module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom C. van der Zanden, Hans L. Bodlaender,
   "Computing Treewidth on the GPU", arXiv:1709.09990, https://arxiv.org/abs/1709.09990.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_09990.Algorithm

/-!
# $(x, y)$-Loop Unnesting State Machine and Semantic Equivalence

This module formalizes Section 4.5 (`main.tex:402-421`, Table 6) of Tom C. van der Zanden and
Hans L. Bodlaender, "Computing Treewidth on the GPU" (`arXiv:1709.09990`):

- **Unnesting iteration budgets (`LoopBudget`, `main.tex:416`)**: either a positive finite bound
  `finite n hn` (`0 < n`) or `unbounded` (`∞`), capturing all parameter pairs in Table 6
  (`(1, 1)`, `(∞, ∞)`, `(1, ∞)`, `(∞, 1)`, `(3, 2)`).
- **3-state machine (`UnnestPhase`, `UnnestState`, `main.tex:414`)**: simulates the three nested
  loops of Listing 1 (outer vertex loop, middle DFS stack loop, inner adjacency-list neighbor loop)
  in a single flattened loop with states:
  1. `scanNeighbors`: processing the adjacency list of the current vertex;
  2. `popStack`: ready to pop the next vertex from the DFS stack (or finish the DFS);
  3. `nextVertex`: ready to begin processing a new candidate vertex `v ∉ S`.
- **Termination and exact semantic equivalence (`main.tex:414-418`)**:
  for every `(x, y : LoopBudget)`, the `(x, y)`-unnested state machine terminates via a strictly
  decreasing well-founded measure (`unnestMeasure`) and produces the exact same successor wavefront
  `wavefrontStep G k {S}` as the 3-nested-loop algorithm of Listing 1
  (`runUnnested_eq_wavefrontStep`, `runUnnested_budget_invariance`).

## Main definitions

- `Papers.arxiv_1709_09990.LoopBudget`
- `Papers.arxiv_1709_09990.UnnestPhase`, `Papers.arxiv_1709_09990.UnnestState`
- `Papers.arxiv_1709_09990.stepInner`, `Papers.arxiv_1709_09990.runInner`,
  `Papers.arxiv_1709_09990.stepMiddle`, `Papers.arxiv_1709_09990.runMiddle`,
  `Papers.arxiv_1709_09990.stepOuter`, `Papers.arxiv_1709_09990.runUnnested`

## Main results

- `Papers.arxiv_1709_09990.runUnnested_eq_wavefrontStep`
- `Papers.arxiv_1709_09990.runUnnested_budget_invariance`
-/

public section

namespace Papers.arxiv_1709_09990

open SimpleGraph

section StateMachine

/-- Iteration budget for $(x, y)$-loop unnesting (`main.tex:416`): either a positive finite step
count `finite n hn` (`0 < n`) or `unbounded` (`∞`). -/
inductive LoopBudget where
  /-- Execute up to `n` iterations (`0 < n`) before yielding to the enclosing loop. -/
  | finite (n : ℕ) (hn : 0 < n) : LoopBudget
  /-- Run the inner loop to completion (`∞`). -/
  | unbounded : LoopBudget
  deriving DecidableEq

/-- The 3-state machine phase of Section 4.5 (`main.tex:414`). -/
inductive UnnestPhase (V : Type*) where
  /-- State (1): processing remaining adjacency-list entries `nbrs` of a popped vertex. -/
  | scanNeighbors (cand : V) (nbrs : List V) (stack : List V) (visited : Finset V) (deg : ℕ)
  /-- State (2): ready to pop the next vertex from `stack`, or conclude the DFS for `cand`. -/
  | popStack (cand : V) (stack : List V) (visited : Finset V) (deg : ℕ)
  /-- State (3): finished a DFS and ready to begin the next candidate vertex from `remaining`. -/
  | nextVertex

/-- Full configuration of the unnested single-loop state machine (`main.tex:414-416`). -/
@[ext]
structure UnnestState (V : Type*) where
  /-- Current phase among the 3 states of `main.tex:414`. -/
  phase : UnnestPhase V
  /-- Candidate vertices yet to be started by the outer loop. -/
  remaining : List V
  /-- Accumulated feasible successor sets `insert v S`. -/
  outp : Finset (Finset V)

variable {V : Type*}

/-- Boolean test for whether a phase is `UnnestPhase.nextVertex`. -/
private def UnnestPhase.isNextVertex : UnnestPhase V → Bool
  | .nextVertex => true
  | _ => false

private lemma UnnestPhase.isNextVertex_eq_true {p : UnnestPhase V} :
    p.isNextVertex = true ↔ p = .nextVertex := by
  cases p <;> simp [UnnestPhase.isNextVertex]

/-- One step of the inner neighbor-scanning loop (`main.tex:414`, State 1). Outside
`scanNeighbors`, this is a no-op. -/
def stepInner [DecidableEq V] (S : Finset V) (st : UnnestState V) : UnnestState V :=
  match st.phase with
  | .scanNeighbors cand [] stack visited deg =>
    { st with phase := .popStack cand stack visited deg }
  | .scanNeighbors cand (w :: ws) stack visited deg =>
    if w ∈ visited then
      { st with phase := .scanNeighbors cand ws stack visited deg }
    else if w ∈ S then
      { st with phase := .scanNeighbors cand ws (w :: stack) (insert w visited) deg }
    else
      { st with phase := .scanNeighbors cand ws stack (insert w visited) (deg + 1) }
  | .popStack _ _ _ _ => st
  | .nextVertex => st

/-- Run the inner neighbor-scanning loop under budget `x : LoopBudget` (`main.tex:416`). -/
def runInner [DecidableEq V] (S : Finset V) (x : LoopBudget) (st : UnnestState V) :
    UnnestState V :=
  match x with
  | .finite n _ => (stepInner S)^[n] st
  | .unbounded =>
    match st.phase with
    | .scanNeighbors cand nbrs stack visited deg =>
      let res := dfsProcessNeighbors S nbrs stack visited deg
      { st with phase := .popStack cand res.1 res.2.1 res.2.2 }
    | .popStack _ _ _ _ => st
    | .nextVertex => st

/-- Maximum adjacency-list length plus `3`, used in the termination measure. -/
private def adjStride [Fintype V] (adj : V → List V) : ℕ :=
  Finset.univ.sup (fun u : V ↦ (adj u).length) + 3

/-- Phase-level termination measure for the inner and middle loops. -/
private def phaseMeasure [Fintype V] [DecidableEq V] (adj : V → List V) : UnnestPhase V → ℕ
  | .nextVertex => 0
  | .popStack _ stack visited _ =>
    (2 * (Finset.univ \ visited).card + stack.length) * adjStride adj + 1
  | .scanNeighbors _ nbrs stack visited _ =>
    (2 * (Finset.univ \ visited).card + stack.length) * adjStride adj + nbrs.length + 2

/-- Global well-founded termination measure for `(x, y)`-unnested execution. -/
private def unnestMeasure [Fintype V] [DecidableEq V] (adj : V → List V)
    (st : UnnestState V) : ℕ :=
  let block := (2 * Fintype.card V + 2) * adjStride adj + 3
  st.remaining.length * block + phaseMeasure adj st.phase

private lemma phaseMeasure_stepInner_le [Fintype V] [DecidableEq V] (S : Finset V)
    (adj : V → List V) (st : UnnestState V) :
    phaseMeasure adj (stepInner S st).phase ≤ phaseMeasure adj st.phase ∧
    (∀ c nbrs stk vis d, st.phase = .scanNeighbors c nbrs stk vis d →
      phaseMeasure adj (stepInner S st).phase < phaseMeasure adj st.phase) ∧
    (stepInner S st).remaining = st.remaining := by
  cases hph : st.phase with
  | nextVertex => simp [stepInner, hph]
  | popStack c stk vis d => simp [stepInner, hph]
  | scanNeighbors c nbrs stk vis d =>
    cases nbrs with
    | nil =>
      simp only [stepInner, hph, phaseMeasure, List.length_nil]
      exact ⟨by omega, fun _ _ _ _ _ _ ↦ by omega, trivial⟩
    | cons w ws =>
      simp only [stepInner, hph]
      split_ifs with hwv hwS
      · simp only [phaseMeasure, List.length_cons]
        exact ⟨by omega, fun _ _ _ _ _ _ ↦ by omega, trivial⟩
      · have hdrop : (Finset.univ \ insert w vis).card + 1 = (Finset.univ \ vis).card := by
          have h1 : Finset.univ \ insert w vis = (Finset.univ \ vis).erase w := by ext z; simp
          rw [h1, Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwv⟩)]
        simp only [phaseMeasure, List.length_cons]
        have hmul :
            (2 * (Finset.univ \ insert w vis).card + (stk.length + 1)) * adjStride adj ≤
              (2 * (Finset.univ \ vis).card + stk.length) * adjStride adj :=
          Nat.mul_le_mul_right _ (by omega)
        exact ⟨by omega, fun _ _ _ _ _ _ ↦ by omega, trivial⟩
      · have hdrop : (Finset.univ \ insert w vis).card + 1 = (Finset.univ \ vis).card := by
          have h1 : Finset.univ \ insert w vis = (Finset.univ \ vis).erase w := by ext z; simp
          rw [h1, Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwv⟩)]
        simp only [phaseMeasure, List.length_cons]
        have hmul :
            (2 * (Finset.univ \ insert w vis).card + stk.length) * adjStride adj ≤
              (2 * (Finset.univ \ vis).card + stk.length) * adjStride adj :=
          Nat.mul_le_mul_right _ (by omega)
        exact ⟨by omega, fun _ _ _ _ _ _ ↦ by omega, trivial⟩

private lemma dfsProcessNeighbors_measure [Fintype V] [DecidableEq V] (S : Finset V)
    (nbrs : List V) :
    ∀ (stk : List V) (vis : Finset V) (d : ℕ),
      let res := dfsProcessNeighbors S nbrs stk vis d
      2 * (Finset.univ \ res.2.1).card + res.1.length ≤
        2 * (Finset.univ \ vis).card + stk.length := by
  induction nbrs with
  | nil => intro stk vis d; simp [dfsProcessNeighbors_nil]
  | cons w ws ih =>
    intro stk vis d
    simp only [dfsProcessNeighbors_cons]
    split_ifs with hwv hwS
    · exact ih stk vis d
    · have hdrop : (Finset.univ \ insert w vis).card + 1 = (Finset.univ \ vis).card := by
        have h1 : Finset.univ \ insert w vis = (Finset.univ \ vis).erase w := by ext z; simp
        rw [h1, Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwv⟩)]
      have h1 := ih (w :: stk) (insert w vis) d
      simp only [List.length_cons] at h1
      omega
    · have hdrop : (Finset.univ \ insert w vis).card + 1 = (Finset.univ \ vis).card := by
        have h1 : Finset.univ \ insert w vis = (Finset.univ \ vis).erase w := by ext z; simp
        rw [h1, Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwv⟩)]
      have h1 := ih stk (insert w vis) (d + 1)
      omega

private lemma phaseMeasure_runInner [Fintype V] [DecidableEq V] (S : Finset V) (adj : V → List V)
    (x : LoopBudget) (st : UnnestState V) :
    phaseMeasure adj (runInner S x st).phase ≤ phaseMeasure adj st.phase ∧
    (∀ c nbrs stk vis d, st.phase = .scanNeighbors c nbrs stk vis d →
      phaseMeasure adj (runInner S x st).phase < phaseMeasure adj st.phase) ∧
    (runInner S x st).remaining = st.remaining := by
  cases x with
  | finite n hn =>
    have hiter : ∀ m (s : UnnestState V),
        phaseMeasure adj ((stepInner S)^[m] s).phase ≤ phaseMeasure adj s.phase ∧
        ((stepInner S)^[m] s).remaining = s.remaining := by
      intro m
      induction m with
      | zero => intro s; simp
      | succ m ih =>
        intro s
        rw [Function.iterate_succ_apply]
        have h1 := phaseMeasure_stepInner_le S adj s
        have h2 := ih (stepInner S s)
        exact ⟨h2.1.trans h1.1, h2.2.trans h1.2.2⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simp only [runInner, Function.iterate_succ_apply]
    have h1 := phaseMeasure_stepInner_le S adj st
    have h2 := hiter k (stepInner S st)
    exact ⟨h2.1.trans h1.1, fun c nbrs stk vis d hph ↦
      lt_of_le_of_lt h2.1 (h1.2.1 c nbrs stk vis d hph), h2.2.trans h1.2.2⟩
  | unbounded =>
    cases hph : st.phase with
    | nextVertex => simp [runInner, hph]
    | popStack c stk vis d => simp [runInner, hph]
    | scanNeighbors c nbrs stk vis d =>
      simp only [runInner, hph, phaseMeasure]
      have hle := dfsProcessNeighbors_measure S nbrs stk vis d
      have hmul := Nat.mul_le_mul_right (adjStride adj) hle
      exact ⟨by omega, fun _ _ _ _ _ _ ↦ by omega, trivial⟩

/-- One step of the middle DFS loop (`main.tex:414, 416`): runs `runInner S x`, then if in
`popStack` pops the next vertex to scan (or finalizes the DFS and transitions to `nextVertex`). -/
def stepMiddle [DecidableEq V] (S : Finset V) (adj : V → List V) (k : ℕ) (x : LoopBudget)
    (st : UnnestState V) : UnnestState V :=
  let st₁ := runInner S x st
  match st₁.phase with
  | .popStack cand [] _ deg =>
    let outp' := if deg ≤ k then insert (insert cand S) st₁.outp else st₁.outp
    { st₁ with phase := .nextVertex, outp := outp' }
  | .popStack cand (u :: rest) visited deg =>
    { st₁ with phase := .scanNeighbors cand (adj u) rest visited deg }
  | .scanNeighbors _ _ _ _ _ => st₁
  | .nextVertex => st₁

private lemma phaseMeasure_stepMiddle [Fintype V] [DecidableEq V] (S : Finset V)
    (adj : V → List V) (k : ℕ) (x : LoopBudget) (st : UnnestState V) :
    phaseMeasure adj (stepMiddle S adj k x st).phase ≤ phaseMeasure adj st.phase ∧
    (st.phase ≠ .nextVertex →
      phaseMeasure adj (stepMiddle S adj k x st).phase < phaseMeasure adj st.phase) ∧
    (stepMiddle S adj k x st).remaining = st.remaining := by
  dsimp only [stepMiddle]
  set st₁ := runInner S x st
  have h1 : phaseMeasure adj st₁.phase ≤ phaseMeasure adj st.phase ∧
      (∀ c nbrs stk vis d, st.phase = .scanNeighbors c nbrs stk vis d →
        phaseMeasure adj st₁.phase < phaseMeasure adj st.phase) ∧
      st₁.remaining = st.remaining := phaseMeasure_runInner S adj x st
  cases hph₁ : st₁.phase with
  | nextVertex =>
    refine ⟨h1.1, fun hne ↦ ?_, h1.2.2⟩
    cases hph : st.phase with
    | nextVertex => exact (hne hph).elim
    | popStack c stk vis d =>
      simp only [hph₁, phaseMeasure]; omega
    | scanNeighbors c nbrs stk vis d =>
      simpa [hph] using h1.2.1 c nbrs stk vis d hph
  | scanNeighbors c nbrs stk vis d =>
    refine ⟨h1.1, fun hne ↦ ?_, h1.2.2⟩
    cases hph : st.phase with
    | nextVertex => exact (hne hph).elim
    | popStack c' stk' vis' d' =>
      exfalso
      cases x with
      | finite n _ =>
        have hfix : ∀ m (s : UnnestState V), s.phase = .popStack c' stk' vis' d' →
            ((stepInner S)^[m] s).phase = .popStack c' stk' vis' d' := by
          intro m
          induction m with
          | zero => intro s hs; simpa using hs
          | succ m ih =>
            intro s hs
            rw [Function.iterate_succ_apply]
            have hstep : stepInner S s = s := by simp [stepInner, hs]
            rw [hstep]; exact ih s hs
        have hsame := hfix n st hph
        change st₁.phase = .popStack c' stk' vis' d' at hsame
        rw [hph₁] at hsame; cases hsame
      | unbounded =>
        have hsame : st₁.phase = .popStack c' stk' vis' d' := by simp [st₁, runInner, hph]
        rw [hph₁] at hsame; cases hsame
    | scanNeighbors c' nbrs' stk' vis' d' =>
      simpa [hph] using h1.2.1 c' nbrs' stk' vis' d' hph
  | popStack c stk vis d =>
    cases stk with
    | nil =>
      have hlt : phaseMeasure adj (UnnestPhase.nextVertex : UnnestPhase V) <
          phaseMeasure adj st₁.phase := by
        rw [hph₁]; simp only [phaseMeasure]; omega
      exact ⟨(le_of_lt hlt).trans h1.1, fun _ ↦ lt_of_lt_of_le hlt h1.1, h1.2.2⟩
    | cons u rest =>
      have hlt : phaseMeasure adj (UnnestPhase.scanNeighbors c (adj u) rest vis d) <
          phaseMeasure adj st₁.phase := by
        rw [hph₁]; simp only [phaseMeasure, List.length_cons]
        have hlen_le : (adj u).length ≤ Finset.univ.sup (fun z : V ↦ (adj z).length) :=
          Finset.le_sup (f := fun z : V ↦ (adj z).length) (Finset.mem_univ u)
        have hstride : adjStride adj = Finset.univ.sup (fun z : V ↦ (adj z).length) + 3 := rfl
        have hmul :
            (2 * (Finset.univ \ vis).card + (rest.length + 1)) * adjStride adj =
              (2 * (Finset.univ \ vis).card + rest.length) * adjStride adj + adjStride adj := by
          rw [← Nat.add_assoc, Nat.add_mul, one_mul]
        omega
      exact ⟨(le_of_lt hlt).trans h1.1, fun _ ↦ lt_of_lt_of_le hlt h1.1, h1.2.2⟩

/-- Run the middle DFS loop to completion when `y = unbounded`. -/
def runMiddleUnbounded [Fintype V] [DecidableEq V] (S : Finset V) (adj : V → List V) (k : ℕ)
    (x : LoopBudget) (st : UnnestState V) : UnnestState V :=
  if st.phase.isNextVertex then
    st
  else
    runMiddleUnbounded S adj k x (stepMiddle S adj k x st)
termination_by phaseMeasure adj st.phase
decreasing_by
  refine (phaseMeasure_stepMiddle S adj k x st).2.1 fun hnv ↦ ?_
  simp [hnv, UnnestPhase.isNextVertex] at *

/-- Run the middle DFS loop under budget `(x, y)` (`main.tex:416`). -/
def runMiddle [Fintype V] [DecidableEq V] (S : Finset V) (adj : V → List V) (k : ℕ)
    (x y : LoopBudget) (st : UnnestState V) : UnnestState V :=
  match y with
  | .finite m _ => (stepMiddle S adj k x)^[m] st
  | .unbounded => runMiddleUnbounded S adj k x st

private lemma phaseMeasure_runMiddle [Fintype V] [DecidableEq V] (S : Finset V)
    (adj : V → List V) (k : ℕ) (x y : LoopBudget) (st : UnnestState V) :
    phaseMeasure adj (runMiddle S adj k x y st).phase ≤ phaseMeasure adj st.phase ∧
    (st.phase ≠ .nextVertex →
      phaseMeasure adj (runMiddle S adj k x y st).phase < phaseMeasure adj st.phase) ∧
    (runMiddle S adj k x y st).remaining = st.remaining := by
  cases y with
  | finite m hm =>
    have hiter : ∀ r (s : UnnestState V),
        phaseMeasure adj ((stepMiddle S adj k x)^[r] s).phase ≤ phaseMeasure adj s.phase ∧
        ((stepMiddle S adj k x)^[r] s).remaining = s.remaining := by
      intro r
      induction r with
      | zero => intro s; simp
      | succ r ih =>
        intro s
        rw [Function.iterate_succ_apply]
        have h1 := phaseMeasure_stepMiddle S adj k x s
        have h2 := ih (stepMiddle S adj k x s)
        exact ⟨h2.1.trans h1.1, h2.2.trans h1.2.2⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    simp only [runMiddle, Function.iterate_succ_apply]
    have h1 := phaseMeasure_stepMiddle S adj k x st
    have h2 := hiter r (stepMiddle S adj k x st)
    exact ⟨h2.1.trans h1.1, fun hne ↦ lt_of_le_of_lt h2.1 (h1.2.1 hne), h2.2.trans h1.2.2⟩
  | unbounded =>
    dsimp only [runMiddle]
    induction st using runMiddleUnbounded.induct S adj k x with
    | case1 st h =>
      rw [runMiddleUnbounded]
      simp only [h, ↓reduceIte]
      exact ⟨le_rfl, fun hne ↦ (hne (UnnestPhase.isNextVertex_eq_true.mp h)).elim, trivial⟩
    | case2 st h ih =>
      rw [runMiddleUnbounded]
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      have h1 := phaseMeasure_stepMiddle S adj k x st
      have hlt := h1.2.1 (fun hnv ↦ h (UnnestPhase.isNextVertex_eq_true.mpr hnv))
      exact ⟨ih.1.trans (le_of_lt hlt), fun _ ↦ lt_of_le_of_lt ih.1 hlt, ih.2.2.trans h1.2.2⟩

/-- One outer iteration of the `(x, y)`-unnested single loop (`main.tex:416`). -/
def stepOuter [Fintype V] [DecidableEq V] (S : Finset V) (adj : V → List V) (k : ℕ)
    (x y : LoopBudget) (st : UnnestState V) : UnnestState V :=
  let st₁ := runMiddle S adj k x y st
  match st₁.phase with
  | .nextVertex =>
    match st₁.remaining with
    | [] => st₁
    | v :: vs =>
      if v ∈ S then
        { st₁ with remaining := vs }
      else
        { st₁ with phase := .popStack v [v] {v} 0, remaining := vs }
  | .popStack _ _ _ _ => st₁
  | .scanNeighbors _ _ _ _ _ => st₁

private lemma unnestMeasure_stepOuter_lt [Fintype V] [DecidableEq V] (S : Finset V)
    (adj : V → List V) (k : ℕ) (x y : LoopBudget) (st : UnnestState V)
    (hnotHalt : ¬ (st.phase = .nextVertex ∧ st.remaining = [])) :
    unnestMeasure adj (stepOuter S adj k x y st) < unnestMeasure adj st := by
  dsimp only [stepOuter]
  set st₁ := runMiddle S adj k x y st
  have h1 : phaseMeasure adj st₁.phase ≤ phaseMeasure adj st.phase ∧
      (st.phase ≠ .nextVertex → phaseMeasure adj st₁.phase < phaseMeasure adj st.phase) ∧
      st₁.remaining = st.remaining := phaseMeasure_runMiddle S adj k x y st
  have hrem₁ : st₁.remaining = st.remaining := h1.2.2
  cases hph₁ : st₁.phase with
  | popStack c stk vis d =>
    dsimp only
    have hne : st.phase ≠ .nextVertex := by
      intro hnv
      have hle : phaseMeasure adj st₁.phase ≤ 0 := by simpa [hnv, phaseMeasure] using h1.1
      rw [hph₁, phaseMeasure] at hle
      omega
    have hlt := h1.2.1 hne
    simp only [unnestMeasure, hrem₁]
    omega
  | scanNeighbors c nbrs stk vis d =>
    dsimp only
    have hne : st.phase ≠ .nextVertex := by
      intro hnv
      have hle : phaseMeasure adj st₁.phase ≤ 0 := by simpa [hnv, phaseMeasure] using h1.1
      rw [hph₁, phaseMeasure] at hle
      omega
    have hlt := h1.2.1 hne
    simp only [unnestMeasure, hrem₁]
    omega
  | nextVertex =>
    cases hrem : st₁.remaining with
    | nil =>
      dsimp only
      have hst_rem : st.remaining = [] := hrem₁.symm.trans hrem
      have hne : st.phase ≠ .nextVertex := fun hnv ↦ hnotHalt ⟨hnv, hst_rem⟩
      have hlt := h1.2.1 hne
      simp only [unnestMeasure, hrem₁]
      omega
    | cons v vs =>
      dsimp only
      have hst_len : st.remaining.length = vs.length + 1 := by
        rw [← hrem₁, hrem, List.length_cons]
      split_ifs with hvS
      · simp only [unnestMeasure, hst_len, phaseMeasure]
        have hmul : (vs.length + 1) * ((2 * Fintype.card V + 2) * adjStride adj + 3) =
            vs.length * ((2 * Fintype.card V + 2) * adjStride adj + 3) +
              ((2 * Fintype.card V + 2) * adjStride adj + 3) := by
          rw [Nat.add_mul, one_mul]
        omega
      · simp only [unnestMeasure, hst_len, phaseMeasure, List.length_singleton]
        have hcard : (Finset.univ \ ({v} : Finset V)).card ≤ Fintype.card V :=
          Finset.card_le_univ _
        have hpm_lt : (2 * (Finset.univ \ ({v} : Finset V)).card + 1) * adjStride adj + 1 <
            (2 * Fintype.card V + 2) * adjStride adj + 3 := by
          have hmul : (2 * (Finset.univ \ ({v} : Finset V)).card + 1) * adjStride adj ≤
              (2 * Fintype.card V + 2) * adjStride adj :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hmul : (vs.length + 1) * ((2 * Fintype.card V + 2) * adjStride adj + 3) =
            vs.length * ((2 * Fintype.card V + 2) * adjStride adj + 3) +
              ((2 * Fintype.card V + 2) * adjStride adj + 3) := by
          rw [Nat.add_mul, one_mul]
        omega

/-- Full execution of the `(x, y)`-unnested single loop (`main.tex:414-416`) until halting at
`phase = nextVertex` and `remaining = []`. -/
def runUnnestedLoop [Fintype V] [DecidableEq V] (S : Finset V) (adj : V → List V) (k : ℕ)
    (x y : LoopBudget) (st : UnnestState V) : Finset (Finset V) :=
  if st.phase.isNextVertex && st.remaining.isEmpty then
    st.outp
  else
    runUnnestedLoop S adj k x y (stepOuter S adj k x y st)
termination_by unnestMeasure adj st
decreasing_by
  refine unnestMeasure_stepOuter_lt S adj k x y st fun ⟨hph, hrem⟩ ↦ ?_
  simp [hph, hrem, UnnestPhase.isNextVertex] at *

/-- Top-level `(x, y)`-unnested single-state expansion (`main.tex:414-418`): runs the `(x, y)`
state machine on candidate list `verts` starting from `phase = nextVertex`, `outp = ∅`. -/
def runUnnested [Fintype V] [DecidableEq V] (S : Finset V) (adj : V → List V) (k : ℕ)
    (x y : LoopBudget) (verts : List V) : Finset (Finset V) :=
  runUnnestedLoop S adj k x y ⟨.nextVertex, verts, ∅⟩

end StateMachine

section SemanticEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Continuation semantics of a list of remaining candidate vertices. -/
private def evalRemaining (S : Finset V) (adj : V → List V) (k : ℕ)
    (verts : List V) (outp : Finset (Finset V)) : Finset (Finset V) :=
  outp ∪
    (verts.toFinset.filter fun v ↦ v ∉ S ∧ dfsElimDegAdj S adj v ≤ k).image (fun v ↦ insert v S)

/-- Continuation semantics of an arbitrary `UnnestState`: the exact final output that completing
the current DFS and all remaining vertices produces. -/
private def evalState (S : Finset V) (adj : V → List V) (k : ℕ)
    (st : UnnestState V) : Finset (Finset V) :=
  match st.phase with
  | .nextVertex => evalRemaining S adj k st.remaining st.outp
  | .popStack cand stack visited deg =>
    let finalDeg := (dfsElimLoop S adj stack visited deg 0).2.1
    let outp' := if finalDeg ≤ k then insert (insert cand S) st.outp else st.outp
    evalRemaining S adj k st.remaining outp'
  | .scanNeighbors cand nbrs stack visited deg =>
    let res := dfsProcessNeighbors S nbrs stack visited deg
    let finalDeg := (dfsElimLoop S adj res.1 res.2.1 res.2.2 0).2.1
    let outp' := if finalDeg ≤ k then insert (insert cand S) st.outp else st.outp
    evalRemaining S adj k st.remaining outp'

private lemma evalState_stepInner (S : Finset V) (adj : V → List V) (k : ℕ)
    (st : UnnestState V) :
    evalState S adj k (stepInner S st) = evalState S adj k st := by
  cases hph : st.phase with
  | nextVertex => simp [stepInner, hph]
  | popStack c stk vis d => simp [stepInner, hph]
  | scanNeighbors c nbrs stk vis d =>
    cases nbrs with
    | nil =>
      simp [stepInner, evalState, hph, dfsProcessNeighbors_nil]
    | cons w ws =>
      simp only [stepInner, evalState, hph, dfsProcessNeighbors_cons]
      by_cases hwv : w ∈ vis
      · simp [hwv]
      · by_cases hwS : w ∈ S <;> simp [hwv, hwS]

private lemma evalState_runInner (S : Finset V) (adj : V → List V) (k : ℕ) (x : LoopBudget)
    (st : UnnestState V) :
    evalState S adj k (runInner S x st) = evalState S adj k st := by
  cases x with
  | finite n _ =>
    have hiter : ∀ m (s : UnnestState V),
        evalState S adj k ((stepInner S)^[m] s) = evalState S adj k s := by
      intro m
      induction m with
      | zero => intro s; rfl
      | succ m ih =>
        intro s
        rw [Function.iterate_succ_apply, ih (stepInner S s), evalState_stepInner]
    exact hiter n st
  | unbounded =>
    cases hph : st.phase with
    | nextVertex => simp [runInner, hph]
    | popStack c stk vis d => simp [runInner, hph]
    | scanNeighbors c nbrs stk vis d =>
      simp [runInner, evalState, hph]

private lemma evalState_stepMiddle (S : Finset V) (adj : V → List V) (k : ℕ) (x : LoopBudget)
    (st : UnnestState V) :
    evalState S adj k (stepMiddle S adj k x st) = evalState S adj k st := by
  dsimp only [stepMiddle]
  rw [← evalState_runInner S adj k x st]
  set st₁ := runInner S x st
  cases hph₁ : st₁.phase with
  | nextVertex => rfl
  | scanNeighbors c nbrs stk vis d => rfl
  | popStack c stk vis d =>
    cases stk with
    | nil =>
      simp [evalState, hph₁, dfsElimLoop_nil]
    | cons u rest =>
      simp only [evalState, hph₁, dfsElimLoop_cons]
      simp only [dfsElimLoop_deg_independent S adj _ _ _ 1 0]

private lemma evalState_runMiddle (S : Finset V) (adj : V → List V) (k : ℕ) (x y : LoopBudget)
    (st : UnnestState V) :
    evalState S adj k (runMiddle S adj k x y st) = evalState S adj k st := by
  cases y with
  | finite m _ =>
    have hiter : ∀ r (s : UnnestState V),
        evalState S adj k ((stepMiddle S adj k x)^[r] s) = evalState S adj k s := by
      intro r
      induction r with
      | zero => intro s; rfl
      | succ r ih =>
        intro s
        rw [Function.iterate_succ_apply, ih (stepMiddle S adj k x s), evalState_stepMiddle]
    exact hiter m st
  | unbounded =>
    dsimp only [runMiddle]
    induction st using runMiddleUnbounded.induct S adj k x with
    | case1 st h =>
      rw [runMiddleUnbounded]
      simp only [h, ↓reduceIte]
    | case2 st h ih =>
      rw [runMiddleUnbounded]
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [ih, evalState_stepMiddle]

private lemma evalState_stepOuter (S : Finset V) (adj : V → List V) (k : ℕ) (x y : LoopBudget)
    (st : UnnestState V) :
    evalState S adj k (stepOuter S adj k x y st) = evalState S adj k st := by
  dsimp only [stepOuter]
  rw [← evalState_runMiddle S adj k x y st]
  set st₁ := runMiddle S adj k x y st
  cases hph₁ : st₁.phase with
  | popStack c stk vis d => rfl
  | scanNeighbors c nbrs stk vis d => rfl
  | nextVertex =>
    cases hrem : st₁.remaining with
    | nil => rfl
    | cons v vs =>
      dsimp only
      split_ifs with hvS
      · simp only [evalState, evalRemaining, hph₁, hrem]
        congr 1
        ext T
        simp only [Finset.mem_image, Finset.mem_filter, List.toFinset_cons, Finset.mem_insert]
        constructor
        · rintro ⟨w, ⟨hw, hwnS, hdeg⟩, rfl⟩
          exact ⟨w, ⟨.inr hw, hwnS, hdeg⟩, rfl⟩
        · rintro ⟨w, ⟨rfl | hw, hwnS, hdeg⟩, rfl⟩
          · exact (hwnS hvS).elim
          · exact ⟨w, ⟨hw, hwnS, hdeg⟩, rfl⟩
      · simp only [evalState, evalRemaining, hph₁, hrem, dfsElimLoop_init_deg]
        split_ifs with hdeg
        · ext T
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            List.toFinset_cons]
          constructor
          · rintro ((rfl | hT) | ⟨w, ⟨hw, hwnS, hd⟩, rfl⟩)
            · exact .inr ⟨v, ⟨.inl rfl, hvS, hdeg⟩, rfl⟩
            · exact .inl hT
            · exact .inr ⟨w, ⟨.inr hw, hwnS, hd⟩, rfl⟩
          · rintro (hT | ⟨w, ⟨rfl | hw, hwnS, hd⟩, rfl⟩)
            · exact .inl (.inr hT)
            · exact .inl (.inl rfl)
            · exact .inr ⟨w, ⟨hw, hwnS, hd⟩, rfl⟩
        · ext T
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, List.toFinset_cons,
            Finset.mem_insert]
          constructor
          · rintro (hT | ⟨w, ⟨hw, hwnS, hd⟩, rfl⟩)
            · exact .inl hT
            · exact .inr ⟨w, ⟨.inr hw, hwnS, hd⟩, rfl⟩
          · rintro (hT | ⟨w, ⟨rfl | hw, hwnS, hd⟩, rfl⟩)
            · exact .inl hT
            · exact (hdeg hd).elim
            · exact .inr ⟨w, ⟨hw, hwnS, hd⟩, rfl⟩

private lemma runUnnestedLoop_eq_evalState (S : Finset V) (adj : V → List V) (k : ℕ)
    (x y : LoopBudget) (st : UnnestState V) :
    runUnnestedLoop S adj k x y st = evalState S adj k st := by
  induction st using runUnnestedLoop.induct S adj k x y with
  | case1 st h =>
    rw [runUnnestedLoop]
    simp only [h, ↓reduceIte]
    simp only [Bool.and_eq_true, UnnestPhase.isNextVertex_eq_true, List.isEmpty_iff] at h
    simp [evalState, evalRemaining, h.1, h.2]
  | case2 st h ih =>
    rw [runUnnestedLoop]
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [ih, evalState_stepOuter]

/-- **Main Loop-Unnesting Semantic Equivalence Theorem (`main.tex:414-418`, Table 6)**:
for every graph `G`, adjacency-list representation `adj`, state `S`, width `k`, full vertex
enumeration `verts` (`∀ v, v ∈ verts`), and arbitrary unnesting budgets `x, y : LoopBudget`
(including `(1, 1)`, `(3, 2)`, `(1, ∞)`, `(∞, 1)`, and `(∞, ∞)`), the `(x, y)`-unnested single-loop
state machine computes the exact same successor wavefront `wavefrontStep G k {S}` as the 3-nested-
loop algorithm of Listing 1. -/
theorem runUnnested_eq_wavefrontStep {G : SimpleGraph V} {adj : V → List V}
    (hadj : ∀ u w, w ∈ adj u ↔ G.Adj u w) (S : Finset V) (k : ℕ) (x y : LoopBudget)
    {verts : List V} (hverts : ∀ v : V, v ∈ verts) :
    runUnnested S adj k x y verts = wavefrontStep G k {S} := by
  rw [runUnnested, runUnnestedLoop_eq_evalState, ← wavefrontStepAdj_eq hadj]
  have hv_univ : verts.toFinset = Finset.univ := by
    ext v; simp [hverts v]
  simp [evalState, evalRemaining, wavefrontStepAdj_singleton, hv_univ]

/-- **Budget invariance (`main.tex:416-418`)**: any two `(x₁, y₁)` and `(x₂, y₂)` unnesting
configurations produce identical outputs on any input `(S, adj, k, verts)`. -/
theorem runUnnested_budget_invariance (S : Finset V) (adj : V → List V) (k : ℕ)
    (x₁ y₁ x₂ y₂ : LoopBudget) (verts : List V) :
    runUnnested S adj k x₁ y₁ verts = runUnnested S adj k x₂ y₂ verts := by
  rw [runUnnested, runUnnested, runUnnestedLoop_eq_evalState, runUnnestedLoop_eq_evalState]

end SemanticEquivalence

end Papers.arxiv_1709_09990
