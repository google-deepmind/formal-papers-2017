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

public import Papers.arxiv_1709_09990.Elimination

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Depth-First Elimination Degree, Breadth-First Wavefront DP, and Iterative Deepening

This module formalizes Section 3.1 (Listing 1, `main.tex:117-158`) of Tom C. van der Zanden and
Hans L. Bodlaender, "Computing Treewidth on the GPU" (`arXiv:1709.09990`):

- **Computable DFS subroutine (`main.tex:130-142`, Listing 1 lines 7–19)**:
  `dfsProcessNeighbors`, `dfsElimLoop`, and `dfsElimDegAdj` compute the degree of `v ∉ S` in the
  graph remaining after eliminating `S` using an explicit stack, visited set, and adjacency-list
  representation `adj : V → List V`. We prove exact correctness (`dfsElimDegAdj_eq_elimDeg`) as
  well as the pop-count bound `≤ S.card + 1` (`dfsElimPopsAdj_le`).
- **Feasible partial elimination prefixes and BFS wavefront DP (`main.tex:123-155`)**:
  `FeasiblePrefix G k S`, `wavefrontStep`, and `wavefront` formalize the level-by-level dynamic
  programming algorithm. We prove `mem_wavefront_iff`, the state-space bound
  `∑ i, (wavefront G k i).card ≤ 2 ^ |V|` (`main.tex:61, 89, 119`), full-depth decision
  correctness (`main.tex:154`), and early termination after `|V| - 1 - k` levels (`main.tex:126,
  156`).
- **Iterative deepening (`main.tex:124-151`)**: `computeTreewidthAdj` and its computable `Fin n`
  specialization `computeTreewidthFin` test increasing `k = 0, ..., n - 1` and return `G.treewidth`
  exactly (`computeTreewidthAdj_eq_treewidth`, `computeTreewidthFin_eq_treewidth`).

## Main definitions

- `Papers.arxiv_1709_09990.dfsProcessNeighbors`, `Papers.arxiv_1709_09990.dfsElimLoop`,
  `Papers.arxiv_1709_09990.dfsElimDegAdj`, `Papers.arxiv_1709_09990.dfsElimPopsAdj`
- `Papers.arxiv_1709_09990.FeasiblePrefix`
- `Papers.arxiv_1709_09990.wavefrontStep`, `Papers.arxiv_1709_09990.wavefront`,
  `Papers.arxiv_1709_09990.wavefrontStepAdj`, `Papers.arxiv_1709_09990.wavefrontAdj`
- `Papers.arxiv_1709_09990.computeTreewidthAdj`, `Papers.arxiv_1709_09990.finAdjList`,
  `Papers.arxiv_1709_09990.computeTreewidthFin`

## Main results

- `Papers.arxiv_1709_09990.dfsElimDegAdj_eq_elimDeg`,
  `Papers.arxiv_1709_09990.dfsElimPopsAdj_le`
- `Papers.arxiv_1709_09990.mem_wavefront_iff`,
  `Papers.arxiv_1709_09990.wavefrontAdj_eq_wavefront`
- `Papers.arxiv_1709_09990.wavefront_card_le_choose`,
  `Papers.arxiv_1709_09990.sum_wavefront_card_le_pow`
- `Papers.arxiv_1709_09990.feasiblePrefix_extends_of_card_compl_le`,
  `Papers.arxiv_1709_09990.wavefront_full_nonempty_iff`,
  `Papers.arxiv_1709_09990.wavefront_early_nonempty_iff`
- `Papers.arxiv_1709_09990.computeTreewidthAdj_eq_treewidth`,
  `Papers.arxiv_1709_09990.computeTreewidthFin_eq_treewidth`
-/

public section

namespace Papers.arxiv_1709_09990

open SimpleGraph

section DFS

variable {V : Type*}

/-- Inner neighbor loop of Listing 1 (`main.tex:135-141`): scans a list of candidate neighbors
`nbrs`, marking each unvisited neighbor `w` visited, pushing `w` onto `stack` if `w ∈ S`, and
otherwise incrementing `deg`. -/
def dfsProcessNeighbors [DecidableEq V] (S : Finset V) :
    List V → List V → Finset V → ℕ → List V × Finset V × ℕ
  | [], stack, visited, deg => (stack, visited, deg)
  | w :: ws, stack, visited, deg =>
    if w ∈ visited then
      dfsProcessNeighbors S ws stack visited deg
    else if w ∈ S then
      dfsProcessNeighbors S ws (w :: stack) (insert w visited) deg
    else
      dfsProcessNeighbors S ws stack (insert w visited) (deg + 1)

/-- Processing an empty neighbor list leaves the DFS state unchanged. -/
@[simp]
theorem dfsProcessNeighbors_nil [DecidableEq V] (S : Finset V) (stack : List V)
    (visited : Finset V) (deg : ℕ) :
    dfsProcessNeighbors S [] stack visited deg = (stack, visited, deg) := by rfl

/-- Processing a nonempty neighbor list branches on `w ∈ visited` and `w ∈ S`. -/
theorem dfsProcessNeighbors_cons [DecidableEq V] (S : Finset V) (w : V) (ws stack : List V)
    (visited : Finset V) (deg : ℕ) :
    dfsProcessNeighbors S (w :: ws) stack visited deg =
      if w ∈ visited then
        dfsProcessNeighbors S ws stack visited deg
      else if w ∈ S then
        dfsProcessNeighbors S ws (w :: stack) (insert w visited) deg
      else
        dfsProcessNeighbors S ws stack (insert w visited) (deg + 1) := by rfl

private lemma dfsProcessNeighbors_spec [Fintype V] [DecidableEq V] (S : Finset V) (nbrs : List V) :
    ∀ (stack : List V) (visited : Finset V) (deg : ℕ),
      let res := dfsProcessNeighbors S nbrs stack visited deg
      res.2.1 = visited ∪ nbrs.toFinset ∧
      res.2.2 = deg + ((nbrs.toFinset \ visited) \ S).card ∧
      (∀ x, x ∈ res.1 ↔ x ∈ stack ∨ (x ∈ nbrs.toFinset ∧ x ∉ visited ∧ x ∈ S)) ∧
      res.1.length + (Finset.univ \ res.2.1).card ≤ stack.length + (Finset.univ \ visited).card ∧
      (∀ w, w ∈ res.1 → w ∈ stack ∨ w ∉ visited) ∧
      res.1.length ≤ stack.length + (res.2.1 \ visited).card := by
  induction nbrs with
  | nil =>
    intro stack visited deg
    exact ⟨by simp [dfsProcessNeighbors], by simp [dfsProcessNeighbors],
      fun x ↦ by simp [dfsProcessNeighbors], by simp [dfsProcessNeighbors],
      fun w hw ↦ .inl hw, by simp [dfsProcessNeighbors]⟩
  | cons w ws ih =>
    intro stack visited deg
    dsimp only [dfsProcessNeighbors]
    split_ifs with hwv hwS
    · obtain ⟨hvis, hdeg, hstk, hmeas, hnew, hlen⟩ := ih stack visited deg
      have hset : visited ∪ (w :: ws).toFinset = visited ∪ ws.toFinset := by
        ext x; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
        constructor
        · rintro (hx | rfl | hx); exacts [.inl hx, .inl hwv, .inr hx]
        · rintro (hx | hx); exacts [.inl hx, .inr (.inr hx)]
      have hsdiff : ((w :: ws).toFinset \ visited) = ws.toFinset \ visited := by
        ext x; simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert]
        exact ⟨fun ⟨hx, hnv⟩ ↦ ⟨hx.resolve_left (fun h ↦ hnv (h ▸ hwv)), hnv⟩,
          fun ⟨hx, hnv⟩ ↦ ⟨.inr hx, hnv⟩⟩
      refine ⟨by rw [hvis, hset], by rw [hdeg, hsdiff], fun x ↦ ?_, hmeas, hnew, ?_⟩
      · rw [hstk]
        simp only [List.toFinset_cons, Finset.mem_insert]
        exact ⟨fun h ↦ h.imp_right fun ⟨hx, h1, h2⟩ ↦ ⟨.inr hx, h1, h2⟩,
          fun h ↦ h.imp_right fun ⟨hx, h1, h2⟩ ↦
            ⟨hx.resolve_left (fun heq ↦ h1 (heq ▸ hwv)), h1, h2⟩⟩
      · simpa only [hvis, hset] using hlen
    · obtain ⟨hvis, hdeg, hstk, hmeas, hnew, hlen⟩ := ih (w :: stack) (insert w visited) deg
      have hset : insert w visited ∪ ws.toFinset = visited ∪ (w :: ws).toFinset := by
        ext x; simp
      have hsdiff : ((w :: ws).toFinset \ visited) \ S = (ws.toFinset \ insert w visited) \ S := by
        ext x
        simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, not_or]
        exact ⟨fun ⟨⟨hx, hnv⟩, hnS⟩ ↦ ⟨⟨hx.resolve_left (fun h ↦ hnS (h ▸ hwS)),
            fun h ↦ hnS (h ▸ hwS), hnv⟩, hnS⟩,
          fun ⟨⟨hx, _, hnv⟩, hnS⟩ ↦ ⟨⟨.inr hx, hnv⟩, hnS⟩⟩
      have hcard_drop :
          (Finset.univ \ insert w visited).card + 1 = (Finset.univ \ visited).card := by
        have h1 : Finset.univ \ insert w visited = (Finset.univ \ visited).erase w := by
          ext x; simp
        rw [h1, Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwv⟩)]
      refine ⟨by rw [hvis, hset], by rw [hdeg, hsdiff], fun x ↦ ?_, ?_, ?_, ?_⟩
      · rw [hstk]
        simp only [List.mem_cons, List.toFinset_cons, Finset.mem_insert, not_or]
        constructor
        · rintro ((rfl | hx) | ⟨hx, ⟨hxw, hxv⟩, hxS⟩)
          · exact .inr ⟨.inl rfl, hwv, hwS⟩
          · exact .inl hx
          · exact .inr ⟨.inr hx, hxv, hxS⟩
        · rintro (hx | ⟨hx, hxv, hxS⟩)
          · exact .inl (.inr hx)
          · rcases hx with rfl | hx
            · exact .inl (.inl rfl)
            · by_cases hxw : x = w
              · exact .inl (.inl hxw)
              · exact .inr ⟨hx, ⟨hxw, hxv⟩, hxS⟩
      · simp only [List.length_cons] at hmeas
        omega
      · intro x hx
        rcases hnew x hx with h | h
        · simp only [List.mem_cons] at h
          exact h.elim (fun heq ↦ .inr (heq ▸ hwv)) .inl
        · exact .inr fun hv ↦ h (Finset.mem_insert_of_mem hv)
      · have hsub : (insert w visited ∪ ws.toFinset) \ insert w visited ⊆
            ((visited ∪ (w :: ws).toFinset) \ visited).erase w := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase,
            List.toFinset_cons, not_or] at hx ⊢
          exact ⟨hx.2.1, hx.1.imp_left (fun h ↦ h.resolve_left hx.2.1) |>.imp_right .inr, hx.2.2⟩
        have hw_mem : w ∈ (visited ∪ (w :: ws).toFinset) \ visited :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (by simp), hwv⟩
        have hcard_le : ((insert w visited ∪ ws.toFinset) \ insert w visited).card + 1 ≤
            ((visited ∪ (w :: ws).toFinset) \ visited).card := by
          rw [← Finset.card_erase_add_one hw_mem]
          exact Nat.add_le_add_right (Finset.card_le_card hsub) 1
        rw [hvis] at hlen ⊢
        rw [hset]
        simp only [List.length_cons] at hlen
        omega
    · obtain ⟨hvis, hdeg, hstk, hmeas, hnew, hlen⟩ := ih stack (insert w visited) (deg + 1)
      have hset : insert w visited ∪ ws.toFinset = visited ∪ (w :: ws).toFinset := by
        ext x; simp
      have hsdiff : ((w :: ws).toFinset \ visited) \ S =
          insert w ((ws.toFinset \ insert w visited) \ S) := by
        ext x
        simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, not_or]
        constructor
        · rintro ⟨⟨rfl | hx, hnv⟩, hnS⟩
          · exact .inl rfl
          · by_cases hxw : x = w
            · exact .inl hxw
            · exact .inr ⟨⟨hx, hxw, hnv⟩, hnS⟩
        · rintro (rfl | ⟨⟨hx, _, hnv⟩, hnS⟩)
          · exact ⟨⟨.inl rfl, hwv⟩, hwS⟩
          · exact ⟨⟨.inr hx, hnv⟩, hnS⟩
      have hw_notMem : w ∉ (ws.toFinset \ insert w visited) \ S := by simp
      have hcard_drop :
          (Finset.univ \ insert w visited).card + 1 = (Finset.univ \ visited).card := by
        have h1 : Finset.univ \ insert w visited = (Finset.univ \ visited).erase w := by
          ext x; simp
        rw [h1, Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwv⟩)]
      refine ⟨by rw [hvis, hset], ?_, fun x ↦ ?_, by omega, ?_, ?_⟩
      · rw [hdeg, hsdiff, Finset.card_insert_of_notMem hw_notMem]; omega
      · rw [hstk]
        simp only [List.toFinset_cons, Finset.mem_insert, not_or]
        constructor
        · rintro (hx | ⟨hx, ⟨_, hxv⟩, hxS⟩)
          · exact .inl hx
          · exact .inr ⟨.inr hx, hxv, hxS⟩
        · rintro (hx | ⟨hx, hxv, hxS⟩)
          · exact .inl hx
          · rcases hx with rfl | hx
            · exact (hwS hxS).elim
            · exact .inr ⟨hx, ⟨fun h ↦ hwS (h ▸ hxS), hxv⟩, hxS⟩
      · intro x hx
        exact (hnew x hx).imp_right fun h hv ↦ h (Finset.mem_insert_of_mem hv)
      · have hsub : (insert w visited ∪ ws.toFinset) \ insert w visited ⊆
            (visited ∪ (w :: ws).toFinset) \ visited := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, List.toFinset_cons,
            not_or] at hx ⊢
          exact ⟨hx.1.imp_left (fun h ↦ h.resolve_left hx.2.1) |>.imp_right .inr, hx.2.2⟩
        rw [hvis] at hlen ⊢
        rw [hset]
        exact hlen.trans (Nat.add_le_add_left (Finset.card_le_card hsub) _)

/-- Main DFS while-loop of Listing 1 (`main.tex:133-142`): pops vertices from `stack` until empty,
returning `(finalVisited, degree, popCount)`. -/
def dfsElimLoop [Fintype V] [DecidableEq V] (S : Finset V) (adj : V → List V) :
    List V → Finset V → ℕ → ℕ → Finset V × ℕ × ℕ
  | [], visited, deg, pops => (visited, deg, pops)
  | u :: rest, visited, deg, pops =>
    let res := dfsProcessNeighbors S (adj u) rest visited deg
    dfsElimLoop S adj res.1 res.2.1 res.2.2 (pops + 1)
termination_by stack visited _ _ => 2 * (Finset.univ \ visited).card + stack.length
decreasing_by
  have hspec := dfsProcessNeighbors_spec S (adj u) rest visited deg
  have h1 : res.1.length + (Finset.univ \ res.2.1).card ≤
      rest.length + (Finset.univ \ visited).card := hspec.2.2.2.1
  have h2 : (Finset.univ \ res.2.1).card ≤ (Finset.univ \ visited).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
    rw [hspec.1] at hx
    exact fun hv ↦ hx (Finset.mem_union_left _ hv)
  simp only [List.length_cons]
  change 2 * (Finset.univ \ res.2.1).card + res.1.length <
    2 * (Finset.univ \ visited).card + (rest.length + 1)
  omega

/-- Computable DFS elimination degree (`main.tex:130-142`): initializes `stack := [v]`,
`visited := {v}`, `degree := 0` and returns the computed degree. -/
def dfsElimDegAdj [Fintype V] [DecidableEq V] (S : Finset V) (adj : V → List V) (v : V) : ℕ :=
  (dfsElimLoop S adj [v] {v} 0 0).2.1

/-- An empty stack terminates `dfsElimLoop` immediately. -/
@[simp]
theorem dfsElimLoop_nil [Fintype V] [DecidableEq V] (S : Finset V) (adj : V → List V)
    (visited : Finset V) (deg pops : ℕ) :
    dfsElimLoop S adj [] visited deg pops = (visited, deg, pops) := by
  rw [dfsElimLoop]

/-- Popping `u` from the DFS stack processes `adj u` and recurses with `pops + 1`. -/
theorem dfsElimLoop_cons [Fintype V] [DecidableEq V] (S : Finset V) (adj : V → List V)
    (u : V) (rest : List V) (visited : Finset V) (deg pops : ℕ) :
    dfsElimLoop S adj (u :: rest) visited deg pops =
      let res := dfsProcessNeighbors S (adj u) rest visited deg
      dfsElimLoop S adj res.1 res.2.1 res.2.2 (pops + 1) := by
  rw [dfsElimLoop]

/-- The final degree returned by `dfsElimLoop` is independent of the pop counter `pops`. -/
theorem dfsElimLoop_deg_independent [Fintype V] [DecidableEq V] (S : Finset V) (adj : V → List V) :
    ∀ (stack : List V) (visited : Finset V) (deg p₁ p₂ : ℕ),
      (dfsElimLoop S adj stack visited deg p₁).2.1 =
        (dfsElimLoop S adj stack visited deg p₂).2.1 := by
  intro stack visited deg p₁
  induction stack, visited, deg, p₁ using dfsElimLoop.induct S adj with
  | case1 visited deg p₁ =>
    intro p₂
    simp [dfsElimLoop_nil]
  | case2 u rest visited deg p₁ res ih =>
    intro p₂
    rw [dfsElimLoop_cons, dfsElimLoop_cons]
    exact ih (p₂ + 1)

/-- Initializing `dfsElimLoop` at `([v], {v}, 0, 0)` computes `dfsElimDegAdj S adj v`. -/
theorem dfsElimLoop_init_deg [Fintype V] [DecidableEq V] (S : Finset V) (adj : V → List V)
    (v : V) :
    (dfsElimLoop S adj [v] {v} 0 0).2.1 = dfsElimDegAdj S adj v := by rfl

/-- Number of stack pops performed by `dfsElimLoop` starting from `v`. -/
def dfsElimPopsAdj [Fintype V] [DecidableEq V] (S : Finset V) (adj : V → List V) (v : V) : ℕ :=
  (dfsElimLoop S adj [v] {v} 0 0).2.2

/-- Loop invariant for `dfsElimLoop`. -/
private def DfsInv [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (v : V)
    (stack : List V) (visited : Finset V) (deg : ℕ) (pops : ℕ) : Prop :=
  v ∈ visited ∧
  deg = (visited \ insert v S).card ∧
  (∀ x ∈ stack, x ∈ visited ∧ (x = v ∨ x ∈ S)) ∧
  stack.Nodup ∧
  (∀ x ∈ visited, x = v ∨ ∃ p : G.Walk v x, ∀ w ∈ p.support, w = v ∨ w = x ∨ w ∈ S) ∧
  (∀ u ∈ visited, (u = v ∨ u ∈ S) → u ∉ stack → ∀ w, G.Adj u w → w ∈ visited) ∧
  pops + stack.length ≤ (visited ∩ insert v S).card

private lemma dfsElimLoop_inv [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {adj : V → List V} (hadj : ∀ u w, w ∈ adj u ↔ G.Adj u w) {v : V} :
    ∀ (stack : List V) (visited : Finset V) (deg pops : ℕ),
      DfsInv G S v stack visited deg pops →
      let out := dfsElimLoop S adj stack visited deg pops
      DfsInv G S v [] out.1 out.2.1 out.2.2 := by
  intro stack visited deg pops
  induction stack, visited, deg, pops using dfsElimLoop.induct S adj with
  | case1 visited deg pops =>
    intro hinv
    simpa [dfsElimLoop] using hinv
  | case2 u rest visited deg pops res ih =>
    intro hinv
    rcases hinv with ⟨hv_vis, hdeg, hstk_mem, hstk_nd, hreach, hfront, hpops⟩
    have hspec := dfsProcessNeighbors_spec S (adj u) rest visited deg
    obtain ⟨hvis', hdeg', hstk', -, -, -⟩ := hspec
    have hu_mem := hstk_mem u (List.mem_cons_self ..)
    have hnd_cons := List.nodup_cons.mp hstk_nd
    have hinv' : DfsInv G S v res.1 res.2.1 res.2.2 (pops + 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hvis']; exact Finset.mem_union_left _ hv_vis
      · rw [hdeg', hdeg, hvis']
        have hdisj : Disjoint (visited \ insert v S) (((adj u).toFinset \ visited) \ S) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx2).1).2 (Finset.mem_sdiff.mp hx1).1
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, not_or]
        constructor
        · rintro (⟨hxv, hne, hnS⟩ | ⟨⟨hxadj, hxnv⟩, hnS⟩)
          · exact ⟨.inl hxv, hne, hnS⟩
          · exact ⟨.inr hxadj, fun heq ↦ hxnv (heq ▸ hv_vis), hnS⟩
        · rintro ⟨hxv | hxadj, hne, hnS⟩
          · exact .inl ⟨hxv, hne, hnS⟩
          · by_cases hx : x ∈ visited
            · exact .inl ⟨hx, hne, hnS⟩
            · exact .inr ⟨⟨hxadj, hx⟩, hnS⟩
      · intro x hx
        rcases (hstk' x).mp hx with hrest | ⟨hxadj, _, hxS⟩
        · have hm := hstk_mem x (List.mem_cons_of_mem u hrest)
          exact ⟨hvis' ▸ Finset.mem_union_left _ hm.1, hm.2⟩
        · exact ⟨hvis' ▸ Finset.mem_union_right _ hxadj, .inr hxS⟩
      · have hnd_aux : ∀ (ws : List V) (st : List V) (vis : Finset V) (d : ℕ),
            st.Nodup → (∀ x ∈ st, x ∈ vis) → (dfsProcessNeighbors S ws st vis d).1.Nodup := by
          intro ws
          induction ws with
          | nil => intro st vis d hnd _; exact hnd
          | cons w ws' ihw =>
            intro st vis d hnd hsub
            dsimp only [dfsProcessNeighbors]
            split_ifs with hwv hwS
            · exact ihw st vis d hnd hsub
            · refine ihw (w :: st) (insert w vis) d
                (List.nodup_cons.mpr ⟨fun hwst ↦ hwv (hsub w hwst), hnd⟩) fun x hx ↦ ?_
              rcases List.mem_cons.mp hx with rfl | hxs
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hsub x hxs)
            · exact ihw st (insert w vis) (d + 1) hnd fun x hx ↦
                Finset.mem_insert_of_mem (hsub x hx)
        exact hnd_aux (adj u) rest visited deg hnd_cons.2 fun x hx ↦
          (hstk_mem x (List.mem_cons_of_mem u hx)).1
      · intro x hx
        rw [hvis', Finset.mem_union] at hx
        rcases hx with hxvis | hxadj
        · exact hreach x hxvis
        · have huadj : G.Adj u x := (hadj u x).mp (List.mem_toFinset.mp hxadj)
          rcases hreach u hu_mem.1 with rfl | ⟨p, hp⟩
          · right
            refine ⟨.cons huadj .nil, fun w hw ↦ ?_⟩
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hw
            exact hw.elim .inl (fun h ↦ .inr (.inl h))
          · right
            refine ⟨p.concat huadj, fun w hw ↦ ?_⟩
            rw [p.concat_eq_append huadj, Walk.mem_support_append_iff, Walk.support_cons,
              Walk.support_nil, List.mem_cons, List.mem_singleton] at hw
            rcases hw with hwp | rfl | rfl
            · rcases hp w hwp with rfl | rfl | hwS
              · exact .inl rfl
              · exact hu_mem.2.elim .inl (fun h ↦ .inr (.inr h))
              · exact .inr (.inr hwS)
            · exact hu_mem.2.elim .inl (fun h ↦ .inr (.inr h))
            · exact .inr (.inl rfl)
      · intro x hx hxS hxnstk w hxw
        rw [hvis', Finset.mem_union] at hx ⊢
        rcases hx with hxvis | hxadj
        · by_cases hxu : x = u
          · subst hxu; exact .inr (List.mem_toFinset.mpr ((hadj x w).mpr hxw))
          · have hxn : x ∉ u :: rest := by
              rw [List.mem_cons, not_or]
              exact ⟨hxu, fun h ↦ hxnstk ((hstk' x).mpr (.inl h))⟩
            exact .inl (hfront x hxvis hxS hxn w hxw)
        · by_cases hxvis : x ∈ visited
          · by_cases hxu : x = u
            · subst hxu; exact .inr (List.mem_toFinset.mpr ((hadj x w).mpr hxw))
            · have hxn : x ∉ u :: rest := by
                rw [List.mem_cons, not_or]
                exact ⟨hxu, fun h ↦ hxnstk ((hstk' x).mpr (.inl h))⟩
              exact .inl (hfront x hxvis hxS hxn w hxw)
          · exfalso
            rcases hxS with rfl | hxS'
            · exact hxvis hv_vis
            · exact hxnstk ((hstk' x).mpr (.inr ⟨hxadj, hxvis, hxS'⟩))
      · have hlen_exact : res.1.length = rest.length + (((adj u).toFinset \ visited) ∩ S).card := by
          have haux : ∀ (ws : List V) (st : List V) (vis : Finset V) (d : ℕ),
              (dfsProcessNeighbors S ws st vis d).1.length =
                st.length + ((ws.toFinset \ vis) ∩ S).card := by
            intro ws
            induction ws with
            | nil => intro st vis d; simp [dfsProcessNeighbors]
            | cons w ws' ihw =>
              intro st vis d
              dsimp only [dfsProcessNeighbors]
              split_ifs with hwv hwS
              · rw [ihw]
                congr 2
                ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, List.toFinset_cons,
                  Finset.mem_insert]
                exact ⟨fun ⟨⟨hx, hnv⟩, hxS⟩ ↦ ⟨⟨.inr hx, hnv⟩, hxS⟩,
                  fun ⟨⟨hx, hnv⟩, hxS⟩ ↦
                    ⟨⟨hx.resolve_left (fun h ↦ hnv (h ▸ hwv)), hnv⟩, hxS⟩⟩
              · rw [ihw, List.length_cons]
                have hset_eq : ((w :: ws').toFinset \ vis) ∩ S =
                    insert w ((ws'.toFinset \ insert w vis) ∩ S) := by
                  ext x
                  simp only [Finset.mem_inter, Finset.mem_sdiff, List.toFinset_cons,
                    Finset.mem_insert, not_or]
                  constructor
                  · rintro ⟨⟨rfl | hx, hnv⟩, hxS⟩
                    · exact .inl rfl
                    · by_cases hxw : x = w
                      · exact .inl hxw
                      · exact .inr ⟨⟨hx, hxw, hnv⟩, hxS⟩
                  · rintro (rfl | ⟨⟨hx, _, hnv⟩, hxS⟩)
                    · exact ⟨⟨.inl rfl, hwv⟩, hwS⟩
                    · exact ⟨⟨.inr hx, hnv⟩, hxS⟩
                have hwn : w ∉ (ws'.toFinset \ insert w vis) ∩ S := by simp
                rw [hset_eq, Finset.card_insert_of_notMem hwn]; omega
              · rw [ihw]
                congr 2
                ext x
                simp only [Finset.mem_inter, Finset.mem_sdiff, List.toFinset_cons,
                  Finset.mem_insert, not_or]
                exact ⟨fun ⟨⟨hx, _, hnv⟩, hxS⟩ ↦ ⟨⟨.inr hx, hnv⟩, hxS⟩,
                  fun ⟨⟨hx, hnv⟩, hxS⟩ ↦ ⟨⟨hx.resolve_left (fun h ↦ hwS (h ▸ hxS)),
                    fun h ↦ hwS (h ▸ hxS), hnv⟩, hxS⟩⟩
          exact haux (adj u) rest visited deg
        have hdisj_s : Disjoint (visited ∩ insert v S) (((adj u).toFinset \ visited) ∩ S) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).1).2 (Finset.mem_inter.mp hx1).1
        have hunion_sub : (visited ∩ insert v S) ∪ (((adj u).toFinset \ visited) ∩ S) ⊆
            res.2.1 ∩ insert v S := by
          intro x hx
          rw [hvis']
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
            Finset.mem_insert] at hx ⊢
          rcases hx with ⟨hxv, hxs⟩ | ⟨⟨hxa, _⟩, hxS⟩
          · exact ⟨.inl hxv, hxs⟩
          · exact ⟨.inr hxa, .inr hxS⟩
        have hcard_le := Finset.card_le_card hunion_sub
        rw [Finset.card_union_of_disjoint hdisj_s] at hcard_le
        simp only [List.length_cons] at hpops
        omega
    simpa [dfsElimLoop, res] using ih hinv'

private lemma dfsInit_inv [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (v : V) :
    DfsInv G S v [v] {v} 0 0 := by
  refine ⟨Finset.mem_singleton_self v, ?_, ?_, List.nodup_singleton v, ?_, ?_, ?_⟩
  · have : ({v} : Finset V) \ insert v S = ∅ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
        Finset.notMem_empty, iff_false, not_and, not_not]
      exact fun h ↦ .inl h
    rw [this, Finset.card_empty]
  · intro x hx
    rw [List.mem_singleton] at hx; subst hx
    exact ⟨Finset.mem_singleton_self _, .inl rfl⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx; exact .inl hx
  · intro u hu _ hnu
    rw [Finset.mem_singleton] at hu
    exact (hnu (by simp [hu])).elim
  · simp

/-- **Exact correctness of Listing 1's DFS subroutine (`main.tex:123, 130-142`)**:
for any adjacency-list representation `adj` of `G` and any `v`, `dfsElimDegAdj S adj v`
computes `elimDeg G S v = |Q(S, v)|`. -/
theorem dfsElimDegAdj_eq_elimDeg [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {adj : V → List V} (hadj : ∀ u w, w ∈ adj u ↔ G.Adj u w) (S : Finset V) (v : V) :
    dfsElimDegAdj S adj v = elimDeg G S v := by
  have hfinal := dfsElimLoop_inv hadj [v] {v} 0 0 (dfsInit_inv G S v)
  rcases hfinal with ⟨hv_vis, hdeg, -, -, hreach, hfront, -⟩
  dsimp only [dfsElimDegAdj]
  rw [hdeg, ← card_elimReachableFinset]
  congr 1
  ext u
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or, mem_elimReachableFinset,
    mem_elimReachable_iff_exists_isPath]
  constructor
  · rintro ⟨hu_vis, huv, huS⟩
    refine ⟨huS, huv, ?_⟩
    rcases hreach u hu_vis with rfl | ⟨p, hp⟩
    · exact (huv rfl).elim
    · refine ⟨p.bypass, p.bypass_isPath, fun w hw hwv hwu ↦ ?_⟩
      rcases hp w (p.support_bypass_subset_support hw) with rfl | rfl | hwS
      · exact (hwv rfl).elim
      · exact (hwu rfl).elim
      · exact hwS
  · rintro ⟨huS, huv, p, hp_path, hp⟩
    refine ⟨?_, huv, huS⟩
    have hall : ∀ {a b : V} (q : G.Walk a b),
        a ∈ (dfsElimLoop S adj [v] {v} 0 0).1 →
        (∀ w ∈ q.support.dropLast, w = v ∨ w ∈ S) → b ∈ (dfsElimLoop S adj [v] {v} 0 0).1 := by
      intro a b q ha hq
      induction q with
      | nil => exact ha
      | @cons x y z hxy q' ih =>
        have hx_drop : x ∈ (Walk.cons hxy q').support.dropLast := by
          rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q')]
          exact List.mem_cons_self ..
        have hx_in : x = v ∨ x ∈ S := hq x hx_drop
        have hy_vis : y ∈ (dfsElimLoop S adj [v] {v} 0 0).1 :=
          hfront x ha hx_in List.not_mem_nil y hxy
        refine ih hy_vis fun w hw ↦ hq w ?_
        rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q')]
        exact List.mem_cons_of_mem x hw
    refine hall p hv_vis fun w hw ↦ ?_
    have hw_supp : w ∈ p.support := List.mem_of_mem_dropLast hw
    have hwu : w ≠ u := by
      intro hEq
      have hnd := hp_path.support_nodup
      have hne := Walk.support_ne_nil p
      have hconc : p.support.dropLast ++ [u] = p.support := by
        have hlast : p.support.getLast hne = u := Walk.getLast_support p
        exact (congrArg (fun x ↦ p.support.dropLast ++ [x]) hlast.symm).trans
          (List.dropLast_append_getLast hne)
      rw [← hconc, List.nodup_append] at hnd
      exact hnd.2.2 u (hEq ▸ hw) u (List.mem_singleton_self u) rfl
    by_cases hwv : w = v
    · exact .inl hwv
    · exact .inr (hp w hw_supp hwv hwu)

/-- **DFS pop-count bound (`main.tex:99, 237`)**: each vertex of `insert v S` is popped from the
DFS stack at most once, so `dfsElimPopsAdj S adj v ≤ S.card + 1 ≤ Fintype.card V`. -/
theorem dfsElimPopsAdj_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {adj : V → List V} (hadj : ∀ u w, w ∈ adj u ↔ G.Adj u w) (S : Finset V) (v : V) :
    dfsElimPopsAdj S adj v ≤ (insert v S).card ∧ dfsElimPopsAdj S adj v ≤ Fintype.card V := by
  have hfinal := dfsElimLoop_inv hadj [v] {v} 0 0 (dfsInit_inv G S v)
  have hpops := hfinal.2.2.2.2.2.2
  simp only [List.length_nil, add_zero] at hpops
  refine ⟨hpops.trans (Finset.card_le_card Finset.inter_subset_right),
    hpops.trans (Finset.card_le_univ _)⟩

end DFS

section Wavefront

variable {V : Type*} [Fintype V]

/-- A vertex subset `S : Finset V` is a *`k`-feasible elimination prefix* (`main.tex:91, 154`)
if its vertices can be eliminated one by one without ever eliminating a vertex of degree `> k`. -/
inductive FeasiblePrefix (G : SimpleGraph V) (k : ℕ) : Finset V → Prop
  | empty : FeasiblePrefix G k ∅
  | insert {S : Finset V} {v : V} :
      FeasiblePrefix G k S → v ∉ S → elimDeg G S v ≤ k →
        ∀ [DecidableEq V], FeasiblePrefix G k (insert v S)

/-- Monotonicity of `FeasiblePrefix` in the width bound `k`. -/
theorem FeasiblePrefix.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {S : Finset V}
    (hS : FeasiblePrefix G k₁ S) : FeasiblePrefix G k₂ S := by
  induction hS with
  | empty => exact .empty
  | insert _ hv hdeg ih => exact .insert ih hv (hdeg.trans h)

/-- One BFS wavefront expansion step (`main.tex:127-147`, Listing 1 lines 4–24): expands every
state `S ∈ inp` by every `v ∉ S` whose elimination degree `elimDeg G S v` is at most `k`. -/
noncomputable def wavefrontStep (G : SimpleGraph V) (k : ℕ)
    (inp : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact inp.biUnion fun S ↦
    (Finset.univ.filter fun v ↦ v ∉ S ∧ elimDeg G S v ≤ k).image (fun v ↦ insert v S)

/-- The `i`-th BFS wavefront `wavefront G k i` (`main.tex:125-148`). -/
noncomputable def wavefront (G : SimpleGraph V) (k : ℕ) : ℕ → Finset (Finset V)
  | 0 => {∅}
  | i + 1 => wavefrontStep G k (wavefront G k i)

/-- Level-0 wavefront contains only the empty set. -/
@[simp]
theorem wavefront_zero (G : SimpleGraph V) (k : ℕ) : wavefront G k 0 = {∅} := by rfl

/-- Wavefront recurrence equation. -/
@[simp]
theorem wavefront_succ (G : SimpleGraph V) (k i : ℕ) :
    wavefront G k (i + 1) = wavefrontStep G k (wavefront G k i) := by rfl

/-- Monotonicity of `wavefrontStep` in the input state set. -/
theorem wavefrontStep_mono {G : SimpleGraph V} {k : ℕ} {A B : Finset (Finset V)} (h : A ⊆ B) :
    wavefrontStep G k A ⊆ wavefrontStep G k B := by
  classical
  intro T hT
  simp only [wavefrontStep, Finset.mem_biUnion] at hT ⊢
  rcases hT with ⟨S, hSA, hTS⟩
  exact ⟨S, h hSA, hTS⟩

/-- Inserting a valid next vertex `v ∉ S` with `elimDeg G S v ≤ k` lies in
`wavefrontStep G k {S}`. -/
theorem insert_mem_wavefrontStep_singleton [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {S : Finset V} {v : V} (hv : v ∉ S) (hdeg : elimDeg G S v ≤ k) :
    insert v S ∈ wavefrontStep G k {S} := by
  classical
  simp only [wavefrontStep, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨S, rfl, v, ⟨hv, hdeg⟩, by convert rfl⟩

/-- Computable BFS wavefront expansion step using `dfsElimDegAdj` (Listing 1 lines 4–24). -/
def wavefrontStepAdj [DecidableEq V] (adj : V → List V) (k : ℕ)
    (inp : Finset (Finset V)) : Finset (Finset V) :=
  inp.biUnion fun S ↦
    (Finset.univ.filter fun v ↦ v ∉ S ∧ dfsElimDegAdj S adj v ≤ k).image (fun v ↦ insert v S)

/-- Expanding a singleton wavefront `{S}` with `wavefrontStepAdj` produces the filtered image over
all vertices `v ∉ S` with `dfsElimDegAdj S adj v ≤ k`. -/
theorem wavefrontStepAdj_singleton [DecidableEq V] (adj : V → List V) (k : ℕ) (S : Finset V) :
    wavefrontStepAdj adj k {S} =
      (Finset.univ.filter fun v ↦ v ∉ S ∧ dfsElimDegAdj S adj v ≤ k).image
        (fun v ↦ insert v S) := by
  simp [wavefrontStepAdj]

/-- Computable `i`-th BFS wavefront using `dfsElimDegAdj` (Listing 1 lines 2–25). -/
def wavefrontAdj [DecidableEq V] (adj : V → List V) (k : ℕ) : ℕ → Finset (Finset V)
  | 0 => {∅}
  | i + 1 => wavefrontStepAdj adj k (wavefrontAdj adj k i)

/-- The computable DFS-based wavefront step coincides with the mathematical `wavefrontStep`. -/
theorem wavefrontStepAdj_eq [DecidableEq V] {G : SimpleGraph V} {adj : V → List V}
    (hadj : ∀ u w, w ∈ adj u ↔ G.Adj u w) (k : ℕ) (inp : Finset (Finset V)) :
    wavefrontStepAdj adj k inp = wavefrontStep G k inp := by
  ext T
  simp only [wavefrontStepAdj, wavefrontStep, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨S, hS, v, ⟨hv, hdeg⟩, rfl⟩
    rw [dfsElimDegAdj_eq_elimDeg hadj] at hdeg
    exact ⟨S, hS, v, ⟨hv, hdeg⟩, by convert rfl⟩
  · rintro ⟨S, hS, v, ⟨hv, hdeg⟩, rfl⟩
    exact ⟨S, hS, v, ⟨hv, by rwa [dfsElimDegAdj_eq_elimDeg hadj]⟩, by convert rfl⟩

/-- The computable DFS-based wavefront `wavefrontAdj` coincides with `wavefront` at every level. -/
theorem wavefrontAdj_eq_wavefront [DecidableEq V] {G : SimpleGraph V} {adj : V → List V}
    (hadj : ∀ u w, w ∈ adj u ↔ G.Adj u w) (k i : ℕ) :
    wavefrontAdj adj k i = wavefront G k i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [wavefrontAdj, wavefront, ih, wavefrontStepAdj_eq hadj]

/-- **Exact characterization of the BFS wavefront (`main.tex:91, 154`)**:
`S ∈ wavefront G k i` if and only if `S.card = i` and `FeasiblePrefix G k S`. -/
theorem mem_wavefront_iff {G : SimpleGraph V} {k i : ℕ} {S : Finset V} :
    S ∈ wavefront G k i ↔ S.card = i ∧ FeasiblePrefix G k S := by
  classical
  induction i generalizing S with
  | zero =>
    simp only [wavefront, Finset.mem_singleton, Finset.card_eq_zero]
    exact ⟨fun h ↦ ⟨h, h ▸ .empty⟩, fun ⟨h, _⟩ ↦ h⟩
  | succ i ih =>
    simp only [wavefront, wavefrontStep, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨T, hT, v, ⟨hv, hdeg⟩, rfl⟩
      obtain ⟨hcard, hfeas⟩ := ih.mp hT
      exact ⟨by rw [Finset.card_insert_of_notMem hv, hcard], .insert hfeas hv hdeg⟩
    · rintro ⟨hcard, hfeas⟩
      cases hfeas with
      | empty => simp at hcard
      | @insert T v hT hv hdeg _ =>
        have hTcard : T.card = i := by
          have := Finset.card_insert_of_notMem hv
          omega
        exact ⟨T, ih.mpr ⟨hTcard, hT⟩, v, ⟨hv, hdeg⟩, by convert rfl⟩

/-- Every level-`i` wavefront has cardinality at most `n.choose i`. -/
theorem wavefront_card_le_choose (G : SimpleGraph V) (k i : ℕ) :
    (wavefront G k i).card ≤ (Fintype.card V).choose i := by
  classical
  have hsub : wavefront G k i ⊆ Finset.powersetCard i (Finset.univ : Finset V) := by
    intro S hS
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ S, (mem_wavefront_iff.mp hS).1⟩
  exact (Finset.card_le_card hsub).trans (by simp [Finset.card_powersetCard])

/-- **$O^*(2^n)$ state-space bound (`main.tex:61, 89, 119`)**: across all levels `i = 0, ..., n`,
the total number of wavefront states generated for a fixed width `k` is at most `2 ^ |V|`. -/
theorem sum_wavefront_card_le_pow (G : SimpleGraph V) (k : ℕ) :
    ∑ i ∈ Finset.range (Fintype.card V + 1), (wavefront G k i).card ≤ 2 ^ Fintype.card V := by
  calc
    ∑ i ∈ Finset.range (Fintype.card V + 1), (wavefront G k i).card
        ≤ ∑ i ∈ Finset.range (Fintype.card V + 1), (Fintype.card V).choose i :=
      Finset.sum_le_sum fun i _ ↦ wavefront_card_le_choose G k i
    _ = 2 ^ Fintype.card V := Nat.sum_range_choose (Fintype.card V)

/-- Every elimination ordering `σ` of width `≤ k` induces feasible prefixes at every depth
`m ≤ n`. -/
theorem feasiblePrefix_of_elimOrdering {G : SimpleGraph V} {k : ℕ}
    {σ : Fin (Fintype.card V) ≃ V} (hw : elimWidth G σ ≤ k) (m : ℕ) (hm : m ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = m ∧ FeasiblePrefix G k S ∧
      ∀ v, v ∈ S ↔ (σ.symm v).val < m := by
  classical
  induction m with
  | zero =>
    exact ⟨∅, rfl, .empty, fun v ↦ by simp⟩
  | succ m ih =>
    obtain ⟨S, hScard, hSfeas, hSmem⟩ := ih (by omega)
    let i : Fin (Fintype.card V) := ⟨m, hm⟩
    have hv_notMem : σ i ∉ S := by
      rw [hSmem]; simp [i]
    have hS_eq : S = prefixSet σ i := by
      ext u
      rw [hSmem, mem_prefixSet_iff]
      exact Iff.rfl
    have hdeg : elimDeg G S (σ i) ≤ k := by
      rw [hS_eq]
      exact elimWidth_le_iff.mp hw i
    refine ⟨insert (σ i) S, by rw [Finset.card_insert_of_notMem hv_notMem, hScard],
      .insert hSfeas hv_notMem hdeg, fun v ↦ ?_⟩
    rw [Finset.mem_insert, hSmem]
    constructor
    · rintro (rfl | hlt)
      · simp [i]
      · omega
    · intro hlt
      by_cases hEq : (σ.symm v).val = m
      · left
        have hfin : σ.symm v = i := Fin.ext hEq
        rw [← hfin, Equiv.apply_symm_apply]
      · right; omega

/-- Every feasible prefix `S` admits a bijection `σ : Fin (Fintype.card V) ≃ V` whose first
`S.card` vertices are `S` eliminated with degree `≤ k`. -/
theorem exists_prefix_ordering_of_feasiblePrefix {G : SimpleGraph V} {k : ℕ} {S : Finset V}
    (hS : FeasiblePrefix G k S) :
    ∃ σ : Fin (Fintype.card V) ≃ V,
      (∀ i : Fin (Fintype.card V), σ i ∈ S ↔ i.val < S.card) ∧
      (∀ i : Fin (Fintype.card V), i.val < S.card → elimDeg G (prefixSet σ i) (σ i) ≤ k) := by
  classical
  induction hS with
  | empty =>
    exact ⟨(Fintype.equivFin V).symm, fun i ↦ by simp, fun i hi ↦ by simp at hi⟩
  | @insert T v hT hv hdeg _ ih =>
    obtain ⟨σ, hσ_mem, hσ_deg⟩ := ih
    have hv_idx_ge : T.card ≤ (σ.symm v).val := by
      have hnot : σ (σ.symm v) ∉ T := by simpa using hv
      have := (hσ_mem (σ.symm v)).not.mp hnot
      omega
    have hT_lt : T.card < Fintype.card V := lt_of_le_of_lt hv_idx_ge (σ.symm v).isLt
    let j₀ : Fin (Fintype.card V) := ⟨T.card, hT_lt⟩
    let j₁ : Fin (Fintype.card V) := σ.symm v
    let τ : Fin (Fintype.card V) ≃ V := (Equiv.swap j₀ j₁).trans σ
    have hτ_lt : ∀ i : Fin (Fintype.card V), i.val < T.card → τ i = σ i := fun i hi ↦ by
      have hi0 : i ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; simp [j₀] at this; omega
      have hi1 : i ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; omega
      simp [τ, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
    have hτ_j₀ : τ j₀ = v := by simp [τ, j₁]
    have hcard_ins : (insert v T).card = T.card + 1 := Finset.card_insert_of_notMem hv
    refine ⟨τ, fun i ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hcard_ins, Finset.mem_insert]
      by_cases hi_lt : i.val < T.card
      · rw [hτ_lt i hi_lt]
        exact ⟨fun _ ↦ by omega, fun _ ↦ .inr ((hσ_mem i).mpr hi_lt)⟩
      · by_cases hi_eq : i.val = T.card
        · have hij₀ : i = j₀ := Fin.ext hi_eq
          rw [hij₀, hτ_j₀]
          exact ⟨fun _ ↦ by simp [j₀], fun _ ↦ .inl rfl⟩
        · have hi0 : i ≠ j₀ := fun h ↦ hi_eq (congrArg Fin.val h)
          constructor
          · rintro (hv_eq | hT_eq)
            · exfalso
              have := τ.injective (hv_eq.trans hτ_j₀.symm)
              exact hi0 this
            · exfalso
              by_cases hi1 : i = j₁
              · have hτj₁ : τ j₁ = σ j₀ := by simp [τ]
                rw [hi1, hτj₁] at hT_eq
                have := (hσ_mem j₀).mp hT_eq
                simp [j₀] at this
              · have hτi : τ i = σ i := by simp [τ, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
                rw [hτi] at hT_eq
                have := (hσ_mem i).mp hT_eq
                omega
          · intro hlt; omega
    · rw [hcard_ins] at hi
      by_cases hi_lt : i.val < T.card
      · have hpre_eq : prefixSet τ i = prefixSet σ i := by
          ext u
          rw [mem_prefixSet_iff, mem_prefixSet_iff]
          constructor
          · intro hlt
            have hlt' : (τ.symm u).val < T.card := lt_trans hlt hi_lt
            have hu : σ (τ.symm u) = u := by rw [← hτ_lt (τ.symm u) hlt', Equiv.apply_symm_apply]
            have hsymm : σ.symm u = τ.symm u := by
              apply σ.injective; rw [Equiv.apply_symm_apply, hu]
            rwa [hsymm]
          · intro hlt
            have hlt' : (σ.symm u).val < T.card := lt_trans hlt hi_lt
            have hu : τ (σ.symm u) = u := by rw [hτ_lt (σ.symm u) hlt', Equiv.apply_symm_apply]
            have hsymm : τ.symm u = σ.symm u := by
              apply τ.injective; rw [Equiv.apply_symm_apply, hu]
            rwa [hsymm]
        rw [hpre_eq, hτ_lt i hi_lt]
        exact hσ_deg i hi_lt
      · have hi_eq : i = j₀ := Fin.ext (by simp [j₀]; omega)
        subst hi_eq
        have hpre_eq : prefixSet τ j₀ = T := by
          ext u
          rw [mem_prefixSet_iff]
          constructor
          · intro hlt
            have hlt' : (τ.symm u).val < T.card := hlt
            have hu : τ (τ.symm u) = σ (τ.symm u) := hτ_lt (τ.symm u) hlt'
            rw [Equiv.apply_symm_apply] at hu
            rw [hu]
            exact (hσ_mem (τ.symm u)).mpr hlt'
          · intro huT
            have hlt : (σ.symm u).val < T.card := by
              have := (hσ_mem (σ.symm u)).mp (by simpa using huT)
              exact this
            have hu : τ (σ.symm u) = u := by rw [hτ_lt (σ.symm u) hlt, Equiv.apply_symm_apply]
            have hsymm : τ.symm u = σ.symm u := by
              apply τ.injective; rw [Equiv.apply_symm_apply, hu]
            rw [hsymm]
            exact Fin.mk_lt_mk.mpr hlt
        rw [hpre_eq, hτ_j₀]
        exact hdeg

/-- **Early-termination suffix theorem (`main.tex:126, 156`, Optimization 3)**:
any `k`-feasible prefix `S` leaving at most `k + 1` vertices (`|V| - |S| ≤ k + 1`) can be
extended in *any* order on `V \ S` to a full elimination ordering of width `≤ k`, witnessing
`G.treewidth ≤ k`. -/
theorem feasiblePrefix_extends_of_card_compl_le {G : SimpleGraph V} {k : ℕ} {S : Finset V}
    (hS : FeasiblePrefix G k S) (hrem : Fintype.card V - S.card ≤ k + 1) :
    G.treewidth ≤ k := by
  classical
  obtain ⟨σ, _, hσ_deg⟩ := exists_prefix_ordering_of_feasiblePrefix hS
  rw [treewidth_le_iff_exists_elimOrdering]
  refine ⟨σ, elimWidth_le_iff.mpr fun i ↦ ?_⟩
  by_cases hi : i.val < S.card
  · exact hσ_deg i hi
  · have hnotMem : σ i ∉ prefixSet σ i := by simp [mem_prefixSet_iff]
    have hpre_card : (prefixSet σ i).card = i.val := card_prefixSet σ i
    have hbd := elimDeg_le_card_sdiff_sub_one G (prefixSet σ i) hnotMem
    rw [hpre_card] at hbd
    omega

/-- **Full-depth decision correctness (`main.tex:154`)**: after `|V|` iterations,
`wavefront G k |V|` is nonempty if and only if `G.treewidth ≤ k`. -/
theorem wavefront_full_nonempty_iff {G : SimpleGraph V} {k : ℕ} :
    (wavefront G k (Fintype.card V)).Nonempty ↔ G.treewidth ≤ k := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨hcard, hfeas⟩ := mem_wavefront_iff.mp hS
    exact feasiblePrefix_extends_of_card_compl_le hfeas (by omega)
  · intro htw
    obtain ⟨σ, hσ⟩ := treewidth_le_iff_exists_elimOrdering.mp htw
    obtain ⟨S, hcard, hfeas, _⟩ := feasiblePrefix_of_elimOrdering hσ (Fintype.card V) le_rfl
    exact ⟨S, mem_wavefront_iff.mpr ⟨hcard, hfeas⟩⟩

/-- **Early-termination decision correctness (`main.tex:126, 156`, Listing 1)**: after `|V| - 1 - k`
iterations, `wavefront G k (|V| - 1 - k)` is nonempty if and only if `G.treewidth ≤ k`. -/
theorem wavefront_early_nonempty_iff {G : SimpleGraph V} {k : ℕ} :
    (wavefront G k (Fintype.card V - 1 - k)).Nonempty ↔ G.treewidth ≤ k := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨hcard, hfeas⟩ := mem_wavefront_iff.mp hS
    exact feasiblePrefix_extends_of_card_compl_le hfeas (by omega)
  · intro htw
    obtain ⟨σ, hσ⟩ := treewidth_le_iff_exists_elimOrdering.mp htw
    obtain ⟨S, hcard, hfeas, _⟩ :=
      feasiblePrefix_of_elimOrdering hσ (Fintype.card V - 1 - k) (by omega)
    exact ⟨S, mem_wavefront_iff.mpr ⟨hcard, hfeas⟩⟩

end Wavefront

section IterativeDeepening

variable {V : Type*} [Fintype V]

/-- Helper loop testing `k, k + 1, ..., limit` for `(wavefrontAdj adj k (n - 1 - k)).Nonempty`. -/
def iterativeDeepeningLoop [DecidableEq V] (adj : V → List V) : ℕ → ℕ → ℕ
  | k, 0 => k
  | k, fuel + 1 =>
    if (wavefrontAdj adj k (Fintype.card V - 1 - k)).Nonempty then
      k
    else
      iterativeDeepeningLoop adj (k + 1) fuel

/-- **Listing 1 iterative-deepening algorithm (`main.tex:124-151`)**: tests `k = 0, 1, ..., n - 1`
in order and returns the first `k` for which `wavefrontAdj adj k (n - 1 - k)` is nonempty. -/
def computeTreewidthAdj [DecidableEq V] (adj : V → List V) : ℕ :=
  iterativeDeepeningLoop adj 0 (Fintype.card V - 1)

private lemma iterativeDeepeningLoop_eq [DecidableEq V] {G : SimpleGraph V} {adj : V → List V}
    (hadj : ∀ u w, w ∈ adj u ↔ G.Adj u w) :
    ∀ (fuel k : ℕ), k ≤ G.treewidth → G.treewidth ≤ k + fuel →
      iterativeDeepeningLoop adj k fuel = G.treewidth := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk1 hk2
    simp only [iterativeDeepeningLoop]
    omega
  | succ fuel ih =>
    intro k hk1 hk2
    simp only [iterativeDeepeningLoop]
    split_ifs with hne
    · rw [wavefrontAdj_eq_wavefront hadj, wavefront_early_nonempty_iff] at hne
      omega
    · rw [wavefrontAdj_eq_wavefront hadj, wavefront_early_nonempty_iff] at hne
      exact ih (k + 1) (by omega) (by omega)

/-- **Main Algorithm Correctness Theorem (`main.tex` Section 3.1, Listing 1)**:
for any finite simple graph `G` and any adjacency-list representation `adj` of `G`,
`computeTreewidthAdj adj = G.treewidth`. -/
theorem computeTreewidthAdj_eq_treewidth [DecidableEq V] {G : SimpleGraph V} {adj : V → List V}
    (hadj : ∀ u w, w ∈ adj u ↔ G.Adj u w) :
    computeTreewidthAdj adj = G.treewidth := by
  have hle : G.treewidth ≤ Fintype.card V - 1 := by
    simpa [Nat.card_eq_fintype_card] using G.treewidth_le_natCard_sub_one
  exact iterativeDeepeningLoop_eq hadj (Fintype.card V - 1) 0 (Nat.zero_le _) (by omega)

/-- Computable adjacency list of a decidable simple graph on `Fin n`. -/
def finAdjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun w ↦ decide (G.Adj u w))

/-- Membership characterization of `finAdjList`. -/
theorem mem_finAdjList_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u w : Fin n) :
    w ∈ finAdjList G u ↔ G.Adj u w := by
  simp [finAdjList]

/-- Fully computable Listing 1 treewidth algorithm on `SimpleGraph (Fin n)`. -/
def computeTreewidthFin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  computeTreewidthAdj (finAdjList G)

/-- **Exact correctness of `computeTreewidthFin`**: for every decidable simple graph `G` on
`Fin n`, `computeTreewidthFin G = G.treewidth`. -/
theorem computeTreewidthFin_eq_treewidth {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    computeTreewidthFin G = G.treewidth :=
  computeTreewidthAdj_eq_treewidth (mem_finAdjList_iff G)

end IterativeDeepening

end Papers.arxiv_1709_09990
