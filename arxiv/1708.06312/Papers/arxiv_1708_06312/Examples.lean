module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Anticoli, Carla Piazza, Leonardo
   Taglialegne, Paolo Zuliani, "Verifying Quantum Programs: From Quipper to QPMC",
   arXiv:1708.06312, https://arxiv.org/abs/1708.06312. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1708_06312.Translation

/-!
# Concrete Case Studies and Non-Vacuity Witnesses (Deutsch and Grover `N = 4`)

Formalization of the concrete quantum-algorithm examples from Sections 3–5 of Anticoli, Piazza,
Taglialegne, and Zuliani, *Verifying Quantum Programs: From Quipper to QPMC* (`arXiv:1708.06312`),
together with non-degenerate joint-hypothesis witnesses for the main structures and predicates:

* **Deutsch's Algorithm (`main.tex:414-436`, `694-722`)**: constructed as a genuine non-Normal-Form
  2-qubit DAG `QuantumCircuit 2 1 DeutschNode DeutschEdge` with 1-qubit Hadamard gates
  (`dim = 1 < 2`) and a 2-qubit `CNOT` oracle (`f(x) = x`). We prove
  `¬ deutschCircuit.IsNormalForm`, evaluate the end-to-end translated QMCs
  `translateBinarySwap deutschCircuit` and `translateGenSwap deutschCircuit` on `|01⟩`, and verify
  measurement probability `1` for outcome `b = (true)` and `0` for `b = (false)`.
* **Grover's Search Algorithm for `N = 4` (`main.tex:730-785`)**: constructed as the 3-qubit,
  14-gate SNF circuit `grover4SNF : SNFCircuit 3 2` marking `x = 3 = |11⟩` with an ancilla qubit
  initialized to `|1⟩`. We prove that on input `|001⟩`, the circuit evolves to `-|111⟩`, the
  associated QMC reaches terminal state `t_3` with density matrix `|111⟩⟨111|` and probability `1`,
  and reaches `t_0, t_1, t_2` with probability `0`.
* **Joint Non-Vacuity Witnesses**: explicit non-degenerate witnesses inhabiting `QuantumCircuit`,
  `IsNormalForm`, `IsStrongNormalForm`, `QuantumMarkovChain`, and `QCTLStateFormula`.

## References

* L. Anticoli, C. Piazza, L. Taglialegne, P. Zuliani,
  *Verifying Quantum Programs: From Quipper to QPMC*, arXiv:1708.06312 (2017).
-/

public section

namespace Papers.arxiv_1708_06312

open Matrix Finset Cslib.Quantum

section GateEvalHelpers

/-- Embedding a single wire `w : Fin k` into `Fin k`. -/
def wireEmb {k : ℕ} (w : Fin k) : Fin 1 ↪ Fin k where
  toFun _ := w
  inj' i j _ := Subsingleton.elim i j

@[simp]
private theorem wireEmb_apply {k : ℕ} (w : Fin k) (i : Fin 1) : wireEmb w i = w := rfl

/-- Single-qubit Hadamard gate placed on wire `w` of a `k`-qubit register. -/
noncomputable def hadamardOn {k : ℕ} (w : Fin k) : Gate k :=
  place (wireEmb w) Gate.hadamard

/-- Single-qubit NOT (`X`) gate placed on wire `w` of a `k`-qubit register. -/
noncomputable def notOn {k : ℕ} (w : Fin k) : Gate k :=
  place (wireEmb w) Gate.not

private theorem eval_hadamardOn_apply {k : ℕ} (w : Fin k) (ψ : Qubits k) (y : Fin k → Bool) :
    (unitaryEquiv (hadamardOn w) ψ).ofLp y =
      (ψ.ofLp (Function.update y w false) +
        (if y w then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y w true)) *
        ((Real.sqrt 2)⁻¹ : ℝ) := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  let xf : Fin k → Bool := Function.update y w false
  let xt : Fin k → Bool := Function.update y w true
  have hne : xf ≠ xt := by
    intro heq
    have hw := congrFun heq w
    simp [xf, xt] at hw
  have hsub : ∀ x : Fin k → Bool,
      x ∉ ({xf, xt} : Finset (Fin k → Bool)) →
        (hadamardOn w : Matrix _ _ ℂ) y x * ψ.ofLp x = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hdiff : ∃ j : Fin k, j ≠ w ∧ y j ≠ x j := by
      by_contra hall
      push Not at hall
      cases hxw : x w
      · apply hx.1
        funext j
        by_cases hj : j = w
        · subst hj; simp [xf, hxw]
        · simp [xf, hj, hall j hj]
      · apply hx.2
        funext j
        by_cases hj : j = w
        · subst hj; simp [xt, hxw]
        · simp [xt, hj, hall j hj]
    obtain ⟨j, hjw, hjne⟩ := hdiff
    have hnot : ¬∀ j' : Fin k, (¬∃ i : Fin 1, wireEmb w i = j') → y j' = x j' := by
      intro hall
      exact hjne (hall j (by rintro ⟨i, hi⟩; exact hjw hi.symm))
    rw [hadamardOn, place_apply, ite_eq_right hnot, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ({xf, xt} : Finset (Fin k → Bool)))
    (fun x _ hx => hsub x hx)]
  rw [Finset.sum_pair hne]
  have hxf : ∀ j : Fin k, (¬∃ i : Fin 1, wireEmb w i = j) → y j = xf j := by
    intro j hj
    have hjw : j ≠ w := fun heq => hj ⟨0, heq.symm⟩
    simp [xf, hjw]
  have hxt : ∀ j : Fin k, (¬∃ i : Fin 1, wireEmb w i = j) → y j = xt j := by
    intro j hj
    have hjw : j ≠ w := fun heq => hj ⟨0, heq.symm⟩
    simp [xt, hjw]
  have h1 : (hadamardOn w : Matrix _ _ ℂ) y xf = ((Real.sqrt 2)⁻¹ : ℝ) := by
    rw [hadamardOn, place_apply, ite_eq_left hxf, Gate.hadamard_apply]
    simp [xf]
  have h2 : (hadamardOn w : Matrix _ _ ℂ) y xt =
      (if y w then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) := by
    rw [hadamardOn, place_apply, ite_eq_left hxt, Gate.hadamard_apply]
    simp [xt]
  rw [h1, h2]
  ring

private theorem eval_notOn_apply {k : ℕ} (w : Fin k) (ψ : Qubits k) (y : Fin k → Bool) :
    (unitaryEquiv (notOn w) ψ).ofLp y = ψ.ofLp (Function.update y w (!y w)) := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  let x₀ : Fin k → Bool := Function.update y w (!y w)
  rw [Finset.sum_eq_single x₀]
  · have hagree : ∀ j : Fin k, (¬∃ i : Fin 1, wireEmb w i = j) → y j = x₀ j := by
      intro j hj
      have hjw : j ≠ w := fun heq => hj ⟨0, heq.symm⟩
      simp [x₀, hjw]
    have hm : (notOn w : Matrix _ _ ℂ) y x₀ = 1 := by
      rw [notOn, place_apply, ite_eq_left hagree]
      dsimp only [Gate.not, Gate.ofInvolutive]
      rw [Gate.ofPerm_apply]
      change (if y ∘ wireEmb w = (fun _ : Fin 1 => !(x₀ ∘ wireEmb w) 0) then (1 : ℂ) else 0) = 1
      have hcomp : y ∘ wireEmb w = (fun _ : Fin 1 => !(x₀ ∘ wireEmb w) 0) := by
        funext i
        fin_cases i
        simp [x₀]
      rw [ite_eq_left hcomp]
    rw [hm, one_mul]
  · intro x _ hne
    by_cases hagree : ∀ j : Fin k, (¬∃ i : Fin 1, wireEmb w i = j) → y j = x j
    · have hxw : x w ≠ !y w := by
        intro hEq
        apply hne
        funext j
        by_cases hj : j = w
        · subst hj; simp [x₀, hEq]
        · have hj' : ¬∃ i : Fin 1, wireEmb w i = j := by rintro ⟨i, hi⟩; exact hj hi.symm
          simp [x₀, hj, (hagree j hj').symm]
      have hm : (notOn w : Matrix _ _ ℂ) y x = 0 := by
        rw [notOn, place_apply, ite_eq_left hagree]
        dsimp only [Gate.not, Gate.ofInvolutive]
        rw [Gate.ofPerm_apply]
        change (if y ∘ wireEmb w = (fun _ : Fin 1 => !(x ∘ wireEmb w) 0) then (1 : ℂ) else 0) = 0
        have hcomp : y ∘ wireEmb w ≠ (fun _ : Fin 1 => !(x ∘ wireEmb w) 0) := by
          intro hEq
          have h0 := congrFun hEq 0
          simp only [Function.comp_apply, wireEmb_apply] at h0
          apply hxw
          rw [h0, Bool.not_not]
        rw [ite_eq_right hcomp]
      rw [hm, zero_mul]
    · rw [notOn, place_apply, ite_eq_right hagree, zero_mul]
  · intro habs; exact absurd (Finset.mem_univ x₀) habs

private theorem eval_cnot_apply (ψ : Qubits 2) (y : Fin 2 → Bool) :
    (unitaryEquiv Gate.cnot ψ).ofLp y = ψ.ofLp (Function.update y 1 (y 1 ^^ y 0)) := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  let x₀ : Fin 2 → Bool := Function.update y 1 (y 1 ^^ y 0)
  rw [Finset.sum_eq_single x₀]
  · have hm : (Gate.cnot : Matrix _ _ ℂ) y x₀ = 1 := by
      dsimp only [Gate.cnot, Gate.ofInvolutive]
      rw [Gate.ofPerm_apply]
      change (if y = Function.update x₀ 1 (x₀ 1 ^^ x₀ 0) then (1 : ℂ) else 0) = 1
      have hEq : y = Function.update x₀ 1 (x₀ 1 ^^ x₀ 0) := by
        funext i; fin_cases i <;> simp [x₀]
      rw [ite_eq_left hEq]
    rw [hm, one_mul]
  · intro x _ hne
    have hm : (Gate.cnot : Matrix _ _ ℂ) y x = 0 := by
      dsimp only [Gate.cnot, Gate.ofInvolutive]
      rw [Gate.ofPerm_apply]
      change (if y = Function.update x 1 (x 1 ^^ x 0) then (1 : ℂ) else 0) = 0
      have hEq : y ≠ Function.update x 1 (x 1 ^^ x 0) := by
        intro hy
        apply hne
        funext i
        fin_cases i
        · have h0 := congrFun hy 0; simpa [x₀] using h0.symm
        · have h0 := congrFun hy 0; have h1 := congrFun hy 1
          simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Function.update_self] at h0 h1
          simp [x₀, h0, h1]
      rw [ite_eq_right hEq]
    rw [hm, zero_mul]
  · intro habs; exact absurd (Finset.mem_univ x₀) habs

private theorem eval_toffoli_apply (ψ : Qubits 3) (y : Fin 3 → Bool) :
    (unitaryEquiv Gate.toffoli ψ).ofLp y =
      ψ.ofLp (Function.update y 2 (y 2 ^^ (y 0 && y 1))) := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  let x₀ : Fin 3 → Bool := Function.update y 2 (y 2 ^^ (y 0 && y 1))
  rw [Finset.sum_eq_single x₀]
  · have hm : (Gate.toffoli : Matrix _ _ ℂ) y x₀ = 1 := by
      dsimp only [Gate.toffoli, Gate.ofInvolutive]
      rw [Gate.ofPerm_apply]
      change (if y = Function.update x₀ 2 (x₀ 2 ^^ (x₀ 0 && x₀ 1)) then (1 : ℂ) else 0) = 1
      have hEq : y = Function.update x₀ 2 (x₀ 2 ^^ (x₀ 0 && x₀ 1)) := by
        funext i; fin_cases i <;> simp [x₀]
      rw [ite_eq_left hEq]
    rw [hm, one_mul]
  · intro x _ hne
    have hm : (Gate.toffoli : Matrix _ _ ℂ) y x = 0 := by
      dsimp only [Gate.toffoli, Gate.ofInvolutive]
      rw [Gate.ofPerm_apply]
      change (if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then (1 : ℂ) else 0) = 0
      have hEq : y ≠ Function.update x 2 (x 2 ^^ (x 0 && x 1)) := by
        intro hy
        apply hne
        funext i
        fin_cases i
        · have h0 := congrFun hy 0; simpa [x₀] using h0.symm
        · have h1 := congrFun hy 1; simpa [x₀] using h1.symm
        · have h0 := congrFun hy 0; have h1 := congrFun hy 1; have h2 := congrFun hy 2
          simp only [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
            Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
            Function.update_self] at h0 h1 h2
          simp [x₀, h0, h1, h2]
      rw [ite_eq_right hEq]
    rw [hm, zero_mul]
  · intro habs; exact absurd (Finset.mem_univ x₀) habs

end GateEvalHelpers

section DeutschExample

/-- Vertices of the 2-qubit Deutsch-algorithm DAG circuit (`main.tex:414-436`, `694-722`) with
balanced oracle `U_f = CNOT` (`f(x) = x`). -/
inductive DeutschNode where
  /-- Input qubit 0. -/
  | q0
  /-- Input qubit 1. -/
  | q1
  /-- Initial Hadamard gate on qubit 0 (`dim = 1 < 2`). -/
  | h0
  /-- Initial Hadamard gate on qubit 1 (`dim = 1 < 2`). -/
  | h1
  /-- Balanced 2-qubit oracle `CNOT` (`dim = 2`). -/
  | cnot
  /-- Final Hadamard gate on qubit 0 (`dim = 1 < 2`). -/
  | h0'
  /-- Measurement of qubit 0. -/
  | meas
  /-- Termination of ancilla qubit 1. -/
  | term
  deriving DecidableEq

/-- Edges of the 2-qubit Deutsch-algorithm DAG circuit. -/
inductive DeutschEdge where
  | q0_h0
  | q1_h1
  | h0_cnot
  | h1_cnot
  | cnot_h0'
  | cnot_term
  | h0'_meas
  deriving DecidableEq

/-- Equivalence `DeutschNode ≃ Fin 8`. -/
def deutschNodeEquiv : DeutschNode ≃ Fin 8 where
  toFun
    | .q0 => 0 | .q1 => 1 | .h0 => 2 | .h1 => 3
    | .cnot => 4 | .h0' => 5 | .meas => 6 | .term => 7
  invFun i := match i.1 with
    | 0 => .q0 | 1 => .q1 | 2 => .h0 | 3 => .h1
    | 4 => .cnot | 5 => .h0' | 6 => .meas | _ => .term
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Equivalence `DeutschEdge ≃ Fin 7`. -/
def deutschEdgeEquiv : DeutschEdge ≃ Fin 7 where
  toFun
    | .q0_h0 => 0 | .q1_h1 => 1 | .h0_cnot => 2 | .h1_cnot => 3
    | .cnot_h0' => 4 | .cnot_term => 5 | .h0'_meas => 6
  invFun i := match i.1 with
    | 0 => .q0_h0 | 1 => .q1_h1 | 2 => .h0_cnot | 3 => .h1_cnot
    | 4 => .cnot_h0' | 5 => .cnot_term | _ => .h0'_meas
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeDeutschNode : Fintype DeutschNode :=
  Fintype.ofEquiv _ deutschNodeEquiv.symm

instance instFintypeDeutschEdge : Fintype DeutschEdge :=
  Fintype.ofEquiv _ deutschEdgeEquiv.symm

private def deutschRank : DeutschNode → ℕ
  | .q0 => 0 | .q1 => 0 | .h0 => 1 | .h1 => 1
  | .cnot => 2 | .h0' => 3 | .meas => 4 | .term => 4

private def deutschSrc : DeutschEdge → DeutschNode
  | .q0_h0 => .q0 | .q1_h1 => .q1 | .h0_cnot => .h0 | .h1_cnot => .h1
  | .cnot_h0' => .cnot | .cnot_term => .cnot | .h0'_meas => .h0'

private def deutschTgt : DeutschEdge → DeutschNode
  | .q0_h0 => .h0 | .q1_h1 => .h1 | .h0_cnot => .cnot | .h1_cnot => .cnot
  | .cnot_h0' => .h0' | .cnot_term => .term | .h0'_meas => .meas

private def deutschKind : DeutschNode → GateKind
  | .q0 => .qubit | .q1 => .qubit
  | .h0 => .unitary | .h1 => .unitary | .cnot => .unitary | .h0' => .unitary
  | .meas => .measurement | .term => .termination

private def deutschDim : DeutschNode → ℕ
  | .q0 => 1 | .q1 => 1
  | .h0 => 1 | .h1 => 1 | .cnot => 2 | .h0' => 1
  | .meas => 1 | .term => 1

private def deutschSrcLabel : DeutschEdge → ℕ
  | .cnot_term => 2
  | _ => 1

private def deutschTgtLabel : DeutschEdge → ℕ
  | .h1_cnot => 2
  | _ => 1

/-- The 2-qubit Deutsch-algorithm DAG circuit (`main.tex:414-436`, `694-722`) with `k = 2` input
qubits, `h = 1` measured output, and four unitary gates (`H` on wire 0, `H` on wire 1, `CNOT`, `H`
on wire 0). -/
noncomputable def deutschCircuit : QuantumCircuit 2 1 DeutschNode DeutschEdge where
  src := deutschSrc
  tgt := deutschTgt
  kind := deutschKind
  dim := deutschDim
  srcLabel := deutschSrcLabel
  tgtLabel := deutschTgtLabel
  unitary v hv := match v with
    | .h0 => Gate.hadamard
    | .h1 => Gate.hadamard
    | .cnot => Gate.cnot
    | .h0' => Gate.hadamard
    | .q0 => nomatch hv
    | .q1 => nomatch hv
    | .meas => nomatch hv
    | .term => nomatch hv
  acyclic := ⟨fun v hv => by
    have hlt : ∀ u w : DeutschNode,
        Relation.TransGen (fun a b => ∃ e : DeutschEdge, deutschSrc e = a ∧ deutschTgt e = b)
          u w → deutschRank u < deutschRank w := by
      intro u w h
      induction h with
      | single hstep =>
        rcases hstep with ⟨e, rfl, rfl⟩
        cases e <;> decide
      | tail _ hstep ih =>
        rcases hstep with ⟨e, rfl, rfl⟩
        have hstep_lt : deutschRank (deutschSrc e) < deutschRank (deutschTgt e) := by
          cases e <;> decide
        omega
    exact Nat.lt_irrefl _ (hlt v v hv)⟩
  qubit_deg v hv := by cases v <;> first | exact absurd hv (by decide) | decide
  unitary_deg v hv := by cases v <;> first | exact absurd hv (by decide) | decide
  meas_deg v hv := by cases v <;> first | exact absurd hv (by decide) | decide
  term_deg v hv := by cases v <;> first | exact absurd hv (by decide) | decide
  tgtLabel_image u := by cases u <;> decide
  srcLabel_image u := by cases u <;> decide
  hle := by decide
  qubitNode :=
    { toFun := fun i => match i.1 with
        | 0 => ⟨.q0, rfl⟩
        | _ => ⟨.q1, rfl⟩
      invFun := fun v => match v with
        | ⟨.q0, _⟩ => 0
        | ⟨.q1, _⟩ => 1
        | ⟨.h0, hv⟩ => nomatch hv
        | ⟨.h1, hv⟩ => nomatch hv
        | ⟨.cnot, hv⟩ => nomatch hv
        | ⟨.h0', hv⟩ => nomatch hv
        | ⟨.meas, hv⟩ => nomatch hv
        | ⟨.term, hv⟩ => nomatch hv
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun v => by
        rcases v with ⟨v, hv⟩
        cases v <;> first | rfl | cases hv }
  measNode :=
    { toFun := fun _ => ⟨.meas, rfl⟩
      invFun := fun v => match v with
        | ⟨.meas, _⟩ => 0
        | ⟨.q0, hv⟩ => nomatch hv
        | ⟨.q1, hv⟩ => nomatch hv
        | ⟨.h0, hv⟩ => nomatch hv
        | ⟨.h1, hv⟩ => nomatch hv
        | ⟨.cnot, hv⟩ => nomatch hv
        | ⟨.h0', hv⟩ => nomatch hv
        | ⟨.term, hv⟩ => nomatch hv
      left_inv := fun i => by fin_cases i; rfl
      right_inv := fun v => by
        rcases v with ⟨v, hv⟩
        cases v <;> first | rfl | cases hv }
  termNode :=
    { toFun := fun _ => ⟨.term, rfl⟩
      invFun := fun v => match v with
        | ⟨.term, _⟩ => 0
        | ⟨.q0, hv⟩ => nomatch hv
        | ⟨.q1, hv⟩ => nomatch hv
        | ⟨.h0, hv⟩ => nomatch hv
        | ⟨.h1, hv⟩ => nomatch hv
        | ⟨.cnot, hv⟩ => nomatch hv
        | ⟨.h0', hv⟩ => nomatch hv
        | ⟨.meas, hv⟩ => nomatch hv
      left_inv := fun i => by fin_cases i; rfl
      right_inv := fun v => by
        rcases v with ⟨v, hv⟩
        cases v <;> first | rfl | cases hv }

/-- `deutschCircuit` is strictly **not** in Normal Form (`dim(h0) = 1 ≠ 2`), witnessing that
Normal Form is a non-trivial specialization of general DAG `QuantumCircuit`s. -/
theorem deutschCircuit_not_isNormalForm : ¬ deutschCircuit.IsNormalForm := by
  intro hNF
  have h12 : (1 : ℕ) = 2 := hNF.dim_eq (v := .h0) rfl
  omega

private theorem deutschCircuit_topoOrder :
    deutschCircuit.IsUnitaryTopoOrder [.h0, .h1, .cnot, .h0'] := by
  refine ⟨by decide, ?_, ?_⟩
  · intro v; cases v <;> decide
  · intro e hsrc htgt
    cases e <;> first
      | exact absurd hsrc (by decide)
      | exact absurd htgt (by decide)
      | decide

/-- `deutschCircuit` has exactly 4 unitary nodes. -/
theorem deutschCircuit_numUnitary : deutschCircuit.numUnitary = 4 :=
  (deutschCircuit.length_isUnitaryTopoOrder deutschCircuit_topoOrder).symm

/-- The total unitary of `deutschCircuit` equals `H₀ · CNOT · H₁ · H₀`. -/
theorem deutschCircuit_evalUnitary :
    deutschCircuit.evalUnitary =
      hadamardOn (0 : Fin 2) * Gate.cnot * hadamardOn (1 : Fin 2) * hadamardOn (0 : Fin 2) := by
  let L : List DeutschNode := [.h0, .h1, .cnot, .h0']
  have hL : deutschCircuit.IsUnitaryTopoOrder L := deutschCircuit_topoOrder
  rw [deutschCircuit.evalUnitary_eq_along hL, deutschCircuit.evalUnitaryAlong_eq_sweepUnitary L hL]
  -- Sweep the four unitary gates explicitly along `[h0, h1, cnot, h0']`.
  set hP0 := deutschCircuit.isClosedPrefix_nil
  set wf0 := deutschCircuit.initFrontier
  set hR0 := deutschCircuit.isValidSuffix_of_isUnitaryTopoOrder hL
  have hwf0 : wf0.wire 0 = .q0_h0 ∧ wf0.wire 1 = .q1_h1 := by
    constructor
    · rw [deutschCircuit.initFrontier_wire]
      exact (deutschCircuit.qubitOutEdge_unique (e := .q0_h0) rfl).symm
    · rw [deutschCircuit.initFrontier_wire]
      exact (deutschCircuit.qubitOutEdge_unique (e := .q1_h1) rfl).symm
  -- Step 1: `h0`
  rw [deutschCircuit.sweepUnitary_cons]
  set hu0 := (hR0.mem_unitary_not_mem .h0 List.mem_cons_self).1
  set huP0 := (hR0.mem_unitary_not_mem .h0 List.mem_cons_self).2
  set hready0 := deutschCircuit.ready_of_isValidSuffix_cons hR0
  have hemb0 : deutschCircuit.wiresEmb wf0 .h0 hu0 huP0 hready0 = wireEmb 0 := by
    apply Function.Embedding.ext; intro j
    have hj0 : j.1 = 0 := by have := j.2; change j.1 < 1 at this; omega
    apply wf0.injective
    rw [deutschCircuit.wire_wiresEmb]
    change deutschCircuit.unitaryInEdge .h0 hu0 j = wf0.wire 0
    rw [hwf0.1]
    exact (deutschCircuit.unitaryInEdge_unique hu0 (e := .q0_h0) rfl
      (by change 1 = j.1 + 1; omega)).symm
  set hP1 := deutschCircuit.isClosedPrefix_cons hP0 hu0 huP0 hready0
  set wf1 := deutschCircuit.stepFrontier hP0 wf0 .h0 hu0 huP0 hready0
  set hR1 := deutschCircuit.isValidSuffix_tail hR0
  have hwf1 : wf1.wire 0 = .h0_cnot ∧ wf1.wire 1 = .q1_h1 := by
    constructor
    · have hin : wf0.wire 0 = deutschCircuit.unitaryInEdge .h0 hu0 ⟨0, Nat.zero_lt_one⟩ := by
        rw [hwf0.1]; exact deutschCircuit.unitaryInEdge_unique hu0 (e := .q0_h0) rfl rfl
      rw [deutschCircuit.stepFrontier_wire_of_tgt_eq hP0 wf0 hu0 huP0 hready0 hin]
      exact (deutschCircuit.unitaryOutEdge_unique hu0 (e := .h0_cnot) rfl rfl).symm
    · have hnt : deutschCircuit.tgt (wf0.wire 1) ≠ .h0 := by
        rw [hwf0.2]; decide
      rw [deutschCircuit.stepFrontier_wire_of_tgt_ne hP0 wf0 hu0 huP0 hready0 hnt, hwf0.2]
  -- Step 2: `h1`
  rw [deutschCircuit.sweepUnitary_cons]
  set hu1 := (hR1.mem_unitary_not_mem .h1 List.mem_cons_self).1
  set huP1 := (hR1.mem_unitary_not_mem .h1 List.mem_cons_self).2
  set hready1 := deutschCircuit.ready_of_isValidSuffix_cons hR1
  have hemb1 : deutschCircuit.wiresEmb wf1 .h1 hu1 huP1 hready1 = wireEmb 1 := by
    apply Function.Embedding.ext; intro j
    have hj0 : j.1 = 0 := by have := j.2; change j.1 < 1 at this; omega
    apply wf1.injective
    rw [deutschCircuit.wire_wiresEmb]
    change deutschCircuit.unitaryInEdge .h1 hu1 j = wf1.wire 1
    rw [hwf1.2]
    exact (deutschCircuit.unitaryInEdge_unique hu1 (e := .q1_h1) rfl
      (by change 1 = j.1 + 1; omega)).symm
  set hP2 := deutschCircuit.isClosedPrefix_cons hP1 hu1 huP1 hready1
  set wf2 := deutschCircuit.stepFrontier hP1 wf1 .h1 hu1 huP1 hready1
  set hR2 := deutschCircuit.isValidSuffix_tail hR1
  have hwf2 : wf2.wire 0 = .h0_cnot ∧ wf2.wire 1 = .h1_cnot := by
    constructor
    · have hnt : deutschCircuit.tgt (wf1.wire 0) ≠ .h1 := by
        rw [hwf1.1]; decide
      rw [deutschCircuit.stepFrontier_wire_of_tgt_ne hP1 wf1 hu1 huP1 hready1 hnt, hwf1.1]
    · have hin : wf1.wire 1 = deutschCircuit.unitaryInEdge .h1 hu1 ⟨0, Nat.zero_lt_one⟩ := by
        rw [hwf1.2]; exact deutschCircuit.unitaryInEdge_unique hu1 (e := .q1_h1) rfl rfl
      rw [deutschCircuit.stepFrontier_wire_of_tgt_eq hP1 wf1 hu1 huP1 hready1 hin]
      exact (deutschCircuit.unitaryOutEdge_unique hu1 (e := .h1_cnot) rfl rfl).symm
  -- Step 3: `cnot`
  rw [deutschCircuit.sweepUnitary_cons]
  set hu2 := (hR2.mem_unitary_not_mem .cnot List.mem_cons_self).1
  set huP2 := (hR2.mem_unitary_not_mem .cnot List.mem_cons_self).2
  set hready2 := deutschCircuit.ready_of_isValidSuffix_cons hR2
  have hemb2 : deutschCircuit.wiresEmb wf2 .cnot hu2 huP2 hready2 =
      Function.Embedding.refl (Fin 2) := by
    apply Function.Embedding.ext; intro j
    have hjlt : j.1 < 2 := j.2
    have hcases : j.1 = 0 ∨ j.1 = 1 := by omega
    rcases hcases with hj0 | hj1
    · have hj : j = ⟨0, by decide⟩ := Fin.ext hj0
      subst hj
      apply wf2.injective
      rw [deutschCircuit.wire_wiresEmb]
      change deutschCircuit.unitaryInEdge .cnot hu2 ⟨0, by decide⟩ = wf2.wire 0
      rw [hwf2.1]
      exact (deutschCircuit.unitaryInEdge_unique hu2 (e := .h0_cnot) rfl rfl).symm
    · have hj : j = ⟨1, by decide⟩ := Fin.ext hj1
      subst hj
      apply wf2.injective
      rw [deutschCircuit.wire_wiresEmb]
      change deutschCircuit.unitaryInEdge .cnot hu2 ⟨1, by decide⟩ = wf2.wire 1
      rw [hwf2.2]
      exact (deutschCircuit.unitaryInEdge_unique hu2 (e := .h1_cnot) rfl rfl).symm
  set hP3 := deutschCircuit.isClosedPrefix_cons hP2 hu2 huP2 hready2
  set wf3 := deutschCircuit.stepFrontier hP2 wf2 .cnot hu2 huP2 hready2
  set hR3 := deutschCircuit.isValidSuffix_tail hR2
  have hwf3 : wf3.wire 0 = .cnot_h0' ∧ wf3.wire 1 = .cnot_term := by
    constructor
    · have hin : wf2.wire 0 = deutschCircuit.unitaryInEdge .cnot hu2 ⟨0, by decide⟩ := by
        rw [hwf2.1]; exact deutschCircuit.unitaryInEdge_unique hu2 (e := .h0_cnot) rfl rfl
      rw [deutschCircuit.stepFrontier_wire_of_tgt_eq hP2 wf2 hu2 huP2 hready2 hin]
      exact (deutschCircuit.unitaryOutEdge_unique hu2 (e := .cnot_h0') rfl rfl).symm
    · have hin : wf2.wire 1 = deutschCircuit.unitaryInEdge .cnot hu2 ⟨1, by decide⟩ := by
        rw [hwf2.2]; exact deutschCircuit.unitaryInEdge_unique hu2 (e := .h1_cnot) rfl rfl
      rw [deutschCircuit.stepFrontier_wire_of_tgt_eq hP2 wf2 hu2 huP2 hready2 hin]
      exact (deutschCircuit.unitaryOutEdge_unique hu2 (e := .cnot_term) rfl rfl).symm
  -- Step 4: `h0'`
  rw [deutschCircuit.sweepUnitary_cons]
  set hu3 := (hR3.mem_unitary_not_mem .h0' List.mem_cons_self).1
  set huP3 := (hR3.mem_unitary_not_mem .h0' List.mem_cons_self).2
  set hready3 := deutschCircuit.ready_of_isValidSuffix_cons hR3
  have hemb3 : deutschCircuit.wiresEmb wf3 .h0' hu3 huP3 hready3 = wireEmb 0 := by
    apply Function.Embedding.ext; intro j
    have hj0 : j.1 = 0 := by have := j.2; change j.1 < 1 at this; omega
    apply wf3.injective
    rw [deutschCircuit.wire_wiresEmb]
    change deutschCircuit.unitaryInEdge .h0' hu3 j = wf3.wire 0
    rw [hwf3.1]
    exact (deutschCircuit.unitaryInEdge_unique hu3 (e := .cnot_h0') rfl
      (by change 1 = j.1 + 1; omega)).symm
  set wf4 := deutschCircuit.stepFrontier hP3 wf3 .h0' hu3 huP3 hready3
  have hwf4 : wf4.wire 0 = .h0'_meas ∧ wf4.wire 1 = .cnot_term := by
    constructor
    · have hin : wf3.wire 0 = deutschCircuit.unitaryInEdge .h0' hu3 ⟨0, Nat.zero_lt_one⟩ := by
        rw [hwf3.1]; exact deutschCircuit.unitaryInEdge_unique hu3 (e := .cnot_h0') rfl rfl
      rw [deutschCircuit.stepFrontier_wire_of_tgt_eq hP3 wf3 hu3 huP3 hready3 hin]
      exact (deutschCircuit.unitaryOutEdge_unique hu3 (e := .h0'_meas) rfl rfl).symm
    · have hnt : deutschCircuit.tgt (wf3.wire 1) ≠ .h0' := by
        rw [hwf3.2]; decide
      rw [deutschCircuit.stepFrontier_wire_of_tgt_ne hP3 wf3 hu3 huP3 hready3 hnt, hwf3.2]
  rw [deutschCircuit.sweepUnitary_nil]
  have hfin : deutschCircuit.finalPerm wf4
      (fun v hv => ((deutschCircuit.isValidSuffix_tail hR3).cover v hv).resolve_right (by simp)) =
      1 := by
    apply Equiv.ext; intro i; fin_cases i
    · apply deutschCircuit.outputInEdge_injective
      rw [deutschCircuit.outputInEdge_finalPerm]
      change wf4.wire 0 = deutschCircuit.outputInEdge 0
      rw [hwf4.1]
      exact deutschCircuit.outputInEdge_unique (e := .h0'_meas)
        (by rw [deutschCircuit.outputNode_of_lt (by decide)]; rfl)
    · apply deutschCircuit.outputInEdge_injective
      rw [deutschCircuit.outputInEdge_finalPerm]
      change wf4.wire 1 = deutschCircuit.outputInEdge 1
      rw [hwf4.2]
      exact deutschCircuit.outputInEdge_unique (e := .cnot_term)
        (by rw [deutschCircuit.outputNode_of_ge (by decide)]; rfl)
  rw [hfin, wirePermGate_one, one_mul, hemb0, hemb1, hemb2, hemb3]
  change hadamardOn (0 : Fin 2) * place (Function.Embedding.refl (Fin 2)) Gate.cnot *
      hadamardOn (1 : Fin 2) * hadamardOn (0 : Fin 2) = _
  rw [place_refl]

/-- On input `|01⟩`, `deutschCircuit` evolves to `|1⟩ ⊗ |-⟩`, i.e. amplitude `± 1/√2` on `|10⟩`
and `|11⟩` and `0` on `|00⟩` and `|01⟩`. -/
theorem deutschCircuit_evalState_01 :
    let x01 : Fin 2 → Bool := ![false, true]
    ∀ y : Fin 2 → Bool,
      (deutschCircuit.evalState (ket x01)).ofLp y =
        if y 0 then (if y 1 then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) else 0 := by
  intro x01 y
  rw [deutschCircuit.evalState_eq, deutschCircuit_evalUnitary, unitaryEquiv_mul, unitaryEquiv_mul,
    unitaryEquiv_mul]
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  -- Evaluate the 4 layers pointwise.
  have hstep1 : ∀ z : Fin 2 → Bool,
      (unitaryEquiv (hadamardOn (0 : Fin 2)) (ket x01)).ofLp z =
        if z 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (0 : ℂ) := by
    intro z
    rw [eval_hadamardOn_apply]
    have hf : (ket x01).ofLp (Function.update z 0 false) = if z 1 then 1 else 0 := by
      rw [ket_apply]
      by_cases h1 : z 1 = true
      · have heq : Function.update z 0 false = x01 := by
          funext i; fin_cases i <;> simp [x01, h1]
        simp [heq, h1]
      · have hne : Function.update z 0 false ≠ x01 := by
          intro hEq; have := congrFun hEq 1; simp [x01, h1] at this
        simp [hne, h1]
    have ht : (ket x01).ofLp (Function.update z 0 true) = 0 := by
      rw [ket_apply]
      have hne : Function.update z 0 true ≠ x01 := by
        intro hEq; have := congrFun hEq 0; simp [x01] at this
      simp [hne]
    rw [hf, ht]
    split_ifs <;> ring
  have hstep2 : ∀ z : Fin 2 → Bool,
      (unitaryEquiv (hadamardOn (1 : Fin 2))
        (unitaryEquiv (hadamardOn (0 : Fin 2)) (ket x01))).ofLp z =
        (if z 1 then (-1 : ℂ) else 1) * (2 : ℂ)⁻¹ := by
    intro z
    rw [eval_hadamardOn_apply, hstep1, hstep1]
    simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, zero_add]
    calc
      (if z 1 = true then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        = (if z 1 = true then (-1 : ℂ) else 1) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
      _ = (if z 1 = true then (-1 : ℂ) else 1) * (2 : ℂ)⁻¹ := by rw [hsq2]
  have hstep3 : ∀ z : Fin 2 → Bool,
      (unitaryEquiv Gate.cnot (unitaryEquiv (hadamardOn (1 : Fin 2))
        (unitaryEquiv (hadamardOn (0 : Fin 2)) (ket x01)))).ofLp z =
        (if z 0 then (-1 : ℂ) else 1) * (if z 1 then (-1 : ℂ) else 1) * (2 : ℂ)⁻¹ := by
    intro z
    rw [eval_cnot_apply, hstep2]
    simp only [Function.update_self]
    cases z 0 <;> cases z 1 <;> norm_num
  rw [eval_hadamardOn_apply, hstep3, hstep3]
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Bool.false_eq_true, ↓reduceIte]
  cases y 0 <;> cases y 1 <;> norm_num

/-- On input `|01⟩`, `deutschCircuit` outputs measurement result `b = (true)` with probability `1`
and `b = (false)` with probability `0`, and both translated QMCs (`translateBinarySwap` and
`translateGenSwap`) agree identically on bounded-until reachability (`main.tex:694-722`). -/
theorem deutschCircuit_translate_qprob :
    let τ : Qubits 2 := ket ![false, true]
    let bTrue : Fin 1 → Bool := fun _ => true
    let bFalse : Fin 1 → Bool := fun _ => false
    deutschCircuit.measProb τ bTrue = 1 ∧
    deutschCircuit.measProb τ bFalse = 0 ∧
    qprob ((translateBinarySwap deutschCircuit).boundedUntilSuperop (fun _ => True)
        (fun s => s = .term (binEncode 1 bTrue)) ((toSNFBinarySwap deutschCircuit).gates.length + 1)
        (.step ⟨0, Nat.zero_lt_succ _⟩)) (pureState τ) = 1 ∧
    qprob ((translateGenSwap deutschCircuit).boundedUntilSuperop (fun _ => True)
        (fun s => s = .term (binEncode 1 bTrue)) ((toSNFGenSwap deutschCircuit).gates.length + 1)
        (.step ⟨0, Nat.zero_lt_succ _⟩)) (pureState τ) = 1 ∧
    Fintype.card (Fin ((toSNFGenSwap deutschCircuit).gates.length + 1)) = 10 := by
  intro τ bTrue bFalse
  have hprob : ∀ b : Fin 1 → Bool,
      deutschCircuit.measProb τ b = if b 0 then 1 else 0 := by
    intro b
    rw [deutschCircuit.measProb_eq]
    let x0 : Fin 2 → Bool := ![b 0, false]
    let x1 : Fin 2 → Bool := ![b 0, true]
    have hne : x0 ≠ x1 := by
      intro h; have := congrFun h 1; simp [x0, x1] at this
    have hfilt : (Finset.univ.filter fun x : Fin 2 → Bool =>
        prefixBits 2 1 deutschCircuit.hle x = b) = {x0, x1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        have hx0 : x 0 = b 0 := by
          have := congrFun hx 0
          simpa [prefixBits_apply] using this
        cases hx1 : x 1
        · left; funext i; fin_cases i <;> simp [x0, hx0, hx1]
        · right; funext i; fin_cases i <;> simp [x1, hx0, hx1]
      · rintro (rfl | rfl) <;> (funext i; fin_cases i; simp [prefixBits_apply, x0, x1])
    rw [hfilt]
    unfold measureProb
    rw [Finset.sum_pair hne, deutschCircuit_evalState_01, deutschCircuit_evalState_01]
    simp only [x0, x1, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hb : b 0 = true
    · simp only [hb, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · simp [hb]
  have hT : deutschCircuit.measProb τ bTrue = 1 := by simp [hprob, bTrue]
  have hF : deutschCircuit.measProb τ bFalse = 0 := by simp [hprob, bFalse]
  refine ⟨hT, hF, ?_, ?_, ?_⟩
  · rw [translateBinarySwap_qprob_boundedUntil, hT]
  · rw [translateGenSwap_qprob_boundedUntil, hT]
  · rw [translateGenSwap_numInternalStates, deutschCircuit_numUnitary]

end DeutschExample

section GroverExample

/-- **Grover's Search Algorithm for `N = 4` (`main.tex:730-785`)**: 3-qubit, 14-gate SNF circuit
marking `x = 3 = |11⟩` with qubits `0, 1` as the search register (measured, `h = 2`) and qubit `2`
as the ancilla initialized to `|1⟩` (`main.tex:748-751`). -/
noncomputable def grover4SNF : SNFCircuit 3 2 where
  gates :=
    [ hadamardOn 0, hadamardOn 1, hadamardOn 2,
      Gate.toffoli,
      hadamardOn 0, hadamardOn 1,
      notOn 0, notOn 1,
      Gate.toffoli,
      notOn 0, notOn 1,
      hadamardOn 0, hadamardOn 1, hadamardOn 2 ]
  hle := by decide

/-- On input `|001⟩` (`main.tex:762`), one Grover iteration for `N = 4` evolves deterministically to
`-|111⟩ = -|11⟩|1⟩` (`main.tex:734-736`). -/
theorem grover4SNF_evalState :
    grover4SNF.evalState (ket (![false, false, true] : Fin 3 → Bool)) =
      -ket (![true, true, true] : Fin 3 → Bool) := by
  let x001 : Fin 3 → Bool := ![false, false, true]
  let x111 : Fin 3 → Bool := ![true, true, true]
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : ((s : ℂ) * (s : ℂ)) = (2 : ℂ)⁻¹ := by
    simp only [s]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  -- Step-by-step evaluation of the 14 gates.
  let ψ1 := unitaryEquiv (hadamardOn (0 : Fin 3)) (ket x001)
  let ψ2 := unitaryEquiv (hadamardOn (1 : Fin 3)) ψ1
  let ψ3 := unitaryEquiv (hadamardOn (2 : Fin 3)) ψ2
  let ψ4 := unitaryEquiv Gate.toffoli ψ3
  let ψ5 := unitaryEquiv (hadamardOn (0 : Fin 3)) ψ4
  let ψ6 := unitaryEquiv (hadamardOn (1 : Fin 3)) ψ5
  let ψ7 := unitaryEquiv (notOn (0 : Fin 3)) ψ6
  let ψ8 := unitaryEquiv (notOn (1 : Fin 3)) ψ7
  let ψ9 := unitaryEquiv Gate.toffoli ψ8
  let ψ10 := unitaryEquiv (notOn (0 : Fin 3)) ψ9
  let ψ11 := unitaryEquiv (notOn (1 : Fin 3)) ψ10
  let ψ12 := unitaryEquiv (hadamardOn (0 : Fin 3)) ψ11
  let ψ13 := unitaryEquiv (hadamardOn (1 : Fin 3)) ψ12
  let ψ14 := unitaryEquiv (hadamardOn (2 : Fin 3)) ψ13
  have heval : grover4SNF.evalState (ket x001) = ψ14 := by
    rw [grover4SNF.evalState_eq, grover4SNF.unitary_eq]
    dsimp only [grover4SNF]
    repeat rw [gateListProd_cons, unitaryEquiv_mul]
    rw [gateListProd_nil, unitaryEquiv_one]
  rw [heval]
  have hψ1 : ∀ y : Fin 3 → Bool,
      ψ1.ofLp y = if !y 1 && y 2 then (s : ℂ) else 0 := by
    intro y
    rw [show ψ1 = unitaryEquiv (hadamardOn 0) (ket x001) from rfl, eval_hadamardOn_apply]
    have hf : (ket x001).ofLp (Function.update y 0 false) = if !y 1 && y 2 then 1 else 0 := by
      rw [ket_apply]
      cases h1 : y 1 <;> cases h2 : y 2
      · have hne : Function.update y 0 false ≠ x001 := by
          intro h; have := congrFun h 2; simp [x001, h2] at this
        simp [hne]
      · have heq : Function.update y 0 false = x001 := by
          funext i; fin_cases i <;> simp [x001, h1, h2]
        simp [heq]
      · have hne : Function.update y 0 false ≠ x001 := by
          intro h; have := congrFun h 1; simp [x001, h1] at this
        simp [hne]
      · have hne : Function.update y 0 false ≠ x001 := by
          intro h; have := congrFun h 1; simp [x001, h1] at this
        simp [hne]
    have ht : (ket x001).ofLp (Function.update y 0 true) = 0 := by
      rw [ket_apply]
      have hne : Function.update y 0 true ≠ x001 := by
        intro h; have := congrFun h 0; simp [x001] at this
      simp [hne]
    rw [hf, ht]
    cases y 1 <;> cases y 2 <;> simp [s]
  have hψ2 : ∀ y : Fin 3 → Bool,
      ψ2.ofLp y = if y 2 then (2 : ℂ)⁻¹ else 0 := by
    intro y
    rw [show ψ2 = unitaryEquiv (hadamardOn 1) ψ1 from rfl, eval_hadamardOn_apply, hψ1, hψ1]
    simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      mul_zero, add_zero]
    cases y 2
    · simp
    · simp only [↓reduceIte]; exact hs2
  have hψ3 : ∀ y : Fin 3 → Bool,
      ψ3.ofLp y = (if y 2 then (-1 : ℂ) else 1) * (2 : ℂ)⁻¹ * (s : ℂ) := by
    intro y
    rw [show ψ3 = unitaryEquiv (hadamardOn 2) ψ2 from rfl, eval_hadamardOn_apply, hψ2, hψ2]
    simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, zero_add]
    ring
  have hψ4 : ∀ y : Fin 3 → Bool,
      ψ4.ofLp y =
        (if y 0 && y 1 then (-1 : ℂ) else 1) * (if y 2 then (-1 : ℂ) else 1) *
          (2 : ℂ)⁻¹ * (s : ℂ) := by
    intro y
    rw [show ψ4 = unitaryEquiv Gate.toffoli ψ3 from rfl, eval_toffoli_apply, hψ3]
    simp only [Function.update_self]
    cases y 0 <;> cases y 1 <;> cases y 2 <;> norm_num
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    simpa [s] using hs2
  have hψ5 : ∀ y : Fin 3 → Bool,
      ψ5.ofLp y =
        (if y 0 == y 1 then (1 : ℂ) else 0) * (if y 2 then (-1 : ℂ) else 1) * (2 : ℂ)⁻¹ := by
    intro y
    rw [show ψ5 = unitaryEquiv (hadamardOn 0) ψ4 from rfl, eval_hadamardOn_apply, hψ4, hψ4]
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    cases y 0 <;> cases y 1 <;> cases y 2 <;>
      · simp only [s, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, BEq.rfl,
          beq_false, beq_true, Bool.not_true, ↓reduceIte, Complex.ofReal_inv]
        first | linear_combination hsq | linear_combination -hsq | ring
  have hψ6 : ∀ y : Fin 3 → Bool,
      ψ6.ofLp y =
        (if y 0 && y 1 then (-1 : ℂ) else 1) * (if y 2 then (-1 : ℂ) else 1) *
          (2 : ℂ)⁻¹ * (s : ℂ) := by
    intro y
    rw [show ψ6 = unitaryEquiv (hadamardOn 1) ψ5 from rfl, eval_hadamardOn_apply, hψ5, hψ5]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    cases y 0 <;> cases y 1 <;> cases y 2 <;> simp [s]
  have hψ7 : ∀ y : Fin 3 → Bool,
      ψ7.ofLp y =
        (if !y 0 && y 1 then (-1 : ℂ) else 1) * (if y 2 then (-1 : ℂ) else 1) *
          (2 : ℂ)⁻¹ * (s : ℂ) := by
    intro y
    rw [show ψ7 = unitaryEquiv (notOn 0) ψ6 from rfl, eval_notOn_apply, hψ6]
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  have hψ8 : ∀ y : Fin 3 → Bool,
      ψ8.ofLp y =
        (if !y 0 && !y 1 then (-1 : ℂ) else 1) * (if y 2 then (-1 : ℂ) else 1) *
          (2 : ℂ)⁻¹ * (s : ℂ) := by
    intro y
    rw [show ψ8 = unitaryEquiv (notOn 1) ψ7 from rfl, eval_notOn_apply, hψ7]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  have hψ9 : ∀ y : Fin 3 → Bool,
      ψ9.ofLp y =
        (if y 0 == y 1 then (-1 : ℂ) else 1) * (if y 2 then (-1 : ℂ) else 1) *
          (2 : ℂ)⁻¹ * (s : ℂ) := by
    intro y
    rw [show ψ9 = unitaryEquiv Gate.toffoli ψ8 from rfl, eval_toffoli_apply, hψ8]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    cases y 0 <;> cases y 1 <;> cases y 2 <;> norm_num
  have hψ10 : ∀ y : Fin 3 → Bool,
      ψ10.ofLp y =
        (if (!y 0) == y 1 then (-1 : ℂ) else 1) * (if y 2 then (-1 : ℂ) else 1) *
          (2 : ℂ)⁻¹ * (s : ℂ) := by
    intro y
    rw [show ψ10 = unitaryEquiv (notOn 0) ψ9 from rfl, eval_notOn_apply, hψ9]
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  have hψ11 : ∀ y : Fin 3 → Bool,
      ψ11.ofLp y =
        (if y 0 == y 1 then (-1 : ℂ) else 1) * (if y 2 then (-1 : ℂ) else 1) *
          (2 : ℂ)⁻¹ * (s : ℂ) := by
    intro y
    rw [show ψ11 = unitaryEquiv (notOn 1) ψ10 from rfl, eval_notOn_apply, hψ10]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    cases y 0 <;> cases y 1 <;> simp
  have hψ12 : ∀ y : Fin 3 → Bool,
      ψ12.ofLp y =
        (if y 0 then (if y 1 then (1 : ℂ) else -1) else 0) *
          (if y 2 then (-1 : ℂ) else 1) * (2 : ℂ)⁻¹ := by
    intro y
    rw [show ψ12 = unitaryEquiv (hadamardOn 0) ψ11 from rfl, eval_hadamardOn_apply, hψ11, hψ11]
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    cases y 0 <;> cases y 1 <;> cases y 2 <;>
      · simp only [s, Bool.false_eq_true, BEq.rfl, beq_false, beq_true, Bool.not_true, ↓reduceIte,
          Complex.ofReal_inv]
        first | linear_combination hsq | linear_combination -hsq | ring
  have hψ13 : ∀ y : Fin 3 → Bool,
      ψ13.ofLp y =
        if y 0 && y 1 then -(if y 2 then (-1 : ℂ) else 1) * (s : ℂ) else 0 := by
    intro y
    rw [show ψ13 = unitaryEquiv (hadamardOn 1) ψ12 from rfl, eval_hadamardOn_apply, hψ12, hψ12]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    cases y 0 <;> cases y 1 <;> cases y 2 <;> simp [s] <;> ring
  ext y
  rw [show ψ14 = unitaryEquiv (hadamardOn 2) ψ13 from rfl, eval_hadamardOn_apply, hψ13, hψ13]
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), PiLp.neg_apply, ket_apply]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2
  · have hne : y ≠ ![true, true, true] := by intro h; have := congrFun h 0; simp [hy0] at this
    simp [hne]
  · have hne : y ≠ ![true, true, true] := by intro h; have := congrFun h 0; simp [hy0] at this
    simp [hne]
  · have hne : y ≠ ![true, true, true] := by intro h; have := congrFun h 0; simp [hy0] at this
    simp [hne]
  · have hne : y ≠ ![true, true, true] := by intro h; have := congrFun h 0; simp [hy0] at this
    simp [hne]
  · have hne : y ≠ ![true, true, true] := by intro h; have := congrFun h 1; simp [hy1] at this
    simp [hne]
  · have hne : y ≠ ![true, true, true] := by intro h; have := congrFun h 1; simp [hy1] at this
    simp [hne]
  · have hne : y ≠ ![true, true, true] := by intro h; have := congrFun h 2; simp [hy2] at this
    simp [hne, s]
  · have heq : y = ![true, true, true] := by funext i; fin_cases i <;> simp [hy0, hy1, hy2]
    simp only [heq, Bool.and_self, Bool.false_eq_true, ↓reduceIte, neg_neg, one_mul, neg_one_mul]
    linear_combination -2 * hs2

/-- **Grover `N = 4` QMC Validation (`main.tex:761-785`)**: in `associatedQMC grover4SNF` on input
`|001⟩`, the bounded-until probability of reaching terminal outcome `t_3` (`|11⟩`) is `1`, the
probability of reaching `t_0, t_1, t_2` is `0`, and the final density matrix at `t_3` is
`|111⟩⟨111|`. -/
theorem grover4SNF_qmc_validation :
    let τ : Qubits 3 := ket (![false, false, true] : Fin 3 → Bool)
    (∀ m : Fin 4,
      qprob ((associatedQMC grover4SNF).boundedUntilSuperop (fun _ => True)
          (fun s => s = .term m) (grover4SNF.gates.length + 1) (.step ⟨0, Nat.zero_lt_succ _⟩))
          (pureState τ) = if m = 3 then 1 else 0) ∧
    qeval ((associatedQMC grover4SNF).pathSuperoperator (.step ⟨0, Nat.zero_lt_succ _⟩)
        (circuitTermPath grover4SNF.gates.length 2 3)) (pureState τ) =
      pureState (ket (![true, true, true] : Fin 3 → Bool)) := by
  intro τ
  have hbin3 : binEncode 2 (![true, true] : Fin 2 → Bool) = 3 := by
    apply Fin.ext
    rw [binEncode_val, binEncodeVal_succ, binEncodeVal_succ, binEncodeVal_zero]
    decide
  constructor
  · intro m
    let b := (binEncode 2).symm m
    have hm : binEncode 2 b = m := (binEncode 2).apply_symm_apply m
    rw [← hm, (associatedQMC_boundedUntil_term grover4SNF τ b).2, grover4SNF.measProb_eq,
      grover4SNF_evalState]
    have hneg : measureProb (-ket (![true, true, true] : Fin 3 → Bool))
        (Finset.univ.filter fun x => prefixBits 3 2 grover4SNF.hle x = b) =
        measureProb (ket (![true, true, true] : Fin 3 → Bool))
        (Finset.univ.filter fun x => prefixBits 3 2 grover4SNF.hle x = b) := by
      have h1 : (-ket (![true, true, true] : Fin 3 → Bool)) =
          (-1 : ℂ) • ket (![true, true, true] : Fin 3 → Bool) := by simp
      rw [h1, measureProb_smul]
      simp
    rw [hneg, measureProb_ket]
    have hmem : (![true, true, true] : Fin 3 → Bool) ∈
        (Finset.univ.filter fun x => prefixBits 3 2 grover4SNF.hle x = b) ↔ m = 3 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpref : prefixBits 3 2 grover4SNF.hle (![true, true, true] : Fin 3 → Bool) =
          ![true, true] := by
        funext i; fin_cases i <;> simp [prefixBits_apply]
      rw [hpref]
      constructor
      · intro hb; rw [← hm, ← hb, hbin3]
      · intro hm3; rw [← (binEncode 2).apply_eq_iff_eq, hm, hbin3, hm3]
    by_cases hm3 : m = 3
    · rw [ite_eq_left (hmem.mpr hm3), hm, ite_eq_left hm3]
    · rw [ite_eq_right (fun h => hm3 (hmem.mp h)), hm, ite_eq_right hm3]
  · rw [qeval_eq, associatedQMC_pathSuperoperator_term, Superoperator.comp_apply,
      Superoperator.ofUnitary_pureState, ← hbin3, measSuperop_pureState_eq]
    have hstate : (grover4SNF.unitary : Matrix _ _ ℂ).toEuclideanLin τ =
        -ket (![true, true, true] : Fin 3 → Bool) := by
      have h1 : (grover4SNF.unitary : Matrix _ _ ℂ).toEuclideanLin τ = grover4SNF.evalState τ := by
        rw [grover4SNF.evalState_eq]
        ext y; rw [unitaryEquiv_apply]; rfl
      rw [h1, grover4SNF_evalState]
    rw [hstate]
    have hproj : projOutcomes (fun x => prefixBits 3 2 grover4SNF.hle x = ![true, true])
        (-ket (![true, true, true] : Fin 3 → Bool)) =
        -ket (![true, true, true] : Fin 3 → Bool) := by
      ext x
      rw [projOutcomes_apply]
      by_cases hx : prefixBits 3 2 grover4SNF.hle x = ![true, true]
      · simp [hx]
      · simp only [hx, ↓reduceIte, PiLp.neg_apply, ket_apply]
        have hne : x ≠ ![true, true, true] := by
          rintro rfl
          apply hx
          funext i; fin_cases i <;> simp [prefixBits_apply]
        simp [hne]
    rw [hproj]
    have hneg1 : (-ket (![true, true, true] : Fin 3 → Bool)) =
        (-1 : ℂ) • ket (![true, true, true] : Fin 3 → Bool) := by simp
    rw [hneg1, pureState_smul_of_norm_eq_one (-1 : ℂ) (by simp)]

end GroverExample

section JointNonVacuityWitnesses

/-- Joint non-vacuity witness showing that all primary formal structures — general non-Normal-Form
DAG `QuantumCircuit` (`k = 2, h = 1`), Normal-Form `LayeredCircuit`, Strong-Normal-Form
`QuantumCircuit` (`grover4SNF.toQuantumCircuit`, `k = 3, h = 2`, 14 gates), `QuantumMarkovChain`,
and `QCTLStateFormula` — are jointly inhabited by non-degenerate intended-domain objects. -/
theorem joint_nonvacuity_witness :
    (∃ C : QuantumCircuit 2 1 DeutschNode DeutschEdge, ¬ C.IsNormalForm) ∧
    (∃ C : QuantumCircuit 2 1 (LayeredNode 2 4) (LayeredEdge 2 4), C.IsNormalForm) ∧
    (∃ C : QuantumCircuit 3 2 (LayeredNode 3 14) (LayeredEdge 3 14), C.IsStrongNormalForm) ∧
    (∃ M : QuantumMarkovChain (QMCState 14 2) (Fin 3 → Bool) (QMCState 14 2),
      ∃ Φ : QCTLStateFormula (QMCState 14 2) (Fin 3 → Bool),
        qprob (M.trans (.term 3) (.term 3))
            (pureState (ket (![true, true, true] : Fin 3 → Bool))) = 1 ∧
        Φ = .atom (.term 3)) := by
  refine ⟨⟨deutschCircuit, deutschCircuit_not_isNormalForm⟩, ?_, ?_, ?_⟩
  · refine ⟨(deutschCircuit_numUnitary ▸ toNormalForm deutschCircuit).toQuantumCircuit, ?_⟩
    exact (deutschCircuit_numUnitary ▸ toNormalForm deutschCircuit).isNormalForm_toQuantumCircuit
  · exact ⟨grover4SNF.toQuantumCircuit, grover4SNF.isStrongNormalForm_toQuantumCircuit⟩
  · refine ⟨associatedQMC grover4SNF, .atom (.term 3), ?_, rfl⟩
    change qprob ((associatedQMC grover4SNF).trans (.term 3) (.term 3)) _ = 1
    rw [associatedQMC_trans_term_self]
    exact qprob_eq_one_of_isTracePreserving Superoperator.isTracePreserving_id
      (isDensityMatrix_pureState (norm_ket _))

end JointNonVacuityWitnesses

end Papers.arxiv_1708_06312
