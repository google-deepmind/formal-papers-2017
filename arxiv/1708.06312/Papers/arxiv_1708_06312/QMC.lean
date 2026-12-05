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

public import Papers.arxiv_1708_06312.Superoperators

/-!
# Quantum Markov Chains and Quantum Computation Tree Logic (QCTL)

Formalization of Quantum Markov Chains (QMCs), QCTL syntax, and the QPMC superoperator evaluation
functions `qeval` and `qprob` from Section 2.3 (`main.tex:308-379`) of Anticoli, Piazza,
Taglialegne, and Zuliani, *Verifying Quantum Programs: From Quipper to QPMC* (`arXiv:1708.06312`).

## Main definitions

* `Papers.arxiv_1708_06312.QuantumMarkovChain`: a superoperator-weighted Markov chain
  `(S, Q, AP, L)` (`main.tex:340-351`).
* `Papers.arxiv_1708_06312.qeval` / `qprob`: density-matrix evaluation and satisfaction
  probability `tr(E(ρ))` (`main.tex:375-377`).
* `Papers.arxiv_1708_06312.QuantumMarkovChain.pathSuperoperator`: composed transition
  superoperator along a finite state path.
* `Papers.arxiv_1708_06312.QuantumMarkovChain.nextSuperop` / `boundedUntilSuperop`: QPMC
  path-formula superoperators for next-step and bounded-until reachability.
* `Papers.arxiv_1708_06312.QCTLRel`, `QCTLStateFormula`, `QCTLPathFormula`: syntax of QCTL
  (`main.tex:360-368`).

## Main results

* `Papers.arxiv_1708_06312.qprob_mem_Icc`: `qprob E ρ ∈ [0, 1]` for trace-nonincreasing `E`
  and density matrix `ρ`.
* `Papers.arxiv_1708_06312.QuantumMarkovChain.isTraceNonIncreasing_pathSuperoperator`: every
  finite-path superoperator is trace-nonincreasing.
* `Papers.arxiv_1708_06312.QuantumMarkovChain.isTraceNonIncreasing_boundedUntilSuperop`:
  bounded-until superoperators are trace-nonincreasing.
-/

public section

namespace Papers.arxiv_1708_06312

open Matrix Finset Cslib.Quantum

section EvalAndProb

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The QPMC evaluation function `qeval(E, ρ) = E(ρ)` (`main.tex:375-376`). -/
noncomputable def qeval (E : Superoperator ι) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  E ρ

/-- The QPMC probability function `qprob(E, ρ) = Re(tr(E(ρ)))` (`main.tex:377`). -/
noncomputable def qprob (E : Superoperator ι) (ρ : Matrix ι ι ℂ) : ℝ :=
  (qeval E ρ).trace.re

/-- `qeval E ρ` evaluates the superoperator `E` at `ρ`. -/
theorem qeval_eq (E : Superoperator ι) (ρ : Matrix ι ι ℂ) :
    qeval E ρ = E ρ := by
  rfl

/-- `qprob E ρ` equals the real part of the trace of `E ρ`. -/
theorem qprob_eq (E : Superoperator ι) (ρ : Matrix ι ι ℂ) :
    qprob E ρ = (E ρ).trace.re := by
  rfl

/-- For any trace-nonincreasing superoperator `E` and density matrix `ρ`,
`qprob E ρ ∈ [0, 1]` (`main.tex:331-334`, `377`). -/
theorem qprob_mem_Icc {E : Superoperator ι} (hE : E.IsTraceNonIncreasing)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    qprob E ρ ∈ Set.Icc 0 1 := by
  rw [qprob_eq]
  exact Superoperator.trace_re_mem_Icc_of_isTraceNonIncreasing hE hρ

/-- `qprob` of a trace-preserving superoperator on a density matrix is `1`. -/
theorem qprob_eq_one_of_isTracePreserving {E : Superoperator ι} (hE : E.IsTracePreserving)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    qprob E ρ = 1 := by
  rw [qprob_eq, hE.trace_eq ρ, hρ.trace_eq_one, Complex.one_re]

end EvalAndProb

section QMCDef

/-- A **Quantum Markov Chain (QMC)** over the finite-dimensional Hilbert space `ℂ^ι`
(`main.tex:340-351`): a tuple `(S, Q, AP, L)` of finite classical states `S`, trace-nonincreasing
transition superoperators `Q : S × S → S^I(H)` whose outgoing sum at every state is
trace-preserving, finite atomic propositions `AP`, and labelling function `L : S → 2^{AP}`. -/
structure QuantumMarkovChain (S ι AP : Type*) [Fintype S] [Fintype ι] [DecidableEq ι]
    [Fintype AP] where
  /-- The superoperator transition matrix `Q : S × S → S^I(H)`. -/
  trans : S → S → Superoperator ι
  /-- Every transition superoperator is trace-nonincreasing (`Q(s, t) ∈ S^I(H)`). -/
  trans_noninc : ∀ s t, (trans s t).IsTraceNonIncreasing
  /-- For each state `s`, `∑_{t ∈ S} Q(s, t)` is trace-preserving. -/
  sum_trans_tracePreserving : ∀ s, (∑ t : S, trans s t).IsTracePreserving
  /-- The atomic-proposition labelling function `L : S → 2^{AP}`. -/
  label : S → Finset AP

variable {S ι AP : Type*} [Fintype S] [Fintype ι] [DecidableEq ι] [Fintype AP]

/-- Outgoing one-step transition probabilities from any state `s` sum to `1` on every density
matrix `ρ`. -/
theorem QuantumMarkovChain.sum_qprob_trans (M : QuantumMarkovChain S ι AP) (s : S)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ t : S, qprob (M.trans s t) ρ = 1 := by
  have hsum := (M.sum_trans_tracePreserving s).trace_eq ρ
  rw [Superoperator.sum_apply, Matrix.trace_sum, hρ.trace_eq_one] at hsum
  have hre := congrArg Complex.re hsum
  simpa [qprob_eq] using hre

/-- The superoperator obtained by composing transitions along a finite path starting at `s` and
visiting `ss` in order: `Q(s_{m-1}, s_m) ∘ ⋯ ∘ Q(s_0, s_1)`. -/
noncomputable def QuantumMarkovChain.pathSuperoperator (M : QuantumMarkovChain S ι AP) :
    S → List S → Superoperator ι
  | _, [] => Superoperator.id
  | s, t :: rest => (M.pathSuperoperator t rest).comp (M.trans s t)

@[simp]
theorem QuantumMarkovChain.pathSuperoperator_nil (M : QuantumMarkovChain S ι AP) (s : S) :
    M.pathSuperoperator s [] = Superoperator.id := by
  rfl

@[simp]
theorem QuantumMarkovChain.pathSuperoperator_cons (M : QuantumMarkovChain S ι AP)
    (s t : S) (rest : List S) :
    M.pathSuperoperator s (t :: rest) = (M.pathSuperoperator t rest).comp (M.trans s t) := by
  rfl

/-- Appending one transition to the end of a path composes the new transition on the outside. -/
theorem QuantumMarkovChain.pathSuperoperator_append_singleton (M : QuantumMarkovChain S ι AP)
    (s : S) (ss : List S) (u : S) :
    M.pathSuperoperator s (ss ++ [u]) =
      (M.trans (ss.getLastD s) u).comp (M.pathSuperoperator s ss) := by
  induction ss generalizing s with
  | nil => simp [Superoperator.comp_id, Superoperator.id_comp]
  | cons t rest ih =>
    simp only [List.cons_append, pathSuperoperator_cons, ih t]
    have hlast : (t :: rest).getLastD s = rest.getLastD t := by
      cases rest <;> rfl
    rw [hlast, Superoperator.comp_assoc]

/-- Every finite-path superoperator of a QMC is trace-nonincreasing. -/
theorem QuantumMarkovChain.isTraceNonIncreasing_pathSuperoperator
    (M : QuantumMarkovChain S ι AP) (s : S) (ss : List S) :
    (M.pathSuperoperator s ss).IsTraceNonIncreasing := by
  induction ss generalizing s with
  | nil => exact Superoperator.isTracePreserving_id.isTraceNonIncreasing
  | cons t rest ih => exact (ih t).comp (M.trans_noninc s t)

/-- The one-step next-state superoperator `Q=? [X sat]` from state `s`. -/
noncomputable def QuantumMarkovChain.nextSuperop (M : QuantumMarkovChain S ι AP)
    (sat : S → Prop) [DecidablePred sat] (s : S) : Superoperator ι :=
  ∑ t : S, if sat t then M.trans s t else 0

/-- The one-step next-state superoperator is trace-nonincreasing. -/
theorem QuantumMarkovChain.isTraceNonIncreasing_nextSuperop (M : QuantumMarkovChain S ι AP)
    (sat : S → Prop) [DecidablePred sat] (s : S) :
    (M.nextSuperop sat s).IsTraceNonIncreasing := by
  rw [Superoperator.isTraceNonIncreasing_iff]
  intro ρ hρ
  rw [nextSuperop, Superoperator.sum_apply, Matrix.trace_sum, Complex.re_sum]
  calc
    ∑ t : S, ((if sat t then M.trans s t else 0) ρ).trace.re
      ≤ ∑ t : S, (M.trans s t ρ).trace.re := by
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs
          · exact le_rfl
          · simpa using (M.trans s t).trace_re_nonneg hρ.posSemidef
    _ = 1 := by simpa [qprob_eq] using M.sum_qprob_trans s hρ

/-- The bounded-until superoperator `Q=? [sat₁ U^{≤ k} sat₂]` from state `s`
(`main.tex:363-378`). -/
noncomputable def QuantumMarkovChain.boundedUntilSuperop (M : QuantumMarkovChain S ι AP)
    (sat₁ sat₂ : S → Prop) [DecidablePred sat₁] [DecidablePred sat₂] :
    ℕ → S → Superoperator ι
  | 0, s => if sat₂ s then Superoperator.id else 0
  | k + 1, s =>
    if sat₂ s then Superoperator.id
    else if sat₁ s then ∑ t : S, (M.boundedUntilSuperop sat₁ sat₂ k t).comp (M.trans s t)
    else 0

@[simp]
theorem QuantumMarkovChain.boundedUntilSuperop_zero (M : QuantumMarkovChain S ι AP)
    (sat₁ sat₂ : S → Prop) [DecidablePred sat₁] [DecidablePred sat₂] (s : S) :
    M.boundedUntilSuperop sat₁ sat₂ 0 s = if sat₂ s then Superoperator.id else 0 := by
  rfl

@[simp]
theorem QuantumMarkovChain.boundedUntilSuperop_succ (M : QuantumMarkovChain S ι AP)
    (sat₁ sat₂ : S → Prop) [DecidablePred sat₁] [DecidablePred sat₂] (k : ℕ) (s : S) :
    M.boundedUntilSuperop sat₁ sat₂ (k + 1) s =
      if sat₂ s then Superoperator.id
      else if sat₁ s then ∑ t : S, (M.boundedUntilSuperop sat₁ sat₂ k t).comp (M.trans s t)
      else 0 := by
  rfl

/-- Every bounded-until superoperator of a QMC is trace-nonincreasing. -/
theorem QuantumMarkovChain.isTraceNonIncreasing_boundedUntilSuperop
    (M : QuantumMarkovChain S ι AP) (sat₁ sat₂ : S → Prop)
    [DecidablePred sat₁] [DecidablePred sat₂] (k : ℕ) (s : S) :
    (M.boundedUntilSuperop sat₁ sat₂ k s).IsTraceNonIncreasing := by
  induction k generalizing s with
  | zero =>
    rw [boundedUntilSuperop_zero]
    split_ifs
    · exact Superoperator.isTracePreserving_id.isTraceNonIncreasing
    · exact Superoperator.isTraceNonIncreasing_zero
  | succ k ih =>
    rw [boundedUntilSuperop_succ]
    split_ifs
    · exact Superoperator.isTracePreserving_id.isTraceNonIncreasing
    · rw [Superoperator.isTraceNonIncreasing_iff]
      intro ρ hρ
      rw [Superoperator.sum_apply, Matrix.trace_sum, Complex.re_sum]
      calc
        ∑ t : S, ((M.boundedUntilSuperop sat₁ sat₂ k t).comp (M.trans s t) ρ).trace.re
          ≤ ∑ t : S, (M.trans s t ρ).trace.re := by
              refine Finset.sum_le_sum fun t _ => ?_
              rw [Superoperator.comp_apply]
              exact (ih t).trace_re_le ((M.trans s t).map_posSemidef hρ.posSemidef)
        _ = 1 := by simpa [qprob_eq] using M.sum_qprob_trans s hρ
    · exact Superoperator.isTraceNonIncreasing_zero

end QMCDef

section QCTL

universe u v

/-- The comparison operators `≲`, `≳`, `≂` of QCTL (`main.tex:364`). -/
inductive QCTLRel where
  /-- `≲`: trace-less-or-equal comparison. -/
  | le
  /-- `≳`: trace-greater-or-equal comparison. -/
  | ge
  /-- `≂`: trace equivalence. -/
  | eq
  deriving DecidableEq

/-- Semantic interpretation of a QCTL comparison operator on superoperators (`main.tex:336`,
`364`). -/
def QCTLRel.eval {ι : Type*} [Fintype ι] [DecidableEq ι] :
    QCTLRel → Superoperator ι → Superoperator ι → Prop
  | .le, E, F => E.le F
  | .ge, E, F => F.le E
  | .eq, E, F => E.equiv F

mutual
  /-- A **QCTL state formula** `Φ` over atomic propositions `AP` and Hilbert basis `ι`
  (`main.tex:360-368`). Following `main.tex:368`, the quantum operator `Q_{~ E}[φ]` applies to a
  path formula `φ` with threshold superoperator `E ∈ S^I(H)`. -/
  inductive QCTLStateFormula (AP : Type u) (ι : Type v) [Fintype ι] [DecidableEq ι] where
    /-- Atomic proposition `a ∈ AP`. -/
    | atom (a : AP) : QCTLStateFormula AP ι
    /-- Negation `¬Φ`. -/
    | neg (Φ : QCTLStateFormula AP ι) : QCTLStateFormula AP ι
    /-- Conjunction `Φ₁ ∧ Φ₂`. -/
    | and (Φ₁ Φ₂ : QCTLStateFormula AP ι) : QCTLStateFormula AP ι
    /-- Quantum operator `Q_{~ E}[φ]` with `E ∈ S^I(H)`. -/
    | qOp (rel : QCTLRel) (E : Superoperator ι) (hE : E.IsTraceNonIncreasing)
        (φ : QCTLPathFormula AP ι) : QCTLStateFormula AP ι

  /-- A **QCTL path formula** `φ` over atomic propositions `AP` and Hilbert basis `ι`
  (`main.tex:360-368`). -/
  inductive QCTLPathFormula (AP : Type u) (ι : Type v) [Fintype ι] [DecidableEq ι] where
    /-- Next-step formula `X Φ`. -/
    | next (Φ : QCTLStateFormula AP ι) : QCTLPathFormula AP ι
    /-- Bounded-until formula `Φ₁ U^{≤ k} Φ₂`. -/
    | boundedUntil (Φ₁ : QCTLStateFormula AP ι) (k : ℕ) (Φ₂ : QCTLStateFormula AP ι) :
        QCTLPathFormula AP ι
    /-- Unbounded-until formula `Φ₁ U Φ₂`. -/
    | until (Φ₁ Φ₂ : QCTLStateFormula AP ι) : QCTLPathFormula AP ι
end

end QCTL

end Papers.arxiv_1708_06312
