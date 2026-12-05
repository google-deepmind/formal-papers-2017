module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Droste, Werner Kuich, "Weighted
   omega-Restricted One Counter Automata", arXiv:1701.08703, https://arxiv.org/abs/1701.08703,
   DOI: https://doi.org/10.23638/LMCS-14(1:21)2018. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1701_08703.PowerSeries
public import Papers.arxiv_1701_08703.RocOmega

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Weighted ω-Restricted One-Counter Automata and Mixed Algebraic Systems

This module formalizes Section 3 (`main.tex:645-934`) of Manfred Droste and Werner Kuich,
*Weighted omega-Restricted One Counter Automata* (`arXiv:1701.08703`, LMCS 14(1:21), 2018).

## Main definitions

- `OmegaPushdownAutomaton`: an `S'`-`ω`-pushdown automaton `𝒫 = (n, Γ, I, M, P, p_0, k)`
  (`main.tex:662-675`) with behavior `(I (M^*)_{p_0, ε} P, I (M^{ω, k})_{p_0})`.
- `OmegaRocAutomaton`: an `S'`-`ω`-roc automaton `𝒞 = (n, I, M, P, k)` (`main.tex:700-708`) with
  behavior `(I (M^*)_{p, ε} P, I (M^{ω, k})_p)`.
- `IsSolSys1`, `IsSolSys2`, `IsSolSys3`, `IsSolSys4`, `IsSolSys5`, `IsSolSys6`: solution
  predicates for the algebraic and mixed algebraic systems `\eqref{sys:1}`–`\eqref{sys:6}`
  (`main.tex:740-904`).

## Main results

- `isSolSys1_iff`: `(A, U)` solves `\eqref{sys:1}` over the quemiring `S^{n × n} × V^n` iff `A`
  solves `\eqref{sys:2}` and `U` solves `\eqref{sys:3}` (Ésik–Kuich [MAT, Thm. 5.6.1]).
- `thm_3_1_sol` and `thm_3_1_least`: `(M^*)_{p, ε}` solves `\eqref{sys:2}`,
  and is the least solution when `S` is a continuous semiring.
- `thm_3_2`: `((M^*)_{p, ε}, (M^{ω, k})_p)` solves `\eqref{sys:1}`.
- `thm_3_3`: `(‖𝒞‖, ((M^*)_{p, ε}, (M^{ω, k})_p))` solves `\eqref{sys:4}`.
- `thm_3_4`: `(I (M^*)_{p, ε} P, (M^*)_{p, ε}, I (M^{ω, k})_p, (M^{ω, k})_p)`
  solves `\eqref{sys:5}`.
- `thm_3_5`: component-wise solution of `\eqref{sys:6}` with `(σ_0, τ_0) = ‖𝒞‖`.
-/

public section

namespace Papers.arxiv_1701_08703

universe u v w

/-! ### Row/column contractions and weighted `ω`-pushdown / `ω`-roc automata -/

/-- Bilinear form `I * A * P = ∑ i, ∑ j, I i * A i j * P j` (`main.tex:685`). -/
def rowMulMatCol {S : Type w} [Semiring S] {n : ℕ}
    (I : Fin n → S) (A : Matrix (Fin n) (Fin n) S) (P : Fin n → S) : S :=
  ∑ i : Fin n, ∑ j : Fin n, I i * A i j * P j

/-- Sum expansion of `rowMulMatCol`. -/
theorem rowMulMatCol_eq_sum {S : Type w} [Semiring S] {n : ℕ}
    (I : Fin n → S) (A : Matrix (Fin n) (Fin n) S) (P : Fin n → S) :
    rowMulMatCol I A P = ∑ i : Fin n, ∑ j : Fin n, I i * A i j * P j := by rfl

/-- Row-vector times column-vector contraction `I * v = ∑ i, I i • v i` (`main.tex:685`). -/
def rowMulColVec {S : Type w} {V : Type v} [Semiring S] [AddCommMonoid V] [Module S V] {n : ℕ}
    (I : Fin n → S) (v : ColVec n V) : V :=
  ∑ i : Fin n, I i • v i

/-- Sum expansion of `rowMulColVec`. -/
theorem rowMulColVec_eq_sum {S : Type w} {V : Type v} [Semiring S] [AddCommMonoid V] [Module S V]
    {n : ℕ} (I : Fin n → S) (v : ColVec n V) :
    rowMulColVec I v = ∑ i : Fin n, I i • v i := by rfl

/-- Quemiring sandwich `I * (A, U) * P = (I A P, I U)` (`main.tex:821`). -/
def quemiringRowCol {S : Type w} {V : Type v} [Semiring S] [AddCommMonoid V] [Module S V] {n : ℕ}
    (I : Fin n → S) (y : Quemiring (Matrix (Fin n) (Fin n) S) (ColVec n V)) (P : Fin n → S) :
    S × V :=
  (rowMulMatCol I y.fst P, rowMulColVec I y.snd)

/-- Büchi infinite product `(M^{ω, k})_{π_0} ∈ V^n` for a general pushdown transition matrix
`M : PushdownMatrix S n Γ` (`main.tex:685`). -/
noncomputable def pushdownOmegaK {S : Type w} {V : Type v}
    [Semiring S] [AddCommMonoid V] [Module S V]
    [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
    [CompleteSemiringSemimodulePair.{u} S V]
    {n : ℕ} {Γ : Type*} [Small.{u} (List Γ)]
    (M : PushdownMatrix S n Γ) (k : ℕ) (π₀ : List Γ) : ColVec n V :=
  ⟨fun j ↦
    csum.{u} (fun c : ℕ → List Γ ↦
      csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
          (fun t ↦ M.toFun (seqCons π₀ c t) (c t) (seqCons j q.1 t) (q.1 t))))⟩

/-- Coordinate formula for `pushdownOmegaK`. -/
theorem pushdownOmegaK_apply {S : Type w} {V : Type v}
    [Semiring S] [AddCommMonoid V] [Module S V]
    [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
    [CompleteSemiringSemimodulePair.{u} S V]
    {n : ℕ} {Γ : Type*} [Small.{u} (List Γ)]
    (M : PushdownMatrix S n Γ) (k : ℕ) (π₀ : List Γ) (j : Fin n) :
    (pushdownOmegaK.{u} (V := V) M k π₀) j =
      csum.{u} (fun c : ℕ → List Γ ↦
        csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun t ↦ M.toFun (seqCons π₀ c t) (c t) (seqCons j q.1 t) (q.1 t)))) := by rfl

/-- An `S'`-`ω`-pushdown automaton `P = (n, Γ, I, M, P, p_0, k)` (`main.tex:662-675`). -/
structure OmegaPushdownAutomaton (S : Type w) [Semiring S] (S' : Set S) (n : ℕ) (Γ : Type*) where
  /-- State count is positive (`n ≥ 1`, `main.tex:667`). -/
  hn : 1 ≤ n
  /-- Initial state vector `I ∈ S'^{1 × n}`. -/
  initVec : Fin n → S
  /-- Pushdown transition matrix `M ∈ (S'^{n × n})^{Γ^* × Γ^*}`. -/
  trans : PushdownMatrix S n Γ
  /-- Final state vector `P ∈ S'^{n × 1}`. -/
  finalVec : Fin n → S
  /-- Initial pushdown symbol `p_0 ∈ Γ`. -/
  initSym : Γ
  /-- Number of repeated states `k` (`0 ≤ k ≤ n`, repeated states `{0, ..., k - 1}`). -/
  repeatedCount : ℕ
  /-- Upper bound `k ≤ n`. -/
  repeatedCount_le : repeatedCount ≤ n
  /-- Initial weights lie in `S'`. -/
  init_mem : ∀ i, initVec i ∈ S'
  /-- Transition entries lie in `S'`. -/
  trans_mem : ∀ π₁ π₂ i j, trans.toFun π₁ π₂ i j ∈ S'
  /-- Final weights lie in `S'`. -/
  final_mem : ∀ i, finalVec i ∈ S'

/-- Behavior `‖A‖ = (I (M^*)_{p_0, ε} P, I (M^{ω, k})_{p_0}) ∈ S × V` of an `S'`-`ω`-pushdown
automaton (`main.tex:682-686`). -/
noncomputable def OmegaPushdownAutomaton.behavior {S : Type w} {V : Type v}
    [Semiring S] [AddCommMonoid V] [Module S V]
    [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
    [CompleteSemiringSemimodulePair.{u} S V]
    {S' : Set S} {n : ℕ} {Γ : Type*} [Small.{u} (List Γ)]
    (A : OmegaPushdownAutomaton S S' n Γ) : S × V :=
  (rowMulMatCol A.initVec (infMatStar.{u} A.trans.toFun [A.initSym] []) A.finalVec,
   rowMulColVec A.initVec (pushdownOmegaK.{u} (V := V) A.trans A.repeatedCount [A.initSym]))

/-- First (finite-word) component of `OmegaPushdownAutomaton.behavior`. -/
theorem OmegaPushdownAutomaton.behavior_fst {S : Type w} {V : Type v}
    [Semiring S] [AddCommMonoid V] [Module S V]
    [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
    [CompleteSemiringSemimodulePair.{u} S V]
    {S' : Set S} {n : ℕ} {Γ : Type*} [Small.{u} (List Γ)]
    (A : OmegaPushdownAutomaton S S' n Γ) :
    (A.behavior.{u} (V := V)).1 =
      rowMulMatCol A.initVec (infMatStar.{u} A.trans.toFun [A.initSym] []) A.finalVec := by rfl

/-- Second (infinite-word) component of `OmegaPushdownAutomaton.behavior`. -/
theorem OmegaPushdownAutomaton.behavior_snd {S : Type w} {V : Type v}
    [Semiring S] [AddCommMonoid V] [Module S V]
    [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
    [CompleteSemiringSemimodulePair.{u} S V]
    {S' : Set S} {n : ℕ} {Γ : Type*} [Small.{u} (List Γ)]
    (A : OmegaPushdownAutomaton S S' n Γ) :
    (A.behavior.{u} (V := V)).2 =
      rowMulColVec A.initVec
        (pushdownOmegaK.{u} (V := V) A.trans A.repeatedCount [A.initSym]) := by rfl

/-- An `S'`-`ω`-restricted one-counter (`ω`-roc) automaton `𝒞 = (n, I, M, P, k)`
(`main.tex:700-708`). -/
structure OmegaRocAutomaton (S : Type w) [Semiring S] (S' : Set S) (n : ℕ) where
  /-- State count is positive (`n ≥ 1`). -/
  hn : 1 ≤ n
  /-- Initial state vector `I ∈ S'^{1 × n}`. -/
  initVec : Fin n → S
  /-- Restricted one-counter transition matrix `M`. -/
  trans : RocMatrix S n
  /-- Final state vector `P ∈ S'^{n × 1}`. -/
  finalVec : Fin n → S
  /-- Number of repeated states `k` (`0 ≤ k ≤ n`). -/
  repeatedCount : ℕ
  /-- Upper bound `k ≤ n`. -/
  repeatedCount_le : repeatedCount ≤ n
  /-- Initial weights lie in `S'`. -/
  init_mem : ∀ i, initVec i ∈ S'
  /-- Push transition weights lie in `S'`. -/
  push_mem : ∀ i j, trans.pushA i j ∈ S'
  /-- Keep transition weights lie in `S'`. -/
  keep_mem : ∀ i j, trans.keepC i j ∈ S'
  /-- Pop transition weights lie in `S'`. -/
  pop_mem : ∀ i j, trans.popB i j ∈ S'
  /-- Final weights lie in `S'`. -/
  final_mem : ∀ i, finalVec i ∈ S'

/-- Behavior `‖𝒞‖ = (I (M^*)_{p, ε} P, I (M^{ω, k})_p) ∈ S × V` of an `S'`-`ω`-roc automaton
(`main.tex:706-708`). -/
noncomputable def OmegaRocAutomaton.behavior {S : Type w} {V : Type v}
    [Semiring S] [AddCommMonoid V] [Module S V]
    [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
    [CompleteSemiringSemimodulePair.{u} S V]
    {S' : Set S} {n : ℕ}
    (𝒞 : OmegaRocAutomaton S S' n) : S × V :=
  (rowMulMatCol 𝒞.initVec (infMatStar.{u} 𝒞.trans.toBlock 1 0) 𝒞.finalVec,
   rowMulColVec 𝒞.initVec (rocOmegaK.{u} (V := V) 𝒞.trans 𝒞.repeatedCount 1))

/-- First (finite-word) component of `OmegaRocAutomaton.behavior`. -/
theorem OmegaRocAutomaton.behavior_fst {S : Type w} {V : Type v}
    [Semiring S] [AddCommMonoid V] [Module S V]
    [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
    [CompleteSemiringSemimodulePair.{u} S V]
    {S' : Set S} {n : ℕ}
    (𝒞 : OmegaRocAutomaton S S' n) :
    (𝒞.behavior.{u} (V := V)).1 =
      rowMulMatCol 𝒞.initVec (infMatStar.{u} 𝒞.trans.toBlock 1 0) 𝒞.finalVec := by rfl

/-- Second (infinite-word) component of `OmegaRocAutomaton.behavior`. -/
theorem OmegaRocAutomaton.behavior_snd {S : Type w} {V : Type v}
    [Semiring S] [AddCommMonoid V] [Module S V]
    [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
    [CompleteSemiringSemimodulePair.{u} S V]
    {S' : Set S} {n : ℕ}
    (𝒞 : OmegaRocAutomaton S S' n) :
    (𝒞.behavior.{u} (V := V)).2 =
      rowMulColVec 𝒞.initVec (rocOmegaK.{u} (V := V) 𝒞.trans 𝒞.repeatedCount 1) := by rfl

/-- Canonical equivalence `List Unit ≃ ℕ` identifying `p^k` with `k : ℕ`. -/
def listUnitEquivNat : List Unit ≃ ℕ where
  toFun := List.length
  invFun k := List.replicate k ()
  left_inv l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases a
      dsimp only at ih ⊢
      rw [List.length_cons, List.replicate_succ, ih]
  right_inv k := List.length_replicate

/-- Forward evaluation of `listUnitEquivNat`. -/
@[simp]
theorem listUnitEquivNat_apply (l : List Unit) : listUnitEquivNat l = l.length := by rfl

/-- Inverse evaluation of `listUnitEquivNat`. -/
@[simp]
theorem listUnitEquivNat_symm_apply (k : ℕ) : listUnitEquivNat.symm k = List.replicate k () := by
  rfl

/-- View an `S'`-`ω`-roc automaton as a 1-symbol `S'`-`ω`-pushdown automaton
(`main.tex:700-705`). -/
def OmegaRocAutomaton.toOmegaPushdownAutomaton {S : Type w} [Semiring S] {S' : Set S} {n : ℕ}
    (𝒞 : OmegaRocAutomaton S S' n) (h0 : (0 : S) ∈ S') :
    OmegaPushdownAutomaton S S' n Unit where
  hn := 𝒞.hn
  initVec := 𝒞.initVec
  trans := 𝒞.trans.toPushdownMatrix
  finalVec := 𝒞.finalVec
  initSym := ()
  repeatedCount := 𝒞.repeatedCount
  repeatedCount_le := 𝒞.repeatedCount_le
  init_mem := 𝒞.init_mem
  trans_mem := fun π₁ π₂ i j ↦ by
    rw [RocMatrix.toPushdownMatrix_toFun]
    cases h1 : π₁.length with
    | zero => simpa using h0
    | succ r =>
      by_cases hj1 : π₂.length = r + 2
      · rw [hj1, RocMatrix.toBlock_push]; exact 𝒞.push_mem i j
      · by_cases hj2 : π₂.length = r + 1
        · rw [hj2, RocMatrix.toBlock_keep]; exact 𝒞.keep_mem i j
        · by_cases hj3 : π₂.length = r
          · rw [hj3, RocMatrix.toBlock_pop]; exact 𝒞.pop_mem i j
          · have hne : (𝒞.trans.toBlock (r + 1) π₂.length) = 0 := by
              by_cases hlt : π₂.length < r
              · exact 𝒞.trans.toBlock_eq_zero_of_lt (by omega)
              · exact 𝒞.trans.toBlock_eq_zero_of_gt (by omega)
            rw [hne]; exact h0
  final_mem := 𝒞.final_mem

/-- Viewing an `S'`-`ω`-roc automaton as a 1-symbol `S'`-`ω`-pushdown automaton preserves its
behavior (`main.tex:700-708`). -/
theorem OmegaRocAutomaton.toOmegaPushdownAutomaton_behavior {S : Type w} {V : Type v}
    [Semiring S] [AddCommMonoid V] [Module S V]
    [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
    [CompleteSemiringSemimodulePair.{u} S V]
    {S' : Set S} {n : ℕ}
    (𝒞 : OmegaRocAutomaton S S' n) (h0 : (0 : S) ∈ S') :
    (𝒞.toOmegaPushdownAutomaton h0).behavior (V := V) = 𝒞.behavior (V := V) := by
  have hpow : ∀ m : ℕ, ∀ π₁ π₂ : List Unit,
      infMatPow.{u} 𝒞.trans.toPushdownMatrix.toFun m π₁ π₂ =
        infMatPow.{u} 𝒞.trans.toBlock m π₁.length π₂.length := by
    intro m
    induction m with
    | zero =>
      intro π₁ π₂
      simp only [infMatPow_zero]
      by_cases h : π₁ = π₂
      · subst h; simp
      · have hne : π₁.length ≠ π₂.length := fun hl ↦ h (listUnitEquivNat.injective hl)
        rw [infMatOne_of_ne h, infMatOne_of_ne hne]
    | succ m ih =>
      intro π₁ π₂
      rw [infMatPow_succ, infMatPow_succ]
      simp_rw [ih]
      rw [← csum_equiv.{u} listUnitEquivNat]
      refine csum_congr (fun π ↦ ?_)
      rw [RocMatrix.toPushdownMatrix_toFun]
      rfl
  have hstar : infMatStar.{u} 𝒞.trans.toPushdownMatrix.toFun [()] [] =
      infMatStar.{u} 𝒞.trans.toBlock 1 0 := by
    rw [infMatStar_eq_csum, infMatStar_eq_csum]
    refine csum_congr (fun m ↦ ?_)
    simpa using hpow m [()] []
  have homega : pushdownOmegaK.{u} (V := V) 𝒞.trans.toPushdownMatrix 𝒞.repeatedCount [()] =
      rocOmegaK.{u} (V := V) 𝒞.trans 𝒞.repeatedCount 1 := by
    apply ColVec.ext; funext j
    change (pushdownOmegaK.{u} (V := V) 𝒞.trans.toPushdownMatrix 𝒞.repeatedCount [()]) j =
      (rocOmegaK.{u} (V := V) 𝒞.trans 𝒞.repeatedCount 1) j
    rw [pushdownOmegaK_apply.{u}, rocOmegaK_apply.{u}]
    let e : (ℕ → List Unit) ≃ (ℕ → ℕ) :=
      Equiv.arrowCongr (Equiv.refl ℕ) listUnitEquivNat
    rw [← csum_equiv.{u} e]
    refine csum_congr (fun c ↦ csum_congr (fun q ↦ ?_))
    congr 1
    funext t
    have hlen : (seqCons [()] c t).length = seqCons 1 (e c) t := by
      cases t with
      | zero => simp [seqCons_zero]
      | succ t' => simp [seqCons_succ, e, listUnitEquivNat]
    rw [RocMatrix.toPushdownMatrix_toFun, hlen]
    rfl
  unfold OmegaPushdownAutomaton.behavior OmegaRocAutomaton.behavior
  change (rowMulMatCol 𝒞.initVec (infMatStar.{u} 𝒞.trans.toPushdownMatrix.toFun [()] []) 𝒞.finalVec,
      rowMulColVec 𝒞.initVec (pushdownOmegaK.{u} (V := V) 𝒞.trans.toPushdownMatrix
        𝒞.repeatedCount [()])) = _
  rw [hstar, homega]

/-! ### Algebraic systems `\eqref{sys:1}`–`\eqref{sys:6}` and Theorems 3.1–3.5 -/

section AlgebraicSystems

variable {S : Type w} {V : Type v}
  [Semiring S] [AddCommMonoid V] [Module S V]
  [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
  [CompleteSemiringSemimodulePair.{u} S V]
  {n : ℕ}

/-- Solution predicate for the algebraic system `\eqref{sys:1}` (`main.tex:740-743`) over the
quemiring `S^{n × n} × V^n`: `y = M_{p, p^2} y y + M_{p, p} y + M_{p, ε}`. -/
def IsSolSys1 (M : RocMatrix S n) (y : Quemiring (Matrix (Fin n) (Fin n) S) (ColVec n V)) : Prop :=
  y = Quemiring.ofScalar M.pushA * y * y + Quemiring.ofScalar M.keepC * y +
    Quemiring.ofScalar M.popB

/-- Solution predicate for the algebraic system `\eqref{sys:2}` (`main.tex:748-751`) over
`S^{n × n}`: `x = M_{p, p^2} x x + M_{p, p} x + M_{p, ε}`. -/
def IsSolSys2 (M : RocMatrix S n) (A : Matrix (Fin n) (Fin n) S) : Prop :=
  A = M.pushA * A * A + M.keepC * A + M.popB

/-- Solution predicate for the linear system `\eqref{sys:3}` (`main.tex:754-757`) over `V^n`:
`z = M_{p, p^2} z + M_{p, p^2} A z + M_{p, p} z`. -/
def IsSolSys3 (M : RocMatrix S n) (A : Matrix (Fin n) (Fin n) S) (U : ColVec n V) : Prop :=
  U = M.pushA • U + (M.pushA * A) • U + M.keepC • U

omit [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
  [CompleteSemiringSemimodulePair.{u} S V] in
/-- **Theorem 5.6.1 of Ésik–Kuich [MAT]** (`main.tex:744-757`): `(A, U)` is a solution of
`\eqref{sys:1}` over the quemiring `S^{n × n} × V^n` iff `A` solves `\eqref{sys:2}` and `U`
solves `\eqref{sys:3}`. -/
theorem isSolSys1_iff (M : RocMatrix S n) (A : Matrix (Fin n) (Fin n) S) (U : ColVec n V) :
    IsSolSys1 M (⟨A, U⟩ : Quemiring (Matrix (Fin n) (Fin n) S) (ColVec n V)) ↔
      IsSolSys2 M A ∧ IsSolSys3 M A U := by
  unfold IsSolSys1 IsSolSys2 IsSolSys3
  rw [Quemiring.ext_iff]
  simp [Quemiring.mul_fst, Quemiring.mul_snd, Quemiring.add_fst, Quemiring.add_snd]

/-- **Theorem 3.1 (first sentence)** (`\label{thm:3.1}`, `main.tex:759-763`): for any complete
semiring `S` and roc-matrix `M`, `(M^*)_{p, ε}` is a solution of `\eqref{sys:2}`. -/
theorem thm_3_1_sol (M : RocMatrix S n) :
    IsSolSys2 M (infMatStar.{u} M.toBlock 1 0) := by
  unfold IsSolSys2
  calc
    infMatStar.{u} M.toBlock 1 0 = infMatPlus.{u} M.toBlock 1 0 :=
      rocMatrix_star_succ_eq_plus M 0
    _ = infMatMul.{u} M.toBlock (infMatStar.{u} M.toBlock) 1 0 :=
      (infMatMul_star_eq_plus.{u} M.toBlock 1 0).symm
    _ = csum.{u} (fun j : ℕ ↦ M.toBlock 1 j * infMatStar.{u} M.toBlock j 0) :=
      infMatMul_apply.{u} M.toBlock (infMatStar.{u} M.toBlock) 1 0
    _ = (∑ j ∈ Finset.range 3, M.toBlock 1 j * infMatStar.{u} M.toBlock j 0) +
          csum.{u} (fun j : ℕ ↦ M.toBlock 1 (3 + j) * infMatStar.{u} M.toBlock (3 + j) 0) :=
      csum_nat_split _ 3
    _ = M.pushA * infMatStar.{u} M.toBlock 1 0 * infMatStar.{u} M.toBlock 1 0 +
          M.keepC * infMatStar.{u} M.toBlock 1 0 + M.popB := by
      have htail : csum.{u} (fun j : ℕ ↦
          M.toBlock 1 (3 + j) * infMatStar.{u} M.toBlock (3 + j) 0) = 0 := by
        calc
          csum.{u} (fun j : ℕ ↦ _) = csum.{u} (fun _ : ℕ ↦ (0 : Matrix (Fin n) (Fin n) S)) := by
            refine csum_congr (fun j ↦ ?_)
            rw [M.toBlock_eq_zero_of_gt (by omega), zero_mul]
          _ = 0 := csum_zero
      rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      rw [M.toBlock_one_zero, M.toBlock_one_one, M.toBlock_one_two,
        rocMatrix_star_zero_zero, mul_one, thm_2_1 M 1, mul_assoc]
      rw [add_comm (M.popB + M.keepC * infMatStar.{u} M.toBlock 1 0),
        add_comm M.popB (M.keepC * infMatStar.{u} M.toBlock 1 0), add_assoc]

end AlgebraicSystems

section AlgebraicSystemsContinuous

/-- **Theorem 3.1 (second sentence)** (`\label{thm:3.1}`, `main.tex:764-766`): if `S` is a
continuous semiring, then `(M^*)_{p, ε}` is the least solution of `\eqref{sys:2}` with respect
to the natural order `NatLE`. -/
theorem thm_3_1_least {n : ℕ} {S : Type w} [Semiring S] [ContinuousSemiring.{u} S]
    (M : RocMatrix S n) {X : Matrix (Fin n) (Fin n) S} (hX : IsSolSys2 M X) :
    NatLE (infMatStar.{u} M.toBlock 1 0) X := by
  have hstep : ∀ i : ℕ,
      X ^ i = infMatOne (A := Matrix (Fin n) (Fin n) S) i 0 +
        csum.{u} (fun j : ℕ ↦ M.toBlock i j * X ^ j) := by
    intro i
    cases i with
    | zero =>
      rw [pow_zero, infMatOne_self]
      have h0 : csum.{u} (fun j : ℕ ↦ M.toBlock 0 j * X ^ j) = 0 := by
        calc
          csum.{u} (fun j : ℕ ↦ _) = csum.{u} (fun _ : ℕ ↦ (0 : Matrix (Fin n) (Fin n) S)) :=
            csum_congr (fun j ↦ by simp)
          _ = 0 := csum_zero
      rw [h0, add_zero]
    | succ r =>
      rw [infMatOne_of_ne (Nat.succ_ne_zero r), zero_add]
      have hsplit := csum_nat_split (fun j : ℕ ↦ M.toBlock (r + 1) j * X ^ j) (r + 3)
      have htail : csum.{u} (fun j : ℕ ↦ M.toBlock (r + 1) (r + 3 + j) * X ^ (r + 3 + j)) = 0 := by
        calc
          csum.{u} (fun j : ℕ ↦ _) = csum.{u} (fun _ : ℕ ↦ (0 : Matrix (Fin n) (Fin n) S)) := by
            refine csum_congr (fun j ↦ ?_)
            rw [M.toBlock_eq_zero_of_gt (by omega), zero_mul]
          _ = 0 := csum_zero
      have hpre : ∑ j ∈ Finset.range r, M.toBlock (r + 1) j * X ^ j = 0 := by
        refine Finset.sum_eq_zero (fun j hj ↦ ?_)
        have hjlt : j < r := Finset.mem_range.mp hj
        rw [M.toBlock_eq_zero_of_lt (by omega), zero_mul]
      rw [hsplit, htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, hpre, zero_add]
      rw [M.toBlock_pop r, M.toBlock_keep r, M.toBlock_push r]
      have hp1 : X ^ (r + 1) = X * X ^ r := pow_succ' X r
      have hp2 : X ^ (r + 2) = X * (X * X ^ r) := by rw [pow_succ', pow_succ']
      rw [hp2, hp1]
      unfold IsSolSys2 at hX
      calc
        X * X ^ r = (M.pushA * X * X + M.keepC * X + M.popB) * X ^ r := by rw [← hX]
        _ = M.popB * X ^ r + M.keepC * (X * X ^ r) + M.pushA * (X * (X * X ^ r)) := by
          simp only [add_mul, mul_assoc]
          rw [add_comm (M.pushA * (X * (X * X ^ r)) + M.keepC * (X * X ^ r)),
            add_comm (M.pushA * (X * (X * X ^ r))), add_assoc]
  have hind : ∀ N : ℕ, ∀ i : ℕ,
      X ^ i = (∑ m ∈ Finset.range N, infMatPow.{u} M.toBlock m i 0) +
        csum.{u} (fun j : ℕ ↦ infMatPow.{u} M.toBlock N i j * X ^ j) := by
    intro N
    induction N with
    | zero =>
      intro i
      rw [Finset.sum_range_zero, zero_add]
      have h0 : (fun j : ℕ ↦ infMatPow.{u} M.toBlock 0 i j * X ^ j) =
          (fun j : ℕ ↦ if j = i then X ^ i else 0) := by
        funext j
        rw [infMatPow_zero]
        by_cases hji : j = i
        · subst hji; simp
        · rw [infMatOne_of_ne (Ne.symm hji), zero_mul]; simp [hji]
      rw [h0, csum_ite_eq]
    | succ N ih =>
      intro i
      rw [hstep i]
      have hsub : csum.{u} (fun j : ℕ ↦ M.toBlock i j * X ^ j) =
          csum.{u} (fun j : ℕ ↦ M.toBlock i j *
            ((∑ m ∈ Finset.range N, infMatPow.{u} M.toBlock m j 0) +
              csum.{u} (fun k : ℕ ↦ infMatPow.{u} M.toBlock N j k * X ^ k))) :=
        csum_congr (fun j ↦ congrArg (M.toBlock i j * ·) (ih j))
      rw [hsub]
      simp_rw [mul_add]
      rw [csum_add]
      have hterm1 : csum.{u} (fun j : ℕ ↦ M.toBlock i j *
          ∑ m ∈ Finset.range N, infMatPow.{u} M.toBlock m j 0) =
          ∑ m ∈ Finset.range N, infMatPow.{u} M.toBlock (m + 1) i 0 := by
        simp_rw [Finset.mul_sum, ← csum_finset.{u}]
        rw [csum_comm]
        refine csum_congr (fun m ↦ (infMatPow_succ.{u} M.toBlock m.1 i 0).symm)
      have hterm2 : csum.{u} (fun j : ℕ ↦ M.toBlock i j *
          csum.{u} (fun k : ℕ ↦ infMatPow.{u} M.toBlock N j k * X ^ k)) =
          csum.{u} (fun k : ℕ ↦ infMatPow.{u} M.toBlock (N + 1) i k * X ^ k) := by
        simp_rw [mul_csum, ← mul_assoc]
        rw [csum_comm]
        refine csum_congr (fun k ↦ ?_)
        rw [← csum_mul, infMatPow_succ.{u}]
      rw [hterm1, hterm2, ← add_assoc, ← infMatPow_zero.{u} M.toBlock i 0, Finset.sum_range_succ']
      rw [add_comm (∑ m ∈ Finset.range N, infMatPow.{u} M.toBlock (m + 1) i 0)]
  rw [infMatStar_eq_csum]
  apply csum_natLE_of_finset
  intro F
  let N := F.sup id + 1
  have hsub : F ⊆ Finset.range N := by
    intro m hm
    rw [Finset.mem_range]
    have hle : m ≤ F.sup id := Finset.le_sup (f := id) hm
    omega
  have hle1 : NatLE (∑ m ∈ F, infMatPow.{u} M.toBlock m 1 0)
      (∑ m ∈ Finset.range N, infMatPow.{u} M.toBlock m 1 0) := by
    rw [natLE_iff]
    refine ⟨∑ m ∈ Finset.range N \ F, infMatPow.{u} M.toBlock m 1 0, ?_⟩
    rw [add_comm]
    exact Finset.sum_sdiff hsub
  have hle2 : NatLE (∑ m ∈ Finset.range N, infMatPow.{u} M.toBlock m 1 0) X := by
    rw [natLE_iff]
    refine ⟨csum.{u} (fun j : ℕ ↦ infMatPow.{u} M.toBlock N 1 j * X ^ j), ?_⟩
    simpa [pow_one] using (hind N 1).symm
  exact natLE_trans hle1 hle2

end AlgebraicSystemsContinuous

section AlgebraicSystemsPair

variable {S : Type w} {V : Type v}
  [Semiring S] [AddCommMonoid V] [Module S V]
  [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
  [CompleteSemiringSemimodulePair.{u} S V]
  {n : ℕ}

/-- **Theorem 3.2** (`\label{thm:3.2}`, `main.tex:781-800`): for any complete semiring-semimodule
pair `(S, V)`, roc-matrix `M`, and `k ≤ n`, `((M^*)_{p, ε}, (M^{ω, k})_p)` is a solution of
`\eqref{sys:1}`. -/
theorem thm_3_2 (M : RocMatrix S n) (k : ℕ) :
    IsSolSys1 M (⟨infMatStar.{u} M.toBlock 1 0, rocOmegaK.{u} (V := V) M k 1⟩ :
      Quemiring (Matrix (Fin n) (Fin n) S) (ColVec n V)) := by
  rw [isSolSys1_iff]
  refine ⟨thm_3_1_sol M, ?_⟩
  unfold IsSolSys3
  have h := thm_2_7 (V := V) M k
  simpa [add_smul] using h

/-- Solution predicate for the algebraic system `\eqref{sys:4}` (`main.tex:811-813`) associated
to an `S'`-`ω`-roc automaton `𝒞 = (n, I, M, P, k)`:
`y_0 = I y P` and `y = M_{p, p^2} y y + M_{p, p} y + M_{p, ε}`. -/
def IsSolSys4 {S' : Set S} (𝒞 : OmegaRocAutomaton S S' n)
    (y₀ : S × V) (y : Quemiring (Matrix (Fin n) (Fin n) S) (ColVec n V)) : Prop :=
  y₀ = quemiringRowCol 𝒞.initVec y 𝒞.finalVec ∧ IsSolSys1 𝒞.trans y

/-- **Theorem 3.3** (`\label{thm:3.3}`, `main.tex:807-825`): for any complete semiring-semimodule
pair `(S, V)` and `S'`-`ω`-roc automaton `𝒞 = (n, I, M, P, k)`,
`(‖𝒞‖, ((M^*)_{p, ε}, (M^{ω, k})_p))` is a solution of `\eqref{sys:4}`. -/
theorem thm_3_3 {S' : Set S} (𝒞 : OmegaRocAutomaton S S' n) :
    IsSolSys4 𝒞 (𝒞.behavior (V := V))
      ⟨infMatStar.{u} 𝒞.trans.toBlock 1 0, rocOmegaK.{u} (V := V) 𝒞.trans 𝒞.repeatedCount 1⟩ :=
  ⟨rfl, thm_3_2 (V := V) 𝒞.trans 𝒞.repeatedCount⟩

end AlgebraicSystemsPair

section PowerSeriesSystems

variable {S : Type w} {α : Type u}
  [Semiring S] [CompleteSemiring.{u} S] [CompleteStarOmegaSemiring.{u} S]
  {n : ℕ}

/-- Solution predicate for the mixed algebraic system `\eqref{sys:5}` (`main.tex:838-843`) over
`((S ≪ α^* ≫)^{n × n}, (S ≪ α^ω ≫)^n)` associated to a `ShortSeries S α`-`ω`-roc automaton `𝒞`. -/
def IsSolSys5 (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) (ShortSeries S α) n)
    (x₀ : FormalPowerSeries S α)
    (x : Matrix (Fin n) (Fin n) (FormalPowerSeries S α))
    (z₀ : OmegaPowerSeries S α)
    (z : ColVec n (OmegaPowerSeries S α)) : Prop :=
  x₀ = rowMulMatCol 𝒞.initVec x 𝒞.finalVec ∧
  IsSolSys2 𝒞.trans x ∧
  z₀ = rowMulColVec 𝒞.initVec z ∧
  IsSolSys3 𝒞.trans x z

/-- **Theorem 3.4** (`\label{thm:3.4}`, `main.tex:853-860`): for a complete star-omega semiring `S`
and an `S ⟨α ∪ {ε}⟩`-`ω`-roc automaton `𝒞 = (n, I, M, P, k)`,
`(I (M^*)_{p, ε} P, (M^*)_{p, ε}, I (M^{ω, k})_p, (M^{ω, k})_p)` solves `\eqref{sys:5}`. -/
theorem thm_3_4 (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) (ShortSeries S α) n) :
    IsSolSys5 𝒞
      (rowMulMatCol 𝒞.initVec (infMatStar.{u} 𝒞.trans.toBlock 1 0) 𝒞.finalVec)
      (infMatStar.{u} 𝒞.trans.toBlock 1 0)
      (rowMulColVec 𝒞.initVec
        (rocOmegaK.{u} (V := OmegaPowerSeries S α) 𝒞.trans 𝒞.repeatedCount 1))
      (rocOmegaK.{u} (V := OmegaPowerSeries S α) 𝒞.trans 𝒞.repeatedCount 1) := by
  have h33 := thm_3_3 (V := OmegaPowerSeries S α) 𝒞
  have h1 := (isSolSys1_iff 𝒞.trans _ _).mp h33.2
  exact ⟨rfl, h1.1, rfl, h1.2⟩

/-- Solution predicate for the component-wise mixed algebraic system `\eqref{sys:6}`
(`main.tex:889-904`) over `(S ≪ α^* ≫, S ≪ α^ω ≫)` with variables `x_0`, `[i, p, j]`, `z_0`,
`[i, p]`. -/
def IsSolSys6 (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) (ShortSeries S α) n)
    (σ₀ : FormalPowerSeries S α)
    (σ : Fin n → Fin n → FormalPowerSeries S α)
    (τ₀ : OmegaPowerSeries S α)
    (τ : Fin n → OmegaPowerSeries S α) : Prop :=
  (σ₀ = ∑ m₁ : Fin n, ∑ m₂ : Fin n, 𝒞.initVec m₁ * σ m₁ m₂ * 𝒞.finalVec m₂) ∧
  (∀ i j : Fin n,
    σ i j =
      (∑ m₁ : Fin n, ∑ m₂ : Fin n, 𝒞.trans.pushA i m₁ * σ m₁ m₂ * σ m₂ j) +
      (∑ m : Fin n, 𝒞.trans.keepC i m * σ m j) +
      𝒞.trans.popB i j) ∧
  (τ₀ = ∑ m : Fin n, 𝒞.initVec m • τ m) ∧
  (∀ i : Fin n,
    τ i =
      (∑ m : Fin n, 𝒞.trans.pushA i m • τ m) +
      (∑ m₁ : Fin n, ∑ m₂ : Fin n, (𝒞.trans.pushA i m₁ * σ m₁ m₂) • τ m₂) +
      (∑ m : Fin n, 𝒞.trans.keepC i m • τ m))

/-- Component-wise equivalence between `\eqref{sys:5}` and `\eqref{sys:6}`. -/
theorem isSolSys6_of_isSolSys5
    (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) (ShortSeries S α) n)
    {σ₀ : FormalPowerSeries S α}
    {x : Matrix (Fin n) (Fin n) (FormalPowerSeries S α)}
    {τ₀ : OmegaPowerSeries S α}
    {z : ColVec n (OmegaPowerSeries S α)}
    (h : IsSolSys5 𝒞 σ₀ x τ₀ z) :
    IsSolSys6 𝒞 σ₀ (fun i j ↦ x i j) τ₀ (fun i ↦ z i) := by
  rcases h with ⟨hσ₀, hx, hτ₀, hz⟩
  refine ⟨hσ₀, fun i j ↦ ?_, hτ₀, fun i ↦ ?_⟩
  · dsimp only
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) (FormalPowerSeries S α) ↦ M i j) hx
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_mul] at hij
    rw [hij]
    congr 2
    rw [Finset.sum_comm]
  · dsimp only
    have hi := congrArg (fun v : ColVec n (OmegaPowerSeries S α) ↦ v i) hz
    simp only [ColVec.add_apply, ColVec.smul_apply, Matrix.mul_apply] at hi
    rw [hi]
    congr 2
    have hsum : ∀ m₂ : Fin n,
        (∑ m₁ : Fin n, 𝒞.trans.pushA i m₁ * x m₁ m₂) • z m₂ =
          ∑ m₁ : Fin n, (𝒞.trans.pushA i m₁ * x m₁ m₂) • z m₂ := fun m₂ ↦ by
      rw [← csum_fintype.{u}, csum_smul, csum_fintype.{u}]
    simp_rw [hsum]
    rw [Finset.sum_comm]

/-- **Theorem 3.5** (`\label{thm:3.5}`, `main.tex:918-933`): for a complete star-omega semiring `S`
and an `S ⟨α ∪ {ε}⟩`-`ω`-roc automaton `𝒞 = (n, I, M, P, k)`,
`(σ_0, ((M^*)_{p, ε})_{ij}, τ_0, (M^{ω, k})_p)` is a solution of `\eqref{sys:6}` with
`‖𝒞‖ = (σ_0, τ_0)`. -/
theorem thm_3_5 (𝒞 : OmegaRocAutomaton (FormalPowerSeries S α) (ShortSeries S α) n) :
    let σ₀ := (𝒞.behavior (V := OmegaPowerSeries S α)).1
    let τ₀ := (𝒞.behavior (V := OmegaPowerSeries S α)).2
    IsSolSys6 𝒞 σ₀
      (fun i j ↦ infMatStar.{u} 𝒞.trans.toBlock 1 0 i j)
      τ₀
      (fun i ↦ (rocOmegaK.{u} (V := OmegaPowerSeries S α) 𝒞.trans 𝒞.repeatedCount 1) i) ∧
      𝒞.behavior (V := OmegaPowerSeries S α) = (σ₀, τ₀) :=
  ⟨isSolSys6_of_isSolSys5 𝒞 (thm_3_4 𝒞), rfl⟩

end PowerSeriesSystems

end Papers.arxiv_1701_08703
