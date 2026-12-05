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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Small.Basic

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Complete Semirings, Semiring-Semimodule Pairs, Matrix Lifting, and Quemirings

This module formalizes Section 2 (Preliminaries) and the quemiring algebraic framework of Section 3
from Manfred Droste and Werner Kuich, *Weighted omega-Restricted One Counter Automata*
(`arXiv:1701.08703`, LMCS 14(1:21), 2018), based on Conway (1971), Eilenberg (1974), Kuich (1997),
and Ésik–Kuich (2004, 2007, 2017).

## Main definitions

- `CompleteAddCommMonoid`: commutative monoid with arbitrary-indexed sums satisfying finite
  extension and partition associativity.
- `CompleteSemiring`: complete monoid semiring with infinite left/right distributivity and the
  canonical Kleene star `kstar a = ∑_{j ≥ 0} a^j`.
- `ContinuousSemiring`: complete semiring whose natural preorder `a ≤ b ↔ ∃ c, a + c = b` is a
  partial order in which infinite sums are suprema of finite subsums.
- `CompleteSemiringSemimodulePair`: semiring-semimodule pair `(S, V)` with infinite distributivity
  and an infinite product `infProd : (ℕ → S) → V` satisfying grouping (for unbounded monotone
  index sequences `0 = n 0 ≤ n 1 ≤ ...`), shift, and infinite distributivity.
- `CompleteStarOmegaSemiring`: complete star-omega semiring `(S, S)`.
- `ColVec`: column vectors `V^n` as a left `Matrix (Fin n) (Fin n) S`-semimodule, realizing the
  matrix lifting `(S^{n × n}, V^n)`.
- `Quemiring`: quemiring `S × V` determined by a semiring-semimodule pair `(S, V)`.

## Main results

- `omega_zero`: `0^ω = 0` in every complete semiring-semimodule pair.
- `instCompleteSemiringSemimodulePairMatrix`: lifting a complete semiring-semimodule pair `(S, V)`
  to `(Matrix (Fin n) (Fin n) S, ColVec n V)` (Ésik–Kuich).
- `instContinuousSemiringMatrix`: lifting continuity from `S` to `Matrix (Fin n) (Fin n) S`.
-/

public section

namespace Papers.arxiv_1701_08703

universe u v w z

/-! ### Complete commutative monoids -/

/-- A complete (additive commutative) monoid equipped with arbitrary `Type u`-indexed sums
satisfying finite extension and partition associativity (Section 2, `main.tex:207-223`). -/
class CompleteAddCommMonoid (M : Type w) [AddCommMonoid M] where
  /-- Arbitrary `Type u`-indexed summation operation. -/
  infSum : {ι : Type u} → (ι → M) → M
  /-- The empty sum equals `0`. -/
  infSum_empty : ∀ f : PEmpty.{u + 1} → M, infSum f = 0
  /-- A singleton sum equals the single summand. -/
  infSum_punit : ∀ f : PUnit.{u + 1} → M, infSum f = f PUnit.unit
  /-- A two-element sum equals the binary sum. -/
  infSum_bool : ∀ f : ULift.{u} Bool → M, infSum f = f ⟨false⟩ + f ⟨true⟩
  /-- Partition associativity and reindexing invariance for arbitrary partitions. -/
  infSum_sigma_equiv :
    ∀ {J : Type u} {I : J → Type u} {κ : Type u} (e : (Σ j, I j) ≃ κ) (f : κ → M),
      infSum (fun j ↦ infSum (fun i ↦ f (e ⟨j, i⟩))) = infSum f

section CompleteAddCommMonoid

variable {M : Type w} [AddCommMonoid M] [CompleteAddCommMonoid.{u} M]

/-- Reindexing invariance of `infSum` along an equivalence `ι ≃ κ`. -/
theorem infSum_equiv {ι κ : Type u} (e : ι ≃ κ) (f : κ → M) :
    CompleteAddCommMonoid.infSum (fun i ↦ f (e i)) = CompleteAddCommMonoid.infSum f := by
  let e' : (Σ _ : ι, PUnit.{u + 1}) ≃ κ := (Equiv.sigmaPUnit ι).trans e
  have h := CompleteAddCommMonoid.infSum_sigma_equiv e' f
  simpa [e', CompleteAddCommMonoid.infSum_punit] using h

/-- Arbitrary summation over any `Small.{u}` index type `ι`. -/
noncomputable def csum {ι : Type v} [Small.{u} ι] (f : ι → M) : M :=
  CompleteAddCommMonoid.infSum (fun x : Shrink.{u} ι ↦ f ((equivShrink ι).symm x))

/-- `csum` agrees with `CompleteAddCommMonoid.infSum` when `ι : Type u`. -/
theorem csum_eq_infSum {ι : Type u} (f : ι → M) :
    csum.{u} f = CompleteAddCommMonoid.infSum f := by
  simpa [csum] using infSum_equiv (equivShrink.{u} ι).symm f

/-- Characterization of `csum` via `Shrink`. -/
theorem csum_eq_infSum_shrink {ι : Type v} [Small.{u} ι] (f : ι → M) :
    csum.{u} f =
      CompleteAddCommMonoid.infSum (fun x : Shrink.{u} ι ↦ f ((equivShrink ι).symm x)) := by
  rfl

/-- Congruence for `csum`. -/
theorem csum_congr {ι : Type v} [Small.{u} ι] {f g : ι → M} (h : ∀ i, f i = g i) :
    csum.{u} f = csum.{u} g := by
  simp only [csum, h]

/-- Reindexing invariance of `csum` along an equivalence between `Small.{u}` types. -/
theorem csum_equiv {ι : Type v} {κ : Type z} [Small.{u} ι] [Small.{u} κ]
    (e : ι ≃ κ) (f : κ → M) :
    csum.{u} (fun i ↦ f (e i)) = csum.{u} f := by
  unfold csum
  let e' : Shrink.{u} ι ≃ Shrink.{u} κ := (equivShrink ι).symm.trans (e.trans (equivShrink κ))
  have h := infSum_equiv e' (fun y ↦ f ((equivShrink κ).symm y))
  simpa [e'] using h

/-- Empty sum vanishes. -/
@[simp]
theorem csum_of_isEmpty {ι : Type v} [Small.{u} ι] [IsEmpty ι] (f : ι → M) :
    csum.{u} f = 0 := by
  rw [← csum_equiv (Equiv.equivOfIsEmpty PEmpty.{u + 1} ι) f, csum_eq_infSum]
  exact CompleteAddCommMonoid.infSum_empty _

/-- Singleton sum equals the value at `default`. -/
theorem csum_unique {ι : Type v} [Small.{u} ι] [Unique ι] (f : ι → M) :
    csum.{u} f = f default := by
  let e : PUnit.{u + 1} ≃ ι :=
    { toFun := fun _ ↦ default
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  rw [← csum_equiv e f, csum_eq_infSum, CompleteAddCommMonoid.infSum_punit]
  rfl

/-- Sum over `Bool`. -/
theorem csum_bool (f : Bool → M) : csum.{u} f = f false + f true := by
  rw [← csum_equiv Equiv.ulift f, csum_eq_infSum]
  exact CompleteAddCommMonoid.infSum_bool _

/-- Partition associativity for `csum`. -/
theorem csum_sigma {J : Type v} {I : J → Type z} [Small.{u} J] [∀ j, Small.{u} (I j)]
    (f : (Σ j, I j) → M) :
    csum.{u} (fun j ↦ csum.{u} (fun i ↦ f ⟨j, i⟩)) = csum.{u} f := by
  let eJ := equivShrink.{u} J
  let eI : (j : Shrink.{u} J) → Shrink.{u} (I (eJ.symm j)) ≃ I (eJ.symm j) :=
    fun j ↦ (equivShrink.{u} (I (eJ.symm j))).symm
  let eSig : (Σ j : Shrink.{u} J, Shrink.{u} (I (eJ.symm j))) ≃ Shrink.{u} (Σ j, I j) :=
    (Equiv.sigmaCongr eJ.symm eI).trans (equivShrink.{u} (Σ j, I j))
  have h := CompleteAddCommMonoid.infSum_sigma_equiv eSig
    (fun x ↦ f ((equivShrink.{u} (Σ j, I j)).symm x))
  have hsimp : ∀ (j : Shrink.{u} J) (i : Shrink.{u} (I (eJ.symm j))),
      ((equivShrink.{u} (Σ j, I j)).symm (eSig ⟨j, i⟩)) = ⟨eJ.symm j, eI j i⟩ := by
    intro j i
    simp [eSig, Equiv.sigmaCongr]
  simp_rw [hsimp] at h
  exact h

/-- Partition associativity with an explicit equivalence `(Σ j, I j) ≃ κ`. -/
theorem csum_sigma_equiv {J : Type v} {I : J → Type z} {κ : Type*}
    [Small.{u} J] [∀ j, Small.{u} (I j)] [Small.{u} κ]
    (e : (Σ j, I j) ≃ κ) (f : κ → M) :
    csum.{u} (fun j ↦ csum.{u} (fun i ↦ f (e ⟨j, i⟩))) = csum.{u} f := by
  rw [csum_sigma (fun p : Σ j, I j ↦ f (e p)), csum_equiv e]

/-- Sum over a sum type `ι ⊕ κ` splits into the binary sum. -/
theorem csum_sum {ι : Type v} {κ : Type z} [Small.{u} ι] [Small.{u} κ]
    (f : ι ⊕ κ → M) :
    csum.{u} f = csum.{u} (fun i ↦ f (.inl i)) + csum.{u} (fun k ↦ f (.inr k)) := by
  let I : Bool → Type (max v z) := fun b ↦
    match b with
    | false => ULift.{z} ι
    | true => ULift.{v} κ
  have : ∀ b, Small.{u} (I b) := fun b ↦ by
    cases b with
    | false => change Small.{u} (ULift.{z} ι); infer_instance
    | true => change Small.{u} (ULift.{v} κ); infer_instance
  let e : (Σ b : Bool, I b) ≃ ι ⊕ κ :=
    { toFun := fun
        | ⟨false, ⟨i⟩⟩ => .inl i
        | ⟨true, ⟨k⟩⟩ => .inr k
      invFun := fun
        | .inl i => ⟨false, ⟨i⟩⟩
        | .inr k => ⟨true, ⟨k⟩⟩
      left_inv := fun
        | ⟨false, ⟨_⟩⟩ => rfl
        | ⟨true, ⟨_⟩⟩ => rfl
      right_inv := fun
        | .inl _ => rfl
        | .inr _ => rfl }
  rw [← csum_sigma_equiv e f, csum_bool]
  congr 1
  · exact csum_equiv Equiv.ulift (fun i ↦ f (.inl i))
  · exact csum_equiv Equiv.ulift (fun k ↦ f (.inr k))

/-- Sum over a product `ι × κ` equals the iterated sum. -/
theorem csum_prod {ι : Type v} {κ : Type z} [Small.{u} ι] [Small.{u} κ]
    (f : ι × κ → M) :
    csum.{u} f = csum.{u} (fun i ↦ csum.{u} (fun k ↦ f (i, k))) :=
  (csum_sigma_equiv (Equiv.sigmaEquivProd ι κ) f).symm

/-- Fubini swap for double sums. -/
theorem csum_comm {ι : Type v} {κ : Type z} [Small.{u} ι] [Small.{u} κ]
    (f : ι → κ → M) :
    csum.{u} (fun i ↦ csum.{u} (fun k ↦ f i k)) =
      csum.{u} (fun k ↦ csum.{u} (fun i ↦ f i k)) := by
  rw [← csum_prod (fun p : ι × κ ↦ f p.1 p.2), ← csum_equiv (Equiv.prodComm κ ι), csum_prod]
  rfl

/-- Sum of the constant zero family is `0`. -/
@[simp]
theorem csum_zero {ι : Type v} [Small.{u} ι] :
    csum.{u} (fun _ : ι ↦ (0 : M)) = 0 := by
  let I : ι → Type 0 := fun _ ↦ Empty
  have h := csum_sigma (M := M) (J := ι) (I := I) (fun _ ↦ (0 : M))
  have hL : csum.{u} (fun j : ι ↦ csum.{u} (fun _ : I j ↦ (0 : M))) =
      csum.{u} (fun _ : ι ↦ (0 : M)) := by
    refine csum_congr (fun _ ↦ ?_)
    exact csum_of_isEmpty (M := M) (ι := Empty) (fun _ ↦ 0)
  have : IsEmpty (Σ j : ι, I j) := ⟨fun ⟨_, e⟩ ↦ e.elim⟩
  rw [← hL, h, csum_of_isEmpty]

/-- Splitting a sum by a predicate `p`. -/
theorem csum_split {ι : Type v} [Small.{u} ι] (p : ι → Prop) (f : ι → M) :
    csum.{u} f = csum.{u} (fun x : {i // p i} ↦ f x.1) +
      csum.{u} (fun x : {i // ¬ p i} ↦ f x.1) := by
  classical
  rw [← csum_equiv (Equiv.sumCompl p) f, csum_sum]
  rfl

/-- Restricting a sum to a predicate containing the support of `f`. -/
theorem csum_subtype_eq_of_support {ι : Type v} [Small.{u} ι] (p : ι → Prop)
    (f : ι → M) (hf : ∀ i, ¬ p i → f i = 0) :
    csum.{u} (fun x : {i // p i} ↦ f x.1) = csum.{u} f := by
  rw [csum_split p f]
  have h0 : csum.{u} (fun x : {i // ¬ p i} ↦ f x.1) = 0 := by
    calc
      csum.{u} (fun x : {i // ¬ p i} ↦ f x.1) = csum.{u} (fun _ : {i // ¬ p i} ↦ (0 : M)) :=
        csum_congr (fun x ↦ hf x.1 x.2)
      _ = 0 := csum_zero
  rw [h0, add_zero]

/-- Sum of an indicator `if i = a then x else 0` equals `x`. -/
theorem csum_ite_eq {ι : Type v} [Small.{u} ι] [DecidableEq ι] (a : ι) (x : M) :
    csum.{u} (fun i : ι ↦ if i = a then x else 0) = x := by
  rw [← csum_subtype_eq_of_support (fun i ↦ i = a)]
  · let _ : Unique {i // i = a} := ⟨⟨⟨a, rfl⟩⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
    rw [csum_unique]
    simp
  · intro i hi
    simp [hi]

/-- Sum of an indicator `if a = i then x else 0` equals `x`. -/
theorem csum_ite_eq' {ι : Type v} [Small.{u} ι] [DecidableEq ι] (a : ι) (x : M) :
    csum.{u} (fun i : ι ↦ if a = i then x else 0) = x := by
  have h : (fun i : ι ↦ if a = i then x else 0) = (fun i : ι ↦ if i = a then x else 0) := by
    funext i
    by_cases hi : i = a
    · subst hi; simp
    · have hne : a ≠ i := Ne.symm hi
      simp [hi, hne]
  rw [h, csum_ite_eq]

/-- Pointwise addition distributes over `csum`. -/
theorem csum_add {ι : Type v} [Small.{u} ι] (f g : ι → M) :
    csum.{u} (fun i ↦ f i + g i) = csum.{u} f + csum.{u} g := by
  let h : ι → Bool → M := fun i b ↦ match b with | false => f i | true => g i
  have h1 : csum.{u} (fun i ↦ f i + g i) = csum.{u} (fun i ↦ csum.{u} (fun b ↦ h i b)) := by
    refine csum_congr (fun i ↦ ?_)
    rw [csum_bool]
  rw [h1, csum_comm, csum_bool]

/-- A sum over a `Finset` equals the corresponding `csum` over its subtype. -/
theorem csum_finset {ι : Type v} [Small.{u} ι] (s : Finset ι) (f : ι → M) :
    csum.{u} (fun x : s ↦ f x.1) = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact csum_of_isEmpty _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    let e : (PUnit.{1} ⊕ {x // x ∈ s}) ≃ {x // x ∈ insert a s} :=
      { toFun := fun
          | .inl _ => ⟨a, Finset.mem_insert_self a s⟩
          | .inr ⟨x, hx⟩ => ⟨x, Finset.mem_insert_of_mem hx⟩
        invFun := fun ⟨x, hx⟩ ↦
          if hxa : x = a then .inl PUnit.unit
          else .inr ⟨x, (Finset.mem_insert.mp hx).resolve_left hxa⟩
        left_inv := fun
          | .inl PUnit.unit => by simp
          | .inr ⟨x, hx⟩ => by
            have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
            simp [hne]
        right_inv := fun ⟨x, hx⟩ ↦ by
          by_cases hxa : x = a
          · subst hxa; simp
          · simp [hxa] }
    rw [← csum_equiv e, csum_sum, csum_unique]
    simpa [e] using congrArg (f a + ·) ih

/-- For a `Fintype`, `csum` agrees with the finite sum `∑ i, f i`. -/
theorem csum_fintype {ι : Type v} [Small.{u} ι] [Fintype ι] (f : ι → M) :
    csum.{u} f = ∑ i : ι, f i := by
  let e : {x // x ∈ (Finset.univ : Finset ι)} ≃ ι :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← csum_equiv e f]
  exact csum_finset Finset.univ f

/-- Separating the `0`-th term from a sum over `ℕ`. -/
theorem csum_nat_succ (f : ℕ → M) :
    csum.{u} f = f 0 + csum.{u} (fun n : ℕ ↦ f (n + 1)) := by
  let e : PUnit.{1} ⊕ ℕ ≃ ℕ :=
    { toFun := fun
        | .inl _ => 0
        | .inr n => n + 1
      invFun := fun
        | 0 => .inl PUnit.unit
        | n + 1 => .inr n
      left_inv := fun
        | .inl PUnit.unit => rfl
        | .inr _ => rfl
      right_inv := fun
        | 0 => rfl
        | _ + 1 => rfl }
  rw [← csum_equiv e f, csum_sum, csum_unique]
  rfl

/-- Sum over `Finset.range N` extracted from a `ℕ`-indexed `csum`. -/
theorem csum_nat_split (f : ℕ → M) (N : ℕ) :
    csum.{u} f = (∑ k ∈ Finset.range N, f k) + csum.{u} (fun n : ℕ ↦ f (N + n)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    rw [csum_nat_succ (fun n ↦ f (N + n))]
    simp only [Nat.add_zero]
    congr 1
    refine csum_congr (fun n ↦ ?_)
    congr 1
    omega

end CompleteAddCommMonoid

/-! ### Complete semirings and continuous semirings -/

/-- A complete semiring: a semiring with arbitrary-indexed sums satisfying left and right
infinite distributivity (Section 2, `main.tex:207-231`). -/
class CompleteSemiring (S : Type w) [Semiring S] extends CompleteAddCommMonoid.{u} S where
  /-- Left infinite distributivity `c * ∑ i, a i = ∑ i, c * a i`. -/
  mul_infSum : ∀ {ι : Type u} (c : S) (f : ι → S),
    c * CompleteAddCommMonoid.infSum f = CompleteAddCommMonoid.infSum (fun i ↦ c * f i)
  /-- Right infinite distributivity `(∑ i, a i) * c = ∑ i, a i * c`. -/
  infSum_mul : ∀ {ι : Type u} (f : ι → S) (c : S),
    CompleteAddCommMonoid.infSum f * c = CompleteAddCommMonoid.infSum (fun i ↦ f i * c)

section CompleteSemiring

variable {S : Type w} [Semiring S] [CompleteSemiring.{u} S]

/-- Left infinite distributivity for `csum`. -/
theorem mul_csum {ι : Type v} [Small.{u} ι] (c : S) (f : ι → S) :
    c * csum.{u} f = csum.{u} (fun i ↦ c * f i) :=
  CompleteSemiring.mul_infSum c _

/-- Right infinite distributivity for `csum`. -/
theorem csum_mul {ι : Type v} [Small.{u} ι] (f : ι → S) (c : S) :
    csum.{u} f * c = csum.{u} (fun i ↦ f i * c) :=
  CompleteSemiring.infSum_mul _ c

/-- Product of two `csum`s expands to a double sum. -/
theorem csum_mul_csum {ι : Type v} {κ : Type z} [Small.{u} ι] [Small.{u} κ]
    (f : ι → S) (g : κ → S) :
    csum.{u} f * csum.{u} g = csum.{u} (fun i ↦ csum.{u} (fun k ↦ f i * g k)) := by
  rw [csum_mul]
  refine csum_congr (fun i ↦ ?_)
  exact mul_csum (f i) g

/-- Kleene star `a^* = ∑_{j ≥ 0} a^j` in a complete semiring (`main.tex:229`). -/
noncomputable def kstar (a : S) : S :=
  csum.{u} (fun j : ℕ ↦ a ^ j)

/-- Expansion of Kleene star as a sum of powers. -/
theorem kstar_eq_csum (a : S) : kstar.{u} a = csum.{u} (fun j : ℕ ↦ a ^ j) := by
  rfl

/-- Unfolding identity `a^* = 1 + a * a^*`. -/
theorem kstar_eq_one_add_mul_kstar (a : S) :
    kstar.{u} a = 1 + a * kstar.{u} a := by
  conv_lhs => unfold kstar; rw [csum_nat_succ, pow_zero]
  rw [kstar, mul_csum]
  congr 1
  exact csum_congr (fun n ↦ pow_succ' a n)

/-- Unfolding identity `a^* = 1 + a^* * a`. -/
theorem kstar_eq_one_add_kstar_mul (a : S) :
    kstar.{u} a = 1 + kstar.{u} a * a := by
  conv_lhs => unfold kstar; rw [csum_nat_succ, pow_zero]
  rw [kstar, csum_mul]
  congr 1
  exact csum_congr (fun n ↦ pow_succ a n)

/-- `0^* = 1`. -/
@[simp]
theorem kstar_zero : kstar.{u} (0 : S) = 1 := by
  rw [kstar_eq_one_add_mul_kstar, zero_mul, add_zero]

end CompleteSemiring

/-- The natural preorder on an additive commutative monoid: `a ≤ b` iff `∃ c, a + c = b`. -/
def NatLE {M : Type w} [AddCommMonoid M] (a b : M) : Prop :=
  ∃ c : M, a + c = b

/-- Characterization of the natural preorder `NatLE`. -/
theorem natLE_iff {M : Type w} [AddCommMonoid M] {a b : M} :
    NatLE a b ↔ ∃ c : M, a + c = b := by
  rfl

/-- Reflexivity of `NatLE`. -/
theorem natLE_refl {M : Type w} [AddCommMonoid M] (a : M) : NatLE a a :=
  ⟨0, add_zero a⟩

/-- Transitivity of `NatLE`. -/
theorem natLE_trans {M : Type w} [AddCommMonoid M] {a b c : M}
    (hab : NatLE a b) (hbc : NatLE b c) : NatLE a c := by
  rcases hab with ⟨d₁, rfl⟩
  rcases hbc with ⟨d₂, rfl⟩
  exact ⟨d₁ + d₂, (add_assoc a d₁ d₂).symm⟩

/-- `0` is minimal in `NatLE`. -/
theorem natLE_zero {M : Type w} [AddCommMonoid M] (a : M) : NatLE (0 : M) a :=
  ⟨a, zero_add a⟩

/-- Left summand lies below a sum in `NatLE`. -/
theorem natLE_add_right {M : Type w} [AddCommMonoid M] (a b : M) : NatLE a (a + b) :=
  ⟨b, rfl⟩

/-- Right summand lies below a sum in `NatLE`. -/
theorem natLE_add_left {M : Type w} [AddCommMonoid M] (a b : M) : NatLE b (a + b) :=
  ⟨a, add_comm b a⟩

/-- A continuous semiring (Kuich 1997, Section 2; `main.tex:764-766`): a complete semiring
that is naturally ordered (`NatLE` is antisymmetric) and satisfies the supremum property
for infinite sums over finite subsums. -/
class ContinuousSemiring (S : Type w) [Semiring S] extends CompleteSemiring.{u} S where
  /-- The natural order `∃ c, a + c = b` is antisymmetric. -/
  natLE_antisymm : ∀ {a b : S}, NatLE a b → NatLE b a → a = b
  /-- Continuity: if every finite subsum is bounded by `c`, so is the infinite sum. -/
  infSum_natLE_of_finset : ∀ {ι : Type u} (f : ι → S) (c : S),
    (∀ F : Finset ι, NatLE (∑ i ∈ F, f i) c) → NatLE (CompleteAddCommMonoid.infSum f) c

/-- Continuity lifted to arbitrary `Small.{u}` index types. -/
theorem csum_natLE_of_finset {S : Type w} [Semiring S] [ContinuousSemiring.{u} S]
    {ι : Type v} [Small.{u} ι] (f : ι → S) (c : S)
    (h : ∀ F : Finset ι, NatLE (∑ i ∈ F, f i) c) :
    NatLE (csum.{u} f) c := by
  classical
  apply ContinuousSemiring.infSum_natLE_of_finset
  intro F
  let e := (equivShrink.{u} ι).symm
  have hsum : (∑ x ∈ F, f (e x)) = ∑ y ∈ F.map e.toEmbedding, f y := by
    rw [Finset.sum_map]; rfl
  rw [hsum]
  exact h (F.map e.toEmbedding)

/-! ### Complete semiring-semimodule pairs -/

/-- Ordered product `s a * s (a + 1) * ... * s (b - 1)` in a (possibly non-commutative) semiring,
equal to `1` when `b ≤ a`. -/
def listProdRange {S : Type w} [Semiring S] (s : ℕ → S) (a b : ℕ) : S :=
  ((List.range (b - a)).map (fun k ↦ s (a + k))).prod

@[simp]
theorem listProdRange_self {S : Type w} [Semiring S] (s : ℕ → S) (a : ℕ) :
    listProdRange s a a = 1 := by
  simp [listProdRange]

/-- Empty range (`b ≤ a`) yields `1`. -/
theorem listProdRange_of_le {S : Type w} [Semiring S] (s : ℕ → S) {a b : ℕ} (h : b ≤ a) :
    listProdRange s a b = 1 := by
  have hsub : b - a = 0 := Nat.sub_eq_zero_of_le h
  simp [listProdRange, hsub]

/-- Right-endpoint step for `listProdRange`. -/
theorem listProdRange_succ_right {S : Type w} [Semiring S] (s : ℕ → S) {a b : ℕ} (h : a ≤ b) :
    listProdRange s a (b + 1) = listProdRange s a b * s b := by
  unfold listProdRange
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  rw [hsub, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton]
  have hab : a + (b - a) = b := by omega
  rw [hab]

/-- Left-endpoint step for `listProdRange`. -/
theorem listProdRange_succ_left {S : Type w} [Semiring S] (s : ℕ → S) {a b : ℕ} (h : a < b) :
    listProdRange s a b = s a * listProdRange s (a + 1) b := by
  unfold listProdRange
  have hsub : b - a = (b - (a + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.prod_cons, Nat.add_zero]
  congr 1
  rw [List.map_map]
  congr 1
  refine List.map_congr_left (fun k _ ↦ ?_)
  dsimp only [Function.comp_apply]
  congr 1
  omega

/-- Concatenation of adjacent `listProdRange` intervals. -/
theorem listProdRange_mul_listProdRange {S : Type w} [Semiring S] (s : ℕ → S)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    listProdRange s a b * listProdRange s b c = listProdRange s a c := by
  induction c with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; simp
  | succ c ih =>
    by_cases hbc' : b ≤ c
    · rw [listProdRange_succ_right s hbc', listProdRange_succ_right s (le_trans hab hbc'),
        ← mul_assoc, ih hbc']
    · have hb : b = c + 1 := by omega
      subst hb
      simp

/-- Constant sequence yields a power. -/
theorem listProdRange_const {S : Type w} [Semiring S] (s : S) (a b : ℕ) :
    listProdRange (fun _ ↦ s) a b = s ^ (b - a) := by
  unfold listProdRange
  have hmap : ((List.range (b - a)).map (fun _ ↦ s)) = List.replicate (b - a) s := by
    rw [List.map_const', List.length_range]
  rw [hmap, List.prod_replicate]

/-- Congruence for `listProdRange` on `[a, b)`. -/
theorem listProdRange_congr {S : Type w} [Semiring S] {f g : ℕ → S} {a b : ℕ}
    (h : ∀ k, a ≤ k → k < b → f k = g k) :
    listProdRange f a b = listProdRange g a b := by
  unfold listProdRange
  congr 1
  refine List.map_congr_left (fun k hk ↦ ?_)
  have hk' : k < b - a := List.mem_range.mp hk
  exact h (a + k) (Nat.le_add_right a k) (by omega)

/-- Index shift for `listProdRange`. -/
theorem listProdRange_shift {S : Type w} [Semiring S] (f : ℕ → S) (a b d : ℕ) :
    listProdRange f (a + d) (b + d) = listProdRange (fun k ↦ f (k + d)) a b := by
  unfold listProdRange
  have hsub : b + d - (a + d) = b - a := by omega
  rw [hsub]
  congr 1
  refine List.map_congr_left (fun k _ ↦ ?_)
  congr 1
  omega

/-- If any factor in `[a, b)` is `0`, `listProdRange` vanishes. -/
theorem listProdRange_eq_zero_of_exists {S : Type w} [Semiring S] {f : ℕ → S} {a b : ℕ}
    (h : ∃ k, a ≤ k ∧ k < b ∧ f k = 0) :
    listProdRange f a b = 0 := by
  rcases h with ⟨k, hak, hkb, hk0⟩
  rw [← listProdRange_mul_listProdRange f hak (le_of_lt hkb),
    listProdRange_succ_left f hkb, hk0, zero_mul, mul_zero]

/-- Ordered product from `0` in a commutative semiring agrees with `Finset.prod`. -/
theorem listProdRange_zero_comm {S : Type w} [CommSemiring S] (s : ℕ → S) (n : ℕ) :
    listProdRange s 0 n = ∏ k ∈ Finset.range n, s k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [listProdRange_succ_right s (Nat.zero_le n), ih, Finset.prod_range_succ]

/-- A complete semiring-semimodule pair `(S, V)` (Ésik–Kuich 2007, `main.tex:325-360`):
`(S, V)` is a left semimodule over a complete semiring `S` with a complete monoid `V`,
infinite left/right scalar distributivity, and an infinite product operation
`infProd : (ℕ → S) → V` satisfying grouping (for unbounded monotone sequences
`0 = n 0 ≤ n 1 ≤ ...`), shift, and infinite distributivity. -/
class CompleteSemiringSemimodulePair (S : Type w) (V : Type v)
    [Semiring S] [AddCommMonoid V] [Module S V]
    [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V] where
  /-- Left infinite scalar distributivity `s • ∑ i, v i = ∑ i, s • v i`. -/
  smul_infSum : ∀ {ι : Type u} (s : S) (f : ι → V),
    s • CompleteAddCommMonoid.infSum f = CompleteAddCommMonoid.infSum (fun i ↦ s • f i)
  /-- Right infinite scalar distributivity `(∑ i, s i) • v = ∑ i, s i • v`. -/
  infSum_smul : ∀ {ι : Type u} (f : ι → S) (v : V),
    CompleteAddCommMonoid.infSum f • v = CompleteAddCommMonoid.infSum (fun i ↦ f i • v)
  /-- Infinite product mapping sequences `s : ℕ → S` to `V`. -/
  infProd : (ℕ → S) → V
  /-- Grouping axiom along any unbounded monotone partition `0 = n 0 ≤ n 1 ≤ ...`. -/
  infProd_group : ∀ (s : ℕ → S) (n : ℕ → ℕ),
    n 0 = 0 → Monotone n → (∀ m, ∃ i, m ≤ n i) →
    infProd (fun i ↦ listProdRange s (n i) (n (i + 1))) = infProd s
  /-- Shift axiom `s 0 • ∏_{i ≥ 1} s i = ∏_{i ≥ 0} s i`. -/
  infProd_shift : ∀ s : ℕ → S,
    s 0 • infProd (fun i ↦ s (i + 1)) = infProd s
  /-- Infinite distributivity of `infProd` over `infSum`. -/
  infProd_infSum : ∀ {I : ℕ → Type u} (f : (j : ℕ) → I j → S),
    infProd (fun j ↦ CompleteAddCommMonoid.infSum (f j)) =
      CompleteAddCommMonoid.infSum
        (fun g : (∀ j : ℕ, I j) ↦ infProd (fun j ↦ f j (g j)))

/-- A complete star-omega semiring `S`: a complete semiring such that `(S, S)` is a
complete semiring-semimodule pair (`main.tex:369-370`). -/
abbrev CompleteStarOmegaSemiring (S : Type w) [Semiring S] [CompleteSemiring.{u} S] :=
  CompleteSemiringSemimodulePair.{u} S S

section CompleteSemiringSemimodulePair

variable {S : Type w} {V : Type v}
  [Semiring S] [AddCommMonoid V] [Module S V]
  [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
  [CompleteSemiringSemimodulePair.{u} S V]

/-- Left infinite scalar distributivity for `csum`. -/
theorem smul_csum {ι : Type z} [Small.{u} ι] (s : S) (f : ι → V) :
    s • csum.{u} f = csum.{u} (fun i ↦ s • f i) :=
  CompleteSemiringSemimodulePair.smul_infSum s _

/-- Right infinite scalar distributivity for `csum`. -/
theorem csum_smul {ι : Type z} [Small.{u} ι] (f : ι → S) (v : V) :
    csum.{u} f • v = csum.{u} (fun i ↦ f i • v) :=
  CompleteSemiringSemimodulePair.infSum_smul _ v

/-- Infinite distributivity of `infProd` over `csum` for arbitrary `Small.{u}` families. -/
theorem infProd_csum {I : ℕ → Type z} [∀ j, Small.{u} (I j)]
    (f : (j : ℕ) → I j → S) :
    CompleteSemiringSemimodulePair.infProd (S := S) (V := V) (fun j ↦ csum.{u} (f j)) =
      csum.{u} (fun g : (∀ j : ℕ, I j) ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V) (fun j ↦ f j (g j))) := by
  let e : (∀ j, Shrink.{u} (I j)) ≃ (∀ j, I j) :=
    Equiv.piCongrRight (fun j ↦ (equivShrink.{u} (I j)).symm)
  have h := CompleteSemiringSemimodulePair.infProd_infSum (S := S) (V := V)
    (I := fun j ↦ Shrink.{u} (I j)) (fun j x ↦ f j ((equivShrink.{u} (I j)).symm x))
  rw [← csum_eq_infSum] at h
  rw [← csum_equiv e]
  exact h

/-- Splitting off a finite prefix of length `m` from `infProd`. -/
theorem listProdRange_smul_infProd (s : ℕ → S) (m : ℕ) :
    listProdRange s 0 m • CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
      (fun i ↦ s (m + i)) = CompleteSemiringSemimodulePair.infProd s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [listProdRange_succ_right s (Nat.zero_le m), mul_smul]
    have hshift : s m • CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
        (fun i ↦ s (m + 1 + i)) =
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V) (fun i ↦ s (m + i)) := by
      have h := CompleteSemiringSemimodulePair.infProd_shift (S := S) (V := V)
        (fun i ↦ s (m + i))
      simpa [Nat.add_assoc, Nat.add_comm 1] using h
    rw [hshift, ih]

/-- Any factor equal to `0` annihilates `infProd`. -/
theorem infProd_eq_zero_of_exists_zero {s : ℕ → S} (h : ∃ k, s k = 0) :
    CompleteSemiringSemimodulePair.infProd (S := S) (V := V) s = 0 := by
  classical
  rcases h with ⟨k, hk⟩
  let I : ℕ → Type u := fun j ↦ if j = k then PEmpty.{u + 1} else PUnit.{u + 1}
  let f : (j : ℕ) → I j → S := fun j i ↦
    if hj : j = k then (cast (by simp [I, hj]) i : PEmpty.{u + 1}).elim else s j
  have hfun : (fun j ↦ CompleteAddCommMonoid.infSum (f j)) = s := by
    funext j
    by_cases hj : j = k
    · subst hj
      have hI : I j = PEmpty.{u + 1} := by simp [I]
      have : IsEmpty (I j) := by rw [hI]; infer_instance
      rw [← csum_eq_infSum, csum_of_isEmpty, hk]
    · have hI : I j = PUnit.{u + 1} := by simp [I, hj]
      let _ : Unique (I j) := by rw [hI]; infer_instance
      rw [← csum_eq_infSum, csum_unique]
      simp [f, hj]
  have : IsEmpty (∀ j, I j) := ⟨fun g ↦ (cast (by simp [I]) (g k) : PEmpty.{u + 1}).elim⟩
  rw [← hfun, CompleteSemiringSemimodulePair.infProd_infSum, ← csum_eq_infSum, csum_of_isEmpty]

/-- The omega operation `s^ω = ∏_{i ≥ 1} s` (`main.tex:355`). -/
def omega (s : S) : V :=
  CompleteSemiringSemimodulePair.infProd (S := S) (V := V) (fun _ ↦ s)

/-- `0^ω = 0` (`main.tex:363`). -/
@[simp]
theorem omega_zero : omega.{u} (S := S) (V := V) 0 = 0 :=
  infProd_eq_zero_of_exists_zero ⟨0, rfl⟩

/-- Fixed-point equation `s • s^ω = s^ω`. -/
theorem smul_omega (s : S) :
    s • omega.{u} (S := S) (V := V) s = omega.{u} (S := S) (V := V) s :=
  CompleteSemiringSemimodulePair.infProd_shift (fun _ ↦ s)

end CompleteSemiringSemimodulePair

/-! ### Column vectors and matrix lifting `(S^{n × n}, V^n)` -/

/-- Column vector of length `n` over `V`, providing a clean non-orphan left
`Matrix (Fin n) (Fin n) S`-semimodule carrier (`V^n`). -/
@[ext]
structure ColVec (n : ℕ) (V : Type v) where
  /-- Coordinate function `Fin n → V`. -/
  toFun : Fin n → V

instance {n : ℕ} {V : Type v} : FunLike (ColVec n V) (Fin n) V where
  coe := ColVec.toFun
  coe_injective _ _ h := ColVec.ext h

@[simp]
theorem ColVec.mk_apply {n : ℕ} {V : Type v} (f : Fin n → V) (i : Fin n) :
    (ColVec.mk f) i = f i := by rfl

section ColVecInstances

variable {n : ℕ} {S : Type w} {V : Type v}

instance [AddCommMonoid V] : AddCommMonoid (ColVec n V) where
  add x y := ⟨fun i ↦ x i + y i⟩
  zero := ⟨fun _ ↦ 0⟩
  nsmul k x := ⟨fun i ↦ k • x i⟩
  add_assoc x y z := by ext i; exact add_assoc _ _ _
  zero_add x := by ext i; exact zero_add _
  add_zero x := by ext i; exact add_zero _
  nsmul_zero x := by ext i; exact zero_nsmul _
  nsmul_succ k x := by ext i; exact succ_nsmul _ _
  add_comm x y := by ext i; exact add_comm _ _

@[simp]
theorem ColVec.zero_apply [AddCommMonoid V] (i : Fin n) : (0 : ColVec n V) i = 0 := by rfl

@[simp]
theorem ColVec.add_apply [AddCommMonoid V] (x y : ColVec n V) (i : Fin n) :
    (x + y) i = x i + y i := by rfl

/-- Evaluation of a finite sum of column vectors. -/
theorem ColVec.finset_sum_apply [AddCommMonoid V] {ι : Type*} (s : Finset ι)
    (f : ι → ColVec n V) (i : Fin n) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance [AddCommMonoid V] [CompleteAddCommMonoid.{u} V] :
    CompleteAddCommMonoid.{u} (ColVec n V) where
  infSum f := ⟨fun i ↦ CompleteAddCommMonoid.infSum (fun a ↦ f a i)⟩
  infSum_empty f := by ext i; exact CompleteAddCommMonoid.infSum_empty (fun a ↦ f a i)
  infSum_punit f := by ext i; exact CompleteAddCommMonoid.infSum_punit (fun a ↦ f a i)
  infSum_bool f := by ext i; exact CompleteAddCommMonoid.infSum_bool (fun a ↦ f a i)
  infSum_sigma_equiv e f := by
    ext i
    exact CompleteAddCommMonoid.infSum_sigma_equiv e (fun a ↦ f a i)

/-- Coordinatewise evaluation of `csum` on `ColVec`. -/
theorem ColVec.csum_apply [AddCommMonoid V] [CompleteAddCommMonoid.{u} V]
    {ι : Type z} [Small.{u} ι] (f : ι → ColVec n V) (i : Fin n) :
    (csum.{u} f) i = csum.{u} (fun a ↦ f a i) := by rfl

private theorem finset_sum_smul {ι : Type*} [Semiring S] [AddCommMonoid V] [Module S V]
    (s : Finset ι) (f : ι → S) (v : V) : (∑ i ∈ s, f i) • v = ∑ i ∈ s, f i • v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, add_smul, ih]

instance [Semiring S] [AddCommMonoid V] [Module S V] :
    Module (Matrix (Fin n) (Fin n) S) (ColVec n V) where
  smul A v := ⟨fun i ↦ ∑ j : Fin n, A i j • v j⟩
  one_smul v := by
    ext i
    change (∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) S) i j • v j) = v i
    simp [Matrix.one_apply]
  mul_smul A B v := by
    ext i
    change (∑ k : Fin n, (A * B) i k • v k) = ∑ j : Fin n, A i j • ∑ k : Fin n, B j k • v k
    simp only [Matrix.mul_apply, finset_sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  smul_zero A := by
    ext i
    change (∑ j : Fin n, A i j • (0 : V)) = 0
    simp
  smul_add A v w := by
    ext i
    change (∑ j : Fin n, A i j • (v j + w j)) =
      (∑ j : Fin n, A i j • v j) + ∑ j : Fin n, A i j • w j
    simp [smul_add, Finset.sum_add_distrib]
  add_smul A B v := by
    ext i
    change (∑ j : Fin n, (A i j + B i j) • v j) =
      (∑ j : Fin n, A i j • v j) + ∑ j : Fin n, B i j • v j
    simp [add_smul, Finset.sum_add_distrib]
  zero_smul v := by
    ext i
    change (∑ j : Fin n, (0 : S) • v j) = 0
    simp

@[simp]
theorem ColVec.smul_apply [Semiring S] [AddCommMonoid V] [Module S V]
    (A : Matrix (Fin n) (Fin n) S) (v : ColVec n V) (i : Fin n) :
    (A • v) i = ∑ j : Fin n, A i j • v j := by rfl

end ColVecInstances

/-! ### Complete semiring structure on `Matrix (Fin n) (Fin n) S` -/

section MatrixComplete

variable {n : ℕ} {S : Type w} {V : Type v}

instance instCompleteAddCommMonoidMatrix [AddCommMonoid S] [CompleteAddCommMonoid.{u} S] :
    CompleteAddCommMonoid.{u} (Matrix (Fin n) (Fin n) S) where
  infSum f i j := CompleteAddCommMonoid.infSum (fun a ↦ f a i j)
  infSum_empty f := by ext i j; exact CompleteAddCommMonoid.infSum_empty (fun a ↦ f a i j)
  infSum_punit f := by ext i j; exact CompleteAddCommMonoid.infSum_punit (fun a ↦ f a i j)
  infSum_bool f := by ext i j; exact CompleteAddCommMonoid.infSum_bool (fun a ↦ f a i j)
  infSum_sigma_equiv e f := by
    ext i j
    exact CompleteAddCommMonoid.infSum_sigma_equiv e (fun a ↦ f a i j)

/-- Entrywise evaluation of `csum` on square matrices. -/
theorem matrix_csum_apply [AddCommMonoid S] [CompleteAddCommMonoid.{u} S]
    {ι : Type z} [Small.{u} ι] (f : ι → Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    (csum.{u} f) i j = csum.{u} (fun a ↦ f a i j) := by rfl

instance instCompleteSemiringMatrix [Semiring S] [CompleteSemiring.{u} S] :
    CompleteSemiring.{u} (Matrix (Fin n) (Fin n) S) where
  mul_infSum c f := by
    ext i j
    change ∑ k : Fin n, c i k * CompleteAddCommMonoid.infSum (fun a ↦ f a k j) =
      CompleteAddCommMonoid.infSum (fun a ↦ ∑ k : Fin n, c i k * f a k j)
    rw [← csum_fintype.{u}, ← csum_eq_infSum]
    simp_rw [← csum_eq_infSum, mul_csum, ← csum_fintype.{u}]
    exact csum_comm _
  infSum_mul f c := by
    ext i j
    change ∑ k : Fin n, CompleteAddCommMonoid.infSum (fun a ↦ f a i k) * c k j =
      CompleteAddCommMonoid.infSum (fun a ↦ ∑ k : Fin n, f a i k * c k j)
    rw [← csum_fintype.{u}, ← csum_eq_infSum]
    simp_rw [← csum_eq_infSum, csum_mul, ← csum_fintype.{u}]
    exact csum_comm _

/-- Natural order on `Matrix (Fin n) (Fin n) S` holds iff it holds entrywise. -/
theorem matrix_natLE_iff [AddCommMonoid S] {A B : Matrix (Fin n) (Fin n) S} :
    NatLE A B ↔ ∀ i j, NatLE (A i j) (B i j) := by
  constructor
  · rintro ⟨C, rfl⟩ i j
    exact ⟨C i j, rfl⟩
  · intro h
    refine ⟨fun i j ↦ (h i j).choose, ?_⟩
    ext i j
    exact (h i j).choose_spec

private theorem matrix_finset_sum_apply [AddCommMonoid S] {ι : Type*} (F : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    (∑ a ∈ F, f a) i j = ∑ a ∈ F, f a i j := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Lifting `ContinuousSemiring` from `S` to `Matrix (Fin n) (Fin n) S`. -/
instance instContinuousSemiringMatrix [Semiring S] [ContinuousSemiring.{u} S] :
    ContinuousSemiring.{u} (Matrix (Fin n) (Fin n) S) where
  natLE_antisymm h₁ h₂ := by
    ext i j
    exact ContinuousSemiring.natLE_antisymm
      (matrix_natLE_iff.mp h₁ i j) (matrix_natLE_iff.mp h₂ i j)
  infSum_natLE_of_finset f C h := by
    rw [matrix_natLE_iff]
    intro i j
    apply ContinuousSemiring.infSum_natLE_of_finset
    intro F
    have hF := matrix_natLE_iff.mp (h F) i j
    rwa [matrix_finset_sum_apply] at hF

/-! ### Complete semiring-semimodule pair lifting to `(S^{n × n}, V^n)` -/

/-- Prepend a head element to a sequence `ℕ → α`. -/
def seqCons {α : Type*} (x : α) (s : ℕ → α) : ℕ → α
  | 0 => x
  | k + 1 => s k

@[simp]
theorem seqCons_zero {α : Type*} (x : α) (s : ℕ → α) : seqCons x s 0 = x := by rfl

@[simp]
theorem seqCons_succ {α : Type*} (x : α) (s : ℕ → α) (k : ℕ) :
    seqCons x s (k + 1) = s k := by rfl

/-- Entry `(i, j)` of an ordered product `listProdRange A a b` of matrices as a sum over
intermediate state sequences. -/
theorem matrix_listProdRange_apply [Semiring S] [CompleteSemiring.{u} S]
    (A : ℕ → Matrix (Fin n) (Fin n) S) (a b : ℕ) (hab : a ≤ b) (i j : Fin n) :
    listProdRange A a b i j =
      csum.{u} (fun path : {p : Fin (b - a + 1) → Fin n // p 0 = i ∧ p ⟨b - a, by omega⟩ = j} ↦
        listProdRange (fun k ↦
          if hk : k < b - a then
            A (a + k) (path.1 ⟨k, by omega⟩) (path.1 ⟨k + 1, by omega⟩)
          else 1) 0 (b - a)) := by
  classical
  have hd : ∀ d : ℕ, ∀ i j : Fin n,
      listProdRange A a (a + d) i j =
        csum.{u} (fun path : {p : Fin (d + 1) → Fin n // p 0 = i ∧ p ⟨d, by omega⟩ = j} ↦
          listProdRange (fun k ↦
            if hk : k < d then
              A (a + k) (path.1 ⟨k, by omega⟩) (path.1 ⟨k + 1, by omega⟩)
            else 1) 0 d) := by
    intro d
    induction d with
    | zero =>
      intro i j
      simp only [Nat.add_zero, listProdRange_self]
      by_cases hij : i = j
      · subst hij
        let _ : Unique {p : Fin 1 → Fin n // p 0 = i ∧ p ⟨0, by omega⟩ = i} :=
          { default := ⟨fun _ ↦ i, rfl, rfl⟩
            uniq := fun ⟨p, hp0, _⟩ ↦ by
              apply Subtype.ext
              funext x
              rw [Fin.eq_zero x]
              exact hp0 }
        rw [csum_unique, Matrix.one_apply_eq]
      · have : IsEmpty {p : Fin 1 → Fin n // p 0 = i ∧ p ⟨0, by omega⟩ = j} :=
          ⟨fun ⟨p, h0, h1⟩ ↦ hij (h0.symm.trans h1)⟩
        rw [csum_of_isEmpty, Matrix.one_apply_ne hij]
    | succ d ih =>
      intro i j
      rw [show a + (d + 1) = (a + d) + 1 by omega, listProdRange_succ_right A (by omega),
        Matrix.mul_apply, ← csum_fintype.{u}]
      simp_rw [ih, csum_mul]
      let e : (Σ m : Fin n, {p : Fin (d + 1) → Fin n // p 0 = i ∧ p ⟨d, by omega⟩ = m}) ≃
          {p : Fin (d + 2) → Fin n // p 0 = i ∧ p ⟨d + 1, by omega⟩ = j} :=
        { toFun := fun ⟨_, p, h0, _⟩ ↦
            ⟨fun t ↦ if ht : t.1 ≤ d then p ⟨t.1, by omega⟩ else j,
              by simp [h0], by simp⟩
          invFun := fun ⟨q, h0, _⟩ ↦
            ⟨q ⟨d, by omega⟩, ⟨fun t ↦ q ⟨t.1, by omega⟩, h0, rfl⟩⟩
          left_inv := fun ⟨m, p, h0, hd'⟩ ↦ by
            have hm : (if ht : d ≤ d then p ⟨d, by omega⟩ else j) = m := by simpa using hd'
            refine Sigma.ext hm ?_
            refine (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; simp [hd'])).mpr ?_
            funext t
            have ht : t.1 ≤ d := by omega
            simp [ht]
          right_inv := fun ⟨q, h0, h1⟩ ↦ by
            apply Subtype.ext
            funext t
            by_cases ht : t.1 ≤ d
            · simp [ht]
            · have htv : t.1 = d + 1 := by omega
              have ht' : t = ⟨d + 1, by omega⟩ := Fin.ext htv
              rw [ht']
              simp [h1] }
      rw [← csum_sigma_equiv e]
      refine csum_congr (fun m ↦ csum_congr (fun p ↦ ?_))
      rw [listProdRange_succ_right _ (Nat.zero_le d)]
      simp only [e, Equiv.coe_fn_mk, Nat.lt_succ_self, ↓reduceDIte, Nat.le_refl,
        Nat.not_succ_le_self, p.2.2]
      congr 1
      unfold listProdRange
      congr 1
      refine List.map_congr_left (fun k hk ↦ ?_)
      have hkd : k < d := List.mem_range.mp hk
      have hk1 : k < d + 1 := by omega
      have hle1 : k ≤ d := by omega
      have hle2 : k + 1 ≤ d := by omega
      simp [hkd, hk1, hle1, hle2]
  have hba : a + (b - a) = b := by omega
  simpa [hba] using hd (b - a) i j

private theorem exists_lt_block {b : ℕ → ℕ} (hb0 : b 0 = 0)
    (hb_unb : ∀ m, ∃ r, m ≤ b r) (t : ℕ) : ∃ r, t < b (r + 1) := by
  rcases hb_unb (t + 1) with ⟨r, hr⟩
  cases r with
  | zero => omega
  | succ r => exact ⟨r, by omega⟩

/-- Auxiliary helper: given an unbounded monotone sequence `0 = b 0 ≤ b 1 ≤ ...`, find the
unique block index `r` such that `b r ≤ t < b (r + 1)`. -/
private noncomputable def blockIdx (b : ℕ → ℕ) (hb0 : b 0 = 0)
    (hb_unb : ∀ m, ∃ r, m ≤ b r) (t : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_lt_block hb0 hb_unb t)

private theorem blockIdx_lt {b : ℕ → ℕ} (hb0 : b 0 = 0)
    (hb_unb : ∀ m, ∃ r, m ≤ b r) (t : ℕ) :
    t < b (blockIdx b hb0 hb_unb t + 1) := by
  classical
  unfold blockIdx
  exact Nat.find_spec (exists_lt_block hb0 hb_unb t)

private theorem blockIdx_le {b : ℕ → ℕ} (hb0 : b 0 = 0)
    (hb_unb : ∀ m, ∃ r, m ≤ b r) (t : ℕ) :
    b (blockIdx b hb0 hb_unb t) ≤ t := by
  classical
  unfold blockIdx
  cases hr : Nat.find (exists_lt_block hb0 hb_unb t) with
  | zero => rw [hb0]; exact Nat.zero_le t
  | succ r' =>
    have hmin := Nat.find_min (exists_lt_block hb0 hb_unb t) (m := r') (by omega)
    omega

private theorem blockIdx_unique {b : ℕ → ℕ} (hb0 : b 0 = 0) (hb_mono : Monotone b)
    (hb_unb : ∀ m, ∃ r, m ≤ b r) {t r : ℕ} (h1 : b r ≤ t) (h2 : t < b (r + 1)) :
    blockIdx b hb0 hb_unb t = r := by
  have hlt := blockIdx_lt hb0 hb_unb t
  have hle := blockIdx_le hb0 hb_unb t
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : b (blockIdx b hb0 hb_unb t + 1) ≤ b r := hb_mono (by omega)
    omega
  · have : b (r + 1) ≤ b (blockIdx b hb0 hb_unb t) := hb_mono (by omega)
    omega

/-- Lifting a complete semiring-semimodule pair `(S, V)` to `(Matrix (Fin n) (Fin n) S, ColVec n V)`
(Ésik–Kuich [EK], `main.tex:366`). -/
noncomputable instance instCompleteSemiringSemimodulePairMatrix
    [Semiring S] [AddCommMonoid V] [Module S V]
    [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
    [CompleteSemiringSemimodulePair.{u} S V] :
    CompleteSemiringSemimodulePair.{u} (Matrix (Fin n) (Fin n) S) (ColVec n V) where
  smul_infSum A f := by
    ext i
    change ∑ j : Fin n, A i j • CompleteAddCommMonoid.infSum (fun a ↦ f a j) =
      CompleteAddCommMonoid.infSum (fun a ↦ ∑ j : Fin n, A i j • f a j)
    rw [← csum_fintype.{u}, ← csum_eq_infSum]
    simp_rw [← csum_eq_infSum, smul_csum, ← csum_fintype.{u}]
    exact csum_comm _
  infSum_smul f v := by
    ext i
    change ∑ j : Fin n, CompleteAddCommMonoid.infSum (fun a ↦ f a i j) • v j =
      CompleteAddCommMonoid.infSum (fun a ↦ ∑ j : Fin n, f a i j • v j)
    rw [← csum_fintype.{u}, ← csum_eq_infSum]
    simp_rw [← csum_eq_infSum, csum_smul, ← csum_fintype.{u}]
    exact csum_comm _
  infProd A := ⟨fun i ↦ csum.{u} (fun q : ℕ → Fin n ↦
    CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
      (fun t ↦ A t (seqCons i q t) (q t)))⟩
  infProd_group A b hb0 hb_mono hb_unb := by
    classical
    ext i
    change csum.{u} (fun q : ℕ → Fin n ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
          (fun r ↦ listProdRange A (b r) (b (r + 1)) (seqCons i q r) (q r))) =
      csum.{u} (fun q : ℕ → Fin n ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
          (fun t ↦ A t (seqCons i q t) (q t)))
    have hstep :
        (fun q : ℕ → Fin n ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun r ↦ listProdRange A (b r) (b (r + 1)) (seqCons i q r) (q r))) =
        (fun q : ℕ → Fin n ↦
          csum.{u} (fun ps : (r : ℕ) →
              {p : Fin (b (r + 1) - b r + 1) → Fin n //
                p 0 = seqCons i q r ∧ p ⟨b (r + 1) - b r, by omega⟩ = q r} ↦
            CompleteSemiringSemimodulePair.infProd (S := S) (V := V) (fun r ↦
              listProdRange (fun k ↦
                if hk : k < b (r + 1) - b r then
                  A (b r + k) ((ps r).1 ⟨k, by omega⟩) ((ps r).1 ⟨k + 1, by omega⟩)
                else 1) 0 (b (r + 1) - b r)))) := by
      funext q
      have hblock : (fun r ↦ listProdRange A (b r) (b (r + 1)) (seqCons i q r) (q r)) =
          (fun r ↦ csum.{u} (fun p :
              {p : Fin (b (r + 1) - b r + 1) → Fin n //
                p 0 = seqCons i q r ∧ p ⟨b (r + 1) - b r, by omega⟩ = q r} ↦
            listProdRange (fun k ↦
              if hk : k < b (r + 1) - b r then
                A (b r + k) (p.1 ⟨k, by omega⟩) (p.1 ⟨k + 1, by omega⟩)
              else 1) 0 (b (r + 1) - b r))) := by
        funext r
        exact matrix_listProdRange_apply A (b r) (b (r + 1)) (hb_mono (Nat.le_succ r)) _ _
      rw [hblock]
      exact infProd_csum _
    rw [hstep, csum_sigma (fun x : Σ q : ℕ → Fin n, (r : ℕ) →
        {p : Fin (b (r + 1) - b r + 1) → Fin n //
          p 0 = seqCons i q r ∧ p ⟨b (r + 1) - b r, by omega⟩ = q r} ↦
      CompleteSemiringSemimodulePair.infProd (S := S) (V := V) (fun r ↦
        listProdRange (fun k ↦
          if hk : k < b (r + 1) - b r then
            A (b r + k) ((x.2 r).1 ⟨k, by omega⟩) ((x.2 r).1 ⟨k + 1, by omega⟩)
          else 1) 0 (b (r + 1) - b r)))]
    have hzero_step : ∀ (q : ℕ → Fin n)
        (ps : (r : ℕ) → {p : Fin (b (r + 1) - b r + 1) → Fin n //
          p 0 = seqCons i q r ∧ p ⟨b (r + 1) - b r, by omega⟩ = q r})
        (r : ℕ), b (r + 1) = b r → q r = seqCons i q r := by
      intro q ps r hbr
      have h00 : (⟨b (r + 1) - b r, by omega⟩ : Fin (b (r + 1) - b r + 1)) = 0 :=
        Fin.ext (by simp [hbr])
      exact (ps r).2.2.symm.trans ((congrArg (ps r).1 h00).trans (ps r).2.1)
    have hzero_state : ∀ (q : ℕ → Fin n)
        (ps : (r : ℕ) → {p : Fin (b (r + 1) - b r + 1) → Fin n //
          p 0 = seqCons i q r ∧ p ⟨b (r + 1) - b r, by omega⟩ = q r})
        (r : ℕ), b r = 0 → (ps r).1 0 = i := by
      intro q ps r
      induction r with
      | zero => intro _; rw [(ps 0).2.1]; rfl
      | succ r' ih =>
        intro hbr
        have hle : b r' ≤ b (r' + 1) := hb_mono (Nat.le_succ r')
        have hbr' : b r' = 0 := by omega
        rw [(ps (r' + 1)).2.1, seqCons_succ, hzero_step q ps r' (by omega), ← (ps r').2.1]
        exact ih hbr'
    have hchain_state : ∀ (q : ℕ → Fin n)
        (ps : (r : ℕ) → {p : Fin (b (r + 1) - b r + 1) → Fin n //
          p 0 = seqCons i q r ∧ p ⟨b (r + 1) - b r, by omega⟩ = q r})
        (r' d : ℕ), b (r' + 1 + d) = b (r' + 1) → q (r' + d) = q r' := by
      intro q ps r' d
      induction d with
      | zero => intro _; rfl
      | succ d ihd =>
        intro hbd
        have hbd' : b (r' + 1 + d) = b (r' + 1) := by
          have := hb_mono (show r' + 1 ≤ r' + 1 + d by omega)
          have := hb_mono (show r' + 1 + d ≤ r' + 1 + (d + 1) by omega)
          omega
        have heq : q (r' + 1 + d) = q (r' + d) := by
          have hs := hzero_step q ps (r' + 1 + d)
            (by rw [show r' + 1 + d + 1 = r' + 1 + (d + 1) by omega]; omega)
          rw [show r' + 1 + d = (r' + d) + 1 by omega] at hs
          rw [seqCons_succ] at hs
          simpa [Nat.add_assoc, Nat.add_comm 1] using hs
        rw [show r' + (d + 1) = r' + 1 + d by omega, heq]
        exact ihd hbd'
    let fwd : (Σ q : ℕ → Fin n, (r : ℕ) →
        {p : Fin (b (r + 1) - b r + 1) → Fin n //
          p 0 = seqCons i q r ∧ p ⟨b (r + 1) - b r, by omega⟩ = q r}) → (ℕ → Fin n) :=
      fun ⟨_, ps⟩ t ↦
        let r := blockIdx b hb0 hb_unb t
        have h1 : b r ≤ t := blockIdx_le hb0 hb_unb t
        have h2 : t < b (r + 1) := blockIdx_lt hb0 hb_unb t
        (ps r).1 ⟨t - b r + 1, by omega⟩
    have hprev_state : ∀ (q : ℕ → Fin n)
        (ps : (r : ℕ) → {p : Fin (b (r + 1) - b r + 1) → Fin n //
          p 0 = seqCons i q r ∧ p ⟨b (r + 1) - b r, by omega⟩ = q r})
        (r m : ℕ), b r = m + 1 → fwd ⟨q, ps⟩ m = (ps r).1 0 := by
      intro q ps r m hbr
      dsimp only [fwd]
      set r' := blockIdx b hb0 hb_unb m
      have hm1 : b r' ≤ m := blockIdx_le hb0 hb_unb m
      have hm2 : m < b (r' + 1) := blockIdx_lt hb0 hb_unb m
      have hr'le : r' + 1 ≤ r := by
        by_contra hgt
        have : b r ≤ b r' := hb_mono (by omega)
        omega
      have hbeq : b (r' + 1) = b r := by
        have hle1 : b (r' + 1) ≤ b r := hb_mono hr'le
        omega
      have hlast : (ps r').1 ⟨m - b r' + 1, by omega⟩ = q r' := by
        have hidx_eq : (⟨m - b r' + 1, by omega⟩ : Fin (b (r' + 1) - b r' + 1)) =
            ⟨b (r' + 1) - b r', by omega⟩ := Fin.ext (by dsimp; omega)
        exact (congrArg (ps r').1 hidx_eq).trans (ps r').2.2
      rw [hlast, (ps r).2.1]
      cases r with
      | zero => omega
      | succ r₁ =>
        rw [seqCons_succ]
        have hd : r₁ = r' + (r₁ - r') := by omega
        rw [hd]
        exact (hchain_state q ps r' (r₁ - r')
          (by rw [show r' + 1 + (r₁ - r') = r₁ + 1 by omega]; exact hbeq.symm)).symm
    have hfwd_block : ∀ (q : ℕ → Fin n)
        (ps : (r : ℕ) → {p : Fin (b (r + 1) - b r + 1) → Fin n //
          p 0 = seqCons i q r ∧ p ⟨b (r + 1) - b r, by omega⟩ = q r})
        (r k : ℕ) (hk : k < b (r + 1) - b r),
        fwd ⟨q, ps⟩ (b r + k) = (ps r).1 ⟨k + 1, by omega⟩ := by
      intro q ps r k hk
      dsimp only [fwd]
      have hidx : blockIdx b hb0 hb_unb (b r + k) = r :=
        blockIdx_unique hb0 hb_mono hb_unb (Nat.le_add_right _ _) (by omega)
      have hps_eq : ∀ (r₁ r₂ : ℕ) (_ : r₁ = r₂) (a₁ a₂ : ℕ) (ha₁ ha₂), a₁ = a₂ →
          (ps r₁).1 ⟨a₁, ha₁⟩ = (ps r₂).1 ⟨a₂, ha₂⟩ := by
        rintro r₁ _ rfl a₁ _ _ _ rfl; rfl
      exact hps_eq _ _ hidx _ _ _ _ (by simp only [hidx]; omega)
    let e : (Σ q : ℕ → Fin n, (r : ℕ) →
          {p : Fin (b (r + 1) - b r + 1) → Fin n //
            p 0 = seqCons i q r ∧ p ⟨b (r + 1) - b r, by omega⟩ = q r}) ≃ (ℕ → Fin n) :=
      { toFun := fwd
        invFun := fun s ↦
          ⟨fun r ↦ if hr : b (r + 1) = 0 then i else s (b (r + 1) - 1),
           fun r ↦
            ⟨fun t ↦ if ht : b r + t.1 = 0 then i else s (b r + t.1 - 1),
             by
               cases r with
               | zero => simp [hb0]
               | succ r' =>
                 simp only [Fin.val_zero, Nat.add_zero, seqCons_succ]
                 by_cases h : b (r' + 1) = 0 <;> simp [h]
             ,
             by
               have hle : b r ≤ b (r + 1) := hb_mono (Nat.le_succ r)
               have hsum : b r + (b (r + 1) - b r) = b (r + 1) := by omega
               simp [hsum]⟩⟩
        left_inv := by
          rintro ⟨q, ps⟩
          have hq :
              (fun r ↦ if hr : b (r + 1) = 0 then i else fwd ⟨q, ps⟩ (b (r + 1) - 1)) = q := by
            funext r
            induction r with
            | zero =>
              by_cases h1 : b 1 = 0
              · simp only [h1, ↓reduceDIte]
                exact (hzero_step q ps 0 (by simpa [hb0] using h1)).symm
              · simp only [h1, ↓reduceDIte]
                have hpos : b 1 - 1 < b 1 - b 0 := by omega
                have hsub : b 0 + (b 1 - 1) = b 1 - 1 := by omega
                rw [← hsub, hfwd_block q ps 0 (b 1 - 1) hpos]
                exact (congrArg (ps 0).1 (Fin.ext (by dsimp; omega))).trans (ps 0).2.2
            | succ r ih =>
              by_cases hsame : b (r + 1) = b (r + 2)
              · have hqq : q (r + 1) = q r := by
                  have hs := hzero_step q ps (r + 1) hsame.symm
                  rw [seqCons_succ] at hs; exact hs
                rw [hqq, ← ih]
                simp [hsame]
              · have hlt : b (r + 1) < b (r + 2) :=
                  lt_of_le_of_ne (hb_mono (Nat.le_succ _)) hsame
                have hne : b (r + 2) ≠ 0 := by omega
                simp only [hne, ↓reduceDIte]
                have hk : b (r + 2) - b (r + 1) - 1 < b (r + 1 + 1) - b (r + 1) := by
                  rw [show r + 1 + 1 = r + 2 by omega]; omega
                have hsub : b (r + 1) + (b (r + 2) - b (r + 1) - 1) = b (r + 2) - 1 := by omega
                rw [← hsub, hfwd_block q ps (r + 1) (b (r + 2) - b (r + 1) - 1) hk]
                exact (congrArg (ps (r + 1)).1 (Fin.ext (by
                  dsimp; rw [show r + 1 + 1 = r + 2 by omega]; omega))).trans (ps (r + 1)).2.2
          refine Sigma.ext hq ?_
          refine Function.hfunext rfl (fun r r' hr ↦ ?_)
          subst hr
          refine (Subtype.heq_iff_coe_eq (fun _ ↦ by
            dsimp only
            have hqr : (if hr : b (r + 1) = 0 then i else fwd ⟨q, ps⟩ (b (r + 1) - 1)) = q r :=
              congrFun hq r
            rw [hq, hqr])).mpr ?_
          funext t
          rcases t with ⟨tv, htv⟩
          cases tv with
          | zero =>
            rcases Nat.eq_zero_or_pos (b r) with hbr | hpos
            · simp only [Nat.add_zero, hbr, ↓reduceDIte]
              exact (hzero_state q ps r hbr).symm
            · obtain ⟨m, hbr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
              simp only [Nat.add_zero, hbr, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
              exact hprev_state q ps r m hbr
          | succ k =>
            have hne : b r + (k + 1) ≠ 0 := by omega
            have hsub : b r + (k + 1) - 1 = b r + k := by omega
            simp only [hne, ↓reduceDIte, hsub]
            exact hfwd_block q ps r k (by omega)
        right_inv := fun s ↦ by
          funext t
          dsimp only [fwd]
          have h1 : b (blockIdx b hb0 hb_unb t) ≤ t := blockIdx_le hb0 hb_unb t
          have h2 : t < b (blockIdx b hb0 hb_unb t + 1) := blockIdx_lt hb0 hb_unb t
          have hne : b (blockIdx b hb0 hb_unb t) + (t - b (blockIdx b hb0 hb_unb t) + 1) ≠ 0 := by
            omega
          have hsub : b (blockIdx b hb0 hb_unb t) + (t - b (blockIdx b hb0 hb_unb t) + 1) - 1 = t :=
            by omega
          simp only [hne, ↓reduceDIte, hsub] }
    rw [← csum_equiv e]
    refine csum_congr (fun ⟨q, ps⟩ ↦ ?_)
    have hgr := CompleteSemiringSemimodulePair.infProd_group (S := S) (V := V)
      (fun t ↦ A t (seqCons i (e ⟨q, ps⟩) t) (e ⟨q, ps⟩ t)) b hb0 hb_mono hb_unb
    rw [← hgr]
    congr 1
    funext r
    unfold listProdRange
    congr 1
    refine List.map_congr_left (fun k hk ↦ ?_)
    have hkr : k < b (r + 1) - b r := List.mem_range.mp hk
    simp only [hkr, ↓reduceDIte, Nat.zero_add]
    have hrow : (ps r).1 ⟨k, by omega⟩ = seqCons i (e ⟨q, ps⟩) (b r + k) := by
      cases k with
      | zero =>
        simp only [Nat.add_zero]
        rcases Nat.eq_zero_or_pos (b r) with hbr | hpos
        · conv_rhs => rw [hbr, seqCons_zero]
          exact hzero_state q ps r hbr
        · obtain ⟨m, hbr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
          conv_rhs => rw [hbr, seqCons_succ]
          exact (hprev_state q ps r m hbr).symm
      | succ k' =>
        rw [show b r + (k' + 1) = (b r + k') + 1 by omega, seqCons_succ]
        exact (hfwd_block q ps r k' (by omega)).symm
    have hcol : (ps r).1 ⟨k + 1, by omega⟩ = e ⟨q, ps⟩ (b r + k) :=
      (hfwd_block q ps r k hkr).symm
    rw [hrow, hcol]
  infProd_shift A := by
    apply ColVec.ext
    funext i
    change (A 0 • ColVec.mk (fun i ↦ csum.{u} (fun q : ℕ → Fin n ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
          (fun t ↦ A (t + 1) (seqCons i q t) (q t))))) i =
      csum.{u} (fun q : ℕ → Fin n ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
          (fun t ↦ A t (seqCons i q t) (q t)))
    rw [ColVec.smul_apply]
    simp only [ColVec.mk_apply]
    rw [← csum_fintype.{u}]
    simp_rw [smul_csum]
    let e : (Σ j : Fin n, ℕ → Fin n) ≃ (ℕ → Fin n) :=
      { toFun := fun ⟨j, q⟩ ↦ seqCons j q
        invFun := fun q ↦ ⟨q 0, fun t ↦ q (t + 1)⟩
        left_inv := fun ⟨j, q⟩ ↦ by ext <;> rfl
        right_inv := fun q ↦ by
          funext t; cases t <;> rfl }
    rw [← csum_sigma_equiv e]
    refine csum_congr (fun j ↦ csum_congr (fun q ↦ ?_))
    have h := CompleteSemiringSemimodulePair.infProd_shift (S := S) (V := V)
      (fun t ↦ A t (seqCons i (seqCons j q) t) (seqCons j q t))
    simpa [e] using h
  infProd_infSum {I} f := by
    ext i
    change csum.{u} (fun q : ℕ → Fin n ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
          (fun t ↦ CompleteAddCommMonoid.infSum (fun a ↦ f t a (seqCons i q t) (q t)))) =
      CompleteAddCommMonoid.infSum (fun g : (∀ t, I t) ↦
        csum.{u} (fun q : ℕ → Fin n ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun t ↦ f t (g t) (seqCons i q t) (q t))))
    rw [← csum_eq_infSum]
    simp_rw [CompleteSemiringSemimodulePair.infProd_infSum, ← csum_eq_infSum]
    exact csum_comm _

end MatrixComplete

/-! ### Quemiring `S × V` determined by `(S, V)` -/

/-- The quemiring `S × V` determined by a semiring-semimodule pair `(S, V)` (Ésik–Kuich [MAT,
p. 110]; `main.tex:722-729`), with componentwise addition and multiplication
`(s₁, v₁) * (s₂, v₂) = (s₁ * s₂, v₁ + s₁ • v₂)`. -/
@[ext]
structure Quemiring (S : Type w) (V : Type v) where
  /-- Finite-part component in `S`. -/
  fst : S
  /-- Infinite-part component in `V`. -/
  snd : V

section Quemiring

variable {S : Type w} {V : Type v}

instance [AddCommMonoid S] [AddCommMonoid V] : AddCommMonoid (Quemiring S V) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  nsmul k x := ⟨k • x.fst, k • x.snd⟩
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  nsmul_zero x := by ext <;> exact zero_nsmul _
  nsmul_succ k x := by ext <;> exact succ_nsmul _ _
  add_comm x y := by ext <;> exact add_comm _ _

instance [Semiring S] [AddCommMonoid V] : One (Quemiring S V) where
  one := ⟨1, 0⟩

instance [Semiring S] [AddCommMonoid V] [Module S V] : Mul (Quemiring S V) where
  mul x y := ⟨x.fst * y.fst, x.snd + x.fst • y.snd⟩

@[simp]
theorem Quemiring.zero_fst [AddCommMonoid S] [AddCommMonoid V] :
    (0 : Quemiring S V).fst = 0 := by rfl

@[simp]
theorem Quemiring.zero_snd [AddCommMonoid S] [AddCommMonoid V] :
    (0 : Quemiring S V).snd = 0 := by rfl

@[simp]
theorem Quemiring.one_fst [Semiring S] [AddCommMonoid V] :
    (1 : Quemiring S V).fst = 1 := by rfl

@[simp]
theorem Quemiring.one_snd [Semiring S] [AddCommMonoid V] :
    (1 : Quemiring S V).snd = 0 := by rfl

@[simp]
theorem Quemiring.add_fst [AddCommMonoid S] [AddCommMonoid V] (x y : Quemiring S V) :
    (x + y).fst = x.fst + y.fst := by rfl

@[simp]
theorem Quemiring.add_snd [AddCommMonoid S] [AddCommMonoid V] (x y : Quemiring S V) :
    (x + y).snd = x.snd + y.snd := by rfl

@[simp]
theorem Quemiring.mul_fst [Semiring S] [AddCommMonoid V] [Module S V] (x y : Quemiring S V) :
    (x * y).fst = x.fst * y.fst := by rfl

@[simp]
theorem Quemiring.mul_snd [Semiring S] [AddCommMonoid V] [Module S V] (x y : Quemiring S V) :
    (x * y).snd = x.snd + x.fst • y.snd := by rfl

/-- Embed a scalar `s : S` into the quemiring `S × V` as `(s, 0)`. -/
def Quemiring.ofScalar [AddCommMonoid V] (s : S) : Quemiring S V :=
  ⟨s, 0⟩

@[simp]
theorem Quemiring.ofScalar_fst [AddCommMonoid V] (s : S) :
    (Quemiring.ofScalar (V := V) s).fst = s := by rfl

@[simp]
theorem Quemiring.ofScalar_snd [AddCommMonoid V] (s : S) :
    (Quemiring.ofScalar (V := V) s).snd = 0 := by rfl

/-- Associativity of quemiring multiplication. -/
theorem Quemiring.mul_assoc [Semiring S] [AddCommMonoid V] [Module S V]
    (x y z : Quemiring S V) : x * y * z = x * (y * z) := by
  ext
  · exact _root_.mul_assoc _ _ _
  · simp [smul_add, mul_smul, add_assoc]

/-- Left identity in a quemiring. -/
theorem Quemiring.one_mul [Semiring S] [AddCommMonoid V] [Module S V]
    (x : Quemiring S V) : 1 * x = x := by
  ext <;> simp

/-- Right identity in a quemiring. -/
theorem Quemiring.mul_one [Semiring S] [AddCommMonoid V] [Module S V]
    (x : Quemiring S V) : x * 1 = x := by
  ext <;> simp

/-- Right distributivity in a quemiring: `(x + y) * z = x * z + y * z`. -/
theorem Quemiring.add_mul [Semiring S] [AddCommMonoid V] [Module S V]
    (x y z : Quemiring S V) : (x + y) * z = x * z + y * z := by
  ext
  · exact _root_.add_mul _ _ _
  · simp only [Quemiring.mul_snd, Quemiring.add_fst, Quemiring.add_snd, _root_.add_smul]
    ac_rfl

/-- Scalar multiplication in a quemiring: `ofScalar s * y = ⟨s * y.1, s • y.2⟩`. -/
theorem Quemiring.ofScalar_mul [Semiring S] [AddCommMonoid V] [Module S V]
    (s : S) (y : Quemiring S V) :
    Quemiring.ofScalar s * y = ⟨s * y.fst, s • y.snd⟩ := by
  ext <;> simp

/-- Left distributivity for scalar multipliers in a quemiring. -/
theorem Quemiring.ofScalar_mul_add [Semiring S] [AddCommMonoid V] [Module S V]
    (s : S) (y z : Quemiring S V) :
    Quemiring.ofScalar s * (y + z) =
      Quemiring.ofScalar s * y + Quemiring.ofScalar s * z := by
  ext
  · exact _root_.mul_add _ _ _
  · simp [smul_add]

/-- Left-right sandwich action `I y P` of a row vector `I : Fin n → S` and column vector
`P : Fin n → S` on a matrix-quemiring element
`y : Quemiring (Matrix (Fin n) (Fin n) S) (ColVec n V)` (`main.tex:812, 821`). -/
def Quemiring.sandwich {n : ℕ} [Semiring S] [AddCommMonoid V] [Module S V]
    (I : Fin n → S) (y : Quemiring (Matrix (Fin n) (Fin n) S) (ColVec n V)) (P : Fin n → S) :
    Quemiring S V :=
  ⟨∑ i : Fin n, ∑ j : Fin n, I i * y.fst i j * P j, ∑ i : Fin n, I i • y.snd i⟩

@[simp]
theorem Quemiring.sandwich_fst {n : ℕ} [Semiring S] [AddCommMonoid V] [Module S V]
    (I : Fin n → S) (y : Quemiring (Matrix (Fin n) (Fin n) S) (ColVec n V)) (P : Fin n → S) :
    (Quemiring.sandwich I y P).fst = ∑ i : Fin n, ∑ j : Fin n, I i * y.fst i j * P j := by rfl

@[simp]
theorem Quemiring.sandwich_snd {n : ℕ} [Semiring S] [AddCommMonoid V] [Module S V]
    (I : Fin n → S) (y : Quemiring (Matrix (Fin n) (Fin n) S) (ColVec n V)) (P : Fin n → S) :
    (Quemiring.sandwich I y P).snd = ∑ i : Fin n, I i • y.snd i := by rfl

end Quemiring

end Papers.arxiv_1701_08703
