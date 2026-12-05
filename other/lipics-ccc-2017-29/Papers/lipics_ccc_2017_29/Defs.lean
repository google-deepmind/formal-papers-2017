module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irit Dinur, Inbal Livni Navon,
   "Exponentially Small Soundness for the Direct Product Z-Test", lipics-ccc-2017-29, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.29. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Direct Product Testing (`lipics-ccc-2017-29`)

Defines all mathematical objects, tests, probability distributions, and predicates from
Dinur and Livni Navon, *Exponentially Small Soundness for the Direct Product Z-Test*
(LIPIcs CCC 2017, DOI `10.4230/LIPIcs.CCC.2017.29`), inside `namespace Papers.«lipics-ccc-2017-29»`.

## Main definitions

- Approximate equality `approxEq`, `notApproxEq`, `approxEqOn`, `notApproxEqOn` (Definition 7).
- Plurality `argmaxWeight`, `pluralityOf` (Definition 8).
- Direct product tests on tuples: `alphaV` (Test 2), `alphaZTwo` (Test 5), `alphaZ` (Test 1).
- Direct product tests on sets: `SetFun`, `alphaZSet` (Tests 3 & 4), `alphaTriangleSet` (Test 6).
- Correlated distributions: `rhoCorrWeight` (Definition 13) and `almostRhoCorrWeight`
  (Definition 32).
- Restrictions, excellence, and local averaging: `Restriction`, `consistentStrings`,
  `restrictionDistProb`, `IsGoodRestriction`, `IsDPRestriction`, `restrictedFun`,
  `IsExcellentRestriction`, `localAvgOp`, `candidateProductFun` (Definitions 17–20, 22–23, 25, 30).
- Set-setting pairs `IsGoodPair`, `IsDPPair` (Definitions 35–36).
- Tuple-stitching and dense agreement objects: `goodTupleSets`, `ConsistentProductFuns`,
  `consistentInputs`, `denseDiff`, `denseDiffGlobal`, `denseAgree`, `IsStrongEdge`, `IsWeakEdge`,
  `consistentInputsGlobal` (Definitions 38–39, 42, 46–47, 49, 55).
- Closeness and farness `IsEpsDeltaClose`, `IsEpsDeltaFar`, `IsSetEpsDeltaClose`,
  `IsSetEpsDeltaFar` (Definition 58).
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

/-! ### Classical Filtering Helpers -/

/-- Filter a `Finset` by any predicate using `Classical.decPred` without shadowing
computable `DecidableEq` instances. -/
@[expose] def cfilter {α : Type*} (s : Finset α) (P : α → Prop) : Finset α :=
  @Finset.filter α P (Classical.decPred P) s

/-- Classical `if-then-else` without shadowing computable `DecidableEq` instances. -/
@[expose] def cite {α : Type*} (P : Prop) (a b : α) : α :=
  @ite α P (Classical.propDecidable P) a b

@[simp] theorem mem_cfilter {α : Type*} {s : Finset α} {P : α → Prop} {x : α} :
    x ∈ cfilter s P ↔ x ∈ s ∧ P x :=
  @Finset.mem_filter α P (Classical.decPred P) s x

theorem cfilter_card_le {α : Type*} (s : Finset α) (P : α → Prop) :
    (cfilter s P).card ≤ s.card :=
  @Finset.card_filter_le α s P (Classical.decPred P)

theorem cfilter_eq_filter {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    cfilter s P = s.filter P := by
  ext x; simp

theorem cite_eq_ite {α : Type*} (P : Prop) [Decidable P] (a b : α) :
    cite P a b = if P then a else b := by
  by_cases h : P <;> simp [cite, h]

/-! ### Coordinate Gluing and Restriction -/

/-- Restrict a tuple `x : Fin k → α` to the coordinates in a subset `S : Finset (Fin k)`. -/
@[expose] def restrictTuple {k : ℕ} {α : Type*} (S : Finset (Fin k))
    (x : Fin k → α) : S → α :=
  fun i ↦ x i.1

/-- Glue a partial tuple `r : A → α` on `A` with `w : Aᶜ → α` on `Aᶜ` into `Fin k → α`. -/
@[expose] def glueTuple {k : ℕ} {α : Type*} (A : Finset (Fin k))
    (r : A → α) (w : (Aᶜ : Finset (Fin k)) → α) : Fin k → α :=
  fun i ↦ if h : i ∈ A then r ⟨i, h⟩ else w ⟨i, mem_compl.mpr h⟩

@[simp] theorem restrictTuple_glueTuple_left {k : ℕ} {α : Type*} (A : Finset (Fin k))
    (r : A → α) (w : (Aᶜ : Finset (Fin k)) → α) :
    restrictTuple A (glueTuple A r w) = r := by
  funext ⟨i, hi⟩
  simp [restrictTuple, glueTuple, hi]

@[simp] theorem restrictTuple_glueTuple_right {k : ℕ} {α : Type*} (A : Finset (Fin k))
    (r : A → α) (w : (Aᶜ : Finset (Fin k)) → α) :
    restrictTuple Aᶜ (glueTuple A r w) = w := by
  funext ⟨i, hi⟩
  have hni : i ∉ A := mem_compl.mp hi
  simp [restrictTuple, glueTuple, hni]

@[simp] theorem glueTuple_restrictTuple {k : ℕ} {α : Type*} (A : Finset (Fin k))
    (x : Fin k → α) :
    glueTuple A (restrictTuple A x) (restrictTuple Aᶜ x) = x := by
  funext i
  by_cases h : i ∈ A <;> simp [restrictTuple, glueTuple, h]

/-- Bijection splitting `Fin k → α` along a coordinate subset `A` and its complement `Aᶜ`. -/
@[expose] def splitTupleEquiv {k : ℕ} {α : Type*} (A : Finset (Fin k)) :
    (Fin k → α) ≃ (A → α) × ((Aᶜ : Finset (Fin k)) → α) where
  toFun x := (restrictTuple A x, restrictTuple Aᶜ x)
  invFun p := glueTuple A p.1 p.2
  left_inv := glueTuple_restrictTuple A
  right_inv p := by ext <;> simp

/-! ### Approximate Equality (Definition 7) -/

/-- Two strings `x, y : ι → α` are `t`-approximately equal (`x ≈_t y`) if their Hamming distance
is at most `t` (Definition 7.1). -/
@[expose] def approxEq {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ℝ) (x y : ι → α) : Prop :=
  (hammingDist x y : ℝ) ≤ t

/-- Two strings `x, y : ι → α` are not `t`-approximately equal (`x ≉_t y`) if they differ in
strictly more than `t` coordinates (Definition 7.2). -/
@[expose] def notApproxEq {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ℝ) (x y : ι → α) : Prop :=
  t < (hammingDist x y : ℝ)

/-- Number of coordinates in `S` where `x` and `y` disagree. -/
@[expose] def hammingDistOn {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (x y : ι → α) : ℕ :=
  (S.filter fun i ↦ x i ≠ y i).card

/-- `x` and `y` agree on all but at most `t` coordinates of `S`. -/
@[expose] def approxEqOn {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (t : ℝ) (x y : ι → α) : Prop :=
  (hammingDistOn S x y : ℝ) ≤ t

/-- `x` and `y` disagree on strictly more than `t` coordinates of `S`. -/
@[expose] def notApproxEqOn {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (t : ℝ) (x y : ι → α) : Prop :=
  t < (hammingDistOn S x y : ℝ)

theorem notApproxEq_iff_not {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ℝ) (x y : ι → α) :
    notApproxEq t x y ↔ ¬ approxEq t x y :=
  not_le.symm

theorem notApproxEqOn_iff_not {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (t : ℝ) (x y : ι → α) :
    notApproxEqOn S t x y ↔ ¬ approxEqOn S t x y :=
  not_le.symm

theorem hammingDistOn_univ {ι α : Type*} [Fintype ι] [DecidableEq α] (x y : ι → α) :
    hammingDistOn Finset.univ x y = hammingDist x y := rfl

theorem hammingDistOn_eq_hammingDist_subtype {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (x y : ι → α) :
    hammingDistOn S x y = hammingDist (fun i : S ↦ x i.1) (fun i : S ↦ y i.1) := by
  unfold hammingDistOn hammingDist
  refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp hi).2
  · intro i₁ _ i₂ _ h
    exact congrArg Subtype.val h
  · intro ⟨i, hi⟩ hmem
    refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩, rfl⟩
    exact (Finset.mem_filter.mp hmem).2

theorem hammingDistOn_comm {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (x y : ι → α) :
    hammingDistOn S x y = hammingDistOn S y x := by
  simp only [hammingDistOn, ne_comm]

theorem hammingDistOn_self {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (x : ι → α) :
    hammingDistOn S x x = 0 := by
  simp [hammingDistOn]

theorem hammingDistOn_le_card {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (x y : ι → α) :
    hammingDistOn S x y ≤ S.card :=
  Finset.card_filter_le S _

theorem hammingDistOn_triangle {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (x y z : ι → α) :
    hammingDistOn S x z ≤ hammingDistOn S x y + hammingDistOn S y z := by
  rw [hammingDistOn_eq_hammingDist_subtype, hammingDistOn_eq_hammingDist_subtype,
    hammingDistOn_eq_hammingDist_subtype]
  exact hammingDist_triangle _ _ _

theorem hammingDistOn_mono {ι α : Type*} [DecidableEq α]
    {S T : Finset ι} (hST : S ⊆ T) (x y : ι → α) :
    hammingDistOn S x y ≤ hammingDistOn T x y :=
  Finset.card_le_card (Finset.filter_subset_filter _ hST)

theorem approxEqOn_trans {ι α : Type*} [DecidableEq α]
    {S : Finset ι} {t₁ t₂ : ℝ} {x y z : ι → α}
    (hxy : approxEqOn S t₁ x y) (hyz : approxEqOn S t₂ y z) :
    approxEqOn S (t₁ + t₂) x z := by
  unfold approxEqOn at *
  have htri : (hammingDistOn S x z : ℝ) ≤ hammingDistOn S x y + hammingDistOn S y z := by
    exact_mod_cast hammingDistOn_triangle S x y z
  linarith

theorem approxEq_trans {ι α : Type*} [Fintype ι] [DecidableEq α]
    {t₁ t₂ : ℝ} {x y z : ι → α}
    (hxy : approxEq t₁ x y) (hyz : approxEq t₂ y z) :
    approxEq (t₁ + t₂) x z := by
  unfold approxEq at *
  have htri : (hammingDist x z : ℝ) ≤ hammingDist x y + hammingDist y z := by
    exact_mod_cast hammingDist_triangle x y z
  linarith

/-! ### Plurality (Definition 8) -/

/-- Choose an element maximizing a real-valued weight function on a finite nonempty type. -/
def argmaxWeight {α : Type*} [Fintype α] [Nonempty α] (wt : α → ℝ) : α :=
  (Finset.exists_max_image Finset.univ wt Finset.univ_nonempty).choose

theorem le_argmaxWeight {α : Type*} [Fintype α] [Nonempty α] (wt : α → ℝ) (a : α) :
    wt a ≤ wt (argmaxWeight wt) :=
  (Finset.exists_max_image Finset.univ wt Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ a)

/-- If `a` is not the argmax of a nonnegative weight function `wt`, then `wt a ≤ (∑ b, wt b) / 2`.
-/
theorem weight_le_half_sum_of_ne_argmax {α : Type*} [Fintype α] [Nonempty α]
    {wt : α → ℝ} (hnn : ∀ b, 0 ≤ wt b) {a : α} (hne : a ≠ argmaxWeight wt) :
    wt a ≤ (∑ b : α, wt b) / 2 := by
  classical
  have hle : wt a ≤ wt (argmaxWeight wt) := le_argmaxWeight wt a
  have hpair : wt a + wt (argmaxWeight wt) ≤ ∑ b : α, wt b := by
    have hsub : ({a, argmaxWeight wt} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ ↦ hnn b)
    rwa [Finset.sum_pair hne] at hsum
  linarith

/-- If two discrete probability distributions `p, q` on a finite nonempty type have different
modes, then their collision probability `∑ a, p a * q a` is at most `1 / 2`. -/
theorem sum_mul_le_half_of_argmax_ne {α : Type*} [Fintype α] [Nonempty α]
    {p q : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp_sum : ∑ a : α, p a = 1) (hq_sum : ∑ a : α, q a = 1)
    (hne : argmaxWeight p ≠ argmaxWeight q) :
    ∑ a : α, p a * q a ≤ 1 / 2 := by
  classical
  set a₁ := argmaxWeight p
  set a₂ := argmaxWeight q
  by_cases hp1 : p a₁ ≤ 1 / 2
  · calc ∑ a : α, p a * q a
        ≤ ∑ a : α, (1 / 2) * q a := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_right ((le_argmaxWeight p a).trans hp1) (hq a)
      _ = (1 / 2) * ∑ a : α, q a := by rw [← Finset.mul_sum]
      _ = 1 / 2 := by rw [hq_sum, mul_one]
  · push Not at hp1
    by_cases hq2 : q a₂ ≤ 1 / 2
    · calc ∑ a : α, p a * q a
          ≤ ∑ a : α, p a * (1 / 2) := Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left ((le_argmaxWeight q a).trans hq2) (hp a)
        _ = (∑ a : α, p a) * (1 / 2) := by rw [← Finset.sum_mul]
        _ = 1 / 2 := by rw [hp_sum, one_mul]
    · push Not at hq2
      have hq1 : q a₁ ≤ 1 - q a₂ := by
        have hpair : q a₁ + q a₂ ≤ ∑ a : α, q a := by
          have := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({a₁, a₂} : Finset α)) (fun a _ _ ↦ hq a)
          rwa [Finset.sum_pair hne] at this
        linarith
      have hrest : ∑ a ∈ Finset.univ.erase a₁, p a = 1 - p a₁ := by
        have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ a₁)
        linarith
      have hsplit : ∑ a : α, p a * q a =
          p a₁ * q a₁ + ∑ a ∈ Finset.univ.erase a₁, p a * q a :=
        (Finset.add_sum_erase Finset.univ (fun a ↦ p a * q a) (Finset.mem_univ a₁)).symm
      have hbound2 : ∑ a ∈ Finset.univ.erase a₁, p a * q a ≤ (1 - p a₁) * q a₂ := by
        calc ∑ a ∈ Finset.univ.erase a₁, p a * q a
            ≤ ∑ a ∈ Finset.univ.erase a₁, p a * q a₂ := Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (le_argmaxWeight q a) (hp a)
          _ = (∑ a ∈ Finset.univ.erase a₁, p a) * q a₂ := by rw [← Finset.sum_mul]
          _ = (1 - p a₁) * q a₂ := by rw [hrest]
      have hbound1 : p a₁ * q a₁ ≤ p a₁ * (1 - q a₂) :=
        mul_le_mul_of_nonneg_left hq1 (hp a₁)
      have hprod : 0 ≤ (p a₁ - 1 / 2) * (q a₂ - 1 / 2) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith

/-- Plurality of a function `val : Ω → α` under a weight distribution `prob : Ω → ℝ`
(Definition 8). -/
def pluralityOf {Ω α : Type*} [Fintype Ω] [Fintype α] [Nonempty α] [DecidableEq α]
    (prob : Ω → ℝ) (val : Ω → α) : α :=
  argmaxWeight (fun β ↦ ∑ x : Ω, if val x = β then prob x else 0)

theorem pluralityOf_spec {Ω α : Type*} [Fintype Ω] [Fintype α] [Nonempty α] [DecidableEq α]
    (prob : Ω → ℝ) (val : Ω → α) (β : α) :
    (∑ x : Ω, if val x = β then prob x else 0) ≤
      ∑ x : Ω, if val x = pluralityOf prob val then prob x else 0 := by
  unfold pluralityOf
  exact le_argmaxWeight (fun γ ↦ ∑ x : Ω, if val x = γ then prob x else 0) β

/-! ### Uniform Probability Helpers -/

/-- Uniform average of a real-valued function on a finite type. -/
@[expose] def uniformAvg {Ω : Type*} [Fintype Ω] (φ : Ω → ℝ) : ℝ :=
  (∑ x : Ω, φ x) / (Fintype.card Ω : ℝ)

/-- Uniform probability of a predicate on a finite type. -/
def uniformProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  ((cfilter Finset.univ P).card : ℝ) / (Fintype.card Ω : ℝ)

theorem uniformProb_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    0 ≤ uniformProb P := by
  unfold uniformProb
  positivity

theorem uniformProb_le_one {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    uniformProb P ≤ 1 := by
  unfold uniformProb
  by_cases h : Fintype.card Ω = 0
  · simp [h]
  · rw [div_le_one (by positivity)]
    have hle : (cfilter (Finset.univ : Finset Ω) P).card ≤ (Finset.univ : Finset Ω).card :=
      cfilter_card_le _ _
    exact_mod_cast hle

theorem uniformProb_eq_uniformAvg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    uniformProb P = uniformAvg (fun x ↦ if P x then 1 else 0) := by
  unfold uniformProb uniformAvg
  rw [cfilter_eq_filter, Finset.sum_boole]

/-- Direct product evaluation of `g : Fin k → Fin N → Fin M` on a tuple `x : Fin k → Fin N`. -/
@[expose] def evalDirectProduct {k N M : ℕ}
    (g : Fin k → Fin N → Fin M) (x : Fin k → Fin N) : Fin k → Fin M :=
  fun i ↦ g i (x i)

/-! ### Direct Product Tests on Tuples (Tests 1, 2, 5) -/

/-- Acceptance probability of Test 2 (the 2-query V-test) with intersection size `t` on
`f : (Fin k → Fin N) → (Fin k → Fin M)`.
1. Choose uniform `A ⊆ Fin k` of size `t`.
2. Choose uniform `x, y : Fin k → Fin N` with `x|_A = y|_A`.
3. Accept iff `f(x)|_A = f(y)|_A`. -/
def alphaV {k N M : ℕ} (t : ℕ)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) : ℝ :=
  let sets := (Finset.univ : Finset (Fin k)).powersetCard t
  (∑ A ∈ sets,
    let passCount : ℕ :=
      ∑ r : A → Fin N,
        ((Finset.univ : Finset (((Aᶜ : Finset (Fin k)) → Fin N) ×
            ((Aᶜ : Finset (Fin k)) → Fin N))).filter
          (fun p ↦ restrictTuple A (f (glueTuple A r p.1)) =
            restrictTuple A (f (glueTuple A r p.2)))).card
    (passCount : ℝ) / ((N : ℝ) ^ t * (N : ℝ) ^ (k - t) * (N : ℝ) ^ (k - t))) /
    (sets.card : ℝ)

/-- Given disjoint `A, B ⊆ Fin k` and a fixed `x : Fin k → Fin N`, the conditional acceptance
probability of Test 5 (the 3-query Z-test) over uniform `y, z` with `y|_A = x|_A` and
`z|_B = y|_B`. -/
def zTestPassGivenABX {k N M : ℕ} (A B : Finset (Fin k))
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (x : Fin k → Fin N) : ℝ :=
  let yCount : ℕ :=
    ∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
      let y := glueTuple A (restrictTuple A x) w
      if restrictTuple A (f x) = restrictTuple A (f y) then
        ((Finset.univ : Finset ((Bᶜ : Finset (Fin k)) → Fin N)).filter
          (fun u ↦
            let z := glueTuple B (restrictTuple B y) u
            restrictTuple B (f z) = restrictTuple B (f y))).card
      else 0
  (yCount : ℝ) / ((N : ℝ) ^ (k - A.card) * (N : ℝ) ^ (k - B.card))

/-- All ordered pairs `(A, B)` of disjoint subsets of `Fin k` with `|A| = t₁` and `|B| = t₂`. -/
@[expose] def disjointPairs (k t₁ t₂ : ℕ) : Finset (Finset (Fin k) × Finset (Fin k)) :=
  (((Finset.univ : Finset (Fin k)).powersetCard t₁) ×ˢ
    ((Finset.univ : Finset (Fin k)).powersetCard t₂)).filter
    (fun p ↦ Disjoint p.1 p.2)

/-- Acceptance probability of Test 5 (the 3-query Z-test with parameters `t₁, t₂`) on
`f : (Fin k → Fin N) → (Fin k → Fin M)`. -/
def alphaZTwo {k N M : ℕ} (t₁ t₂ : ℕ)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) : ℝ :=
  let pairs := disjointPairs k t₁ t₂
  (∑ p ∈ pairs, uniformAvg (fun x ↦ zTestPassGivenABX p.1 p.2 f x)) / (pairs.card : ℝ)

/-- Acceptance probability of Test 1 (the symmetric 3-query Z-test with parameter `t`) on
`f : (Fin k → Fin N) → (Fin k → Fin M)`. -/
@[expose] def alphaZ {k N M : ℕ} (t : ℕ)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) : ℝ :=
  alphaZTwo t t f

/-- Conditional acceptance probability of Test 1 given `A` (with `|A| = t`) and `x`. -/
def zTestPassGivenAX {k N M : ℕ} (t : ℕ) (A : Finset (Fin k))
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (x : Fin k → Fin N) : ℝ :=
  let bs := Aᶜ.powersetCard t
  (∑ B ∈ bs, zTestPassGivenABX A B f x) / (bs.card : ℝ)

theorem zTestPassGivenABX_nonneg {k N M : ℕ} (A B : Finset (Fin k))
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (x : Fin k → Fin N) :
    0 ≤ zTestPassGivenABX A B f x := by
  unfold zTestPassGivenABX
  positivity

theorem zTestPassGivenABX_le_one {k N M : ℕ} (hN : 0 < N) (A B : Finset (Fin k))
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (x : Fin k → Fin N) :
    zTestPassGivenABX A B f x ≤ 1 := by
  unfold zTestPassGivenABX
  have hden : (0 : ℝ) < (N : ℝ) ^ (k - A.card) * (N : ℝ) ^ (k - B.card) := by positivity
  rw [div_le_one hden]
  have hcardAc : Fintype.card ((Aᶜ : Finset (Fin k)) → Fin N) = N ^ (k - A.card) := by
    simp [Fintype.card_fin]
  have hcardBc : Fintype.card ((Bᶜ : Finset (Fin k)) → Fin N) = N ^ (k - B.card) := by
    simp [Fintype.card_fin]
  have hsum_le :
      (∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
        if restrictTuple A (f x) = restrictTuple A (f (glueTuple A (restrictTuple A x) w)) then
          ((Finset.univ : Finset ((Bᶜ : Finset (Fin k)) → Fin N)).filter
            (fun u ↦ restrictTuple B (f (glueTuple B (restrictTuple B
              (glueTuple A (restrictTuple A x) w)) u)) =
              restrictTuple B (f (glueTuple A (restrictTuple A x) w)))).card
        else 0) ≤ N ^ (k - A.card) * N ^ (k - B.card) := by
    calc _ ≤ ∑ _w : (Aᶜ : Finset (Fin k)) → Fin N, N ^ (k - B.card) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          split_ifs
          · calc _ ≤ (Finset.univ : Finset ((Bᶜ : Finset (Fin k)) → Fin N)).card :=
                  Finset.card_filter_le _ _
              _ = N ^ (k - B.card) := by rw [Finset.card_univ, hcardBc]
          · exact Nat.zero_le _
      _ = N ^ (k - A.card) * N ^ (k - B.card) := by
          rw [Finset.sum_const, Finset.card_univ, hcardAc, smul_eq_mul]
  exact_mod_cast hsum_le

theorem alphaV_nonneg {k N M : ℕ} (t : ℕ)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) : 0 ≤ alphaV t f := by
  unfold alphaV
  positivity

theorem alphaZTwo_nonneg {k N M : ℕ} (t₁ t₂ : ℕ)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) : 0 ≤ alphaZTwo t₁ t₂ f := by
  unfold alphaZTwo uniformAvg
  refine div_nonneg (Finset.sum_nonneg fun p _ ↦ div_nonneg (Finset.sum_nonneg fun x _ ↦
    zTestPassGivenABX_nonneg p.1 p.2 f x) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem alphaZ_nonneg {k N M : ℕ} (t : ℕ)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) : 0 ≤ alphaZ t f :=
  alphaZTwo_nonneg t t f

/-! ### Functions Over Sets and Set Tests (Tests 3, 4, 6) -/

/-- Subsets of `Fin N` of cardinality `k`, i.e., `binom([N], k)`. -/
abbrev KSubset (N k : ℕ) := {S : Finset (Fin N) // S.card = k}

/-- Local assignment `f : binom([N], k) → [M]^k`, assigning a value in `Fin M` to every
element `a ∈ S` of every `k`-subset `S ⊆ Fin N`. -/
abbrev SetFun (N M k : ℕ) := ∀ S : KSubset N k, S.1 → Fin M

/-- Helper evaluating a `SetFun` at a `k`-subset `S` and element `a ∈ S`. -/
@[expose] def setFunAt {N M k : ℕ} (f : SetFun N M k) {S : Finset (Fin N)}
    (hS : S.card = k) {a : Fin N} (ha : a ∈ S) : Fin M :=
  f ⟨S, hS⟩ ⟨a, ha⟩

/-- `f(S)` and `g(S)` differ on at most `t` elements of `S`. -/
@[expose] def setApproxEq {N M k : ℕ} (t : ℝ) (f : SetFun N M k) (g : Fin N → Fin M)
    (S : KSubset N k) : Prop :=
  ((S.1.attach.filter fun a ↦ f S a ≠ g a.1).card : ℝ) ≤ t

/-- `f(S)` and `g(S)` differ on strictly more than `t` elements of `S`. -/
@[expose] def setNotApproxEq {N M k : ℕ} (t : ℝ) (f : SetFun N M k) (g : Fin N → Fin M)
    (S : KSubset N k) : Prop :=
  t < ((S.1.attach.filter fun a ↦ f S a ≠ g a.1).card : ℝ)

/-- Given `W, X, Y` with `|W| = t`, `|X| = |Y| = k - t`, `X ∩ W = Y ∩ W = ∅`, check
`f(X ∪ W)|_W = f(Y ∪ W)|_W`. -/
def setAgreeOnW {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W X Y : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hY : Y.card = k - t)
    (hXW : Disjoint X W) (hYW : Disjoint Y W) : Prop :=
  have hXWc : (X ∪ W).card = k := by
    rw [Finset.card_union_of_disjoint hXW, hX, hW]; omega
  have hYWc : (Y ∪ W).card = k := by
    rw [Finset.card_union_of_disjoint hYW, hY, hW]; omega
  ∀ a (ha : a ∈ W),
    setFunAt f hXWc (Finset.mem_union_right X ha) =
      setFunAt f hYWc (Finset.mem_union_right Y ha)

/-- Given `W, Y, V` with `|W| = |V| = t`, `|Y| = k - t`, `Y ∩ W = Y ∩ V = ∅`, check
`f(Y ∪ W)|_Y = f(Y ∪ V)|_Y`. -/
def setAgreeOnY {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W Y V : Finset (Fin N)) (hW : W.card = t) (hY : Y.card = k - t) (hV : V.card = t)
    (hYW : Disjoint Y W) (hYV : Disjoint Y V) : Prop :=
  have hYWc : (Y ∪ W).card = k := by
    rw [Finset.card_union_of_disjoint hYW, hY, hW]; omega
  have hYVc : (Y ∪ V).card = k := by
    rw [Finset.card_union_of_disjoint hYV, hY, hV]; omega
  ∀ a (ha : a ∈ Y),
    setFunAt f hYWc (Finset.mem_union_left W ha) =
      setFunAt f hYVc (Finset.mem_union_left V ha)

/-- Conditional acceptance probability of Test 3 / Test 4 (`Z_set(t)`) given disjoint `W, X`. -/
def zSetPassGivenWX {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) : ℝ :=
  let ySets := Wᶜ.powersetCard (k - t)
  (∑ Y ∈ ySets.attach,
    let hYmem := Finset.mem_powersetCard.mp Y.2
    have hY : Y.1.card = k - t := hYmem.2
    have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦
      Finset.mem_compl.mp (hYmem.1 ha)
    cite (setAgreeOnW ht f W X Y.1 hW hX hY hXW hYW)
      (let vSets := Y.1ᶜ.powersetCard t
       ((cfilter vSets.attach fun V : {S // S ∈ vSets} ↦
         let hVmem := Finset.mem_powersetCard.mp V.2
         have hV : V.1.card = t := hVmem.2
         have hYV : Disjoint Y.1 V.1 := Finset.disjoint_right.mpr fun _ ha ↦
           Finset.mem_compl.mp (hVmem.1 ha)
         setAgreeOnY ht f W Y.1 V.1 hW hY hV hYW hYV).card : ℝ) / (vSets.card : ℝ))
      0) / (ySets.card : ℝ)

/-- Acceptance probability of Test 3 / Test 4 (the Z-test on sets with parameter `t`) on
`f : SetFun N M k`. -/
def alphaZSet {N M k : ℕ} (t : ℕ) (ht : t ≤ k) (f : SetFun N M k) : ℝ :=
  let wSets := (Finset.univ : Finset (Fin N)).powersetCard t
  (∑ W ∈ wSets.attach,
    have hW : W.1.card = t := (Finset.mem_powersetCard.mp W.2).2
    let xSets := W.1ᶜ.powersetCard (k - t)
    (∑ X ∈ xSets.attach,
      let hXmem := Finset.mem_powersetCard.mp X.2
      have hX : X.1.card = k - t := hXmem.2
      have hXW : Disjoint X.1 W.1 := Finset.disjoint_left.mpr fun _ ha ↦
        Finset.mem_compl.mp (hXmem.1 ha)
      zSetPassGivenWX ht f W.1 X.1 hW hX hXW) / (xSets.card : ℝ)) / (wSets.card : ℝ)

/-- All pairwise disjoint triples `(W, X, Y)` of subsets of `Fin N` each of size `m`. -/
@[expose] def disjointTriples (N m : ℕ) :
    Finset (Finset (Fin N) × Finset (Fin N) × Finset (Fin N)) :=
  let s := (Finset.univ : Finset (Fin N)).powersetCard m
  (s ×ˢ (s ×ˢ s)).filter fun t ↦
    Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2

/-- Acceptance predicate of Test 6 (the Triangle test) on a disjoint triple `(W, X, Y)`. -/
def triangleTriplePasses {N M k : ℕ} (hk : 2 * (k / 2) = k) (f : SetFun N M k)
    (W X Y : Finset (Fin N))
    (hW : W.card = k / 2) (hX : X.card = k / 2) (hY : Y.card = k / 2)
    (hWX : Disjoint W X) (hWY : Disjoint W Y) (hXY : Disjoint X Y) : Prop :=
  have hXWc : (X ∪ W).card = k := by rw [Finset.card_union_of_disjoint hWX.symm, hX, hW]; omega
  have hYWc : (Y ∪ W).card = k := by rw [Finset.card_union_of_disjoint hWY.symm, hY, hW]; omega
  have hXYc : (X ∪ Y).card = k := by rw [Finset.card_union_of_disjoint hXY, hX, hY]; omega
  (∀ a (ha : a ∈ W),
    setFunAt f hXWc (Finset.mem_union_right X ha) =
      setFunAt f hYWc (Finset.mem_union_right Y ha)) ∧
  (∀ a (ha : a ∈ Y),
    setFunAt f hXYc (Finset.mem_union_right X ha) =
      setFunAt f hYWc (Finset.mem_union_left W ha)) ∧
  (∀ a (ha : a ∈ X),
    setFunAt f hXWc (Finset.mem_union_left W ha) =
      setFunAt f hXYc (Finset.mem_union_left Y ha))

/-- Acceptance probability of Test 6 (the Triangle test on sets, for even `k = 2 * m`). -/
def alphaTriangleSet {N M k : ℕ} (hk : 2 * (k / 2) = k) (f : SetFun N M k) : ℝ :=
  let m := k / 2
  let triples := disjointTriples N m
  ((cfilter triples.attach fun t : {p // p ∈ triples} ↦
    let W : Finset (Fin N) := t.1.1
    let X : Finset (Fin N) := t.1.2.1
    let Y : Finset (Fin N) := t.1.2.2
    have hm := Finset.mem_filter.mp t.2
    have hW : W.card = m := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
    have hX : X.card = m :=
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hm.1).2).1).2
    have hY : Y.card = m :=
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hm.1).2).2).2
    triangleTriplePasses hk f W X Y hW hX hY hm.2.1 hm.2.2.1 hm.2.2.2).card : ℝ) /
    (triples.card : ℝ)

/-! ### Correlated Distributions (Definitions 13 & 32) -/

/-- Point mass of `(x, J)` under the `ρ`-correlated distribution `N_ρ(y)` (Definition 13). -/
def rhoCorrWeight {ι : Type*} [Fintype ι] {N : ℕ}
    (ρ : ℝ) (y x : ι → Fin N) (J : Finset ι) : ℝ :=
  if ∀ i ∈ J, x i = y i then
    ρ ^ J.card * (1 - ρ) ^ (Fintype.card ι - J.card) / (N : ℝ) ^ (Fintype.card ι - J.card)
  else 0

/-- Expectation of `φ x J` over `(x, J) ~ N_ρ(y)`. -/
def rhoCorrExpect {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (y : ι → Fin N) (φ : (ι → Fin N) → Finset ι → ℝ) : ℝ :=
  ∑ J : Finset ι, ∑ x : ι → Fin N, rhoCorrWeight ρ y x J * φ x J

/-- Probability of an event `E x J` over `(x, J) ~ N_ρ(y)`. -/
def rhoCorrProb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (y : ι → Fin N) (E : (ι → Fin N) → Finset ι → Prop) : ℝ :=
  rhoCorrExpect ρ y (fun x J ↦ cite (E x J) 1 0)

theorem rhoCorrWeight_nonneg {ι : Type*} [Fintype ι] {N : ℕ}
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (y x : ι → Fin N) (J : Finset ι) :
    0 ≤ rhoCorrWeight ρ y x J := by
  unfold rhoCorrWeight
  split_ifs
  · positivity
  · exact le_rfl

/-- Sum of `rhoCorrWeight ρ y x J` over all `x` for a fixed subset `J` equals
`ρ ^ |J| * (1 - ρ) ^ (|ι| - |J|)`. -/
theorem sum_rhoCorrWeight_x {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : 0 < N)
    (ρ : ℝ) (y : ι → Fin N) (J : Finset ι) :
    ∑ x : ι → Fin N, rhoCorrWeight ρ y x J =
      ρ ^ J.card * (1 - ρ) ^ (Fintype.card ι - J.card) := by
  have hsum :
      ∑ x : ι → Fin N, rhoCorrWeight ρ y x J =
        ((Finset.univ.filter fun x : ι → Fin N ↦ ∀ i ∈ J, x i = y i).card : ℝ) *
          (ρ ^ J.card * (1 - ρ) ^ (Fintype.card ι - J.card) /
            (N : ℝ) ^ (Fintype.card ι - J.card)) := by
    calc ∑ x : ι → Fin N, rhoCorrWeight ρ y x J
        = ∑ x ∈ Finset.univ.filter (fun x : ι → Fin N ↦ ∀ i ∈ J, x i = y i),
            (ρ ^ J.card * (1 - ρ) ^ (Fintype.card ι - J.card) /
              (N : ℝ) ^ (Fintype.card ι - J.card)) := by
          rw [Finset.sum_filter]
          unfold rhoCorrWeight
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases h : ∀ i ∈ J, x i = y i <;> simp [h]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hcard :
      (Finset.univ.filter fun x : ι → Fin N ↦ ∀ i ∈ J, x i = y i).card =
        N ^ (Fintype.card ι - J.card) := by
    let e : {x : ι → Fin N // ∀ i ∈ J, x i = y i} ≃ ({i : ι // i ∉ J} → Fin N) :=
      { toFun := fun x i ↦ x.1 i.1
        invFun := fun w ↦ ⟨fun i ↦ if h : i ∈ J then y i else w ⟨i, h⟩, fun i hi ↦ by simp [hi]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          ext i; by_cases h : i ∈ J <;> simp [h, hx]
        right_inv := fun w ↦ by
          funext ⟨i, hi⟩; simp [hi] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [hcard]
  have hden : ((N : ℝ) ^ (Fintype.card ι - J.card)) ≠ 0 := by positivity
  push_cast
  field_simp [hden]

/-- `rhoCorrWeight ρ y` is a probability distribution on `(ι → Fin N) × Finset ι`. -/
theorem sum_rhoCorrWeight {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : 0 < N)
    (ρ : ℝ) (y : ι → Fin N) :
    ∑ J : Finset ι, ∑ x : ι → Fin N, rhoCorrWeight ρ y x J = 1 := by
  simp_rw [sum_rhoCorrWeight_x hN ρ y]
  have h := Fintype.sum_pow_mul_eq_add_pow (ι := ι) ρ (1 - ρ)
  rw [add_sub_cancel, one_pow] at h
  convert h using 2

/-- Point mass of `(x, J)` under the almost `ρ`-correlated distribution `A_ρ(y)` (Definition 32). -/
def almostRhoCorrWeight {ι : Type*} [Fintype ι] {N : ℕ}
    (ρ : ℝ) (y x : ι → Fin N) (J : Finset ι) : ℝ :=
  if J.Nonempty ∧ ∀ i ∈ J, x i = y i then
    (J.card : ℝ) / (Fintype.card ι : ℝ) * ρ ^ (J.card - 1) *
      (1 - ρ) ^ (Fintype.card ι - J.card) / (N : ℝ) ^ (Fintype.card ι - J.card)
  else 0

/-- Probability of an event `E x J` over `(x, J) ~ A_ρ(y)`. -/
def almostRhoCorrProb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (y : ι → Fin N) (E : (ι → Fin N) → Finset ι → Prop) : ℝ :=
  ∑ J : Finset ι, ∑ x : ι → Fin N,
    cite (E x J) (almostRhoCorrWeight ρ y x J) 0

theorem almostRhoCorrWeight_nonneg {ι : Type*} [Fintype ι] {N : ℕ}
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (y x : ι → Fin N) (J : Finset ι) :
    0 ≤ almostRhoCorrWeight ρ y x J := by
  unfold almostRhoCorrWeight
  split_ifs
  · positivity
  · exact le_rfl

/-- Pointwise density comparison used in Claim 33: whenever `|J| ≤ 2 * ρ * |ι|`,
`A_ρ(y)(x, J) ≤ 2 * N_ρ(y)(x, J)`. -/
theorem almostRhoCorrWeight_le_two_mul_rhoCorrWeight {ι : Type*} [Fintype ι] {N : ℕ}
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (y x : ι → Fin N) (J : Finset ι)
    (hJ : (J.card : ℝ) ≤ 2 * ρ * (Fintype.card ι : ℝ)) :
    almostRhoCorrWeight ρ y x J ≤ 2 * rhoCorrWeight ρ y x J := by
  unfold almostRhoCorrWeight rhoCorrWeight
  by_cases hcond : J.Nonempty ∧ ∀ i ∈ J, x i = y i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
      ite_eq_left_of_eq_true _ _ (eq_true hcond.2)]
    have hpos : 0 < J.card := hcond.1.card_pos
    have hι : 0 < Fintype.card ι := lt_of_lt_of_le hpos (Finset.card_le_univ J)
    have hρpow : ρ ^ J.card = ρ * ρ ^ (J.card - 1) := by
      cases hc : J.card with
      | zero => omega
      | succ m => simp [pow_succ']
    have hfactor : (J.card : ℝ) / (Fintype.card ι : ℝ) ≤ 2 * ρ := by
      rw [div_le_iff₀ (by positivity)]
      exact hJ
    have h1m : 0 ≤ (1 - ρ) ^ (Fintype.card ι - J.card) / (N : ℝ) ^ (Fintype.card ι - J.card) := by
      have : 0 ≤ 1 - ρ := by linarith
      positivity
    calc (J.card : ℝ) / (Fintype.card ι : ℝ) * ρ ^ (J.card - 1) *
          (1 - ρ) ^ (Fintype.card ι - J.card) / (N : ℝ) ^ (Fintype.card ι - J.card)
        = ((J.card : ℝ) / (Fintype.card ι : ℝ)) *
          (ρ ^ (J.card - 1) * ((1 - ρ) ^ (Fintype.card ι - J.card) /
            (N : ℝ) ^ (Fintype.card ι - J.card))) := by ring
      _ ≤ (2 * ρ) * (ρ ^ (J.card - 1) * ((1 - ρ) ^ (Fintype.card ι - J.card) /
            (N : ℝ) ^ (Fintype.card ι - J.card))) :=
          mul_le_mul_of_nonneg_right hfactor (mul_nonneg (by positivity) h1m)
      _ = 2 * (ρ ^ J.card * (1 - ρ) ^ (Fintype.card ι - J.card) /
            (N : ℝ) ^ (Fintype.card ι - J.card)) := by rw [hρpow]; ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    have hnn : 0 ≤ rhoCorrWeight ρ y x J := rhoCorrWeight_nonneg hρ0.le hρ1 y x J
    unfold rhoCorrWeight at hnn
    linarith

/-! ### Section 3: Restrictions, Excellence, and Local Averaging (Defs 17–20, 22–23, 25, 30) -/

/-- A restriction `τ = (A, r, γ)` with `|A| = t`, `r : A → Fin N`, `γ : A → Fin M`. -/
@[ext] structure Restriction (k N M t : ℕ) where
  /-- Coordinate subset of size `t`. -/
  A : Finset (Fin k)
  /-- Cardinality proof `|A| = t`. -/
  hA : A.card = t
  /-- Fixed input values on `A`. -/
  r : A → Fin N
  /-- Fixed output values on `A`. -/
  γ : A → Fin M

/-- The restriction generated by `(A, x)` under `f`: `τ = (A, x|_A, f(x)|_A)` (Definition 18). -/
@[expose] def mkRestriction {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    (A : Finset (Fin k)) (hA : A.card = t) (x : Fin k → Fin N) : Restriction k N M t where
  A := A
  hA := hA
  r := restrictTuple A x
  γ := restrictTuple A (f x)

/-- Consistent strings `V_τ = {w : Aᶜ → Fin N | f(r, w)|_A = γ}` (Definition 17). -/
def consistentStrings {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    (τ : Restriction k N M t) : Finset ((τ.Aᶜ : Finset (Fin k)) → Fin N) :=
  Finset.univ.filter fun w ↦ restrictTuple τ.A (f (glueTuple τ.A τ.r w)) = τ.γ

/-- Density of `V_τ` inside `[N]^(Aᶜ)`. -/
def consistentDensity {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    (τ : Restriction k N M t) : ℝ :=
  ((consistentStrings f τ).card : ℝ) / ((N : ℝ) ^ (k - t))

/-- A restriction `τ` is good if `Pr_w[w ∈ V_τ] ≥ ε / 2` (Definition 19). -/
def IsGoodRestriction {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (ε : ℝ)
    (τ : Restriction k N M t) : Prop :=
  ε / 2 ≤ consistentDensity f τ

/-- Restricted function `h_τ(w) = f(r, w)|_{Aᶜ}` (Definition 22). -/
@[expose] def restrictedFun {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    (τ : Restriction k N M t) (w : (τ.Aᶜ : Finset (Fin k)) → Fin N) :
    (τ.Aᶜ : Finset (Fin k)) → Fin M :=
  restrictTuple τ.Aᶜ (f (glueTuple τ.A τ.r w))

/-- A restriction `τ` is a DP restriction if it is good and there exist coordinate functions
`g_i : Fin N → Fin M` (`i ∈ Aᶜ`) with `Pr[h_τ(w) ≉_{λ k} g(w) | w ∈ V_τ] ≤ ε^2` (Definition 20).
-/
def IsDPRestriction {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (ε lam : ℝ)
    (τ : Restriction k N M t) : Prop :=
  IsGoodRestriction f ε τ ∧
  ∃ g : (τ.Aᶜ : Finset (Fin k)) → Fin N → Fin M,
    ((cfilter (consistentStrings f τ) fun w ↦
      notApproxEq (lam * k) (restrictedFun f τ w) (fun i ↦ g i (w i))).card : ℝ) /
      ((consistentStrings f τ).card : ℝ) ≤ ε ^ 2

/-- Probability of a restriction predicate `P` under the test distribution `D` (Definition 18):
pick uniform `A` of size `t` and uniform `x : Fin k → Fin N`, form `τ = (A, x|_A, f(x)|_A)`. -/
def restrictionDistProb {k N M : ℕ} (t : ℕ)
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    (P : Restriction k N M t → Prop) : ℝ :=
  let sets := (Finset.univ : Finset (Fin k)).powersetCard t
  (∑ A ∈ sets.attach,
    have hA : A.1.card = t := (Finset.mem_powersetCard.mp A.2).2
    uniformProb (fun x : Fin k → Fin N ↦ P (mkRestriction f A.1 hA x))) / (sets.card : ℝ)

/-- Inconsistency probability of `h_τ` inside `V_τ` at correlation `ρ` and distance threshold
`α * k`: `Pr_{w, (v, J) ~ N_ρ(w)}[w, v ∈ V_τ ∧ h_τ(w)_J ≉_{α k} h_τ(v)_J]` (Equation (5)). -/
def restrictionInconsistency {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (τ : Restriction k N M t)
    (ρ α : ℝ) : ℝ :=
  uniformAvg fun w : (τ.Aᶜ : Finset (Fin k)) → Fin N ↦
    if w ∈ consistentStrings f τ then
      rhoCorrProb ρ w (fun v J ↦
        v ∈ consistentStrings f τ ∧
          notApproxEqOn J (α * k) (restrictedFun f τ w) (restrictedFun f τ v))
    else 0

/-- An excellent restriction (Definition 23): good, and for every rational `ρ = a / b` with
`0 < a < b ≤ k`, `restrictionInconsistency f τ ρ α ≤ (9 / 10) ^ (α * k / 2)`. -/
def IsExcellentRestriction {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (ε α : ℝ)
    (τ : Restriction k N M t) : Prop :=
  IsGoodRestriction f ε τ ∧
  ∀ a b : ℕ, 0 < a → a < b → b ≤ k →
    restrictionInconsistency f τ ((a : ℝ) / (b : ℝ)) α ≤
      ((9 : ℝ) / 10) ^ (α * (k : ℝ) / 2)

/-- Local averaging operator `P_ρ h` (Definition 25): for each `w` and coordinate `i`, takes the
plurality of `h(v)_i` over `(v, J) ~ N_ρ(w)` restricted to `v ∈ V` and `v_i = w_i`. -/
def localAvgOp {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ} [NeZero M]
    (ρ : ℝ) (V : Finset (ι → Fin N))
    (h : (ι → Fin N) → (ι → Fin M)) (w : ι → Fin N) : ι → Fin M :=
  fun i ↦
    argmaxWeight (fun β : Fin M ↦
      ∑ J : Finset ι, ∑ v : ι → Fin N,
        if v ∈ V ∧ v i = w i ∧ h v i = β then rhoCorrWeight ρ w v J else 0)

/-- Candidate direct product function `g^τ` defined by coordinate-wise plurality of
`P_{3/4} h_τ` (Definition 30). -/
def candidateProductFun {k N M t : ℕ} [NeZero M]
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    (τ : Restriction k N M t) : (τ.Aᶜ : Finset (Fin k)) → Fin N → Fin M :=
  fun i b ↦
    argmaxWeight (fun β : Fin M ↦
      (((Finset.univ : Finset ((τ.Aᶜ : Finset (Fin k)) → Fin N)).filter fun w ↦
        w i = b ∧ localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) w i = β).card :
        ℝ))

/-! ### Section 4: Set-Setting Good and DP Pairs (Definitions 35 & 36) -/

/-- A disjoint pair `(X, W)` with `|W| = t`, `|X| = k - t` is good with parameters `(ε, η)`
if `Pr_Y[f(X ∪ W)_W = f(Y ∪ W)_W | Y ∩ W = ∅] > (ε / 2) * η` (Definition 35). -/
def IsGoodPair {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k) (ε η : ℝ)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) : Prop :=
  let ySets := Wᶜ.powersetCard (k - t)
  (ε / 2) * η <
    ((cfilter ySets.attach fun Y : {S // S ∈ ySets} ↦
      let hYmem := Finset.mem_powersetCard.mp Y.2
      have hY : Y.1.card = k - t := hYmem.2
      have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦
        Finset.mem_compl.mp (hYmem.1 ha)
      setAgreeOnW ht f W X Y.1 hW hX hY hXW hYW).card : ℝ) / (ySets.card : ℝ)

/-- A disjoint pair `(X, W)` is a DP pair with threshold `3 * α * k` (Definition 36). -/
def IsDPPair {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k) (ε η α : ℝ)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) : Prop :=
  IsGoodPair ht f ε η W X hW hX hXW ∧
  ∃ g : Fin N → Fin M,
    let ySets := Wᶜ.powersetCard (k - t)
    let goodY := cfilter ySets.attach fun Y : {S // S ∈ ySets} ↦
      let hYmem := Finset.mem_powersetCard.mp Y.2
      have hY : Y.1.card = k - t := hYmem.2
      have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦
        Finset.mem_compl.mp (hYmem.1 ha)
      setAgreeOnW ht f W X Y.1 hW hX hY hXW hYW
    ((cfilter goodY fun Y : {S // S ∈ ySets} ↦
      let hYmem := Finset.mem_powersetCard.mp Y.2
      have hY : Y.1.card = k - t := hYmem.2
      have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦
        Finset.mem_compl.mp (hYmem.1 ha)
      have hYWc : (Y.1 ∪ W).card = k := by
        rw [Finset.card_union_of_disjoint hYW, hY, hW]; omega
      3 * α * (k : ℝ) <
        ((Y.1.attach.filter fun a ↦
          setFunAt f hYWc (Finset.mem_union_left W a.2) ≠ g a.1).card : ℝ)).card : ℝ) /
      (goodY.card : ℝ) ≤ 2 * ε ^ 2

/-! ### Section 5: Tuple Consistency and Dense Agreement (Defs 38–39, 42, 46–47, 49, 55) -/

/-- The family `A_x` of subsets `A ⊆ Fin k` of size `t` where Test 1 passes with prob `≥ ε / 3`
given `(A, x)` and `τ = (A, x|_A, f(x)|_A)` is excellent (Definition 38). -/
def goodTupleSets {k N M : ℕ} (t : ℕ)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (ε α : ℝ)
    (x : Fin k → Fin N) : Finset (Finset (Fin k)) :=
  cfilter ((Finset.univ : Finset (Fin k)).powersetCard t) fun A ↦
    if hA : A.card = t then
      ε / 3 ≤ zTestPassGivenAX t A f x ∧
        IsExcellentRestriction f ε α (mkRestriction f A hA x)
    else False

/-- Two restricted direct product functions `g₁` on `A₁ᶜ` and `g₂` on `A₂ᶜ` are `lam`-consistent
if `Pr_{i ∈ (A₁ ∪ A₂)ᶜ, u ∈ Fin N}[g₁ i u ≠ g₂ i u] ≤ 60 * lam` (Definition 39). -/
def ConsistentProductFuns {k N M : ℕ} (lam : ℝ)
    (A₁ A₂ : Finset (Fin k))
    (g₁ : (A₁ᶜ : Finset (Fin k)) → Fin N → Fin M)
    (g₂ : (A₂ᶜ : Finset (Fin k)) → Fin N → Fin M) : Prop :=
  let S := (A₁ ∪ A₂)ᶜ
  (∑ i ∈ S.attach,
    ((Finset.univ.filter fun u : Fin N ↦
      g₁ ⟨i.1, Finset.mem_compl.mpr fun h ↦
        (Finset.mem_compl.mp i.2) (Finset.mem_union_left A₂ h)⟩ u ≠
      g₂ ⟨i.1, Finset.mem_compl.mpr fun h ↦
        (Finset.mem_compl.mp i.2) (Finset.mem_union_right A₁ h)⟩ u).card : ℝ) / (N : ℝ)) /
    (S.card : ℝ) ≤ 60 * lam

/-- Set `Z_A` of inputs `z ∈ [N]^k` consistent with `g_A` on `Aᶜ` up to `20 * lam * k`
(Definition 42). -/
def consistentInputs {k N M : ℕ} (lam : ℝ)
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    (A : Finset (Fin k)) (gA : (Aᶜ : Finset (Fin k)) → Fin N → Fin M) :
    Finset (Fin k → Fin N) :=
  cfilter Finset.univ fun z ↦
    approxEq (20 * lam * (k : ℝ)) (restrictTuple Aᶜ (f z)) (fun i ↦ gA i (z i.1))

/-- Difference `Δ(f_{S₁}, f_{S₂})` between two local functions on subsets `S₁, S₂` with respect
to a bounded distance `dist : α → α → ℝ` (Definition 46). -/
def denseDiff {k : ℕ} {α : Type*} (dist : α → α → ℝ)
    {S₁ S₂ : Finset (Fin k)} (f₁ : S₁ → α) (f₂ : S₂ → α) : ℝ :=
  (∑ i ∈ (S₁ ∩ S₂).attach,
    dist (f₁ ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
      (f₂ ⟨i.1, (Finset.mem_inter.mp i.2).2⟩)) / ((S₁ ∩ S₂).card : ℝ)

/-- Difference `Δ(f_S, g)` between a local function `f_S` and a global function `g : Fin k → α`
(Definition 46). -/
def denseDiffGlobal {k : ℕ} {α : Type*} (dist : α → α → ℝ)
    {S : Finset (Fin k)} (fS : S → α) (g : Fin k → α) : ℝ :=
  (∑ i ∈ S.attach, dist (fS i) (g i.1)) / (S.card : ℝ)

/-- Agreement `agree_α(F)` of a collection of local functions `F` on `s`-subsets of `Fin k`
(Definition 47). -/
def denseAgree {k s : ℕ} {α : Type*} (dist : α → α → ℝ)
    (F : ∀ S : {S : Finset (Fin k) // S.card = s}, S.1 → α) (thresh : ℝ) : ℝ :=
  uniformProb (fun p : {S : Finset (Fin k) // S.card = s} × {S : Finset (Fin k) // S.card = s} ↦
    denseDiff dist (F p.1) (F p.2) < thresh)

/-- Strong edge `S₁ - S₂` in the dense agreement graph: `Δ(f_{S₁}, f_{S₂}) < thresh`
(Definition 49.1). -/
@[expose] def IsStrongEdge {k s : ℕ} {α : Type*} (dist : α → α → ℝ)
    (F : ∀ S : {S : Finset (Fin k) // S.card = s}, S.1 → α) (thresh : ℝ)
    (S₁ S₂ : {S : Finset (Fin k) // S.card = s}) : Prop :=
  denseDiff dist (F S₁) (F S₂) < thresh

/-- Weak edge `S₁ ~ S₂` in the dense agreement graph: `Δ(f_{S₁}, f_{S₂}) < 60 * thresh`
(Definition 49.2). -/
@[expose] def IsWeakEdge {k s : ℕ} {α : Type*} (dist : α → α → ℝ)
    (F : ∀ S : {S : Finset (Fin k) // S.card = s}, S.1 → α) (thresh : ℝ)
    (S₁ S₂ : {S : Finset (Fin k) // S.card = s}) : Prop :=
  denseDiff dist (F S₁) (F S₂) < 60 * thresh

/-- Set `Z_A^g` of inputs consistent with both `A` and global product function `g` up to
`2 * δ * k` (Definition 55). -/
def consistentInputsGlobal {k N M : ℕ} (lam δ : ℝ)
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    (A : Finset (Fin k)) (gA : (Aᶜ : Finset (Fin k)) → Fin N → Fin M)
    (g : Fin k → Fin N → Fin M) : Finset (Fin k → Fin N) :=
  cfilter (consistentInputs lam f A gA) fun z ↦
    approxEq (2 * δ * (k : ℝ)) (fun i ↦ gA i (z i.1)) (fun i ↦ g i.1 (z i.1))

/-! ### Section 6: Closeness and Farness (Definition 58) -/

/-- Two functions `f₁, f₂ : [N]^k → [M]^k` are `(ε, δ)`-close if
`Pr_x[f₁(x) ≈_{δ k} f₂(x)] ≥ ε` (Definition 58). -/
def IsEpsDeltaClose {k N M : ℕ} (ε δ : ℝ)
    (f₁ f₂ : (Fin k → Fin N) → (Fin k → Fin M)) : Prop :=
  ε ≤ uniformProb (fun x ↦ approxEq (δ * (k : ℝ)) (f₁ x) (f₂ x))

/-- A function `f : [N]^k → [M]^k` is `(ε, δ)`-far from every direct product function
(Definition 58). -/
def IsEpsDeltaFar {k N M : ℕ} (ε δ : ℝ)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) : Prop :=
  ∀ g : Fin k → Fin N → Fin M, ¬ IsEpsDeltaClose ε δ f (evalDirectProduct g)

/-- A set function `f : binom([N], k) → [M]^k` is `(ε, δ)`-close to a global function
`g : Fin N → Fin M`. -/
def IsSetEpsDeltaClose {N M k : ℕ} (ε δ : ℝ)
    (f : SetFun N M k) (g : Fin N → Fin M) : Prop :=
  ε ≤ uniformProb (fun S : KSubset N k ↦ setApproxEq (δ * (k : ℝ)) f g S)

/-- A set function `f : binom([N], k) → [M]^k` is `(ε, δ)`-far from every global function
`g : Fin N → Fin M`. -/
def IsSetEpsDeltaFar {N M k : ℕ} (ε δ : ℝ) (f : SetFun N M k) : Prop :=
  ∀ g : Fin N → Fin M, ¬ IsSetEpsDeltaClose ε δ f g

/-! ### Semantic API Lemmas for Downstream Modules -/

theorem uniformProb_eq {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    uniformProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uniformProb
  rw [cfilter_eq_filter]

theorem rhoCorrWeight_eq {ι : Type*} [Fintype ι] {N : ℕ}
    (ρ : ℝ) (y x : ι → Fin N) (J : Finset ι) :
    rhoCorrWeight ρ y x J =
      if ∀ i ∈ J, x i = y i then
        ρ ^ J.card * (1 - ρ) ^ (Fintype.card ι - J.card) / (N : ℝ) ^ (Fintype.card ι - J.card)
      else 0 := by rfl

theorem rhoCorrExpect_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (y : ι → Fin N) (φ : (ι → Fin N) → Finset ι → ℝ) :
    rhoCorrExpect ρ y φ = ∑ J : Finset ι, ∑ x : ι → Fin N, rhoCorrWeight ρ y x J * φ x J := by
  rfl

theorem rhoCorrProb_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (y : ι → Fin N) (E : (ι → Fin N) → Finset ι → Prop) [∀ x J, Decidable (E x J)] :
    rhoCorrProb ρ y E =
      ∑ J : Finset ι, ∑ x : ι → Fin N, if E x J then rhoCorrWeight ρ y x J else 0 := by
  unfold rhoCorrProb rhoCorrExpect
  refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [cite_eq_ite]
  split_ifs <;> simp

theorem almostRhoCorrWeight_eq {ι : Type*} [Fintype ι] {N : ℕ}
    (ρ : ℝ) (y x : ι → Fin N) (J : Finset ι) :
    almostRhoCorrWeight ρ y x J =
      if J.Nonempty ∧ ∀ i ∈ J, x i = y i then
        (J.card : ℝ) / (Fintype.card ι : ℝ) * ρ ^ (J.card - 1) *
          (1 - ρ) ^ (Fintype.card ι - J.card) / (N : ℝ) ^ (Fintype.card ι - J.card)
      else 0 := by rfl

theorem almostRhoCorrProb_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (y : ι → Fin N) (E : (ι → Fin N) → Finset ι → Prop) [∀ x J, Decidable (E x J)] :
    almostRhoCorrProb ρ y E =
      ∑ J : Finset ι, ∑ x : ι → Fin N, if E x J then almostRhoCorrWeight ρ y x J else 0 := by
  unfold almostRhoCorrProb
  refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  exact cite_eq_ite _ _ _

theorem mem_consistentStrings {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    (τ : Restriction k N M t) (w : (τ.Aᶜ : Finset (Fin k)) → Fin N) :
    w ∈ consistentStrings f τ ↔ restrictTuple τ.A (f (glueTuple τ.A τ.r w)) = τ.γ := by
  simp [consistentStrings]

theorem consistentDensity_eq {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (τ : Restriction k N M t) :
    consistentDensity f τ = ((consistentStrings f τ).card : ℝ) / ((N : ℝ) ^ (k - t)) := by rfl

theorem isGoodRestriction_iff {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (ε : ℝ) (τ : Restriction k N M t) :
    IsGoodRestriction f ε τ ↔ ε / 2 ≤ consistentDensity f τ := by rfl

theorem isDPRestriction_iff {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (ε lam : ℝ) (τ : Restriction k N M t) :
    IsDPRestriction f ε lam τ ↔
      IsGoodRestriction f ε τ ∧
      ∃ g : (τ.Aᶜ : Finset (Fin k)) → Fin N → Fin M,
        ((cfilter (consistentStrings f τ) fun w ↦
          notApproxEq (lam * k) (restrictedFun f τ w) (fun i ↦ g i (w i))).card : ℝ) /
          ((consistentStrings f τ).card : ℝ) ≤ ε ^ 2 := by rfl

theorem isExcellentRestriction_iff {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (ε α : ℝ) (τ : Restriction k N M t) :
    IsExcellentRestriction f ε α τ ↔
      IsGoodRestriction f ε τ ∧
      ∀ a b : ℕ, 0 < a → a < b → b ≤ k →
        restrictionInconsistency f τ ((a : ℝ) / (b : ℝ)) α ≤
          ((9 : ℝ) / 10) ^ (α * (k : ℝ) / 2) := by rfl

theorem restrictionDistProb_eq {k N M : ℕ} (t : ℕ)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (P : Restriction k N M t → Prop) :
    restrictionDistProb t f P =
      (∑ A ∈ ((Finset.univ : Finset (Fin k)).powersetCard t).attach,
        have hA : A.1.card = t := (Finset.mem_powersetCard.mp A.2).2
        uniformProb (fun x : Fin k → Fin N ↦ P (mkRestriction f A.1 hA x))) /
        (((Finset.univ : Finset (Fin k)).powersetCard t).card : ℝ) := by rfl

theorem restrictionInconsistency_eq {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (τ : Restriction k N M t) (ρ α : ℝ) :
    restrictionInconsistency f τ ρ α =
      uniformAvg fun w : (τ.Aᶜ : Finset (Fin k)) → Fin N ↦
        if w ∈ consistentStrings f τ then
          rhoCorrProb ρ w (fun v J ↦
            v ∈ consistentStrings f τ ∧
              notApproxEqOn J (α * k) (restrictedFun f τ w) (restrictedFun f τ v))
        else 0 := by rfl

theorem localAvgOp_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ} [NeZero M]
    (ρ : ℝ) (V : Finset (ι → Fin N))
    (h : (ι → Fin N) → (ι → Fin M)) (w : ι → Fin N) (i : ι) :
    localAvgOp ρ V h w i =
      argmaxWeight (fun β : Fin M ↦
        ∑ J : Finset ι, ∑ v : ι → Fin N,
          if v ∈ V ∧ v i = w i ∧ h v i = β then rhoCorrWeight ρ w v J else 0) := by rfl

theorem candidateProductFun_eq {k N M t : ℕ} [NeZero M]
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (τ : Restriction k N M t)
    (i : (τ.Aᶜ : Finset (Fin k))) (b : Fin N) :
    candidateProductFun f τ i b =
      argmaxWeight (fun β : Fin M ↦
        (((Finset.univ : Finset ((τ.Aᶜ : Finset (Fin k)) → Fin N)).filter fun w ↦
          w i = b ∧ localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) w i = β).card :
          ℝ)) := by rfl

theorem alphaV_eq {k N M : ℕ} (t : ℕ) (f : (Fin k → Fin N) → (Fin k → Fin M)) :
    alphaV t f =
      (∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard t,
        ((∑ r : A → Fin N,
          ((Finset.univ : Finset (((Aᶜ : Finset (Fin k)) → Fin N) ×
              ((Aᶜ : Finset (Fin k)) → Fin N))).filter
            (fun p ↦ restrictTuple A (f (glueTuple A r p.1)) =
              restrictTuple A (f (glueTuple A r p.2)))).card : ℕ) : ℝ) /
          ((N : ℝ) ^ t * (N : ℝ) ^ (k - t) * (N : ℝ) ^ (k - t))) /
      (((Finset.univ : Finset (Fin k)).powersetCard t).card : ℝ) := by rfl

theorem zTestPassGivenABX_eq {k N M : ℕ} (A B : Finset (Fin k))
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (x : Fin k → Fin N) :
    zTestPassGivenABX A B f x =
      ((∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
        let y := glueTuple A (restrictTuple A x) w
        if restrictTuple A (f x) = restrictTuple A (f y) then
          ((Finset.univ : Finset ((Bᶜ : Finset (Fin k)) → Fin N)).filter
            (fun u ↦
              let z := glueTuple B (restrictTuple B y) u
              restrictTuple B (f z) = restrictTuple B (f y))).card
        else 0 : ℕ) : ℝ) / ((N : ℝ) ^ (k - A.card) * (N : ℝ) ^ (k - B.card)) := by rfl

theorem alphaZTwo_eq {k N M : ℕ} (t₁ t₂ : ℕ) (f : (Fin k → Fin N) → (Fin k → Fin M)) :
    alphaZTwo t₁ t₂ f =
      (∑ p ∈ disjointPairs k t₁ t₂, uniformAvg (fun x ↦ zTestPassGivenABX p.1 p.2 f x)) /
        ((disjointPairs k t₁ t₂).card : ℝ) := by rfl

theorem zTestPassGivenAX_eq {k N M : ℕ} (t : ℕ) (A : Finset (Fin k))
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (x : Fin k → Fin N) :
    zTestPassGivenAX t A f x =
      (∑ B ∈ Aᶜ.powersetCard t, zTestPassGivenABX A B f x) / ((Aᶜ.powersetCard t).card : ℝ) := by
  rfl

theorem mem_goodTupleSets {k N M : ℕ} (t : ℕ)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (ε α : ℝ) (x : Fin k → Fin N) (A : Finset (Fin k)) :
    A ∈ goodTupleSets t f ε α x ↔
      ∃ hA : A.card = t,
        ε / 3 ≤ zTestPassGivenAX t A f x ∧
          IsExcellentRestriction f ε α (mkRestriction f A hA x) := by
  unfold goodTupleSets
  simp only [mem_cfilter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hA, h⟩
    simp only [hA, ↓reduceDIte] at h
    exact ⟨hA, h⟩
  · rintro ⟨hA, h⟩
    refine ⟨hA, ?_⟩
    simpa [hA] using h

theorem consistentProductFuns_iff {k N M : ℕ} (lam : ℝ)
    (A₁ A₂ : Finset (Fin k))
    (g₁ : (A₁ᶜ : Finset (Fin k)) → Fin N → Fin M)
    (g₂ : (A₂ᶜ : Finset (Fin k)) → Fin N → Fin M) :
    ConsistentProductFuns lam A₁ A₂ g₁ g₂ ↔
      (∑ i ∈ (A₁ ∪ A₂)ᶜ.attach,
        ((Finset.univ.filter fun u : Fin N ↦
          g₁ ⟨i.1, Finset.mem_compl.mpr fun h ↦
            (Finset.mem_compl.mp i.2) (Finset.mem_union_left A₂ h)⟩ u ≠
          g₂ ⟨i.1, Finset.mem_compl.mpr fun h ↦
            (Finset.mem_compl.mp i.2) (Finset.mem_union_right A₁ h)⟩ u).card : ℝ) / (N : ℝ)) /
        (((A₁ ∪ A₂)ᶜ).card : ℝ) ≤ 60 * lam := by rfl

theorem mem_consistentInputs {k N M : ℕ} (lam : ℝ)
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    (A : Finset (Fin k)) (gA : (Aᶜ : Finset (Fin k)) → Fin N → Fin M) (z : Fin k → Fin N) :
    z ∈ consistentInputs lam f A gA ↔
      approxEq (20 * lam * (k : ℝ)) (restrictTuple Aᶜ (f z)) (fun i ↦ gA i (z i.1)) := by
  simp [consistentInputs]

theorem mem_consistentInputsGlobal {k N M : ℕ} (lam δ : ℝ)
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    (A : Finset (Fin k)) (gA : (Aᶜ : Finset (Fin k)) → Fin N → Fin M)
    (g : Fin k → Fin N → Fin M) (z : Fin k → Fin N) :
    z ∈ consistentInputsGlobal lam δ f A gA g ↔
      z ∈ consistentInputs lam f A gA ∧
        approxEq (2 * δ * (k : ℝ)) (fun i ↦ gA i (z i.1)) (fun i ↦ g i.1 (z i.1)) := by
  simp [consistentInputsGlobal]

theorem denseDiff_eq {k : ℕ} {α : Type*} (dist : α → α → ℝ)
    {S₁ S₂ : Finset (Fin k)} (f₁ : S₁ → α) (f₂ : S₂ → α) :
    denseDiff dist f₁ f₂ =
      (∑ i ∈ (S₁ ∩ S₂).attach,
        dist (f₁ ⟨i.1, (Finset.mem_inter.mp i.2).1⟩)
          (f₂ ⟨i.1, (Finset.mem_inter.mp i.2).2⟩)) / ((S₁ ∩ S₂).card : ℝ) := by rfl

theorem denseDiffGlobal_eq {k : ℕ} {α : Type*} (dist : α → α → ℝ)
    {S : Finset (Fin k)} (fS : S → α) (g : Fin k → α) :
    denseDiffGlobal dist fS g = (∑ i ∈ S.attach, dist (fS i) (g i.1)) / (S.card : ℝ) := by rfl

theorem denseAgree_eq {k s : ℕ} {α : Type*} (dist : α → α → ℝ)
    (F : ∀ S : {S : Finset (Fin k) // S.card = s}, S.1 → α) (thresh : ℝ) :
    denseAgree dist F thresh =
      uniformProb (fun p : {S : Finset (Fin k) // S.card = s} ×
          {S : Finset (Fin k) // S.card = s} ↦
        denseDiff dist (F p.1) (F p.2) < thresh) := by rfl

theorem setAgreeOnW_iff {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W X Y : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hY : Y.card = k - t)
    (hXW : Disjoint X W) (hYW : Disjoint Y W) :
    setAgreeOnW ht f W X Y hW hX hY hXW hYW ↔
      have hXWc : (X ∪ W).card = k := by
        rw [Finset.card_union_of_disjoint hXW, hX, hW]; omega
      have hYWc : (Y ∪ W).card = k := by
        rw [Finset.card_union_of_disjoint hYW, hY, hW]; omega
      ∀ a (ha : a ∈ W),
        setFunAt f hXWc (Finset.mem_union_right X ha) =
          setFunAt f hYWc (Finset.mem_union_right Y ha) := by rfl

theorem setAgreeOnY_iff {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W Y V : Finset (Fin N)) (hW : W.card = t) (hY : Y.card = k - t) (hV : V.card = t)
    (hYW : Disjoint Y W) (hYV : Disjoint Y V) :
    setAgreeOnY ht f W Y V hW hY hV hYW hYV ↔
      have hYWc : (Y ∪ W).card = k := by
        rw [Finset.card_union_of_disjoint hYW, hY, hW]; omega
      have hYVc : (Y ∪ V).card = k := by
        rw [Finset.card_union_of_disjoint hYV, hY, hV]; omega
      ∀ a (ha : a ∈ Y),
        setFunAt f hYWc (Finset.mem_union_left W ha) =
          setFunAt f hYVc (Finset.mem_union_left V ha) := by rfl

theorem zSetPassGivenWX_eq {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) :
    zSetPassGivenWX ht f W X hW hX hXW =
      let ySets := Wᶜ.powersetCard (k - t)
      (∑ Y ∈ ySets.attach,
        let hYmem := Finset.mem_powersetCard.mp Y.2
        have hY : Y.1.card = k - t := hYmem.2
        have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦
          Finset.mem_compl.mp (hYmem.1 ha)
        cite (setAgreeOnW ht f W X Y.1 hW hX hY hXW hYW)
          (let vSets := Y.1ᶜ.powersetCard t
           ((cfilter vSets.attach fun V : {S // S ∈ vSets} ↦
             let hVmem := Finset.mem_powersetCard.mp V.2
             have hV : V.1.card = t := hVmem.2
             have hYV : Disjoint Y.1 V.1 := Finset.disjoint_right.mpr fun _ ha ↦
               Finset.mem_compl.mp (hVmem.1 ha)
             setAgreeOnY ht f W Y.1 V.1 hW hY hV hYW hYV).card : ℝ) / (vSets.card : ℝ))
          0) / (ySets.card : ℝ) := by rfl

theorem alphaZSet_eq {N M k : ℕ} (t : ℕ) (ht : t ≤ k) (f : SetFun N M k) :
    alphaZSet t ht f =
      let wSets := (Finset.univ : Finset (Fin N)).powersetCard t
      (∑ W ∈ wSets.attach,
        have hW : W.1.card = t := (Finset.mem_powersetCard.mp W.2).2
        let xSets := W.1ᶜ.powersetCard (k - t)
        (∑ X ∈ xSets.attach,
          let hXmem := Finset.mem_powersetCard.mp X.2
          have hX : X.1.card = k - t := hXmem.2
          have hXW : Disjoint X.1 W.1 := Finset.disjoint_left.mpr fun _ ha ↦
            Finset.mem_compl.mp (hXmem.1 ha)
          zSetPassGivenWX ht f W.1 X.1 hW hX hXW) / (xSets.card : ℝ)) / (wSets.card : ℝ) := by rfl

theorem triangleTriplePasses_iff {N M k : ℕ} (hk : 2 * (k / 2) = k) (f : SetFun N M k)
    (W X Y : Finset (Fin N))
    (hW : W.card = k / 2) (hX : X.card = k / 2) (hY : Y.card = k / 2)
    (hWX : Disjoint W X) (hWY : Disjoint W Y) (hXY : Disjoint X Y) :
    triangleTriplePasses hk f W X Y hW hX hY hWX hWY hXY ↔
      have hXWc : (X ∪ W).card = k := by rw [Finset.card_union_of_disjoint hWX.symm, hX, hW]; omega
      have hYWc : (Y ∪ W).card = k := by rw [Finset.card_union_of_disjoint hWY.symm, hY, hW]; omega
      have hXYc : (X ∪ Y).card = k := by rw [Finset.card_union_of_disjoint hXY, hX, hY]; omega
      (∀ a (ha : a ∈ W),
        setFunAt f hXWc (Finset.mem_union_right X ha) =
          setFunAt f hYWc (Finset.mem_union_right Y ha)) ∧
      (∀ a (ha : a ∈ Y),
        setFunAt f hXYc (Finset.mem_union_right X ha) =
          setFunAt f hYWc (Finset.mem_union_left W ha)) ∧
      (∀ a (ha : a ∈ X),
        setFunAt f hXWc (Finset.mem_union_left W ha) =
          setFunAt f hXYc (Finset.mem_union_left Y ha)) := by rfl

theorem alphaTriangleSet_eq {N M k : ℕ} (hk : 2 * (k / 2) = k) (f : SetFun N M k) :
    alphaTriangleSet hk f =
      let m := k / 2
      let triples := disjointTriples N m
      ((cfilter triples.attach fun t : {p // p ∈ triples} ↦
        let W : Finset (Fin N) := t.1.1
        let X : Finset (Fin N) := t.1.2.1
        let Y : Finset (Fin N) := t.1.2.2
        have hm := Finset.mem_filter.mp t.2
        have hW : W.card = m := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).1).2
        have hX : X.card = m :=
          (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hm.1).2).1).2
        have hY : Y.card = m :=
          (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hm.1).2).2).2
        triangleTriplePasses hk f W X Y hW hX hY hm.2.1 hm.2.2.1 hm.2.2.2).card : ℝ) /
        (triples.card : ℝ) := by rfl

theorem isGoodPair_iff {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k) (ε η : ℝ)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) :
    IsGoodPair ht f ε η W X hW hX hXW ↔
      let ySets := Wᶜ.powersetCard (k - t)
      (ε / 2) * η <
        ((cfilter ySets.attach fun Y : {S // S ∈ ySets} ↦
          let hYmem := Finset.mem_powersetCard.mp Y.2
          have hY : Y.1.card = k - t := hYmem.2
          have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦
            Finset.mem_compl.mp (hYmem.1 ha)
          setAgreeOnW ht f W X Y.1 hW hX hY hXW hYW).card : ℝ) / (ySets.card : ℝ) := by rfl

theorem isDPPair_iff {N M k t : ℕ} (ht : t ≤ k) (f : SetFun N M k) (ε η α : ℝ)
    (W X : Finset (Fin N)) (hW : W.card = t) (hX : X.card = k - t) (hXW : Disjoint X W) :
    IsDPPair ht f ε η α W X hW hX hXW ↔
      IsGoodPair ht f ε η W X hW hX hXW ∧
      ∃ g : Fin N → Fin M,
        let ySets := Wᶜ.powersetCard (k - t)
        let goodY := cfilter ySets.attach fun Y : {S // S ∈ ySets} ↦
          let hYmem := Finset.mem_powersetCard.mp Y.2
          have hY : Y.1.card = k - t := hYmem.2
          have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦
            Finset.mem_compl.mp (hYmem.1 ha)
          setAgreeOnW ht f W X Y.1 hW hX hY hXW hYW
        ((cfilter goodY fun Y : {S // S ∈ ySets} ↦
          let hYmem := Finset.mem_powersetCard.mp Y.2
          have hY : Y.1.card = k - t := hYmem.2
          have hYW : Disjoint Y.1 W := Finset.disjoint_left.mpr fun _ ha ↦
            Finset.mem_compl.mp (hYmem.1 ha)
          have hYWc : (Y.1 ∪ W).card = k := by
            rw [Finset.card_union_of_disjoint hYW, hY, hW]; omega
          3 * α * (k : ℝ) <
            ((Y.1.attach.filter fun a ↦
              setFunAt f hYWc (Finset.mem_union_left W a.2) ≠ g a.1).card : ℝ)).card : ℝ) /
          (goodY.card : ℝ) ≤ 2 * ε ^ 2 := by rfl

theorem isEpsDeltaClose_iff {k N M : ℕ} (ε δ : ℝ)
    (f₁ f₂ : (Fin k → Fin N) → (Fin k → Fin M)) :
    IsEpsDeltaClose ε δ f₁ f₂ ↔
      ε ≤ uniformProb (fun x ↦ approxEq (δ * (k : ℝ)) (f₁ x) (f₂ x)) := by rfl

theorem isEpsDeltaFar_iff {k N M : ℕ} (ε δ : ℝ)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) :
    IsEpsDeltaFar ε δ f ↔
      ∀ g : Fin k → Fin N → Fin M, ¬ IsEpsDeltaClose ε δ f (evalDirectProduct g) := by rfl

theorem isSetEpsDeltaClose_iff {N M k : ℕ} (ε δ : ℝ)
    (f : SetFun N M k) (g : Fin N → Fin M) :
    IsSetEpsDeltaClose ε δ f g ↔
      ε ≤ uniformProb (fun S : KSubset N k ↦ setApproxEq (δ * (k : ℝ)) f g S) := by rfl

theorem isSetEpsDeltaFar_iff {N M k : ℕ} (ε δ : ℝ) (f : SetFun N M k) :
    IsSetEpsDeltaFar ε δ f ↔
      ∀ g : Fin N → Fin M, ¬ IsSetEpsDeltaClose ε δ f g := by rfl

end Papers.lipics_ccc_2017_29

end
