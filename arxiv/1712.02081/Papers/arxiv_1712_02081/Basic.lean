module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Tang, Ting Yao, Shixin Zhu,
   Xiaoshan Kai, "A family of constacyclic codes over $\mathbb{F}_{2^{m}}+u\mathbb{F}_{2^{m}}$
   and its application to quantum codes", arXiv:1712.02081 (v2),
   https://arxiv.org/abs/1712.02081. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.StdBasis

/-!
# Ring $R = \mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$, Trace Orthogonal Bases, Lee Weight, and Gray Map

Foundational algebraic and metric constructions over $R = \mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$
($u^2 = 0$), modeled canonically as `DualNumber F` over a finite field `F` of characteristic `2`:

1. Algebraic properties of `DualNumber F` in characteristic `2`: the unit `onePlusU F = 1 + u`,
   its involution property `(1 + u)^2 = 1`, odd/even powers `(1 + u)^n`, and characterization of
   units `a + u b` (`a ≠ 0`).
2. Trace orthogonal bases (`IsTraceOrthogonalBasis`) of `F` over `ZMod 2` (`Definition 3.1`).
3. Elementwise and word-level Lee weight and Lee distance (`leeWeightElem`, `leeWeight`,
   `leeDist`, `leeMinDist`, `Definition 3.2`), metric axioms, and coincidence of minimum Lee
   distance with minimum nonzero Lee weight for linear codes.
4. The `(ZMod 2)`-linear Gray map `grayMap B n : (Fin n → DualNumber F) ≃ₗ[ZMod 2]
   (Fin (2 * m * n) → ZMod 2)`, the binary Gray image `grayImage B C`, cardinality preservation,
   and the Lee-to-Hamming isometry (`Proposition 3.3`).

## Main declarations

* `Papers.arxiv_1712_02081.onePlusU`, `Papers.arxiv_1712_02081.onePlusUUnit`,
  `Papers.arxiv_1712_02081.onePlusU_sq`, `Papers.arxiv_1712_02081.onePlusU_pow_even`,
  `Papers.arxiv_1712_02081.onePlusU_pow_odd`, `Papers.arxiv_1712_02081.dualNumber_isUnit_iff`.
* `Papers.arxiv_1712_02081.IsTraceOrthogonalBasis`.
* `Papers.arxiv_1712_02081.leeWeightElem`, `Papers.arxiv_1712_02081.leeWeight`,
  `Papers.arxiv_1712_02081.leeDist`, `Papers.arxiv_1712_02081.leeMinDist`,
  `Papers.arxiv_1712_02081.leeDist_self`, `Papers.arxiv_1712_02081.leeDist_comm`,
  `Papers.arxiv_1712_02081.leeDist_triangle`, `Papers.arxiv_1712_02081.leeDist_eq_zero_iff`,
  `Papers.arxiv_1712_02081.leeMinDist_eq_sInf_leeWeight`.
* `Papers.arxiv_1712_02081.blockIndexEquiv`, `Papers.arxiv_1712_02081.grayMap`,
  `Papers.arxiv_1712_02081.grayImage`, `Papers.arxiv_1712_02081.hammingNorm_grayMap`,
  `Papers.arxiv_1712_02081.hammingDist_grayMap`,
  `Papers.arxiv_1712_02081.hammingMinDist_grayImage`,
  `Papers.arxiv_1712_02081.natCard_grayImage`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1712.02081v2`), Sections 2–3:
* Section 2 (ring $R = \mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$, units, odd/even powers of $1+u$):
  `onePlusU`, `onePlusUUnit`, `onePlusU_sq`, `onePlusU_pow_even`, `onePlusU_pow_odd`,
  `dualNumber_isUnit_iff`.
* Definition 3.1 (trace orthogonal basis): `IsTraceOrthogonalBasis`.
* Definition 3.2 (Lee weight and Lee distance): `leeWeightElem`, `leeWeight`, `leeDist`,
  `leeMinDist`, `leeMinDist_eq_sInf_leeWeight`.
* Proposition 3.3 (Gray map isometry and $\mathbb{F}_2$-linearity): `grayMap`, `grayImage`,
  `hammingNorm_grayMap`, `hammingDist_grayMap`, `hammingMinDist_grayImage`.

## Formalization Notes

None (in Section 2 prose, the maximal ideal of $\mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$ is
written $\{0, u\}$ instead of $u\mathbb{F}_{2^m}$; all formal definitions and propositions in
Sections 2–3 are unaffected).
-/

public section

namespace Papers.arxiv_1712_02081

open Finset Module

/-! ### 1. Arithmetic of `DualNumber F` in characteristic 2 -/

section RingArithmetic

/-- The element `1 + u` in `DualNumber F`, where `u = DualNumber.eps`. -/
@[expose] def onePlusU (F : Type*) [Semiring F] : DualNumber F :=
  1 + DualNumber.eps

/-- Definitional unfolding of `onePlusU`. -/
theorem onePlusU_def (F : Type*) [Semiring F] :
    onePlusU F = 1 + DualNumber.eps := rfl

@[simp, grind =]
theorem onePlusU_fst (F : Type*) [Semiring F] : (onePlusU F).fst = 1 := by
  simp [onePlusU]

@[simp, grind =]
theorem onePlusU_snd (F : Type*) [Semiring F] : (onePlusU F).snd = 1 := by
  simp [onePlusU]

/-- In characteristic `2`, `(1 + u)^2 = 1` in `DualNumber F`. -/
@[simp, grind =]
theorem onePlusU_sq (F : Type*) [Ring F] [CharP F 2] :
    onePlusU F * onePlusU F = 1 := by
  ext <;> simp [onePlusU, CharTwo.add_self_eq_zero]

/-- The element `1 + u` as a self-inverse unit of `DualNumber F` in characteristic `2`. -/
@[expose] def onePlusUUnit (F : Type*) [Ring F] [CharP F 2] : (DualNumber F)ˣ where
  val := onePlusU F
  inv := onePlusU F
  val_inv := onePlusU_sq F
  inv_val := onePlusU_sq F

@[simp, grind =]
theorem onePlusUUnit_val (F : Type*) [Ring F] [CharP F 2] :
    (onePlusUUnit F : DualNumber F) = onePlusU F := rfl

@[simp, grind =]
theorem onePlusUUnit_inv (F : Type*) [Ring F] [CharP F 2] :
    (onePlusUUnit F)⁻¹ = onePlusUUnit F := rfl

/-- Even powers of `1 + u` equal `1` in characteristic `2`. -/
theorem onePlusU_pow_even (F : Type*) [Ring F] [CharP F 2] {n : ℕ} (hn : Even n) :
    onePlusU F ^ n = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul, pow_mul, sq, onePlusU_sq, one_pow]

/-- Odd powers of `1 + u` equal `1 + u` in characteristic `2`. -/
theorem onePlusU_pow_odd (F : Type*) [Ring F] [CharP F 2] {n : ℕ} (hn : Odd n) :
    onePlusU F ^ n = onePlusU F := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_succ, onePlusU_pow_even F (even_two_mul k), one_mul]

/-- In `DualNumber F` over a field `F` of characteristic `2`, `c = a + u b` is invertible if and
only if `a ≠ 0`. -/
theorem dualNumber_isUnit_iff {F : Type*} [Field F] [CharP F 2] (c : DualNumber F) :
    IsUnit c ↔ c.fst ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 : ((u : DualNumber F) * (u⁻¹ : (DualNumber F)ˣ)).fst = (1 : DualNumber F).fst :=
      congrArg TrivSqZeroExt.fst u.val_inv
    simp only [TrivSqZeroExt.fst_mul, h0, zero_mul, TrivSqZeroExt.fst_one] at h1
    exact zero_ne_one h1
  · intro ha
    refine ⟨⟨c, TrivSqZeroExt.inl c.fst⁻¹ + TrivSqZeroExt.inr (c.fst⁻¹ ^ 2 * c.snd), ?_, ?_⟩, rfl⟩
    · ext
      · simp [mul_inv_cancel₀ ha]
      · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_one, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        have h1 : c.fst * (c.fst⁻¹ ^ 2 * c.snd) + c.snd * c.fst⁻¹ =
            (c.fst * c.fst⁻¹) * (c.fst⁻¹ * c.snd) + (c.fst⁻¹ * c.snd) := by ring
        rw [h1, mul_inv_cancel₀ ha, one_mul, CharTwo.add_self_eq_zero]
    · ext
      · simp [inv_mul_cancel₀ ha]
      · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_one, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        have h1 : c.fst⁻¹ * c.snd + (c.fst⁻¹ ^ 2 * c.snd) * c.fst =
            (c.fst⁻¹ * c.snd) + (c.fst⁻¹ * c.fst) * (c.fst⁻¹ * c.snd) := by ring
        rw [h1, inv_mul_cancel₀ ha, one_mul, CharTwo.add_self_eq_zero]

/-- Multiplicative expansion in `DualNumber F` in characteristic `2`. -/
theorem dualNumber_mul_fst_snd {F : Type*} [CommRing F] (x y : DualNumber F) :
    (x * y).fst = x.fst * y.fst ∧ (x * y).snd = x.fst * y.snd + x.snd * y.fst :=
  ⟨rfl, rfl⟩

end RingArithmetic

/-! ### 2. Trace Orthogonal Basis, Lee Weight, and Lee Distance -/

section LeeMetric

/-- A basis `B = {α_0, …, α_{m-1}}` of `F` over `ZMod 2` is a **trace orthogonal basis (TOB)**
when `Tr_{F/F_2}(α_i * α_j) = δ_{i, j}` (`Definition 3.1`). -/
def IsTraceOrthogonalBasis (F : Type*) [Field F] [Algebra (ZMod 2) F] (m : ℕ)
    (B : Module.Basis (Fin m) (ZMod 2) F) : Prop :=
  ∀ i j : Fin m, Algebra.trace (ZMod 2) F (B i * B j) = if i = j then 1 else 0

/-- Unfolding characterization of `IsTraceOrthogonalBasis`. -/
@[simp, grind =]
theorem isTraceOrthogonalBasis_iff {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    {B : Module.Basis (Fin m) (ZMod 2) F} :
    IsTraceOrthogonalBasis F m B ↔
      ∀ i j : Fin m, Algebra.trace (ZMod 2) F (B i * B j) = if i = j then 1 else 0 :=
  Iff.rfl

/-- Elementwise Lee weight of `c = a + u b ∈ DualNumber F` with respect to a basis `B` of `F`
over `ZMod 2`: `w_L(a + u b) = w_L(b) + w_L(a + b)` (`Definition 3.2`). -/
@[expose] noncomputable def leeWeightElem {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c : DualNumber F) : ℕ :=
  hammingNorm (B.equivFun c.snd) + hammingNorm (B.equivFun (c.fst + c.snd))

/-- Definitional unfolding of `leeWeightElem`. -/
theorem leeWeightElem_def {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c : DualNumber F) :
    leeWeightElem B c =
      hammingNorm (B.equivFun c.snd) + hammingNorm (B.equivFun (c.fst + c.snd)) :=
  rfl

@[simp, grind =]
theorem leeWeightElem_zero {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) :
    leeWeightElem B 0 = 0 := by
  simp [leeWeightElem_def]

private lemma hammingNorm_neg_eq {ι : Type*} [Fintype ι] (u : ι → ZMod 2) :
    hammingNorm (-u) = hammingNorm u := by
  simp only [hammingNorm, Pi.neg_apply, ne_eq, neg_eq_zero]

@[simp, grind =]
theorem leeWeightElem_neg {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c : DualNumber F) :
    leeWeightElem B (-c) = leeWeightElem B c := by
  have h1 : (-c).snd = -c.snd := rfl
  have h2 : (-c).fst + (-c).snd = -(c.fst + c.snd) := by
    simp only [TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg]; ring
  rw [leeWeightElem_def, leeWeightElem_def, h2, h1, map_neg, map_neg,
    hammingNorm_neg_eq, hammingNorm_neg_eq]

@[simp, grind =]
theorem leeWeightElem_eq_zero_iff {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c : DualNumber F) :
    leeWeightElem B c = 0 ↔ c = 0 := by
  rw [leeWeightElem_def, Nat.add_eq_zero_iff, hammingNorm_eq_zero, hammingNorm_eq_zero]
  simp only [map_eq_zero_iff B.equivFun B.equivFun.injective]
  constructor
  · rintro ⟨hsnd, hadd⟩
    rw [hsnd, add_zero] at hadd
    exact TrivSqZeroExt.ext hadd hsnd
  · rintro rfl
    simp

private lemma hammingNorm_add_le_add {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    hammingNorm (u + v) ≤ hammingNorm u + hammingNorm v := by
  have htri := hammingDist_triangle (-u) 0 v
  simp only [hammingDist_eq_hammingNorm, neg_neg, neg_zero, zero_add, add_zero] at htri
  exact htri

theorem leeWeightElem_add_le {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c₁ c₂ : DualNumber F) :
    leeWeightElem B (c₁ + c₂) ≤ leeWeightElem B c₁ + leeWeightElem B c₂ := by
  rw [leeWeightElem_def, leeWeightElem_def, leeWeightElem_def]
  have h1 : B.equivFun (c₁ + c₂).snd = B.equivFun c₁.snd + B.equivFun c₂.snd := by
    simp [map_add]
  have h2 : B.equivFun ((c₁ + c₂).fst + (c₁ + c₂).snd) =
      B.equivFun (c₁.fst + c₁.snd) + B.equivFun (c₂.fst + c₂.snd) := by
    have heq : (c₁ + c₂).fst + (c₁ + c₂).snd = (c₁.fst + c₁.snd) + (c₂.fst + c₂.snd) := by
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]; ring
    rw [heq, map_add]
  rw [h1, h2]
  have hn1 := hammingNorm_add_le_add (B.equivFun c₁.snd) (B.equivFun c₂.snd)
  have hn2 := hammingNorm_add_le_add (B.equivFun (c₁.fst + c₁.snd))
    (B.equivFun (c₂.fst + c₂.snd))
  omega

/-- Lee weight of a codeword `c : Fin n → DualNumber F` (`Definition 3.2`). -/
@[expose] noncomputable def leeWeight {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c : Fin n → DualNumber F) : ℕ :=
  ∑ i : Fin n, leeWeightElem B (c i)

/-- Definitional unfolding of `leeWeight`. -/
theorem leeWeight_def {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c : Fin n → DualNumber F) :
    leeWeight B c = ∑ i : Fin n, leeWeightElem B (c i) := rfl

@[simp, grind =]
theorem leeWeight_zero {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) :
    leeWeight B (0 : Fin n → DualNumber F) = 0 := by
  simp [leeWeight_def]

@[simp, grind =]
theorem leeWeight_neg {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c : Fin n → DualNumber F) :
    leeWeight B (-c) = leeWeight B c := by
  simp [leeWeight_def]

@[simp, grind =]
theorem leeWeight_eq_zero_iff {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c : Fin n → DualNumber F) :
    leeWeight B c = 0 ↔ c = 0 := by
  rw [leeWeight_def, Finset.sum_eq_zero_iff]
  simp [funext_iff]

/-- Lee distance between two codewords in `Fin n → DualNumber F` (`Definition 3.2`). -/
@[expose] noncomputable def leeDist {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c₁ c₂ : Fin n → DualNumber F) : ℕ :=
  leeWeight B (c₁ - c₂)

/-- Definitional unfolding of `leeDist`. -/
theorem leeDist_def {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c₁ c₂ : Fin n → DualNumber F) :
    leeDist B c₁ c₂ = leeWeight B (c₁ - c₂) := rfl

@[simp, grind =]
theorem leeDist_self {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c : Fin n → DualNumber F) :
    leeDist B c c = 0 := by
  simp [leeDist_def]

theorem leeDist_comm {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c₁ c₂ : Fin n → DualNumber F) :
    leeDist B c₁ c₂ = leeDist B c₂ c₁ := by
  rw [leeDist_def, leeDist_def, ← neg_sub c₂ c₁, leeWeight_neg]

theorem leeDist_triangle {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c₁ c₂ c₃ : Fin n → DualNumber F) :
    leeDist B c₁ c₃ ≤ leeDist B c₁ c₂ + leeDist B c₂ c₃ := by
  rw [leeDist_def, leeDist_def, leeDist_def, leeWeight_def, leeWeight_def, leeWeight_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
    show c₁ i - c₃ i = (c₁ i - c₂ i) + (c₂ i - c₃ i) by ring]
  exact leeWeightElem_add_le B _ _

@[simp, grind =]
theorem leeDist_eq_zero_iff {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c₁ c₂ : Fin n → DualNumber F) :
    leeDist B c₁ c₂ = 0 ↔ c₁ = c₂ := by
  rw [leeDist_def, leeWeight_eq_zero_iff, sub_eq_zero]

/-- Minimum Lee distance of a code `C ⊆ R^n` (`0` if `C` is subsingleton). -/
@[expose] noncomputable def leeMinDist {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (C : Set (Fin n → DualNumber F)) : ℕ :=
  sInf {d : ℕ | ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ leeDist B c₁ c₂ = d}

/-- Definitional unfolding of `leeMinDist`. -/
theorem leeMinDist_def {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (C : Set (Fin n → DualNumber F)) :
    leeMinDist B C = sInf {d : ℕ | ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ leeDist B c₁ c₂ = d} := rfl

/-- For a linear code `C`, the minimum Lee distance equals the minimum nonzero Lee weight. -/
theorem leeMinDist_eq_sInf_leeWeight {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    leeMinDist B (C : Set (Fin n → DualNumber F)) =
      sInf {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ leeWeight B c = d} := by
  rw [leeMinDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨c₁, hc₁, c₂, hc₂, hne, rfl⟩
    exact ⟨c₁ - c₂, C.sub_mem hc₁ hc₂, sub_ne_zero.mpr hne, rfl⟩
  · rintro ⟨c, hc, hne, rfl⟩
    exact ⟨c, hc, 0, C.zero_mem, hne, by simp [leeDist_def]⟩

end LeeMetric

/-! ### 3. The Gray Map and Lee-to-Hamming Isometry (`Proposition 3.3`) -/

section GrayMap

/-- Canonical index equivalence between `(Fin 2 × Fin n) × Fin m` (block half `b ∈ {0, 1}`,
word position `i ∈ Fin n`, basis coordinate `j ∈ Fin m`) and `Fin (2 * m * n)`. -/
@[expose] def blockIndexEquiv (m n : ℕ) : (Fin 2 × Fin n) × Fin m ≃ Fin (2 * m * n) where
  toFun x :=
    ⟨(x.1.1.1 * n + x.1.2.1) * m + x.2.1, by
      have hbn : x.1.1.1 * n + x.1.2.1 < 2 * n := by
        have hi : x.1.2.1 < n := x.1.2.2
        rcases x.1.1 with ⟨_ | _ | _, _⟩
        · simp only [zero_mul, zero_add]; omega
        · simp only; omega
        · omega
      have hmul : (x.1.1.1 * n + x.1.2.1 + 1) * m ≤ (2 * n) * m :=
        Nat.mul_le_mul_right m (Nat.succ_le_of_lt hbn)
      calc
        (x.1.1.1 * n + x.1.2.1) * m + x.2.1 < (x.1.1.1 * n + x.1.2.1) * m + m :=
          Nat.add_lt_add_left x.2.2 _
        _ = (x.1.1.1 * n + x.1.2.1 + 1) * m := by ring
        _ ≤ (2 * n) * m := hmul
        _ = 2 * m * n := by ring⟩
  invFun idx :=
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact Fin.elim0 (by simpa only [mul_zero, zero_mul] using idx)
      · exact hpos
    have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact Fin.elim0 (by simpa only [mul_zero] using idx)
      · exact hpos
    have hdiv_m : idx.1 / m < 2 * n := by
      rw [Nat.div_lt_iff_lt_mul hm_pos]
      calc idx.1 < 2 * m * n := idx.2
        _ = (2 * n) * m := by ring
    ((⟨(idx.1 / m) / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr hdiv_m⟩,
      ⟨(idx.1 / m) % n, Nat.mod_lt _ hn_pos⟩),
     ⟨idx.1 % m, Nat.mod_lt _ hm_pos⟩)
  left_inv x := by
    rcases x with ⟨⟨b, i⟩, j⟩
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ Fin.elim0 (hm0 ▸ j)
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ Fin.elim0 (hn0 ▸ i)
    ext <;> dsimp
    · rw [Nat.add_comm ((b.1 * n + i.1) * m) j.1, Nat.add_mul_div_right _ _ hm_pos,
        Nat.div_eq_of_lt j.2, zero_add, mul_comm b.1 n, Nat.mul_add_div hn_pos,
        Nat.div_eq_of_lt i.2, add_zero]
    · rw [Nat.add_comm ((b.1 * n + i.1) * m) j.1, Nat.add_mul_div_right _ _ hm_pos,
        Nat.div_eq_of_lt j.2, zero_add, mul_comm b.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
    · rw [Nat.add_comm ((b.1 * n + i.1) * m) j.1, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt j.2]
  right_inv idx := by
    ext
    dsimp
    have h1 : ((idx.1 / m) / n) * n + (idx.1 / m) % n = idx.1 / m := by
      rw [mul_comm, Nat.div_add_mod]
    rw [h1, mul_comm, Nat.div_add_mod]

/-- Evaluates `blockIndexEquiv m n` in terms of coordinates. -/
@[simp, grind =]
theorem blockIndexEquiv_apply_val (m n : ℕ) (b : Fin 2) (i : Fin n) (j : Fin m) :
    (blockIndexEquiv m n ((b, i), j) : ℕ) = (b.1 * n + i.1) * m + j.1 := rfl

private lemma zmod2_add_cancel_right (a b : ZMod 2) : b + (a + b) = a :=
  (by decide : ∀ x y : ZMod 2, y + (x + y) = x) a b

/-- The `(ZMod 2)`-linear Gray map `Φ : R^n → F_2^{2mn}` sending
`(r_0 + u q_0, …, r_{n-1} + u q_{n-1})` to
`(q_{0,0}, …, q_{n-1,m-1}, r_{0,0} + q_{0,0}, …, r_{n-1,m-1} + q_{n-1,m-1})` (`Section 3`). -/
noncomputable def grayMap {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (n : ℕ) :
    (Fin n → DualNumber F) ≃ₗ[ZMod 2] (Fin (2 * m * n) → ZMod 2) where
  toFun c idx :=
    let x := (blockIndexEquiv m n).symm idx
    if x.1.1 = 0 then B.equivFun (c x.1.2).snd x.2
    else B.equivFun ((c x.1.2).fst + (c x.1.2).snd) x.2
  invFun v i :=
    let q : F := B.equivFun.symm fun j ↦ v (blockIndexEquiv m n ((0, i), j))
    let s : F := B.equivFun.symm fun j ↦ v (blockIndexEquiv m n ((1, i), j))
    TrivSqZeroExt.inl (s + q) + TrivSqZeroExt.inr q
  left_inv c := funext fun i ↦ by
    ext
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      apply B.equivFun.injective
      ext j
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Equiv.symm_apply_apply, ↓reduceIte, h10, map_add, LinearEquiv.apply_symm_apply,
        Pi.add_apply]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      apply B.equivFun.injective
      ext j
      simp only [LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply, ↓reduceIte]
  right_inv v := funext fun idx ↦ by
    obtain ⟨⟨⟨b, i⟩, j⟩, rfl⟩ := (blockIndexEquiv m n).surjective idx
    dsimp only
    rw [Equiv.symm_apply_apply]
    rcases b with ⟨_ | _ | _, hb⟩
    · simp only [Fin.zero_eta, ↓reduceIte, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, LinearEquiv.apply_symm_apply]
    · have hb1 : (⟨1, hb⟩ : Fin 2) = 1 := Fin.ext rfl
      rw [hb1]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, map_add, LinearEquiv.apply_symm_apply, Pi.add_apply]
      rw [add_comm (v (blockIndexEquiv m n ((1, i), j))) (v (blockIndexEquiv m n ((0, i), j))),
        add_assoc]
      exact zmod2_add_cancel_right _ _
    · omega
  map_add' c₁ c₂ := funext fun idx ↦ by
    dsimp only
    split_ifs with h <;>
      simp only [h, ↓reduceIte, Pi.add_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        map_add, add_add_add_comm]
  map_smul' a c := funext fun idx ↦ by
    dsimp only
    split_ifs with h <;>
      simp only [h, ↓reduceIte, Pi.smul_apply, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul,
        ← smul_add, map_smul, RingHom.id_apply]

/-- Evaluation of `grayMap B n c` on the first `mn` coordinates (`b = 0`). -/
@[simp, grind =]
theorem grayMap_apply_fst_block {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (n : ℕ) (c : Fin n → DualNumber F)
    (i : Fin n) (j : Fin m) :
    grayMap B n c (blockIndexEquiv m n ((0, i), j)) = B.equivFun (c i).snd j := by
  simp [grayMap, Equiv.symm_apply_apply]

/-- Evaluation of `grayMap B n c` on the second `mn` coordinates (`b = 1`). -/
@[simp, grind =]
theorem grayMap_apply_snd_block {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (n : ℕ) (c : Fin n → DualNumber F)
    (i : Fin n) (j : Fin m) :
    grayMap B n c (blockIndexEquiv m n ((1, i), j)) =
      B.equivFun ((c i).fst + (c i).snd) j := by
  simp [grayMap, Equiv.symm_apply_apply]

/-- The binary Gray image of a linear code `C` over `DualNumber F`. -/
@[expose] noncomputable def grayImage {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    TauCeti.LinearCode (ZMod 2) (Fin (2 * m * n)) :=
  (C.restrictScalars (ZMod 2)).map (grayMap B n).toLinearMap

/-- Definitional unfolding of `grayImage`. -/
theorem grayImage_def {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    grayImage B C = (C.restrictScalars (ZMod 2)).map (grayMap B n).toLinearMap := rfl

@[simp, grind =]
theorem mem_grayImage_iff {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (C : TauCeti.LinearCode (DualNumber F) (Fin n))
    (v : Fin (2 * m * n) → ZMod 2) :
    v ∈ grayImage B C ↔ (grayMap B n).symm v ∈ C := by
  rw [grayImage_def, Submodule.mem_map_equiv]
  rfl

/-- `grayImage B C` has the same cardinality as `C`. -/
theorem natCard_grayImage {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    Nat.card (grayImage B C) = Nat.card C := by
  let e₁ : C ≃ C.restrictScalars (ZMod 2) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : C.restrictScalars (ZMod 2) ≃ grayImage B C :=
    (Submodule.equivMapOfInjective (grayMap B n).toLinearMap (grayMap B n).injective
      (C.restrictScalars (ZMod 2))).toEquiv
  exact (Nat.card_congr (e₁.trans e₂)).symm

/-- **Proposition 3.3 (weight preservation)**: `grayMap B n` sends Lee weight on `R^n` to binary
Hamming weight on `F_2^{2mn}`. -/
theorem hammingNorm_grayMap {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c : Fin n → DualNumber F) :
    hammingNorm (grayMap B n c) = leeWeight B c := by
  simp only [hammingNorm, Finset.card_filter, leeWeight_def, leeWeightElem_def]
  rw [← Equiv.sum_comp (blockIndexEquiv m n), Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fin.sum_univ_two, Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [grayMap_apply_fst_block, grayMap_apply_snd_block]

/-- **Proposition 3.3 (distance preservation)**: `grayMap B n` is an isometry from `(R^n, d_L)`
to `(F_2^{2mn}, d_H)`. -/
theorem hammingDist_grayMap {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (c₁ c₂ : Fin n → DualNumber F) :
    hammingDist (grayMap B n c₁) (grayMap B n c₂) = leeDist B c₁ c₂ := by
  rw [hammingDist_eq_hammingNorm, neg_add_eq_sub, ← map_sub, hammingNorm_grayMap,
    ← leeDist_def, leeDist_comm]

/-- Minimum Hamming distance of `grayImage B C` equals minimum Lee distance of `C`. -/
theorem hammingMinDist_grayImage {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    Set.hammingMinDist (grayImage B C : Set (Fin (2 * m * n) → ZMod 2)) =
      leeMinDist B (C : Set (Fin n → DualNumber F)) := by
  rw [Set.hammingMinDist_def, leeMinDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨v₁, hv₁, v₂, hv₂, hne, rfl⟩
    rw [SetLike.mem_coe, mem_grayImage_iff] at hv₁ hv₂
    refine ⟨(grayMap B n).symm v₁, hv₁, (grayMap B n).symm v₂, hv₂, ?_, ?_⟩
    · intro h
      exact hne ((grayMap B n).symm.injective h)
    · have h := hammingDist_grayMap B ((grayMap B n).symm v₁) ((grayMap B n).symm v₂)
      simp only [LinearEquiv.apply_symm_apply] at h
      exact h.symm
  · rintro ⟨c₁, hc₁, c₂, hc₂, hne, rfl⟩
    refine ⟨grayMap B n c₁, ?_, grayMap B n c₂, ?_, ?_, hammingDist_grayMap B c₁ c₂⟩
    · rw [SetLike.mem_coe, mem_grayImage_iff, LinearEquiv.symm_apply_apply]; exact hc₁
    · rw [SetLike.mem_coe, mem_grayImage_iff, LinearEquiv.symm_apply_apply]; exact hc₂
    · exact fun h ↦ hne ((grayMap B n).injective h)

end GrayMap

end Papers.arxiv_1712_02081
