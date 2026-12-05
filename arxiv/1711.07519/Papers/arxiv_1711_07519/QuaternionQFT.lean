module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef El Haoui, Said Fahlaoui, "Miyachi's
   Theorem for the Quaternion Fourier Transform", arXiv:1711.07519 (v2),
   https://arxiv.org/abs/1711.07519, DOI: https://doi.org/10.1007/s00034-019-01243-6. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.QuaternionFourier
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Quaternion Algebra, Function Spaces, and Two-Sided QFT Properties

This file formalizes Sections 2 and 3 of Y. El Haoui and S. Fahlaoui, *Miyachi's Theorem for the
Quaternion Fourier Transform* (`arXiv:1711.07519v2`), under standard Lean axioms.

Section 2 establishes the `ℝ`-algebra and `star`-isomorphism between Hamilton's quaternions `ℍ`
and the Clifford algebra `Cl_{(0,2)}`, the isometric planar vector embedding `ℝ² ↪ ℍ`, the square
and anticommutator inner-product identities for planar vectors, the pointwise supremum formula for
the `L^∞` norm of continuous functions, and the sum Banach space predicate
`L¹(ℝ², E) + L^∞(ℝ², E)` together with its `L^p` inclusions, scaling invariance, and Gaussian-decay
integrability consequence.

Section 3 establishes the `L²` Fourier inversion formula for the two-sided Quaternion Fourier
Transform (QFT), the positive dilation scaling identity, the explicit two-sided QFT of anisotropic
and isotropic quaternion Gaussians, and the polynomial-times-Gaussian QFT theorem preserving exact
total degree.

## Main declarations

* `Papers.arxiv_1711_07519.cliffordZeroTwoEquiv`,
  `Papers.arxiv_1711_07519.cliffordZeroTwoEquiv_star`: `ℝ`-algebra isomorphism
  `ℍ ≃ₐ[ℝ] Cl_{(0,2)}` compatible with conjugation.
* `Papers.arxiv_1711_07519.vecToQuat`, `Papers.arxiv_1711_07519.vecToQuat_sq`,
  `Papers.arxiv_1711_07519.clifford_ι_sq_neg_norm_sq`,
  `Papers.arxiv_1711_07519.inner_eq_neg_half_vecToQuat_anticomm`: isometric planar embedding
  `EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] ℍ` and Clifford vector identities.
* `Papers.arxiv_1711_07519.eLpNorm_top_toReal_of_continuous`: supremum formula for `L^∞` norms
  of continuous quaternion-valued signals.
* `Papers.arxiv_1711_07519.MemL1AddLInfty`,
  `Papers.arxiv_1711_07519.MemL1AddLInfty.of_memLp`,
  `Papers.arxiv_1711_07519.MemL1AddLInfty.comp_smul`,
  `Papers.arxiv_1711_07519.integrable_of_exp_sq_smul_memL1AddLInfty`: the sum space
  `L¹(ℝ², E) + L^∞(ℝ², E)` and its structural properties.
* `Papers.arxiv_1711_07519.twoSidedQFT_inversion_L2`: `L²` inversion formula for the two-sided
  QFT when `f ∈ L²(ℝ², ℍ)` and `𝓕{f} ∈ L¹(ℝ², ℍ)`.
* `Papers.arxiv_1711_07519.twoSidedQFT_scaling`: scaling property of the two-sided QFT.
* `Papers.arxiv_1711_07519.twoSidedQFT_anisotropicGaussian`,
  `Papers.arxiv_1711_07519.twoSidedQFT_isotropicGaussian`: two-sided QFT of anisotropic and
  isotropic quaternion Gaussians.
* `Papers.arxiv_1711_07519.QuatPoly2`, `Papers.arxiv_1711_07519.evalQuatPoly`,
  `Papers.arxiv_1711_07519.quatPolyTotalDegree`,
  `Papers.arxiv_1711_07519.twoSidedQFT_mvPolynomial_mul_gaussian`: two-sided QFT of a real
  bivariate polynomial multiplied by an isotropic Gaussian.

## Source correspondence

* Section 2, Eq. (2.1) and lines 141–170: `cliffordZeroTwoEquiv`,
  `cliffordZeroTwoEquiv_star`, `quat_eq_re_add_im`, `star_quat_eq`, `mul_quat_inv_formula`.
* Section 2, Eqs. (2.2)–(2.3) and lines 160–182: `vecToQuat`, `norm_vecToQuat`,
  `cliffordZeroTwoEquiv_vecToQuat`, `vecToQuat_sq`, `clifford_ι_sq_neg_norm_sq`,
  `inner_eq_neg_half_vecToQuat_anticomm`.
* Section 2, lines 189–193: `bddAbove_range_norm_of_continuous_memLp_top`,
  `eLpNorm_top_toReal_of_continuous`, `MemL1AddLInfty`, `memL1AddLInfty_iff_ae`,
  `MemL1AddLInfty.of_memLp`, `MemL1AddLInfty.comp_smul`,
  `integrable_of_exp_sq_smul_memL1AddLInfty`.
* Section 3, Definition 3.1: `PaperLib.Quaternion.twoSidedQFT` (from
  `PaperLib.Analysis.Fourier.QuaternionFourier`).
* Section 3, Lemma 3.2: `twoSidedQFT_inversion_L2` (together with
  `PaperLib.Quaternion.twoSidedQFTInv_twoSidedQFT_ae`).
* Section 3, Lemma 3.3: `twoSidedQFT_scaling`.
* Section 3, Lemma 3.4: `twoSidedQFT_quatI_mul_coe`,
  `twoSidedQFT_quatJ_mul_coe`, `twoSidedQFT_quatK_mul_coe`, `twoSidedQFT_anisotropicGaussian`,
  `twoSidedQFT_isotropicGaussian`.
* Section 3, Lemma 3.5: `QuatPoly2`, `evalQuatPoly`, `quatPolyTotalDegree`,
  `twoSidedQFT_mvPolynomial_mul_gaussian`.
-/

public section

open MeasureTheory Filter
open scoped Quaternion FourierTransform RealInnerProductSpace ENNReal

namespace Papers.arxiv_1711_07519

/-! ### 1. Quaternion algebra and Clifford `(0, 2)` isomorphism -/

/-- Canonical `ℝ`-algebra isomorphism `ℍ ≃ₐ[ℝ] Cl_{(0,2)}` identifying Hamilton's quaternions with
the Clifford algebra of the negative-definite planar quadratic form
`Q(-1, -1)(x₁, x₂) = -x₁² - x₂²`. -/
def cliffordZeroTwoEquiv :
    ℍ ≃ₐ[ℝ] CliffordAlgebra (CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1 : ℝ)) :=
  (CliffordAlgebraQuaternion.equiv (c₁ := (-1 : ℝ)) (c₂ := (-1 : ℝ))).symm

theorem cliffordZeroTwoEquiv_def :
    cliffordZeroTwoEquiv =
      (CliffordAlgebraQuaternion.equiv (c₁ := (-1 : ℝ)) (c₂ := (-1 : ℝ))).symm :=
  (rfl)

@[simp, grind =]
theorem cliffordZeroTwoEquiv_apply (q : ℍ) :
    cliffordZeroTwoEquiv q =
      CliffordAlgebraQuaternion.ofQuaternion (c₁ := (-1 : ℝ)) (c₂ := (-1 : ℝ)) q :=
  (rfl)

@[simp, grind =]
theorem cliffordZeroTwoEquiv_symm_apply
    (c : CliffordAlgebra (CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1 : ℝ))) :
    cliffordZeroTwoEquiv.symm c =
      CliffordAlgebraQuaternion.toQuaternion (c₁ := (-1 : ℝ)) (c₂ := (-1 : ℝ)) c :=
  (rfl)

/-- `cliffordZeroTwoEquiv` intertwines quaternion conjugation with Clifford conjugation. -/
theorem cliffordZeroTwoEquiv_star (q : ℍ) :
    cliffordZeroTwoEquiv (star q) = star (cliffordZeroTwoEquiv q) :=
  CliffordAlgebraQuaternion.ofQuaternion_star q

/-- Image of `quatI` under `cliffordZeroTwoEquiv`. -/
theorem cliffordZeroTwoEquiv_quatI :
    cliffordZeroTwoEquiv Quaternion.quatI =
      CliffordAlgebra.ι (CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1 : ℝ)) (1, 0) := by
  rw [Quaternion.quatI_def, cliffordZeroTwoEquiv_apply]
  simp

/-- Image of `quatJ` under `cliffordZeroTwoEquiv`. -/
theorem cliffordZeroTwoEquiv_quatJ :
    cliffordZeroTwoEquiv Quaternion.quatJ =
      CliffordAlgebra.ι (CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1 : ℝ)) (0, 1) := by
  rw [Quaternion.quatJ_def, cliffordZeroTwoEquiv_apply]
  simp

/-- Image of `quatK` under `cliffordZeroTwoEquiv`. -/
theorem cliffordZeroTwoEquiv_quatK :
    cliffordZeroTwoEquiv Quaternion.quatK =
      CliffordAlgebra.ι (CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1 : ℝ)) (1, 0) *
        CliffordAlgebra.ι (CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1 : ℝ)) (0, 1) := by
  rw [Quaternion.quatK_def, cliffordZeroTwoEquiv_apply]
  simp

/-- Basis decomposition `q = q₀ + q₁ i + q₂ j + q₃ k` of any quaternion `q : ℍ`. -/
theorem quat_eq_re_add_im (q : ℍ) :
    q = (q.re : ℍ) + q.imI • Quaternion.quatI + q.imJ • Quaternion.quatJ +
      q.imK • Quaternion.quatK := by
  ext <;> simp

/-- Conjugation formula `star q = q₀ - q₁ i - q₂ j - q₃ k` in Hamilton's basis. -/
theorem star_quat_eq (q : ℍ) :
    star q = (q.re : ℍ) - q.imI • Quaternion.quatI - q.imJ • Quaternion.quatJ -
      q.imK • Quaternion.quatK := by
  ext <;> simp

/-- Multiplicative inverse formula `q⁻¹ = ‖q‖⁻² • star q` for a nonzero quaternion `q : ℍ`. -/
theorem mul_quat_inv_formula {q : ℍ} (hq : q ≠ 0) :
    q * ((1 / ‖q‖ ^ 2 : ℝ) • star q) = 1 ∧ q⁻¹ = (1 / ‖q‖ ^ 2 : ℝ) • star q := by
  have hnorm : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  have hmul : q * ((1 / ‖q‖ ^ 2 : ℝ) • star q) = 1 := by
    rw [mul_smul_comm, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
      ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, one_div_mul_cancel hnorm,
      Quaternion.coe_one]
  exact ⟨hmul, inv_eq_of_mul_eq_one_right hmul⟩

/-! ### 2. Planar vector embedding and Clifford vector identities -/

private lemma eq_of_sq_eq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  nlinarith

private lemma euclideanSpace_fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Isometric `ℝ`-linear embedding `EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] ℍ` sending a planar vector
`(x₀, x₁)` to the pure imaginary quaternion `x₀ i + x₁ j = ⟨0, x₀, x₁, 0⟩`. -/
noncomputable def vecToQuat : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] ℍ where
  toFun x := ⟨0, x 0, x 1, 0⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp
  norm_map' x := eq_of_sq_eq_nonneg (norm_nonneg _) (norm_nonneg _) <| by
    change ‖(⟨0, x 0, x 1, 0⟩ : ℍ)‖ ^ 2 = ‖x‖ ^ 2
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
      euclideanSpace_fin2_norm_sq]
    simp only [sq]
    ring

theorem vecToQuat_def (x : EuclideanSpace ℝ (Fin 2)) :
    vecToQuat x = ⟨0, x 0, x 1, 0⟩ :=
  (rfl)

@[simp, grind =]
theorem vecToQuat_apply (x : EuclideanSpace ℝ (Fin 2)) :
    vecToQuat x = ⟨0, x 0, x 1, 0⟩ :=
  (rfl)

/-- Expansion of `vecToQuat x` in terms of `quatI` and `quatJ`. -/
theorem vecToQuat_eq_smul_quatI_add_smul_quatJ (x : EuclideanSpace ℝ (Fin 2)) :
    vecToQuat x = x 0 • Quaternion.quatI + x 1 • Quaternion.quatJ := by
  ext <;> simp

/-- `vecToQuat` preserves the Euclidean norm: `‖vecToQuat x‖ = ‖x‖`. -/
theorem norm_vecToQuat (x : EuclideanSpace ℝ (Fin 2)) : ‖vecToQuat x‖ = ‖x‖ :=
  vecToQuat.norm_map x

/-- Quaternion conjugation negates planar vectors embedded via `vecToQuat`. -/
theorem star_vecToQuat (x : EuclideanSpace ℝ (Fin 2)) : star (vecToQuat x) = -vecToQuat x := by
  ext <;> simp

/-- Compatibility of `vecToQuat` with the canonical generator map `CliffordAlgebra.ι` under
`cliffordZeroTwoEquiv`. -/
theorem cliffordZeroTwoEquiv_vecToQuat (x : EuclideanSpace ℝ (Fin 2)) :
    cliffordZeroTwoEquiv (vecToQuat x) =
      CliffordAlgebra.ι (CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1 : ℝ)) (x 0, x 1) := by
  apply cliffordZeroTwoEquiv.symm.injective
  simp

/-- Square identity `(vecToQuat x)² = -‖x‖²` in `ℍ` for planar vectors. -/
theorem vecToQuat_sq (x : EuclideanSpace ℝ (Fin 2)) :
    vecToQuat x ^ 2 = -((‖x‖ ^ 2 : ℝ) : ℍ) := by
  rw [euclideanSpace_fin2_norm_sq]
  ext <;> simp [sq] <;> ring

/-- Square identity `(ι(x₀, x₁))² = -‖x‖²` in `Cl_{(0,2)}` for planar vectors. -/
theorem clifford_ι_sq_neg_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    CliffordAlgebra.ι (CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1 : ℝ)) (x 0, x 1) ^ 2 =
      -algebraMap ℝ _ (‖x‖ ^ 2) := by
  rw [sq, CliffordAlgebra.ι_sq_scalar, CliffordAlgebraQuaternion.Q_apply,
    euclideanSpace_fin2_norm_sq, ← map_neg]
  congr 1
  ring

/-- Euclidean inner product expressed via the anticommutator of planar vectors in `ℍ`:
`⟪x, y⟫ = -(1 / 2) • (vecToQuat x * vecToQuat y + vecToQuat y * vecToQuat x)`. -/
theorem inner_eq_neg_half_vecToQuat_anticomm (x y : EuclideanSpace ℝ (Fin 2)) :
    ((⟪x, y⟫ : ℝ) : ℍ) =
      -(1 / 2 : ℝ) • (vecToQuat x * vecToQuat y + vecToQuat y * vecToQuat x) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  ext <;> simp <;> ring

/-! ### 3. Continuous `L^∞` norm and the sum space `L¹(ℝ², E) + L^∞(ℝ², E)` -/

/-- A continuous quaternion-valued function in `L^∞(ℝ², ℍ)` has bounded pointwise norm. -/
theorem bddAbove_range_norm_of_continuous_memLp_top
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hcont : Continuous f) (hf : MemLp f ⊤ volume) :
    BddAbove (Set.range fun x ↦ ‖f x‖) := by
  let M : ℝ := (eLpNorm f ⊤ volume).toReal
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), ‖f x‖ ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup f volume] with x hx
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
    simpa [M, eNorm_eq_nnNorm] using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) | ‖f x‖ ≤ M} :=
    isClosed_le hcont.norm continuous_const
  have huniv : {x : EuclideanSpace ℝ (Fin 2) | ‖f x‖ ≤ M} = Set.univ :=
    hclosed.ae_eq_univ_iff_eq.mp (eventuallyEqSet_univ.mpr hae)
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact Set.eq_univ_iff_forall.mp huniv x

/-- For a continuous function `f ∈ L^∞(ℝ², ℍ)`, its `L^∞` norm equals the pointwise supremum
`⨆ x, ‖f x‖`. -/
theorem eLpNorm_top_toReal_of_continuous
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hcont : Continuous f) (hf : MemLp f ⊤ volume) :
    BddAbove (Set.range fun x ↦ ‖f x‖) ∧ (eLpNorm f ⊤ volume).toReal = ⨆ x, ‖f x‖ := by
  have hbdd := bddAbove_range_norm_of_continuous_memLp_top hcont hf
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · have hsup_nonneg : 0 ≤ ⨆ x, ‖f x‖ :=
      (norm_nonneg (f 0)).trans (le_ciSup hbdd 0)
    have hle : eLpNorm f ⊤ volume ≤ ENNReal.ofReal (⨆ x, ‖f x‖) := by
      rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ le_ciSup hbdd x)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal hsup_nonneg)
  · let M : ℝ := (eLpNorm f ⊤ volume).toReal
    have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), ‖f x‖ ≤ M := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup f volume] with x hx
      rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
      simpa [M, eNorm_eq_nnNorm] using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx
    have huniv : {x : EuclideanSpace ℝ (Fin 2) | ‖f x‖ ≤ M} = Set.univ :=
      (isClosed_le hcont.norm continuous_const).ae_eq_univ_iff_eq.mp (eventuallyEqSet_univ.mpr hae)
    exact ciSup_le fun x ↦ Set.eq_univ_iff_forall.mp huniv x

/-- Membership in the sum Banach space `L¹(ℝ², E) + L^∞(ℝ², E)` of functions decomposing as
`f = f₁ + f₂` with `f₁ ∈ L¹(ℝ², E)` and `f₂ ∈ L^∞(ℝ², E)`. -/
def MemL1AddLInfty {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin 2) → E) : Prop :=
  ∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → E,
    f = f₁ + f₂ ∧ Integrable f₁ volume ∧ MemLp f₂ ⊤ volume

theorem memL1AddLInfty_def {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin 2) → E) :
    MemL1AddLInfty f =
      ∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → E,
        f = f₁ + f₂ ∧ Integrable f₁ volume ∧ MemLp f₂ ⊤ volume :=
  (rfl)

@[simp, grind =]
theorem memL1AddLInfty_iff {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E} :
    MemL1AddLInfty f ↔
      ∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → E,
        f = f₁ + f₂ ∧ Integrable f₁ volume ∧ MemLp f₂ ⊤ volume :=
  Iff.rfl

/-- Characterization of `MemL1AddLInfty` up to almost-everywhere equality. -/
theorem memL1AddLInfty_iff_ae {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E} :
    MemL1AddLInfty f ↔
      ∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → E,
        f =ᵐ[volume] f₁ + f₂ ∧ Integrable f₁ volume ∧ MemLp f₂ ⊤ volume := by
  constructor
  · rintro ⟨f₁, f₂, rfl, hf₁, hf₂⟩
    exact ⟨f₁, f₂, EventuallyEq.rfl, hf₁, hf₂⟩
  · rintro ⟨f₁, f₂, hfg, hf₁, hf₂⟩
    refine ⟨f - f₂, f₂, (sub_add_cancel f f₂).symm, ?_, hf₂⟩
    refine hf₁.congr ?_
    filter_upwards [hfg] with x hx
    simp [hx]

/-- Every function in `L¹(ℝ², E) + L^∞(ℝ², E)` is almost everywhere strongly measurable. -/
theorem MemL1AddLInfty.aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : MemL1AddLInfty f) :
    AEStronglyMeasurable f volume := by
  rcases hf with ⟨f₁, f₂, rfl, hf₁, hf₂⟩
  exact hf₁.aestronglyMeasurable.add hf₂.aestronglyMeasurable

/-- The zero function belongs to `L¹(ℝ², E) + L^∞(ℝ², E)`. -/
theorem MemL1AddLInfty.zero {E : Type*} [NormedAddCommGroup E] :
    MemL1AddLInfty (0 : EuclideanSpace ℝ (Fin 2) → E) :=
  ⟨0, 0, (add_zero 0).symm, integrable_zero _ _ _, MemLp.zero⟩

/-- `L¹(ℝ², E) + L^∞(ℝ², E)` is closed under addition. -/
theorem MemL1AddLInfty.add {E : Type*} [NormedAddCommGroup E]
    {f g : EuclideanSpace ℝ (Fin 2) → E}
    (hf : MemL1AddLInfty f) (hg : MemL1AddLInfty g) :
    MemL1AddLInfty (f + g) := by
  rcases hf with ⟨f₁, f₂, rfl, hf₁, hf₂⟩
  rcases hg with ⟨g₁, g₂, rfl, hg₁, hg₂⟩
  exact ⟨f₁ + g₁, f₂ + g₂, add_add_add_comm f₁ f₂ g₁ g₂, hf₁.add hg₁, hf₂.add hg₂⟩

/-- `L¹(ℝ², E) + L^∞(ℝ², E)` is closed under real scalar multiplication. -/
theorem MemL1AddLInfty.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : EuclideanSpace ℝ (Fin 2) → E} (hf : MemL1AddLInfty f) :
    MemL1AddLInfty (c • f) := by
  rcases hf with ⟨f₁, f₂, rfl, hf₁, hf₂⟩
  exact ⟨c • f₁, c • f₂, smul_add c f₁ f₂, hf₁.smul c, hf₂.const_smul c⟩

/-- `MemL1AddLInfty` is invariant under almost-everywhere equality. -/
theorem MemL1AddLInfty.congr_ae {E : Type*} [NormedAddCommGroup E]
    {f g : EuclideanSpace ℝ (Fin 2) → E} (hf : MemL1AddLInfty f) (hfg : f =ᵐ[volume] g) :
    MemL1AddLInfty g := by
  rcases memL1AddLInfty_iff_ae.mp hf with ⟨f₁, f₂, h, hf₁, hf₂⟩
  exact memL1AddLInfty_iff_ae.mpr ⟨f₁, f₂, hfg.symm.trans h, hf₁, hf₂⟩

/-- `L¹(ℝ², E)` embeds into `L¹(ℝ², E) + L^∞(ℝ², E)`. -/
theorem MemL1AddLInfty.of_integrable {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Integrable f volume) :
    MemL1AddLInfty f :=
  ⟨f, 0, (add_zero f).symm, hf, MemLp.zero⟩

/-- `L^∞(ℝ², E)` embeds into `L¹(ℝ², E) + L^∞(ℝ², E)`. -/
theorem MemL1AddLInfty.of_memLp_top {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : MemLp f ⊤ volume) :
    MemL1AddLInfty f :=
  ⟨0, f, (zero_add f).symm, integrable_zero _ _ _, hf⟩

/-- Every `L^p(ℝ², E)` space with `1 ≤ p ≤ ∞` embeds into `L¹(ℝ², E) + L^∞(ℝ², E)`. -/
theorem MemL1AddLInfty.of_memLp {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : MemLp f p volume) :
    MemL1AddLInfty f := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · exact MemL1AddLInfty.of_memLp_top hf
  · let g : EuclideanSpace ℝ (Fin 2) → E := hf.aestronglyMeasurable.mk f
    have hfg : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
    have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hg : MemLp g p volume := hf.ae_eq hfg
    let s : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 < ‖g x‖}
    have hs : MeasurableSet s := measurableSet_lt measurable_const hg_sm.norm.measurable
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hp_real : (1 : ℝ) ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top hp
    have hg_rpow : Integrable (fun x ↦ ‖g x‖ ^ p.toReal) volume :=
      hg.integrable_norm_rpow hp0 hp_top
    have hf₁ : Integrable (s.indicator g) volume := by
      refine hg_rpow.mono' (hg.aestronglyMeasurable.indicator hs) (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        have hx1 : 1 ≤ ‖g x‖ := (hx : 1 < ‖g x‖).le
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hp_real
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact Real.rpow_nonneg (norm_nonneg _) _
    have hf₂ : MemLp (sᶜ.indicator g) ⊤ volume := by
      refine memLp_top_of_bound (hg.aestronglyMeasurable.indicator hs.compl) 1
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ sᶜ
      · rw [Set.indicator_of_mem hx]
        exact le_of_not_gt hx
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact zero_le_one
    have hg_mem : MemL1AddLInfty g :=
      ⟨s.indicator g, sᶜ.indicator g, (s.indicator_self_add_compl g).symm, hf₁, hf₂⟩
    exact hg_mem.congr_ae hfg.symm

/-- Continuous linear maps act by postcomposition on `L¹(ℝ², E) + L^∞(ℝ², E)`. -/
theorem MemL1AddLInfty.comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : MemL1AddLInfty f) :
    MemL1AddLInfty (fun x ↦ L (f x)) := by
  rcases hf with ⟨f₁, f₂, rfl, hf₁, hf₂⟩
  exact ⟨fun x ↦ L (f₁ x), fun x ↦ L (f₂ x), funext fun x ↦ L.map_add (f₁ x) (f₂ x),
    L.integrable_comp hf₁, L.comp_memLp' hf₂⟩

/-- Nonzero scalar dilation preserves `L¹(ℝ², E) + L^∞(ℝ², E)`. -/
theorem MemL1AddLInfty.comp_smul {E : Type*} [NormedAddCommGroup E]
    {c : ℝ} (hc : c ≠ 0) {f : EuclideanSpace ℝ (Fin 2) → E} (hf : MemL1AddLInfty f) :
    MemL1AddLInfty (fun x ↦ f (c • x)) := by
  rcases hf with ⟨f₁, f₂, rfl, hf₁, hf₂⟩
  have hqmp : QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ c • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  have hf₂_ae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      ‖f₂ y‖ ≤ (eLpNorm f₂ ⊤ volume).toReal := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup f₂ volume] with y hy
    rw [← eLpNorm_exponent_top hf₂.aestronglyMeasurable] at hy
    simpa [eNorm_eq_nnNorm] using ENNReal.toReal_mono hf₂.eLpNorm_lt_top.ne hy
  have hf₂' : MemLp (fun x ↦ f₂ (c • x)) ⊤ volume :=
    memLp_top_of_bound (hf₂.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
      (eLpNorm f₂ ⊤ volume).toReal (hqmp.ae hf₂_ae)
  exact ⟨fun x ↦ f₁ (c • x), fun x ↦ f₂ (c • x), rfl, hf₁.comp_smul hc, hf₂'⟩

/-- If `x ↦ exp (α ‖x‖²) • f x` lies in `L¹(ℝ², E) + L^∞(ℝ², E)` for `α > 0`, then `f` is
integrable on `ℝ²`. -/
theorem integrable_of_exp_sq_smul_memL1AddLInfty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ} (hα : 0 < α) {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : MemL1AddLInfty (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • f x)) :
    Integrable f volume := by
  rcases hf with ⟨f₁, f₂, hdecomp, hf₁, hf₂⟩
  have hcont_exp : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-α * ‖x‖ ^ 2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  have hgauss : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-α * ‖x‖ ^ 2)) volume := by
    refine (Complex.reCLM.integrable_comp (by
      simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (b := (α : ℂ)) (by simpa using hα) 0 (0 : EuclideanSpace ℝ (Fin 2)))).congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, show -((α : ℂ) * ↑‖x‖ ^ 2) = ((-α * ‖x‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hint₁ : Integrable (fun x ↦ Real.exp (-α * ‖x‖ ^ 2) • f₁ x) volume := by
    refine hf₁.norm.mono' (hcont_exp.aestronglyMeasurable.smul hf₁.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_le : Real.exp (-α * ‖x‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
    exact (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)).trans_eq (one_mul _)
  have hint₂ : Integrable (fun x ↦ Real.exp (-α * ‖x‖ ^ 2) • f₂ x) volume := by
    let C : ℝ := (eLpNorm f₂ ⊤ volume).toReal
    have hf₂_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), ‖f₂ x‖ ≤ C := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup f₂ volume] with x hx
      rw [← eLpNorm_exponent_top hf₂.aestronglyMeasurable] at hx
      simpa [C, eNorm_eq_nnNorm] using ENNReal.toReal_mono hf₂.eLpNorm_lt_top.ne hx
    refine (hgauss.const_mul C).mono'
      (hcont_exp.aestronglyMeasurable.smul hf₂.aestronglyMeasurable) ?_
    filter_upwards [hf₂_ae] with x hx
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
  have hfeq : f = fun x ↦
      Real.exp (-α * ‖x‖ ^ 2) • f₁ x + Real.exp (-α * ‖x‖ ^ 2) • f₂ x := by
    funext x
    have hx := congrFun hdecomp x
    dsimp only [Pi.add_apply] at hx
    rw [← smul_add, ← hx, smul_smul, ← Real.exp_add]
    have hzero : -α * ‖x‖ ^ 2 + α * ‖x‖ ^ 2 = 0 := by ring
    rw [hzero, Real.exp_zero, one_smul]
  rw [hfeq]
  exact hint₁.add hint₂

/-! ### 4. Two-sided QFT inversion and scaling -/

/-- `L²` Fourier inversion for the two-sided Quaternion Fourier Transform: if `f ∈ L²(ℝ², ℍ)` and
its unitary `L²` transform `twoSidedQFTL2 f` is integrable, then `twoSidedQFTInv` recovers `f`
almost everywhere. -/
theorem twoSidedQFT_inversion_L2 {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume)
    (hF : Integrable (Quaternion.twoSidedQFTL2 (hf.toLp f)) volume) :
    Quaternion.twoSidedQFTInv (Quaternion.twoSidedQFTL2 (hf.toLp f)) =ᵐ[volume] f := by
  let F : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    Quaternion.twoSidedQFTL2 (hf.toLp f)
  have hF₂ : MemLp (⇑F) 2 volume := Lp.memLp F
  have htoLp : hF₂.toLp (⇑F) = F := by
    ext1
    exact hF₂.coeFn_toLp
  have hsymm := Quaternion.coeFn_twoSidedQFTL2_symm_toLp (g := ⇑F) hF hF₂
  rw [htoLp, show F = Quaternion.twoSidedQFTL2 (hf.toLp f) from rfl,
    Quaternion.twoSidedQFTL2_symm_twoSidedQFTL2] at hsymm
  exact hsymm.symm.trans hf.coeFn_toLp

/-- Scaling property of the two-sided QFT for positive dilations `α > 0`:
`twoSidedQFT (fun x ↦ f (α • x)) ξ = (1 / α)² • twoSidedQFT f ((1 / α) • ξ)`. -/
theorem twoSidedQFT_scaling {α : ℝ} (hα : 0 < α)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    Quaternion.twoSidedQFT (fun x ↦ f (α • x)) ξ =
      ((1 / α) ^ 2 : ℝ) • Quaternion.twoSidedQFT f ((1 / α) • ξ) := by
  rw [Quaternion.twoSidedQFT_def, Quaternion.twoSidedQFT_def]
  let G : EuclideanSpace ℝ (Fin 2) → ℍ := fun y ↦
    NormedSpace.exp (-(2 * Real.pi * y 0 * ((1 / α) • ξ) 0) • Quaternion.quatI) * f y *
      NormedSpace.exp (-(2 * Real.pi * y 1 * ((1 / α) • ξ) 1) • Quaternion.quatJ)
  have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      NormedSpace.exp (-(2 * Real.pi * x 0 * ξ 0) • Quaternion.quatI) * f (α • x) *
        NormedSpace.exp (-(2 * Real.pi * x 1 * ξ 1) • Quaternion.quatJ)) =
      fun x ↦ G (α • x) := by
    funext x
    dsimp only [G, PiLp.smul_apply, smul_eq_mul]
    have h0 : -(2 * Real.pi * (α * x 0) * (1 / α * ξ 0)) = -(2 * Real.pi * x 0 * ξ 0) := by
      field_simp [hα.ne']
    have h1 : -(2 * Real.pi * (α * x 1) * (1 / α * ξ 1)) = -(2 * Real.pi * x 1 * ξ 1) := by
      field_simp [hα.ne']
    rw [h0, h1]
  rw [hcongr, Measure.integral_comp_smul_of_nonneg volume G α (hR := hα.le),
    finrank_euclideanSpace_fin]
  have hpow : (α ^ 2)⁻¹ = (1 / α) ^ 2 := by rw [one_div, inv_pow]
  rw [hpow]

/-! ### 5. Separable 2D QFT factorization and Gaussian transforms -/

private noncomputable def embedI : ℂ →L[ℝ] ℍ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (z.re : ℍ) + z.im • Quaternion.quatI
      map_add' := fun z w ↦ by ext <;> simp
      map_smul' := fun r z ↦ by ext <;> simp }
    1 fun z ↦ by
      rw [one_mul]
      refine (eq_of_sq_eq_nonneg (norm_nonneg _) (norm_nonneg _) ?_).le
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm,
        Complex.normSq_apply]
      simp [sq]

private noncomputable def embedJ : ℂ →L[ℝ] ℍ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (z.re : ℍ) + z.im • Quaternion.quatJ
      map_add' := fun z w ↦ by ext <;> simp
      map_smul' := fun r z ↦ by ext <;> simp }
    1 fun z ↦ by
      rw [one_mul]
      refine (eq_of_sq_eq_nonneg (norm_nonneg _) (norm_nonneg _) ?_).le
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm,
        Complex.normSq_apply]
      simp [sq]

private lemma embedI_apply (z : ℂ) : embedI z = (z.re : ℍ) + z.im • Quaternion.quatI := rfl
private lemma embedJ_apply (z : ℂ) : embedJ z = (z.re : ℍ) + z.im • Quaternion.quatJ := rfl

private lemma embedI_ofReal (r : ℝ) : embedI (r : ℂ) = (r : ℍ) := by
  ext <;> simp [embedI_apply]

private lemma embedJ_ofReal (r : ℝ) : embedJ (r : ℂ) = (r : ℍ) := by
  ext <;> simp [embedJ_apply]

private lemma embedI_mul (z w : ℂ) : embedI (z * w) = embedI z * embedI w := by
  ext <;> simp [embedI_apply]

private lemma embedJ_mul (z w : ℂ) : embedJ (z * w) = embedJ z * embedJ w := by
  ext <;> simp [embedJ_apply]

private lemma embedI_injective : Function.Injective embedI := by
  intro z w h
  apply Complex.ext
  · simpa [embedI_apply] using congrArg QuaternionAlgebra.re h
  · simpa [embedI_apply] using congrArg QuaternionAlgebra.imI h

private lemma embedJ_injective : Function.Injective embedJ := by
  intro z w h
  apply Complex.ext
  · simpa [embedJ_apply] using congrArg QuaternionAlgebra.re h
  · simpa [embedJ_apply] using congrArg QuaternionAlgebra.imJ h

private lemma embedI_cexp_mul_I (θ : ℝ) :
    embedI (Complex.exp ((θ : ℂ) * Complex.I)) = NormedSpace.exp (θ • Quaternion.quatI) := by
  rw [Complex.exp_mul_I, Quaternion.exp_smul_quatI]
  ext <;> simp [embedI_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma embedJ_cexp_mul_I (θ : ℝ) :
    embedJ (Complex.exp ((θ : ℂ) * Complex.I)) = NormedSpace.exp (θ • Quaternion.quatJ) := by
  rw [Complex.exp_mul_I, Quaternion.exp_smul_quatJ]
  ext <;> simp [embedJ_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma integral_euclideanSpace_fin2_mul {u v : ℝ → ℍ}
    (hu : Integrable u volume) (hv : Integrable v volume) :
    (∫ x : EuclideanSpace ℝ (Fin 2), u (x 0) * v (x 1)) =
      (∫ x₀ : ℝ, u x₀) * (∫ x₁ : ℝ, v x₁) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  rw [← (volume_preserving_finTwoArrow ℝ).symm.integral_comp
    MeasurableEquiv.finTwoArrow.symm.measurableEmbedding]
  have hprod : Integrable (fun p : ℝ × ℝ ↦ u p.1 * v p.2) (volume.prod volume) := by
    refine (hu.norm.mul_prod hv.norm).mono'
      ((hu.aestronglyMeasurable.comp_fst).mul (hv.aestronglyMeasurable.comp_snd))
      (Eventually.of_forall fun p ↦ ?_)
    simp [norm_mul]
  change (∫ p : ℝ × ℝ, u p.1 * v p.2 ∂(volume.prod volume)) = _
  rw [integral_prod _ hprod]
  have hinner : ∀ x₀ : ℝ, (∫ x₁ : ℝ, u x₀ * v x₁) = u x₀ * ∫ x₁ : ℝ, v x₁ := fun x₀ ↦
    (ContinuousLinearMap.mul ℝ ℍ (u x₀)).integral_comp_comm hv
  simp_rw [hinner]
  exact ((ContinuousLinearMap.mul ℝ ℍ).flip (∫ x₁ : ℝ, v x₁)).integral_comp_comm hu

private lemma integrable_euclideanSpace_fin2_prod_coe {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((f₁ (x 0) * f₂ (x 1) : ℝ) : ℍ)) volume := by
  have hreal : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ f₁ (x 0) * f₂ (x 1)) volume := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    rw [← (volume_preserving_finTwoArrow ℝ).symm.integrable_comp_emb
      MeasurableEquiv.finTwoArrow.symm.measurableEmbedding]
    exact hf₁.mul_prod hf₂
  exact (LinearMap.mkContinuous (Algebra.linearMap ℝ ℍ) 1 fun r ↦ by
    simp [Algebra.linearMap_apply]).integrable_comp hreal

private lemma twoSidedQFT_prod_coe {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    Quaternion.twoSidedQFT (fun x ↦ ((f₁ (x 0) * f₂ (x 1) : ℝ) : ℍ)) ξ =
      embedI (∫ x₀ : ℝ, (f₁ x₀ : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ 0 : ℂ) * (x₀ : ℂ)))) *
        embedJ (∫ x₁ : ℝ, (f₂ x₁ : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ 1 : ℂ) * (x₁ : ℂ)))) := by
  let g₁ : ℝ → ℂ := fun x₀ ↦
    (f₁ x₀ : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (ξ 0 : ℂ) * (x₀ : ℂ)))
  let g₂ : ℝ → ℂ := fun x₁ ↦
    (f₂ x₁ : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (ξ 1 : ℂ) * (x₁ : ℂ)))
  have hg₁ : Integrable g₁ volume := by
    have hcont : Continuous fun x₀ : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ 0 : ℂ) * (x₀ : ℂ))) := by fun_prop
    refine hf₁.norm.mono' ((Complex.ofRealCLM.integrable_comp hf₁).aestronglyMeasurable.mul
      hcont.aestronglyMeasurable) (Eventually.of_forall fun x₀ ↦ ?_)
    have hexp : ‖Complex.exp (-(2 * Real.pi * Complex.I * (ξ 0 : ℂ) * (x₀ : ℂ)))‖ = 1 := by
      rw [show -(2 * Real.pi * Complex.I * (ξ 0 : ℂ) * (x₀ : ℂ)) =
        ((-(2 * Real.pi * ξ 0 * x₀) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [g₁, hexp]
  have hg₂ : Integrable g₂ volume := by
    have hcont : Continuous fun x₁ : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ 1 : ℂ) * (x₁ : ℂ))) := by fun_prop
    refine hf₂.norm.mono' ((Complex.ofRealCLM.integrable_comp hf₂).aestronglyMeasurable.mul
      hcont.aestronglyMeasurable) (Eventually.of_forall fun x₁ ↦ ?_)
    have hexp : ‖Complex.exp (-(2 * Real.pi * Complex.I * (ξ 1 : ℂ) * (x₁ : ℂ)))‖ = 1 := by
      rw [show -(2 * Real.pi * Complex.I * (ξ 1 : ℂ) * (x₁ : ℂ)) =
        ((-(2 * Real.pi * ξ 1 * x₁) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [g₂, hexp]
  rw [Quaternion.twoSidedQFT_def]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      NormedSpace.exp (-(2 * Real.pi * x 0 * ξ 0) • Quaternion.quatI) *
        ((f₁ (x 0) * f₂ (x 1) : ℝ) : ℍ) *
        NormedSpace.exp (-(2 * Real.pi * x 1 * ξ 1) • Quaternion.quatJ) =
      embedI (g₁ (x 0)) * embedJ (g₂ (x 1)) := by
    intro x
    have he₁ : embedI (g₁ (x 0)) =
        NormedSpace.exp (-(2 * Real.pi * x 0 * ξ 0) • Quaternion.quatI) * (f₁ (x 0) : ℍ) := by
      dsimp only [g₁]
      rw [mul_comm (f₁ (x 0) : ℂ), embedI_mul, embedI_ofReal,
        show -(2 * Real.pi * Complex.I * (ξ 0 : ℂ) * (x 0 : ℂ)) =
          ((-(2 * Real.pi * x 0 * ξ 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        embedI_cexp_mul_I, neg_smul]
    have he₂ : embedJ (g₂ (x 1)) =
        (f₂ (x 1) : ℍ) * NormedSpace.exp (-(2 * Real.pi * x 1 * ξ 1) • Quaternion.quatJ) := by
      dsimp only [g₂]
      rw [embedJ_mul, embedJ_ofReal,
        show -(2 * Real.pi * Complex.I * (ξ 1 : ℂ) * (x 1 : ℂ)) =
          ((-(2 * Real.pi * x 1 * ξ 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        embedJ_cexp_mul_I, neg_smul]
    rw [he₁, he₂, Quaternion.coe_mul]
    simp [mul_assoc]
  simp_rw [hpt]
  rw [integral_euclideanSpace_fin2_mul (embedI.integrable_comp hg₁) (embedJ.integrable_comp hg₂),
    embedI.integral_comp_comm hg₁, embedJ.integral_comp_comm hg₂]

private noncomputable def mulLeftQuatICLE : ℍ ≃L[ℝ] ℍ :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.mul ℝ ℍ Quaternion.quatI)
    (ContinuousLinearMap.mul ℝ ℍ (-Quaternion.quatI))
    (fun q ↦ by
      change -Quaternion.quatI * (Quaternion.quatI * q) = q
      rw [← mul_assoc, neg_mul, Quaternion.quatI_mul_quatI, neg_neg, one_mul])
    (fun q ↦ by
      change Quaternion.quatI * (-Quaternion.quatI * q) = q
      rw [← mul_assoc, mul_neg, Quaternion.quatI_mul_quatI, neg_neg, one_mul])

private noncomputable def mulRightQuatJCLE : ℍ ≃L[ℝ] ℍ :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.mul ℝ ℍ).flip Quaternion.quatJ)
    ((ContinuousLinearMap.mul ℝ ℍ).flip (-Quaternion.quatJ))
    (fun q ↦ by
      change q * Quaternion.quatJ * -Quaternion.quatJ = q
      rw [mul_assoc, mul_neg, Quaternion.quatJ_mul_quatJ, neg_neg, mul_one])
    (fun q ↦ by
      change q * -Quaternion.quatJ * Quaternion.quatJ = q
      rw [mul_assoc, neg_mul, Quaternion.quatJ_mul_quatJ, neg_neg, mul_one])

/-- Left multiplication of a real-valued signal by `quatI` factors out on the left of
`twoSidedQFT`. -/
theorem twoSidedQFT_quatI_mul_coe (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    Quaternion.twoSidedQFT (fun x ↦ Quaternion.quatI * (h x : ℍ)) ξ =
      Quaternion.quatI * Quaternion.twoSidedQFT (fun x ↦ (h x : ℍ)) ξ := by
  rw [Quaternion.twoSidedQFT_def, Quaternion.twoSidedQFT_def]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      NormedSpace.exp (-(2 * Real.pi * x 0 * ξ 0) • Quaternion.quatI) *
        (Quaternion.quatI * (h x : ℍ)) *
        NormedSpace.exp (-(2 * Real.pi * x 1 * ξ 1) • Quaternion.quatJ) =
      mulLeftQuatICLE (NormedSpace.exp (-(2 * Real.pi * x 0 * ξ 0) • Quaternion.quatI) *
        (h x : ℍ) * NormedSpace.exp (-(2 * Real.pi * x 1 * ξ 1) • Quaternion.quatJ)) := by
    intro x
    change _ = Quaternion.quatI * _
    rw [Quaternion.exp_smul_quatI, Quaternion.exp_smul_quatJ]
    ext <;> simp
  simp_rw [hpt]
  exact mulLeftQuatICLE.integral_comp_comm _

/-- Left multiplication of a real-valued signal by `quatJ` factors out on the right of
`twoSidedQFT`. -/
theorem twoSidedQFT_quatJ_mul_coe (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    Quaternion.twoSidedQFT (fun x ↦ Quaternion.quatJ * (h x : ℍ)) ξ =
      Quaternion.twoSidedQFT (fun x ↦ (h x : ℍ)) ξ * Quaternion.quatJ := by
  rw [Quaternion.twoSidedQFT_def, Quaternion.twoSidedQFT_def]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      NormedSpace.exp (-(2 * Real.pi * x 0 * ξ 0) • Quaternion.quatI) *
        (Quaternion.quatJ * (h x : ℍ)) *
        NormedSpace.exp (-(2 * Real.pi * x 1 * ξ 1) • Quaternion.quatJ) =
      mulRightQuatJCLE (NormedSpace.exp (-(2 * Real.pi * x 0 * ξ 0) • Quaternion.quatI) *
        (h x : ℍ) * NormedSpace.exp (-(2 * Real.pi * x 1 * ξ 1) • Quaternion.quatJ)) := by
    intro x
    change _ = _ * Quaternion.quatJ
    rw [Quaternion.exp_smul_quatI, Quaternion.exp_smul_quatJ]
    ext <;> simp
  simp_rw [hpt]
  exact mulRightQuatJCLE.integral_comp_comm _

/-- Left multiplication of a real-valued signal by `quatK` factors out as `quatI * · * quatJ` on
`twoSidedQFT`. -/
theorem twoSidedQFT_quatK_mul_coe (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    Quaternion.twoSidedQFT (fun x ↦ Quaternion.quatK * (h x : ℍ)) ξ =
      Quaternion.quatI * Quaternion.twoSidedQFT (fun x ↦ (h x : ℍ)) ξ * Quaternion.quatJ := by
  rw [Quaternion.twoSidedQFT_def, Quaternion.twoSidedQFT_def]
  let E : ℍ ≃L[ℝ] ℍ := mulLeftQuatICLE.trans mulRightQuatJCLE
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      NormedSpace.exp (-(2 * Real.pi * x 0 * ξ 0) • Quaternion.quatI) *
        (Quaternion.quatK * (h x : ℍ)) *
        NormedSpace.exp (-(2 * Real.pi * x 1 * ξ 1) • Quaternion.quatJ) =
      E (NormedSpace.exp (-(2 * Real.pi * x 0 * ξ 0) • Quaternion.quatI) *
        (h x : ℍ) * NormedSpace.exp (-(2 * Real.pi * x 1 * ξ 1) • Quaternion.quatJ)) := by
    intro x
    change _ = Quaternion.quatI * _ * Quaternion.quatJ
    rw [Quaternion.exp_smul_quatI, Quaternion.exp_smul_quatJ]
    ext <;> simp
  simp_rw [hpt]
  exact E.integral_comp_comm _

private lemma cexp_gaussian_fourier_1d {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    (∫ x : ℝ, (Real.exp (-α * x ^ 2) : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) =
      ((Real.sqrt (Real.pi / α) * Real.exp (-(Real.pi ^ 2 / α * ξ ^ 2)) : ℝ) : ℂ) := by
  have hcongr : (fun x : ℝ ↦ (Real.exp (-α * x ^ 2) : ℂ) *
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) =
      fun x : ℝ ↦ Complex.exp (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ) * (x : ℂ)) *
        Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2) := by
    funext x
    rw [Complex.ofReal_exp, mul_comm]
    congr 2 <;> (push_cast; ring)
  rw [hcongr, fourierIntegral_gaussian (b := (α : ℂ)) (by simpa using hα)]
  have hdiv_nonneg : 0 ≤ Real.pi / α := div_nonneg Real.pi_pos.le hα.le
  have hsqrt : ((Real.pi : ℂ) / (α : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / α) : ℂ) := by
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hdiv_nonneg, Real.sqrt_eq_rpow]
  rw [hsqrt, Complex.ofReal_mul (Real.sqrt (Real.pi / α))
    (Real.exp (-(Real.pi ^ 2 / α * ξ ^ 2)))]
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  field_simp [hα.ne']
  ring

/-- Two-sided QFT of an anisotropic quaternion Gaussian
`x ↦ q * exp (-(α₁ x₀² + α₂ x₁²))` for `α₁, α₂ > 0` and `q : ℍ`. -/
theorem twoSidedQFT_anisotropicGaussian {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (q : ℍ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    Quaternion.twoSidedQFT
        (fun x ↦ q * (Real.exp (-(α₁ * (x 0) ^ 2 + α₂ * (x 1) ^ 2)) : ℍ)) ξ =
      q * (((Real.pi / Real.sqrt (α₁ * α₂)) *
        Real.exp (-(Real.pi ^ 2 / α₁ * (ξ 0) ^ 2 + Real.pi ^ 2 / α₂ * (ξ 1) ^ 2)) : ℝ) : ℍ) := by
  let f₁ : ℝ → ℝ := fun x₀ ↦ Real.exp (-α₁ * x₀ ^ 2)
  let f₂ : ℝ → ℝ := fun x₁ ↦ Real.exp (-α₂ * x₁ ^ 2)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (-(α₁ * (x 0) ^ 2 + α₂ * (x 1) ^ 2))
  let c : ℝ := (Real.pi / Real.sqrt (α₁ * α₂)) *
    Real.exp (-(Real.pi ^ 2 / α₁ * (ξ 0) ^ 2 + Real.pi ^ 2 / α₂ * (ξ 1) ^ 2))
  have hf₁ : Integrable f₁ volume := integrable_exp_neg_mul_sq hα₁
  have hf₂ : Integrable f₂ volume := integrable_exp_neg_mul_sq hα₂
  have hg_eq : (fun x ↦ (g x : ℍ)) = fun x ↦ ((f₁ (x 0) * f₂ (x 1) : ℝ) : ℍ) := by
    funext x
    dsimp only [g, f₁, f₂]
    rw [← Real.exp_add]
    congr 2
    ring
  have hg_int : Integrable (fun x ↦ (g x : ℍ)) volume := by
    rw [hg_eq]
    exact integrable_euclideanSpace_fin2_prod_coe hf₁ hf₂
  have hg_qft : Quaternion.twoSidedQFT (fun x ↦ (g x : ℍ)) ξ = (c : ℍ) := by
    rw [hg_eq, twoSidedQFT_prod_coe hf₁ hf₂ ξ, cexp_gaussian_fourier_1d hα₁ (ξ 0),
      cexp_gaussian_fourier_1d hα₂ (ξ 1), embedI_ofReal, embedJ_ofReal, ← Quaternion.coe_mul]
    refine congrArg Quaternion.coe ?_
    have hsqrt : Real.sqrt (Real.pi / α₁) * Real.sqrt (Real.pi / α₂) =
        Real.pi / Real.sqrt (α₁ * α₂) := by
      rw [← Real.sqrt_mul (div_nonneg Real.pi_pos.le hα₁.le),
        show Real.pi / α₁ * (Real.pi / α₂) = Real.pi ^ 2 / (α₁ * α₂) by ring,
        Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]
    dsimp only [c]
    calc
      Real.sqrt (Real.pi / α₁) * Real.exp (-(Real.pi ^ 2 / α₁ * ξ 0 ^ 2)) *
          (Real.sqrt (Real.pi / α₂) * Real.exp (-(Real.pi ^ 2 / α₂ * ξ 1 ^ 2))) =
          (Real.sqrt (Real.pi / α₁) * Real.sqrt (Real.pi / α₂)) *
            (Real.exp (-(Real.pi ^ 2 / α₁ * ξ 0 ^ 2)) *
              Real.exp (-(Real.pi ^ 2 / α₂ * ξ 1 ^ 2))) := by ring
      _ = (Real.pi / Real.sqrt (α₁ * α₂)) *
          Real.exp (-(Real.pi ^ 2 / α₁ * ξ 0 ^ 2 + Real.pi ^ 2 / α₂ * ξ 1 ^ 2)) := by
        rw [hsqrt, ← Real.exp_add, neg_add]
  have hI_int : Integrable (fun x ↦ Quaternion.quatI * (g x : ℍ)) volume :=
    mulLeftQuatICLE.toContinuousLinearMap.integrable_comp hg_int
  have hJ_int : Integrable (fun x ↦ Quaternion.quatJ * (g x : ℍ)) volume :=
    ((ContinuousLinearMap.mul ℝ ℍ) Quaternion.quatJ).integrable_comp hg_int
  have hK_int : Integrable (fun x ↦ Quaternion.quatK * (g x : ℍ)) volume :=
    ((ContinuousLinearMap.mul ℝ ℍ) Quaternion.quatK).integrable_comp hg_int
  have hdecomp : (fun x ↦ q * (g x : ℍ)) =
      (q.re • fun x ↦ (g x : ℍ)) + (q.imI • fun x ↦ Quaternion.quatI * (g x : ℍ)) +
        (q.imJ • fun x ↦ Quaternion.quatJ * (g x : ℍ)) +
        (q.imK • fun x ↦ Quaternion.quatK * (g x : ℍ)) := by
    funext x
    ext <;> simp
  change Quaternion.twoSidedQFT (fun x ↦ q * (g x : ℍ)) ξ = q * (c : ℍ)
  rw [hdecomp,
    Quaternion.twoSidedQFT_add
      (((hg_int.smul q.re).add (hI_int.smul q.imI)).add (hJ_int.smul q.imJ)) (hK_int.smul q.imK),
    Quaternion.twoSidedQFT_add ((hg_int.smul q.re).add (hI_int.smul q.imI)) (hJ_int.smul q.imJ),
    Quaternion.twoSidedQFT_add (hg_int.smul q.re) (hI_int.smul q.imI),
    Quaternion.twoSidedQFT_smul, Quaternion.twoSidedQFT_smul,
    Quaternion.twoSidedQFT_smul, Quaternion.twoSidedQFT_smul,
    twoSidedQFT_quatI_mul_coe, twoSidedQFT_quatJ_mul_coe, twoSidedQFT_quatK_mul_coe, hg_qft]
  ext <;> simp

/-- Two-sided QFT of an isotropic quaternion Gaussian `x ↦ q * exp (-α ‖x‖²)` for `α > 0`. -/
theorem twoSidedQFT_isotropicGaussian {α : ℝ} (hα : 0 < α)
    (q : ℍ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    Quaternion.twoSidedQFT (fun x ↦ q * (Real.exp (-α * ‖x‖ ^ 2) : ℍ)) ξ =
      q * (((Real.pi / α) * Real.exp (-(Real.pi ^ 2 / α) * ‖ξ‖ ^ 2) : ℝ) : ℍ) := by
  have hlhs : (fun x : EuclideanSpace ℝ (Fin 2) ↦ q * (Real.exp (-α * ‖x‖ ^ 2) : ℍ)) =
      fun x ↦ q * (Real.exp (-(α * (x 0) ^ 2 + α * (x 1) ^ 2)) : ℍ) := by
    funext x
    rw [euclideanSpace_fin2_norm_sq x]
    congr 3
    ring
  rw [hlhs, twoSidedQFT_anisotropicGaussian hα hα q ξ, Real.sqrt_mul_self hα.le,
    euclideanSpace_fin2_norm_sq ξ]
  congr 1
  refine congrArg Quaternion.coe ?_
  congr 2
  ring

/-! ### 6. Two-sided QFT of bivariate polynomials multiplied by Gaussians -/

/-- Type of bivariate quaternion polynomials represented in `AddMonoidAlgebra ℍ (Fin 2 →₀ ℕ)`. -/
abbrev QuatPoly2 : Type := AddMonoidAlgebra ℍ (Fin 2 →₀ ℕ)

/-- Pointwise right-coefficient evaluation of a bivariate quaternion polynomial
`Q = ∑_m X^m q_m` at `ξ ∈ ℝ²`: `evalQuatPoly Q ξ = ∑_m (ξ₀^{m₀} ξ₁^{m₁}) • q_m`. -/
noncomputable def evalQuatPoly (Q : AddMonoidAlgebra ℍ (Fin 2 →₀ ℕ))
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  Q.coeff.sum fun m q ↦ (∏ i : Fin 2, ξ i ^ m i) • q

theorem evalQuatPoly_def (Q : AddMonoidAlgebra ℍ (Fin 2 →₀ ℕ))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    evalQuatPoly Q ξ = Q.coeff.sum (fun m q ↦ (∏ i : Fin 2, ξ i ^ m i) • q) :=
  (rfl)

@[simp, grind =]
theorem evalQuatPoly_zero (ξ : EuclideanSpace ℝ (Fin 2)) :
    evalQuatPoly 0 ξ = 0 := by
  simp [evalQuatPoly_def]

/-- Additivity of `evalQuatPoly` in the polynomial argument. -/
theorem evalQuatPoly_add (Q₁ Q₂ : AddMonoidAlgebra ℍ (Fin 2 →₀ ℕ))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    evalQuatPoly (Q₁ + Q₂) ξ = evalQuatPoly Q₁ ξ + evalQuatPoly Q₂ ξ := by
  rw [evalQuatPoly_def, evalQuatPoly_def, evalQuatPoly_def, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _)

/-- Real-scalar homogeneity of `evalQuatPoly`. -/
theorem evalQuatPoly_smul (r : ℝ) (Q : AddMonoidAlgebra ℍ (Fin 2 →₀ ℕ))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    evalQuatPoly (r • Q) ξ = r • evalQuatPoly Q ξ := by
  rw [evalQuatPoly_def, evalQuatPoly_def, AddMonoidAlgebra.coeff_smul,
    Finsupp.sum_smul_index' (fun _ ↦ smul_zero _), Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only
  rw [smul_comm]

@[simp, grind =]
theorem evalQuatPoly_single (m : Fin 2 →₀ ℕ) (q : ℍ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    evalQuatPoly (AddMonoidAlgebra.single m q) ξ = (∏ i : Fin 2, ξ i ^ m i) • q := by
  rw [evalQuatPoly_def, AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (smul_zero _)

/-- Total degree of a bivariate quaternion polynomial `Q`, matching `MvPolynomial.totalDegree`. -/
def quatPolyTotalDegree (Q : AddMonoidAlgebra ℍ (Fin 2 →₀ ℕ)) : ℕ :=
  Q.coeff.support.sup fun m ↦ m.sum fun _ n ↦ n

theorem quatPolyTotalDegree_def (Q : AddMonoidAlgebra ℍ (Fin 2 →₀ ℕ)) :
    quatPolyTotalDegree Q = Q.coeff.support.sup (fun m ↦ m.sum fun _ n ↦ n) :=
  (rfl)

@[simp, grind =]
theorem quatPolyTotalDegree_zero : quatPolyTotalDegree 0 = 0 := by
  simp [quatPolyTotalDegree_def]

private noncomputable def gaussMomentPoly (α : ℝ) : ℕ → Polynomial ℂ
  | 0 => Polynomial.C ((1 / Real.sqrt α : ℝ) : ℂ)
  | 1 => Polynomial.C (-(Complex.I / (α : ℂ))) * Polynomial.X *
      Polynomial.C ((1 / Real.sqrt α : ℝ) : ℂ)
  | m + 2 =>
      Polynomial.C (((m + 1 : ℝ) / (2 * Real.pi * α) : ℝ) : ℂ) * gaussMomentPoly α m +
        Polynomial.C (-(Complex.I / (α : ℂ))) * Polynomial.X * gaussMomentPoly α (m + 1)

private lemma gaussMomentPoly_zero (α : ℝ) :
    gaussMomentPoly α 0 = Polynomial.C ((1 / Real.sqrt α : ℝ) : ℂ) := rfl

private lemma gaussMomentPoly_one (α : ℝ) :
    gaussMomentPoly α 1 = Polynomial.C (-(Complex.I / (α : ℂ))) * Polynomial.X *
      Polynomial.C ((1 / Real.sqrt α : ℝ) : ℂ) := rfl

private lemma gaussMomentPoly_add_two (α : ℝ) (m : ℕ) :
    gaussMomentPoly α (m + 2) =
      Polynomial.C (((m + 1 : ℝ) / (2 * Real.pi * α) : ℝ) : ℂ) * gaussMomentPoly α m +
        Polynomial.C (-(Complex.I / (α : ℂ))) * Polynomial.X * gaussMomentPoly α (m + 1) := rfl

private lemma gaussMomentPoly_natDegree_and_lead {α : ℝ} (hα : 0 < α) :
    ∀ m : ℕ,
      (gaussMomentPoly α m).natDegree = m ∧
        (gaussMomentPoly α m).coeff m =
          ((1 / Real.sqrt α : ℝ) : ℂ) * (-(Complex.I / (α : ℂ))) ^ m := by
  let c₀ : ℂ := ((1 / Real.sqrt α : ℝ) : ℂ)
  let w : ℂ := -(Complex.I / (α : ℂ))
  have hc₀ : c₀ ≠ 0 := by simp [c₀, (Real.sqrt_pos.mpr hα).ne']
  have hw : w ≠ 0 := by simp [w, Complex.I_ne_zero, hα.ne']
  suffices hpair : ∀ m : ℕ,
      ((gaussMomentPoly α m).natDegree = m ∧ (gaussMomentPoly α m).coeff m = c₀ * w ^ m) ∧
      ((gaussMomentPoly α (m + 1)).natDegree = m + 1 ∧
        (gaussMomentPoly α (m + 1)).coeff (m + 1) = c₀ * w ^ (m + 1)) from
    fun m ↦ (hpair m).1
  intro m
  induction m with
  | zero =>
    have h1 : gaussMomentPoly α 1 = Polynomial.monomial 1 (w * c₀) := by
      rw [gaussMomentPoly_one, mul_assoc, Polynomial.X_mul_C, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.C_mul_X_eq_monomial]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [gaussMomentPoly_zero]; exact Polynomial.natDegree_C _
    · rw [gaussMomentPoly_zero, Polynomial.coeff_C_zero, pow_zero, mul_one]
    · rw [h1, Polynomial.natDegree_monomial_eq 1 (mul_ne_zero hw hc₀)]
    · rw [h1, Polynomial.coeff_monomial_same, pow_one, mul_comm]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rcases ih with ⟨⟨hdeg0, _⟩, ⟨hdeg1, hlead1⟩⟩
    change (gaussMomentPoly α (m + 2)).natDegree = m + 2 ∧
      (gaussMomentPoly α (m + 2)).coeff (m + 2) = c₀ * w ^ (m + 2)
    rw [gaussMomentPoly_add_two]
    let A : Polynomial ℂ :=
      Polynomial.C (((m + 1 : ℝ) / (2 * Real.pi * α) : ℝ) : ℂ) * gaussMomentPoly α m
    let B : Polynomial ℂ := Polynomial.C w * Polynomial.X * gaussMomentPoly α (m + 1)
    have hA_deg : A.natDegree ≤ m :=
      (Polynomial.natDegree_C_mul_le _ _).trans_eq hdeg0
    have hA_coeff : A.coeff (m + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hB_eq : B = Polynomial.C w * (Polynomial.X * gaussMomentPoly α (m + 1)) :=
      mul_assoc _ _ _
    have hB_coeff : B.coeff (m + 2) = c₀ * w ^ (m + 2) := by
      rw [hB_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hlead1, pow_succ]; ring
    have hB_deg : B.natDegree ≤ m + 2 := by
      rw [hB_eq]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_mul_le (p := Polynomial.X)
        (q := gaussMomentPoly α (m + 1))).trans ?_
      rw [Polynomial.natDegree_X, hdeg1]; omega
    have hsum_coeff : (A + B).coeff (m + 2) = c₀ * w ^ (m + 2) := by
      rw [Polynomial.coeff_add, hA_coeff, zero_add, hB_coeff]
    have hdeg_le : (A + B).natDegree ≤ m + 2 :=
      (Polynomial.natDegree_add_le A B).trans (max_le (by omega) hB_deg)
    have hdeg_ge : m + 2 ≤ (A + B).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (hsum_coeff ▸ mul_ne_zero hc₀ (pow_ne_zero _ hw))
    exact ⟨le_antisymm hdeg_le hdeg_ge, hsum_coeff⟩

private lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m * Real.exp (-b * x ^ 2)) volume := by
  have hs : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  refine (integrable_rpow_mul_exp_neg_mul_sq hb hs).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.rpow_natCast]

private lemma integrable_cpow_cexp_fourier {b : ℝ} (hb : 0 < b) (m : ℕ) (ξ : ℝ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ m * Complex.exp (-((b : ℝ) : ℂ) * (x : ℂ) ^ 2) *
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) volume := by
  have hreal := integrable_pow_mul_exp_neg_mul_sq hb m
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦
      (x : ℂ) ^ m * Complex.exp (-((b : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) volume :=
    Continuous.aestronglyMeasurable (by fun_prop)
  refine hreal.norm.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  have hexp₁ : ‖Complex.exp (-((b : ℝ) : ℂ) * (x : ℂ) ^ 2)‖ = Real.exp (-b * x ^ 2) := by
    rw [show -((b : ℝ) : ℂ) * (x : ℂ) ^ 2 = ((-b * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp₂ : ‖Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))‖ = 1 := by
    rw [show -(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) =
      ((-(2 * Real.pi * ξ * x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, norm_mul, hexp₁, hexp₂, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]

private lemma integral_cpow_mul_gaussian_fourier {α : ℝ} (hα : 0 < α) :
    ∀ (m : ℕ) (ξ : ℝ),
      (∫ x : ℝ, (x : ℂ) ^ m * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2) *
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) =
        (gaussMomentPoly α m).eval (ξ : ℂ) *
          Complex.exp (-((Real.pi / α : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by
  have hb : 0 < Real.pi * α := mul_pos Real.pi_pos hα
  have hpa_ne : (2 * Real.pi * α : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (mul_pos two_pos Real.pi_pos) hα).ne'
  suffices hpair : ∀ m : ℕ,
      (∀ ξ : ℝ, (∫ x : ℝ, (x : ℂ) ^ m * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2) *
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) =
        (gaussMomentPoly α m).eval (ξ : ℂ) *
          Complex.exp (-((Real.pi / α : ℝ) : ℂ) * (ξ : ℂ) ^ 2)) ∧
      (∀ ξ : ℝ, (∫ x : ℝ, (x : ℂ) ^ (m + 1) *
          Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2) *
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) =
        (gaussMomentPoly α (m + 1)).eval (ξ : ℂ) *
          Complex.exp (-((Real.pi / α : ℝ) : ℂ) * (ξ : ℂ) ^ 2)) from
    fun m ξ ↦ (hpair m).1 ξ
  have hibp : ∀ (n : ℕ) (ξ : ℝ),
      (∫ x : ℝ, (x : ℂ) ^ (n + 1) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2) *
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) =
        ∫ x : ℝ, ((n : ℂ) * (x : ℂ) ^ (n - 1) -
            2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ) ^ n) *
          (1 / (2 * Real.pi * α : ℂ)) *
          Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2) *
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) := by
    intro n ξ
    let c : ℂ := -(2 * Real.pi * Complex.I * (ξ : ℂ))
    let u : ℝ → ℂ := fun x ↦ (x : ℂ) ^ n * Complex.exp (c * (x : ℂ))
    let u' : ℝ → ℂ := fun x ↦
      ((n : ℂ) * (x : ℂ) ^ (n - 1) + c * (x : ℂ) ^ n) * Complex.exp (c * (x : ℂ))
    let v : ℝ → ℂ := fun x ↦
      -(1 / (2 * Real.pi * α : ℂ)) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2)
    let v' : ℝ → ℂ := fun x ↦
      (x : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2)
    have hc_mul : ∀ x : ℝ, c * (x : ℂ) = -(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) :=
      fun x ↦ by dsimp only [c]; ring
    have hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x := by
      intro x
      have hpow : HasDerivAt (fun z : ℂ ↦ z ^ n) ((n : ℂ) * (x : ℂ) ^ (n - 1)) (x : ℂ) := by
        simpa using (hasDerivAt_pow n (x : ℂ))
      have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (c * z))
          (Complex.exp (c * (x : ℂ)) * c) (x : ℂ) := by
        simpa using ((hasDerivAt_id (x : ℂ)).const_mul c).cexp
      have hmul : HasDerivAt (fun z : ℂ ↦ z ^ n * Complex.exp (c * z)) (u' x) (x : ℂ) := by
        convert hpow.mul hexp using 1; dsimp only [u']; ring
      exact hmul.comp_ofReal
    have hv_deriv : ∀ x : ℝ, HasDerivAt v (v' x) x := by
      intro x
      have hquad : HasDerivAt (fun z : ℂ ↦ -((Real.pi * α : ℝ) : ℂ) * z ^ 2)
          (-(2 * Real.pi * α : ℂ) * (x : ℂ)) (x : ℂ) := by
        convert (hasDerivAt_pow 2 (x : ℂ)).const_mul (-((Real.pi * α : ℝ) : ℂ)) using 1
        push_cast; ring
      have hvc : HasDerivAt (fun z : ℂ ↦ -(1 / (2 * Real.pi * α : ℂ)) *
          Complex.exp (-((Real.pi * α : ℝ) : ℂ) * z ^ 2)) (v' x) (x : ℂ) := by
        convert hquad.cexp.const_mul (-(1 / (2 * Real.pi * α : ℂ))) using 1
        dsimp only [v']; field_simp [hpa_ne, Real.pi_ne_zero, hα.ne']
      exact hvc.comp_ofReal
    have huv' : Integrable (u * v') volume := by
      refine (integrable_cpow_cexp_fourier hb (n + 1) ξ).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.mul_apply, u, v']
      rw [hc_mul x, pow_succ]; ring
    have hu'v : Integrable (u' * v) volume := by
      have h1 := (integrable_cpow_cexp_fourier hb (n - 1) ξ).const_mul
        (-(n : ℂ) / (2 * Real.pi * α : ℂ))
      have h2 := (integrable_cpow_cexp_fourier hb n ξ).const_mul
        (-c / (2 * Real.pi * α : ℂ))
      refine (h1.add h2).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.add_apply, Pi.mul_apply, u', v]
      rw [hc_mul x]; dsimp only [c]; ring
    have huv : Integrable (u * v) volume := by
      refine ((integrable_cpow_cexp_fourier hb n ξ).const_mul
        (-(1 / (2 * Real.pi * α : ℂ)))).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.mul_apply, u, v]
      rw [hc_mul x]; ring
    have hlhs : (fun x : ℝ ↦ (x : ℂ) ^ (n + 1) *
        Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) = fun x ↦ u x * v' x := by
      funext x; dsimp only [u, v']; rw [hc_mul x, pow_succ]; ring
    rw [hlhs, integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ ↦ hu_deriv x) (fun x _ ↦ hv_deriv x) huv' hu'v huv, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.neg_apply, u', v]
    rw [hc_mul x]; dsimp only [c]; ring
  have h0 : ∀ ξ : ℝ, (∫ x : ℝ, (x : ℂ) ^ 0 *
      Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2) *
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) =
      (gaussMomentPoly α 0).eval (ξ : ℂ) *
        Complex.exp (-((Real.pi / α : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by
    intro ξ
    have hcongr : (fun x : ℝ ↦ (x : ℂ) ^ 0 *
        Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) =
        fun x : ℝ ↦ (Real.exp (-(Real.pi * α) * x ^ 2) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) := by
      funext x; rw [pow_zero, one_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
    rw [hcongr, cexp_gaussian_fourier_1d hb ξ]
    have hsqrt : Real.sqrt (Real.pi / (Real.pi * α)) = 1 / Real.sqrt α := by
      rw [show Real.pi / (Real.pi * α) = 1 / α by field_simp [Real.pi_ne_zero],
        Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hexp_arg : -(Real.pi ^ 2 / (Real.pi * α) * ξ ^ 2) = -(Real.pi / α) * ξ ^ 2 := by
      field_simp [Real.pi_ne_zero]
    rw [hsqrt, Complex.ofReal_mul, Complex.ofReal_exp, gaussMomentPoly_zero, Polynomial.eval_C]
    congr 2; rw [hexp_arg]; push_cast; ring
  intro m
  induction m with
  | zero =>
    refine ⟨h0, fun ξ ↦ ?_⟩
    rw [hibp 0 ξ]
    have hsimp : (fun x : ℝ ↦ (((0 : ℕ) : ℂ) * (x : ℂ) ^ (0 - 1) -
          2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ) ^ 0) * (1 / (2 * Real.pi * α : ℂ)) *
        Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) =
        fun x : ℝ ↦ (-(Complex.I / (α : ℂ)) * (ξ : ℂ)) *
          ((x : ℂ) ^ 0 * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2) *
            Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) := by
      funext x
      simp only [Nat.cast_zero, zero_mul, zero_sub, pow_zero, mul_one]
      field_simp [Real.pi_ne_zero, hα.ne']
    rw [hsimp, integral_const_mul, h0 ξ, gaussMomentPoly_zero, gaussMomentPoly_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
  | succ m ih =>
    refine ⟨ih.2, fun ξ ↦ ?_⟩
    change (∫ x : ℝ, (x : ℂ) ^ (m + 2) *
        Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) = _
    rw [hibp (m + 1) ξ]
    let f₀ : ℝ → ℂ := fun x ↦ (x : ℂ) ^ m *
      Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2) *
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))
    let f₁ : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (m + 1) *
      Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2) *
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))
    have hsplit : (fun x : ℝ ↦ (((m + 1 : ℕ) : ℂ) * (x : ℂ) ^ ((m + 1) - 1) -
          2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ) ^ (m + 1)) *
          (1 / (2 * Real.pi * α : ℂ)) *
        Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) =
        fun x : ℝ ↦ (((m + 1 : ℝ) / (2 * Real.pi * α) : ℝ) : ℂ) * f₀ x +
          (-(Complex.I / (α : ℂ)) * (ξ : ℂ)) * f₁ x := by
      funext x; dsimp only [f₀, f₁, Nat.add_sub_cancel]; push_cast
      field_simp [Real.pi_ne_zero, hα.ne']; ring
    rw [hsplit, integral_add ((integrable_cpow_cexp_fourier hb m ξ).const_mul _)
      ((integrable_cpow_cexp_fourier hb (m + 1) ξ).const_mul _),
      integral_const_mul, integral_const_mul, ih.1 ξ, ih.2 ξ, gaussMomentPoly_add_two]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

private noncomputable def mkIdx (k₀ k₁ : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![k₀, k₁]

private lemma mkIdx_zero (k₀ k₁ : ℕ) : mkIdx k₀ k₁ 0 = k₀ := rfl
private lemma mkIdx_one (k₀ k₁ : ℕ) : mkIdx k₀ k₁ 1 = k₁ := rfl

private lemma eq_mkIdx (m : Fin 2 →₀ ℕ) : m = mkIdx (m 0) (m 1) := by
  ext i; fin_cases i <;> rfl

private lemma mkIdx_eq_iff (k₀ k₁ : ℕ) (m : Fin 2 →₀ ℕ) :
    mkIdx k₀ k₁ = m ↔ k₀ = m 0 ∧ k₁ = m 1 :=
  ⟨by rintro rfl; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact (eq_mkIdx m).symm⟩

private lemma finsupp_deg_eq (m : Fin 2 →₀ ℕ) :
    (m.sum fun _ n ↦ n) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]

private lemma coeff_finset_sum_apply {ι : Type*} (s : Finset ι)
    (F : ι → AddMonoidAlgebra ℍ (Fin 2 →₀ ℕ)) (m : Fin 2 →₀ ℕ) :
    (∑ i ∈ s, F i).coeff m = ∑ i ∈ s, (F i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add, Pi.add_apply, ih]

private noncomputable def monomialQFTPoly (α : ℝ) (d : Fin 2 →₀ ℕ) :
    AddMonoidAlgebra ℍ (Fin 2 →₀ ℕ) :=
  ∑ k₀ ∈ Finset.range (d 0 + 1), ∑ k₁ ∈ Finset.range (d 1 + 1),
    AddMonoidAlgebra.single (mkIdx k₀ k₁)
      (embedI ((gaussMomentPoly α (d 0)).coeff k₀) *
        embedJ ((gaussMomentPoly α (d 1)).coeff k₁))

private lemma evalQuatPoly_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → AddMonoidAlgebra ℍ (Fin 2 →₀ ℕ)) (ξ : EuclideanSpace ℝ (Fin 2)) :
    evalQuatPoly (∑ i ∈ s, F i) ξ = ∑ i ∈ s, evalQuatPoly (F i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalQuatPoly_add, ih]

private lemma coeff_monomialQFTPoly (α : ℝ) (d m : Fin 2 →₀ ℕ) :
    (monomialQFTPoly α d).coeff m =
      if m 0 ≤ d 0 ∧ m 1 ≤ d 1 then
        embedI ((gaussMomentPoly α (d 0)).coeff (m 0)) *
          embedJ ((gaussMomentPoly α (d 1)).coeff (m 1))
      else 0 := by
  rw [monomialQFTPoly, coeff_finset_sum_apply]
  simp_rw [coeff_finset_sum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, mkIdx_eq_iff]
  split_ifs with hm
  · have hm0 : m 0 ∈ Finset.range (d 0 + 1) := Finset.mem_range.mpr (by omega)
    have hm1 : m 1 ∈ Finset.range (d 1 + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (m 0)]
    · rw [Finset.sum_eq_single (m 1)]
      · simp
      · intro k₁ _ hk₁; simp [hk₁]
      · intro hnot; exact absurd hm1 hnot
    · intro k₀ _ hk₀; exact Finset.sum_eq_zero fun k₁ _ ↦ by simp [hk₀]
    · intro hnot; exact absurd hm0 hnot
  · refine Finset.sum_eq_zero fun k₀ hk₀ ↦ Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
    rw [Finset.mem_range] at hk₀ hk₁
    split_ifs with heq
    · exact absurd ⟨by omega, by omega⟩ hm
    · rfl

private lemma evalQuatPoly_monomialQFTPoly {α : ℝ} (hα : 0 < α) (d : Fin 2 →₀ ℕ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    evalQuatPoly (monomialQFTPoly α d) ξ =
      embedI ((gaussMomentPoly α (d 0)).eval (ξ 0 : ℂ)) *
        embedJ ((gaussMomentPoly α (d 1)).eval (ξ 1 : ℂ)) := by
  have hd0 : (gaussMomentPoly α (d 0)).natDegree = d 0 :=
    (gaussMomentPoly_natDegree_and_lead hα (d 0)).1
  have hd1 : (gaussMomentPoly α (d 1)).natDegree = d 1 :=
    (gaussMomentPoly_natDegree_and_lead hα (d 1)).1
  have heI : embedI ((gaussMomentPoly α (d 0)).eval (ξ 0 : ℂ)) =
      ∑ k₀ ∈ Finset.range (d 0 + 1),
        (ξ 0) ^ k₀ • embedI ((gaussMomentPoly α (d 0)).coeff k₀) := by
    rw [Polynomial.eval_eq_sum_range, hd0, map_sum]
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    rw [mul_comm, ← Complex.ofReal_pow, ← Complex.real_smul, map_smul]
  have heJ : embedJ ((gaussMomentPoly α (d 1)).eval (ξ 1 : ℂ)) =
      ∑ k₁ ∈ Finset.range (d 1 + 1),
        (ξ 1) ^ k₁ • embedJ ((gaussMomentPoly α (d 1)).coeff k₁) := by
    rw [Polynomial.eval_eq_sum_range, hd1, map_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [mul_comm, ← Complex.ofReal_pow, ← Complex.real_smul, map_smul]
  rw [monomialQFTPoly, evalQuatPoly_finset_sum, heI, heJ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
  rw [evalQuatPoly_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [evalQuatPoly_single, Fin.prod_univ_two, mkIdx_zero, mkIdx_one, smul_mul_smul_comm]

/-- Two-sided QFT of a real bivariate polynomial multiplied by an isotropic Gaussian:
for `α > 0` and `P ∈ ℝ[X₀, X₁]`, there exists a quaternion polynomial `Q` with `Q = 0 ↔ P = 0`
and `quatPolyTotalDegree Q = P.totalDegree` such that
`twoSidedQFT (fun x ↦ P(x) exp (-π α ‖x‖²)) ξ = evalQuatPoly Q ξ * exp (-(π / α) ‖ξ‖²)`. -/
theorem twoSidedQFT_mvPolynomial_mul_gaussian {α : ℝ} (hα : 0 < α)
    (P : MvPolynomial (Fin 2) ℝ) :
    ∃ Q : AddMonoidAlgebra ℍ (Fin 2 →₀ ℕ),
      (Q = 0 ↔ P = 0) ∧
      quatPolyTotalDegree Q = P.totalDegree ∧
      ∀ ξ : EuclideanSpace ℝ (Fin 2),
        Quaternion.twoSidedQFT
          (fun x ↦ ((MvPolynomial.eval (fun i ↦ x i) P *
            Real.exp (-Real.pi * α * ‖x‖ ^ 2) : ℝ) : ℍ)) ξ =
          evalQuatPoly Q ξ * (Real.exp (-(Real.pi / α) * ‖ξ‖ ^ 2) : ℍ) := by
  let Q : AddMonoidAlgebra ℍ (Fin 2 →₀ ℕ) :=
    ∑ d ∈ P.coeff.support, P.coeff d • monomialQFTPoly α d
  have hQ_coeff : ∀ m : Fin 2 →₀ ℕ,
      Q.coeff m = ∑ d ∈ P.coeff.support, P.coeff d • (monomialQFTPoly α d).coeff m := by
    intro m
    dsimp only [Q]
    rw [coeff_finset_sum_apply]
    exact Finset.sum_congr rfl fun d _ ↦ AddMonoidAlgebra.coeff_smul_apply _ _ _
  have hdiag_ne : ∀ d : Fin 2 →₀ ℕ, (monomialQFTPoly α d).coeff d ≠ 0 := by
    intro d
    rw [coeff_monomialQFTPoly]
    split_ifs with hself
    · have hc0 : (gaussMomentPoly α (d 0)).coeff (d 0) ≠ 0 := by
        rw [(gaussMomentPoly_natDegree_and_lead hα (d 0)).2]
        exact mul_ne_zero (by simp [(Real.sqrt_pos.mpr hα).ne'])
          (pow_ne_zero _ (by simp [Complex.I_ne_zero, hα.ne']))
      have hc1 : (gaussMomentPoly α (d 1)).coeff (d 1) ≠ 0 := by
        rw [(gaussMomentPoly_natDegree_and_lead hα (d 1)).2]
        exact mul_ne_zero (by simp [(Real.sqrt_pos.mpr hα).ne'])
          (pow_ne_zero _ (by simp [Complex.I_ne_zero, hα.ne']))
      exact mul_ne_zero (fun h ↦ hc0 (embedI_injective (by simpa using h)))
        (fun h ↦ hc1 (embedJ_injective (by simpa using h)))
    · exact absurd ⟨le_rfl, le_rfl⟩ hself
  have hmax_mem : P ≠ 0 → ∃ d₀ ∈ P.coeff.support,
      (d₀.sum fun _ n ↦ n) = P.totalDegree ∧ Q.coeff d₀ ≠ 0 := by
    intro hP
    have hne : P.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (by simpa using hP)
    obtain ⟨d₀, hd₀_mem, hd₀_sup⟩ :=
      Finset.exists_mem_eq_sup P.coeff.support hne (fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ n ↦ n)
    refine ⟨d₀, hd₀_mem, hd₀_sup.symm, ?_⟩
    rw [hQ_coeff d₀, Finset.sum_eq_single d₀]
    · exact smul_ne_zero (Finsupp.mem_support_iff.mp hd₀_mem) (hdiag_ne d₀)
    · intro d hd hne_d
      rw [coeff_monomialQFTPoly]
      split_ifs with hle
      · exfalso
        have hdeg_d : (d.sum fun _ n ↦ n) ≤ (d₀.sum fun _ n ↦ n) :=
          hd₀_sup ▸ Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ n ↦ n) hd
        rw [finsupp_deg_eq, finsupp_deg_eq] at hdeg_d
        exact hne_d ((eq_mkIdx d).trans (by
          rw [show d 0 = d₀ 0 by omega, show d 1 = d₀ 1 by omega, ← eq_mkIdx d₀]))
      · simp
    · intro hnot; exact absurd hd₀_mem hnot
  refine ⟨Q, ?_, ?_, ?_⟩
  · constructor
    · intro hQ
      by_contra hP
      obtain ⟨d₀, _, _, hne⟩ := hmax_mem hP
      exact hne (by simp [hQ])
    · rintro rfl; simp [Q]
  · by_cases hP : P = 0
    · subst hP; simp [Q]
    · apply le_antisymm
      · rw [quatPolyTotalDegree_def]
        refine Finset.sup_le fun m hm ↦ ?_
        have hm_ne : Q.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
        have hex : ∃ d ∈ P.coeff.support, (monomialQFTPoly α d).coeff m ≠ 0 := by
          by_contra! hall
          apply hm_ne
          rw [hQ_coeff m]
          exact Finset.sum_eq_zero fun d hd ↦ by simp [hall d hd]
        rcases hex with ⟨d, hd, hdm⟩
        rw [coeff_monomialQFTPoly] at hdm
        split_ifs at hdm with hle
        · have hmd : (m.sum fun _ n ↦ n) ≤ (d.sum fun _ n ↦ n) := by
            rw [finsupp_deg_eq, finsupp_deg_eq]; omega
          exact hmd.trans (MvPolynomial.le_totalDegree hd)
        · exact absurd rfl hdm
      · obtain ⟨d₀, _, hd₀_deg, hd₀_ne⟩ := hmax_mem hP
        exact hd₀_deg ▸ Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ n ↦ n)
          (Finsupp.mem_support_iff.mpr hd₀_ne)
  · intro ξ
    have hb : 0 < Real.pi * α := mul_pos Real.pi_pos hα
    let monGauss : (Fin 2 →₀ ℕ) → EuclideanSpace ℝ (Fin 2) → ℍ := fun d x ↦
      (((x 0 ^ d 0 * Real.exp (-(Real.pi * α) * x 0 ^ 2)) *
        (x 1 ^ d 1 * Real.exp (-(Real.pi * α) * x 1 ^ 2)) : ℝ) : ℍ)
    have hmon_int : ∀ d : Fin 2 →₀ ℕ, Integrable (monGauss d) volume := fun d ↦
      integrable_euclideanSpace_fin2_prod_coe
        (integrable_pow_mul_exp_neg_mul_sq hb (d 0))
        (integrable_pow_mul_exp_neg_mul_sq hb (d 1))
    have hmon_qft : ∀ d : Fin 2 →₀ ℕ,
        Quaternion.twoSidedQFT (monGauss d) ξ =
          evalQuatPoly (monomialQFTPoly α d) ξ *
            (Real.exp (-(Real.pi / α) * ‖ξ‖ ^ 2) : ℍ) := by
      intro d
      rw [twoSidedQFT_prod_coe (integrable_pow_mul_exp_neg_mul_sq hb (d 0))
        (integrable_pow_mul_exp_neg_mul_sq hb (d 1)) ξ]
      have h1d : ∀ (m : ℕ) (t : ℝ),
          (∫ u : ℝ, ((u ^ m * Real.exp (-(Real.pi * α) * u ^ 2) : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (u : ℂ)))) =
            (gaussMomentPoly α m).eval (t : ℂ) *
              ((Real.exp (-(Real.pi / α) * t ^ 2) : ℝ) : ℂ) := by
        intro m t
        calc
          (∫ u : ℝ, ((u ^ m * Real.exp (-(Real.pi * α) * u ^ 2) : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (u : ℂ)))) =
              ∫ u : ℝ, (u : ℂ) ^ m * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * (u : ℂ) ^ 2) *
                Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (u : ℂ))) := by
            refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
            dsimp only
            rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
            congr 3; push_cast; ring
          _ = (gaussMomentPoly α m).eval (t : ℂ) *
              Complex.exp (-((Real.pi / α : ℝ) : ℂ) * (t : ℂ) ^ 2) :=
            integral_cpow_mul_gaussian_fourier hα m t
          _ = (gaussMomentPoly α m).eval (t : ℂ) *
              ((Real.exp (-(Real.pi / α) * t ^ 2) : ℝ) : ℂ) := by
            rw [Complex.ofReal_exp]; congr 2; push_cast; ring
      rw [h1d (d 0) (ξ 0), h1d (d 1) (ξ 1), embedI_mul, embedJ_mul, embedI_ofReal,
        embedJ_ofReal, evalQuatPoly_monomialQFTPoly hα d ξ]
      have hcomm : ∀ (r : ℝ) (q : ℍ), (r : ℍ) * q = q * (r : ℍ) := Algebra.commutes
      rw [mul_assoc (embedI _), ← mul_assoc (Real.exp _ : ℍ), hcomm _ (embedJ _),
        mul_assoc (embedJ _), ← Quaternion.coe_mul, ← mul_assoc, ← Real.exp_add]
      congr 1
      refine congrArg Quaternion.coe (congrArg Real.exp ?_)
      rw [euclideanSpace_fin2_norm_sq ξ]; ring
    have hcoe_sum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → ℝ),
        ((∑ i ∈ s, g i : ℝ) : ℍ) = ∑ i ∈ s, (g i : ℍ) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Quaternion.coe_add, ih]
    have hlhs : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((MvPolynomial.eval (fun i ↦ x i) P * Real.exp (-Real.pi * α * ‖x‖ ^ 2) : ℝ) : ℍ)) =
        ∑ d ∈ P.coeff.support, P.coeff d • monGauss d := by
      funext x
      rw [MvPolynomial.eval_eq', Finset.sum_mul, hcoe_sum, Finset.sum_apply]
      have hsupp : P.support = P.coeff.support := rfl
      rw [hsupp]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp only [Pi.smul_apply, monGauss]
      rw [Fin.prod_univ_two, euclideanSpace_fin2_norm_sq x,
        ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
      refine congrArg Quaternion.coe ?_
      have hexp : Real.exp (-Real.pi * α * (x 0 ^ 2 + x 1 ^ 2)) =
          Real.exp (-(Real.pi * α) * x 0 ^ 2) * Real.exp (-(Real.pi * α) * x 1 ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    have hqft_sum : ∀ s : Finset (Fin 2 →₀ ℕ),
        Quaternion.twoSidedQFT (∑ d ∈ s, P.coeff d • monGauss d) ξ =
          ∑ d ∈ s, P.coeff d • Quaternion.twoSidedQFT (monGauss d) ξ := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [Quaternion.twoSidedQFT_def]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Quaternion.twoSidedQFT_add ((hmon_int a).smul (P.coeff a))
            (integrable_finsetSum' s fun d _ ↦ (hmon_int d).smul (P.coeff d)),
          Quaternion.twoSidedQFT_smul, ih]
    rw [hlhs, hqft_sum P.coeff.support]
    dsimp only [Q]
    rw [evalQuatPoly_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hmon_qft d, evalQuatPoly_smul, smul_mul_assoc]

end Papers.arxiv_1711_07519
