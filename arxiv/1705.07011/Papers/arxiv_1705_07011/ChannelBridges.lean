module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Sheikh, Alexandre Graell i Amat,
   Gianluigi Liva, "Achievable Information Rates for Coded Modulation with Hard Decision
   Decoding for Coherent Fiber-Optic Systems", arXiv:1705.07011 (v7),
   https://arxiv.org/abs/1705.07011, DOI: https://doi.org/10.1109/JLT.2017.2766978. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
public import Papers.arxiv_1705_07011.SymbolWiseAIR
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Canonical Complex AWGN Measure Bridges and Data-Processing Hierarchy

This module connects the complex AWGN density and symbol-wise hard-detection DMC models in
`ChannelModel` and `SymbolWiseAIR` to the canonical complex Gaussian and mutual-information
foundations in `TauCeti` and `PaperLib`:

1. **Planar Gaussian Law (`complexToR2`, `awgnComplexLaw`, `awgnComplexLaw_eq_withDensity`)**:
   links `TauCeti.Probability.properComplexGaussianMeasure` at variance $2\sigma^2$ to the
   Lebesgue density `awgnDensity σ m` on `ℂ` via `ProbabilityTheory.multivariateGaussian`.
2. **Joint AWGN Measure & Mutual Information (`awgnJointLaw`, `integrable_awgn_airSDDSW`,
   `mutualInfo_awgnJointLaw_ne_top`, `toReal_mutualInfo_awgnJointLaw`, `airSDDSW_nonneg`,
   `airSDDSW_le_logb_card`)**: identifies `airSDDSW constellation σ` (Section III-A) with
   `InformationTheory.mutualInfo (awgnJointLaw constellation σ).toReal / Real.log 2`.
3. **Hard-Detection Pushforward & Data Processing (`measurable_mlHardDetector`,
   `map_mlHardDetector_awgnComplexLaw`, `map_mlHardDetector_awgnJointLaw`,
   `awgnAirHdChaDSW_le_airSDDSW`, `gmiHDDSWClosedForm_nonneg`, `symbolWise_air_hierarchy`)**:
   proves that pushing the AWGN output forward along `mlHardDetector` yields `hardDecisionDMC`,
   establishes the data-processing inequality $I_{\mathsf{HdChaD-SW}} \le I_{\mathsf{SDD-SW}}$
   via `InformationTheory.mutualInfo_map_prodMap_le`, and proves the full symbol-wise AIR
   hierarchy
   $0 \le I_{\mathsf{HDD-SW}}^{\mathsf{gmi}} \le I_{\mathsf{HdChaD-SW}} \le
   I_{\mathsf{SDD-SW}} \le \log_2 M$.

## Source correspondence

Corresponds to Section II, Section III-A, Section III-B, and Section III-C of
`CMH_finalversion_v02_arxive.tex` (`arXiv:1705.07011v7`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ComplexOrder
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_1705_07011

/-! ### 1. Planar Equivalence and Proper Complex AWGN Density Bridge -/

section PlanarComplexAWGN

/-- Measurable equivalence identifying `ℂ` with `EuclideanSpace ℝ (Fin 2)` via
`z ↦ WithLp.toLp 2 ![z.re, z.im]`. -/
def complexToR2 : ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun x := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  left_inv z := by simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  measurable_toFun := by
    have hpi : Measurable fun z : ℂ ↦ ![z.re, z.im] :=
      Measurable.of_eval fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
    exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp hpi
  measurable_invFun := by
    have h0 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := by fun_prop
    have h1 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := by fun_prop
    exact (Complex.continuous_ofReal.measurable.comp h0).add
      ((Complex.continuous_ofReal.measurable.comp h1).mul measurable_const)

/-- Forward evaluation of `complexToR2`. -/
@[simp]
theorem complexToR2_apply (z : ℂ) :
    complexToR2 z = WithLp.toLp 2 ![z.re, z.im] := by
  rfl

/-- Inverse evaluation of `complexToR2`. -/
@[simp]
theorem complexToR2_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    complexToR2.symm x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
  rfl

/-- `complexToR2` preserves Euclidean norm. -/
theorem norm_complexToR2 (z : ℂ) : ‖complexToR2 z‖ = ‖z‖ := by
  have hsq : ‖complexToR2 z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, complexToR2_apply,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Real.norm_eq_abs, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `complexToR2` preserves Lebesgue volume measure between `ℂ` and `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_complexToR2 :
    MeasurePreserving complexToR2 (volume : Measure ℂ)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hcomp : (complexToR2 : ℂ → EuclideanSpace ℝ (Fin 2)) =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ∘
        (MeasurableEquiv.finTwoArrow (α := ℝ)).symm ∘ Complex.measurableEquivRealProd := by
    funext z
    ext i
    fin_cases i <;> rfl
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
      (volume : Measure (Fin 2 → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    PiLp.volume_preserving_toLp (ι := Fin 2)
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
      (volume : Measure (ℝ × ℝ)) (volume : Measure (Fin 2 → ℝ)) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have h1 : MeasurePreserving Complex.measurableEquivRealProd
      (volume : Measure ℂ) (volume : Measure (ℝ × ℝ)) :=
    Complex.volume_preserving_equiv_real_prod
  simpa only [hcomp] using h3.comp (h2.comp h1)

/-- Scalar proper complex Gaussian probability law on `ℂ` with mean `m` and complex variance `v`,
realized via `TauCeti.Probability.properComplexGaussianMeasure`. -/
def awgnComplexLaw (m : ℂ) (v : ℝ) : Measure ℂ :=
  (TauCeti.Probability.properComplexGaussianMeasure
    (fun _ : Unit ↦ m) (Matrix.of fun _ _ ↦ (v : ℂ))).map (· ())

/-- Definitional unfolding of `awgnComplexLaw`. -/
theorem awgnComplexLaw_def (m : ℂ) (v : ℝ) :
    awgnComplexLaw m v =
      (TauCeti.Probability.properComplexGaussianMeasure
        (fun _ : Unit ↦ m) (Matrix.of fun _ _ ↦ (v : ℂ))).map (· ()) := by
  rfl

/-- `awgnComplexLaw m v` is a Borel probability measure on `ℂ`. -/
instance isProbabilityMeasure_awgnComplexLaw (m : ℂ) (v : ℝ) :
    IsProbabilityMeasure (awgnComplexLaw m v) := by
  rw [awgnComplexLaw_def]
  infer_instance

private lemma posSemidef_unitMatrix_ofReal {v : ℝ} (hv : 0 ≤ v) :
    (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosSemidef := by
  have hdiag : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) =
      Matrix.diagonal (fun _ : Unit ↦ (v : ℂ)) := by
    ext i j
    simp
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun _ ↦ Complex.nonneg_iff.mpr ⟨hv, rfl⟩

private lemma posDef_finTwo_scale {a : ℝ} (ha : 0 < a) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  have hdiag : a • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ a) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hdiag]
  exact Matrix.PosDef.diagonal fun _ ↦ ha

/-- Pushing forward `awgnComplexLaw m v` (`0 ≤ v`) by `complexToR2` produces the spherical
bivariate Gaussian `ProbabilityTheory.multivariateGaussian (complexToR2 m) ((v / 2) • 1)`. -/
theorem map_complexToR2_awgnComplexLaw (m : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    (awgnComplexLaw m v).map complexToR2 =
      ProbabilityTheory.multivariateGaussian (complexToR2 m)
        ((v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  rw [awgnComplexLaw_def, Measure.map_map complexToR2.measurable hm]
  simpa [Function.comp_def, complexToR2_apply] using
    TauCeti.Probability.map_finTwo_re_im_eval_properComplexGaussianMeasure
      (fun _ : Unit ↦ m) (posSemidef_unitMatrix_ofReal hv) ()

/-- For `0 < σ`, the proper complex Gaussian law `awgnComplexLaw m (2 * σ ^ 2)` has Lebesgue
density `awgnDensity σ m` on `ℂ`. -/
theorem awgnComplexLaw_eq_withDensity (m : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    awgnComplexLaw m (2 * σ ^ 2) =
      (volume : Measure ℂ).withDensity (fun y ↦ ENNReal.ofReal (awgnDensity σ m y)) := by
  have hv : 0 ≤ 2 * σ ^ 2 := by positivity
  have hS : (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    posDef_finTwo_scale (sq_pos_of_pos hσ)
  apply MeasurableEquiv.map_measurableEquiv_injective complexToR2
  rw [map_complexToR2_awgnComplexLaw m hv, show (2 * σ ^ 2) / 2 = σ ^ 2 by ring,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS (complexToR2 m)]
  have hmap : ((volume : Measure ℂ).withDensity
        (fun y ↦ ENNReal.ofReal (awgnDensity σ m y))).map complexToR2 =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).withDensity
        (fun u ↦ ENNReal.ofReal (awgnDensity σ m (complexToR2.symm u))) := by
    rw [complexToR2.map_withDensity, measurePreserving_complexToR2.map_eq]
  rw [hmap]
  congr 1
  funext u
  rw [TauCeti.Probability.multivariateGaussianPDF_def]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]
  dsimp only
  have hdet : (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = σ ^ 4 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    ring
  have hinv : (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ (sq_pos_of_pos hσ).ne', one_smul]
  have hnorm_eq : ‖u - complexToR2 m‖ = ‖complexToR2.symm u - m‖ := by
    calc ‖u - complexToR2 m‖
        = ‖complexToR2 (complexToR2.symm u) - complexToR2 m‖ := by
          rw [complexToR2.apply_symm_apply]
      _ = ‖complexToR2 (complexToR2.symm u - m)‖ := by
          congr 1; ext i; fin_cases i <;> simp
      _ = ‖complexToR2.symm u - m‖ := norm_complexToR2 _
  have hinner :
      inner ℝ (u - complexToR2 m)
          ((σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin (u - complexToR2 m)) =
        ‖complexToR2.symm u - m‖ ^ 2 / σ ^ 2 := by
    rw [hinv, map_smul, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one,
      LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hnorm_eq, inv_mul_eq_div]
  have hpow1 : (2 * Real.pi) ^ (-((2 : ℕ) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    rw [show (-((2 : ℕ) : ℝ) / 2) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hpow2 : (σ ^ 4) ^ (-(1 : ℝ) / 2) = (σ ^ 2)⁻¹ := by
    rw [show (σ ^ 4 : ℝ) = (σ ^ 2) ^ 2 by ring, ← Real.rpow_natCast (σ ^ 2) 2,
      ← Real.rpow_mul (sq_nonneg σ)]
    norm_num
    rw [Real.rpow_neg_one]
  rw [hdet, hpow1, hpow2, hinner, awgnDensity_def]
  simp only [mul_inv]
  have hexp : -(‖complexToR2.symm u - m‖ ^ 2 / σ ^ 2) / 2 =
      -(‖complexToR2.symm u - m‖ ^ 2) / (2 * σ ^ 2) := by ring
  rw [hexp]

/-- Complex AWGN Markov kernel `x ↦ awgnComplexLaw x (2 * σ ^ 2)` on `ℂ`. -/
def awgnChannelKernel (σ : ℝ) : Kernel ℂ ℂ where
  toFun x := awgnComplexLaw x (2 * σ ^ 2)
  measurable' := by
    have hparam : Measurable fun x : ℂ ↦
        ((fun _ : Unit ↦ x), (fun _ _ : Unit ↦ ((2 * σ ^ 2 : ℝ) : ℂ))) :=
      (Measurable.of_eval fun _ ↦ measurable_id).prodMk measurable_const
    have hcomp := TauCeti.Probability.measurable_properComplexGaussianMeasure.comp hparam
    exact (Measure.measurable_map (fun z : Unit → ℂ ↦ z ()) (measurable_pi_apply ())).comp hcomp

/-- Evaluation of `awgnChannelKernel`. -/
@[simp]
theorem awgnChannelKernel_apply (σ : ℝ) (x : ℂ) :
    awgnChannelKernel σ x = awgnComplexLaw x (2 * σ ^ 2) := by
  rfl

/-- `awgnChannelKernel σ` is a Markov kernel on `ℂ`. -/
instance isMarkovKernel_awgnChannelKernel (σ : ℝ) : IsMarkovKernel (awgnChannelKernel σ) :=
  ⟨fun x ↦ by rw [awgnChannelKernel_apply]; infer_instance⟩

end PlanarComplexAWGN

/-! ### 2. Continuous AWGN Joint Law, Mutual Information Bridge, and Bounds -/

section AWGNMutualInfoBridge

private lemma measurable_uncurry_awgnDensity {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (constellation : X ↪ ℂ) (σ : ℝ) :
    Measurable fun z : X × ℂ ↦ awgnDensity σ (constellation z.1) z.2 := by
  have hc : Measurable (fun x : X ↦ constellation x) := fun s _ ↦
    (Set.toFinite (constellation ⁻¹' s)).measurableSet
  have hdiff : Measurable fun z : X × ℂ ↦ z.2 - constellation z.1 :=
    measurable_snd.sub (hc.comp measurable_fst)
  have hheq : (fun z : X × ℂ ↦ awgnDensity σ (constellation z.1) z.2) = fun z : X × ℂ ↦
      (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-(‖z.2 - constellation z.1‖ ^ 2) / (2 * σ ^ 2)) := by
    ext z; rw [awgnDensity_def]
  rw [hheq]
  exact measurable_const.mul
    (Real.measurable_exp.comp
      ((((continuous_norm.measurable.comp hdiff).pow_const 2).neg).div_const _))

private lemma measurable_snd_awgnMixtureDensity {X : Type*} [Fintype X] [MeasurableSpace X]
    (constellation : X ↪ ℂ) (σ : ℝ) :
    Measurable fun z : X × ℂ ↦ awgnMixtureDensity σ constellation z.2 := by
  have hmix : Measurable (awgnMixtureDensity σ constellation) := by
    have heq : awgnMixtureDensity σ constellation = fun y : ℂ ↦
        (Fintype.card X : ℝ)⁻¹ * ∑ x' : X, awgnDensity σ (constellation x') y := by
      ext y; rw [awgnMixtureDensity_def]
    rw [heq]
    exact (Finset.measurable_sum Finset.univ fun x' _ ↦
      measurable_awgnDensity σ (constellation x')).const_mul _
  exact hmix.comp measurable_snd

variable {X : Type*} [Fintype X] [Nonempty X]

private lemma integrable_awgn_log_div_mixture {σ : ℝ} (hσ : 0 < σ) (constellation : X ↪ ℂ)
    (x : X) :
    Integrable (fun y : ℂ ↦
      awgnDensity σ (constellation x) y *
        Real.log (awgnDensity σ (constellation x) y /
          awgnMixtureDensity σ constellation y)) := by
  let M : ℝ := (Fintype.card X : ℝ)
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr Fintype.card_pos
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hmeas : Measurable (fun y : ℂ ↦
      awgnDensity σ (constellation x) y *
        Real.log (awgnDensity σ (constellation x) y /
          awgnMixtureDensity σ constellation y)) := by
    refine (measurable_awgnDensity σ (constellation x)).mul (Real.measurable_log.comp ?_)
    refine (measurable_awgnDensity σ (constellation x)).div ?_
    exact (Finset.measurable_sum Finset.univ fun x' _ ↦
      measurable_awgnDensity σ (constellation x')).const_mul _
  have hdom : Integrable (fun y : ℂ ↦
      awgnMixtureDensity σ constellation y +
        awgnDensity σ (constellation x) y * Real.log M) :=
    (integrable_awgnMixtureDensity hσ constellation).add
      ((integrable_awgnDensity hσ (constellation x)).mul_const _)
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  set f := awgnDensity σ (constellation x) y
  set g := awgnMixtureDensity σ constellation y
  have hf_pos : 0 < f := awgnDensity_pos hσ (constellation x) y
  have hg_pos : 0 < g := awgnMixtureDensity_pos hσ constellation y
  set u := f / g
  have hu_pos : 0 < u := div_pos hf_pos hg_pos
  have hu_le : u ≤ M := (div_le_iff₀ hg_pos).mpr (by
    simpa [M] using awgnDensity_le_card_mul_awgnMixtureDensity σ constellation x y)
  have hlow_u : -1 ≤ u * Real.log u := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    rw [mul_sub, mul_inv_cancel₀ hu_pos.ne', mul_one] at hmul
    linarith
  have hlow : -g ≤ f * Real.log u := by
    have hmul := mul_le_mul_of_nonneg_left hlow_u hg_pos.le
    have hgf : g * u = f := mul_div_cancel₀ f hg_pos.ne'
    calc -g = g * (-1) := by ring
      _ ≤ g * (u * Real.log u) := hmul
      _ = f * Real.log u := by rw [← mul_assoc, hgf]
  have hupp : f * Real.log u ≤ f * Real.log M :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hu_pos hu_le) hf_pos.le
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · linarith [mul_nonneg hf_pos.le hlogM_nn]
  · linarith [hg_pos.le]

/-- For `0 < σ`, the `airSDDSW` integrand is Bochner-integrable over `ℂ` for each `x : X`. -/
theorem integrable_awgn_airSDDSW {σ : ℝ} (hσ : 0 < σ) (constellation : X ↪ ℂ) (x : X) :
    Integrable (fun y : ℂ ↦
      awgnDensity σ (constellation x) y *
        Real.logb 2 (awgnDensity σ (constellation x) y /
          awgnMixtureDensity σ constellation y)) := by
  have heq : (fun y : ℂ ↦
      awgnDensity σ (constellation x) y *
        Real.logb 2 (awgnDensity σ (constellation x) y /
          awgnMixtureDensity σ constellation y)) =
      fun y ↦ (Real.log 2)⁻¹ * (awgnDensity σ (constellation x) y *
        Real.log (awgnDensity σ (constellation x) y /
          awgnMixtureDensity σ constellation y)) := by
    ext y
    dsimp only [Real.logb]
    ring
  rw [heq]
  exact (integrable_awgn_log_div_mixture hσ constellation x).const_mul _

/-- Nonnegativity of `airSDDSW constellation σ` for `0 < σ` and `[Nonempty X]`. -/
theorem airSDDSW_nonneg (constellation : X ↪ ℂ) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ airSDDSW constellation σ := by
  rw [airSDDSW_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x _ ↦ ?_)
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hmeas_f : Measurable (awgnDensity σ (constellation x)) :=
    measurable_awgnDensity σ (constellation x)
  have hmeas_g : Measurable (awgnMixtureDensity σ constellation) :=
    (Finset.measurable_sum Finset.univ fun x' _ ↦
      measurable_awgnDensity σ (constellation x')).const_mul _
  have hprob_f : IsProbabilityMeasure
      ((volume : Measure ℂ).withDensity
        (fun y ↦ ENNReal.ofReal (awgnDensity σ (constellation x) y))) := by
    rw [← awgnComplexLaw_eq_withDensity (constellation x) hσ]
    infer_instance
  have hprob_g : IsProbabilityMeasure
      ((volume : Measure ℂ).withDensity
        (fun y ↦ ENNReal.ofReal (awgnMixtureDensity σ constellation y))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_awgnMixtureDensity hσ constellation)
        (ae_of_all _ fun y ↦ awgnMixtureDensity_nonneg σ constellation y),
      integral_awgnMixtureDensity_eq_one hσ constellation, ENNReal.ofReal_one]
  have hkl_nn := InformationTheory.densityKLDiv_nonneg
    (ν := (volume : Measure ℂ))
    (f := awgnDensity σ (constellation x))
    (g := awgnMixtureDensity σ constellation)
    hmeas_f hmeas_g (awgnDensity_nonneg σ (constellation x))
    (awgnMixtureDensity_pos hσ constellation)
    (integrable_awgn_log_div_mixture hσ constellation x)
  rw [InformationTheory.densityKLDiv_def] at hkl_nn
  have heq : (∫ y : ℂ, awgnDensity σ (constellation x) y *
      Real.logb 2 (awgnDensity σ (constellation x) y /
        awgnMixtureDensity σ constellation y)) =
      (∫ y : ℂ, awgnDensity σ (constellation x) y *
        Real.log (awgnDensity σ (constellation x) y /
          awgnMixtureDensity σ constellation y)) / Real.log 2 := by
    rw [← integral_div]
    congr 1
    ext y
    dsimp only [Real.logb]
    ring
  rw [heq]
  exact div_nonneg hkl_nn hlog2

/-- Input cardinality upper bound `airSDDSW constellation σ ≤ Real.logb 2 (Fintype.card X)`. -/
theorem airSDDSW_le_logb_card (constellation : X ↪ ℂ) {σ : ℝ} (hσ : 0 < σ) :
    airSDDSW constellation σ ≤ Real.logb 2 (Fintype.card X) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ x : X,
      (∫ y : ℂ, awgnDensity σ (constellation x) y *
        Real.logb 2 (awgnDensity σ (constellation x) y /
          awgnMixtureDensity σ constellation y)) ≤ Real.logb 2 (Fintype.card X) := fun x ↦ by
    have hpt : ∀ y : ℂ,
        awgnDensity σ (constellation x) y *
          Real.logb 2 (awgnDensity σ (constellation x) y /
            awgnMixtureDensity σ constellation y) ≤
          Real.logb 2 (Fintype.card X) * awgnDensity σ (constellation x) y := fun y ↦ by
      have hf_pos := awgnDensity_pos hσ (constellation x) y
      have hg_pos := awgnMixtureDensity_pos hσ constellation y
      have hdiv_pos := div_pos hf_pos hg_pos
      have hdiv_le : awgnDensity σ (constellation x) y /
          awgnMixtureDensity σ constellation y ≤ (Fintype.card X : ℝ) :=
        (div_le_iff₀ hg_pos).mpr
          (awgnDensity_le_card_mul_awgnMixtureDensity σ constellation x y)
      have hlog_le : Real.logb 2 (awgnDensity σ (constellation x) y /
          awgnMixtureDensity σ constellation y) ≤ Real.logb 2 (Fintype.card X) := by
        dsimp only [Real.logb]
        exact div_le_div_of_nonneg_right (Real.log_le_log hdiv_pos hdiv_le) hlog2_pos.le
      calc awgnDensity σ (constellation x) y *
            Real.logb 2 (awgnDensity σ (constellation x) y /
              awgnMixtureDensity σ constellation y)
          ≤ awgnDensity σ (constellation x) y * Real.logb 2 (Fintype.card X) :=
            mul_le_mul_of_nonneg_left hlog_le hf_pos.le
        _ = Real.logb 2 (Fintype.card X) * awgnDensity σ (constellation x) y := mul_comm _ _
    calc (∫ y : ℂ, awgnDensity σ (constellation x) y *
          Real.logb 2 (awgnDensity σ (constellation x) y /
            awgnMixtureDensity σ constellation y))
        ≤ ∫ y : ℂ, Real.logb 2 (Fintype.card X) * awgnDensity σ (constellation x) y :=
          integral_mono (integrable_awgn_airSDDSW hσ constellation x)
            ((integrable_awgnDensity hσ (constellation x)).const_mul _) hpt
      _ = Real.logb 2 (Fintype.card X) := by
          rw [integral_const_mul, integral_awgnDensity_eq_one hσ (constellation x), mul_one]
  rw [airSDDSW_def]
  calc (Fintype.card X : ℝ)⁻¹ * ∑ x : X, _
      ≤ (Fintype.card X : ℝ)⁻¹ * ∑ _x : X, Real.logb 2 (Fintype.card X) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hterm x)
          (inv_nonneg.mpr hcard_pos.le)
    _ = Real.logb 2 (Fintype.card X) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ hcard_pos.ne']

/-- Joint input-output probability law `(PMF.uniformFintype X) ⊗ₘ awgnChannelKernel σ` on `X × ℂ`
for uniform constellation symbol `X` over `constellation : X ↪ ℂ`. -/
def awgnJointLaw [MeasurableSpace X] [MeasurableSingletonClass X]
    (constellation : X ↪ ℂ) (σ : ℝ) : Measure (X × ℂ) :=
  (PMF.uniformFintype X).toMeasure ⊗ₘ
    ((awgnChannelKernel σ).comap constellation (measurable_of_countable constellation))

/-- Definitional unfolding of `awgnJointLaw`. -/
theorem awgnJointLaw_def [MeasurableSpace X] [MeasurableSingletonClass X]
    (constellation : X ↪ ℂ) (σ : ℝ) :
    awgnJointLaw constellation σ =
      (PMF.uniformFintype X).toMeasure ⊗ₘ
        ((awgnChannelKernel σ).comap constellation (measurable_of_countable constellation)) := by
  rfl

/-- `awgnJointLaw constellation σ` is a probability measure on `X × ℂ`. -/
instance isProbabilityMeasure_awgnJointLaw [MeasurableSpace X] [MeasurableSingletonClass X]
    (constellation : X ↪ ℂ) (σ : ℝ) :
    IsProbabilityMeasure (awgnJointLaw constellation σ) := by
  rw [awgnJointLaw_def]
  infer_instance

private lemma awgnJointLaw_apply_prod [MeasurableSpace X] [MeasurableSingletonClass X]
    (constellation : X ↪ ℂ) {σ : ℝ} (hσ : 0 < σ) {s : Set X} {t : Set ℂ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    awgnJointLaw constellation σ (s ×ˢ t) =
      ∫⁻ x in s, ∫⁻ y in t, ENNReal.ofReal (awgnDensity σ (constellation x) y) ∂volume
        ∂(PMF.uniformFintype X).toMeasure := by
  rw [awgnJointLaw_def, Measure.compProd_apply (hs.prod ht)]
  have heq : (fun x : X ↦
      ((awgnChannelKernel σ).comap constellation (measurable_of_countable constellation) x)
        (Prod.mk x ⁻¹' (s ×ˢ t))) =
      s.indicator fun x ↦ ∫⁻ y in t,
        ENNReal.ofReal (awgnDensity σ (constellation x) y) ∂volume := by
    ext x
    by_cases hx : x ∈ s
    · have hpre : Prod.mk x ⁻¹' (s ×ˢ t) = t := by ext y; simp [hx]
      rw [Set.indicator_of_mem hx, Kernel.comap_apply, awgnChannelKernel_apply,
        awgnComplexLaw_eq_withDensity (constellation x) hσ, hpre, withDensity_apply _ ht]
    · have hpre : Prod.mk x ⁻¹' (s ×ˢ t) = ∅ := by ext y; simp [hx]
      rw [Set.indicator_of_notMem hx, hpre, measure_empty]
  rw [heq, lintegral_indicator hs]

private lemma fst_awgnJointLaw [MeasurableSpace X] [MeasurableSingletonClass X]
    (constellation : X ↪ ℂ) (σ : ℝ) :
    (awgnJointLaw constellation σ).fst = (PMF.uniformFintype X).toMeasure := by
  ext s hs
  rw [Measure.fst_apply hs,
    show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℂ) from by ext ⟨x, y⟩; simp,
    awgnJointLaw_def, Measure.compProd_apply (hs.prod MeasurableSet.univ)]
  have heq : (fun x : X ↦
      ((awgnChannelKernel σ).comap constellation (measurable_of_countable constellation) x)
        (Prod.mk x ⁻¹' (s ×ˢ Set.univ))) = s.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x
    by_cases hx : x ∈ s
    · have hpre : Prod.mk x ⁻¹' (s ×ˢ (Set.univ : Set ℂ)) = Set.univ := by
        ext y; simp [hx]
      rw [Set.indicator_of_mem hx, hpre, measure_univ]
    · have hpre : Prod.mk x ⁻¹' (s ×ˢ (Set.univ : Set ℂ)) = ∅ := by
        ext y; simp [hx]
      rw [Set.indicator_of_notMem hx, hpre, measure_empty]
  rw [heq, lintegral_indicator hs, setLIntegral_one]

private lemma lintegral_uniformFintype [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂(PMF.uniformFintype X).toMeasure = (Fintype.card X : ℝ≥0∞)⁻¹ * ∑ x : X, f x := by
  rw [MeasureTheory.lintegral_countable', tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
    PMF.uniformFintype_apply, mul_comm]

private lemma integral_uniformFintype [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : X → ℝ) :
    ∫ x, f x ∂(PMF.uniformFintype X).toMeasure = (Fintype.card X : ℝ)⁻¹ * ∑ x : X, f x := by
  rw [PMF.integral_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, mul_comm]

private lemma snd_awgnJointLaw [MeasurableSpace X] [MeasurableSingletonClass X]
    (constellation : X ↪ ℂ) {σ : ℝ} (hσ : 0 < σ) :
    (awgnJointLaw constellation σ).snd =
      (volume : Measure ℂ).withDensity
        (fun y ↦ ENNReal.ofReal (awgnMixtureDensity σ constellation y)) := by
  ext t ht
  rw [Measure.snd_apply ht,
    show Prod.snd ⁻¹' t = (Set.univ : Set X) ×ˢ t from by ext ⟨x, y⟩; simp,
    awgnJointLaw_apply_prod constellation hσ MeasurableSet.univ ht,
    setLIntegral_univ, lintegral_uniformFintype, ← lintegral_finsetSum' _ (fun x _ ↦
      (measurable_awgnDensity σ (constellation x)).ennreal_ofReal.aemeasurable),
    ← lintegral_const_mul _ (Finset.measurable_sum _ fun x _ ↦
      (measurable_awgnDensity σ (constellation x)).ennreal_ofReal),
    withDensity_apply _ ht]
  refine lintegral_congr fun y ↦ ?_
  rw [awgnMixtureDensity_def, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦ awgnDensity_nonneg σ (constellation x) y]

private lemma awgnJointLaw_eq_withDensity [MeasurableSpace X] [MeasurableSingletonClass X]
    (constellation : X ↪ ℂ) {σ : ℝ} (hσ : 0 < σ) :
    awgnJointLaw constellation σ =
      ((PMF.uniformFintype X).toMeasure.prod (volume : Measure ℂ)).withDensity
        (fun z ↦ ENNReal.ofReal (awgnDensity σ (constellation z.1) z.2)) := by
  have hm : Measurable fun z : X × ℂ ↦ ENNReal.ofReal (awgnDensity σ (constellation z.1) z.2) :=
    (measurable_uncurry_awgnDensity constellation σ).ennreal_ofReal
  have _ : IsProbabilityMeasure
      (((PMF.uniformFintype X).toMeasure.prod (volume : Measure ℂ)).withDensity
        (fun z ↦ ENNReal.ofReal (awgnDensity σ (constellation z.1) z.2))) := by
    have hinner : ∀ x : X,
        ∫⁻ y : ℂ, ENNReal.ofReal (awgnDensity σ (constellation x) y) ∂volume = 1 := by
      intro x
      have hw : ((volume : Measure ℂ).withDensity
          (fun y ↦ ENNReal.ofReal (awgnDensity σ (constellation x) y))) Set.univ = 1 := by
        rw [← awgnComplexLaw_eq_withDensity (constellation x) hσ, measure_univ]
      simpa [withDensity_apply _ MeasurableSet.univ] using hw
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod _ hm.aemeasurable]
    simp_rw [hinner]
    rw [lintegral_one, measure_univ]
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [awgnJointLaw_apply_prod constellation hσ hs ht, withDensity_apply _ (hs.prod ht),
    ← Measure.prod_restrict s t, lintegral_prod _ hm.aemeasurable]

private lemma fst_prod_snd_awgnJointLaw_eq_withDensity [MeasurableSpace X]
    [MeasurableSingletonClass X] (constellation : X ↪ ℂ) {σ : ℝ} (hσ : 0 < σ) :
    (awgnJointLaw constellation σ).fst.prod (awgnJointLaw constellation σ).snd =
      ((PMF.uniformFintype X).toMeasure.prod (volume : Measure ℂ)).withDensity
        (fun z ↦ ENNReal.ofReal (awgnMixtureDensity σ constellation z.2)) := by
  have hm : Measurable fun z : X × ℂ ↦ ENNReal.ofReal (awgnMixtureDensity σ constellation z.2) :=
    (measurable_snd_awgnMixtureDensity constellation σ).ennreal_ofReal
  have _ : IsProbabilityMeasure
      ((volume : Measure ℂ).withDensity
        (fun y ↦ ENNReal.ofReal (awgnMixtureDensity σ constellation y))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_awgnMixtureDensity hσ constellation)
        (ae_of_all _ fun y ↦ awgnMixtureDensity_nonneg σ constellation y),
      integral_awgnMixtureDensity_eq_one hσ constellation, ENNReal.ofReal_one]
  have _ : IsProbabilityMeasure
      (((PMF.uniformFintype X).toMeasure.prod (volume : Measure ℂ)).withDensity
        (fun z ↦ ENNReal.ofReal (awgnMixtureDensity σ constellation z.2))) := by
    have hmix1 :
        ∫⁻ y : ℂ, ENNReal.ofReal (awgnMixtureDensity σ constellation y) ∂volume = 1 := by
      simpa [withDensity_apply _ MeasurableSet.univ] using (measure_univ :
        ((volume : Measure ℂ).withDensity
          (fun y ↦ ENNReal.ofReal (awgnMixtureDensity σ constellation y))) Set.univ = 1)
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod _ hm.aemeasurable]
    simp_rw [hmix1]
    rw [lintegral_one, measure_univ]
  rw [fst_awgnJointLaw, snd_awgnJointLaw constellation hσ]
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.prod_prod, withDensity_apply _ ht, withDensity_apply _ (hs.prod ht),
    ← Measure.prod_restrict s t, lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [mul_comm]

private lemma integrable_awgn_log_div_mixture_prod [MeasurableSpace X]
    [MeasurableSingletonClass X] (constellation : X ↪ ℂ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z : X × ℂ ↦
      awgnDensity σ (constellation z.1) z.2 *
        Real.log (awgnDensity σ (constellation z.1) z.2 /
          awgnMixtureDensity σ constellation z.2))
      ((PMF.uniformFintype X).toMeasure.prod (volume : Measure ℂ)) := by
  let p : Measure X := (PMF.uniformFintype X).toMeasure
  have hmeas : Measurable (fun z : X × ℂ ↦
      awgnDensity σ (constellation z.1) z.2 *
        Real.log (awgnDensity σ (constellation z.1) z.2 /
          awgnMixtureDensity σ constellation z.2)) :=
    (measurable_uncurry_awgnDensity constellation σ).mul
      (Real.measurable_log.comp ((measurable_uncurry_awgnDensity constellation σ).div
        (measurable_snd_awgnMixtureDensity constellation σ)))
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x ↦ integrable_awgn_log_div_mixture hσ constellation x, ?_⟩
  exact Integrable.of_finite

/-- Finiteness of `InformationTheory.mutualInfo (awgnJointLaw constellation σ)` for `0 < σ`. -/
theorem mutualInfo_awgnJointLaw_ne_top [MeasurableSpace X] [MeasurableSingletonClass X]
    (constellation : X ↪ ℂ) {σ : ℝ} (hσ : 0 < σ) :
    InformationTheory.mutualInfo (awgnJointLaw constellation σ) ≠ ∞ := by
  rw [InformationTheory.mutualInfo_def, fst_prod_snd_awgnJointLaw_eq_withDensity constellation hσ,
    awgnJointLaw_eq_withDensity constellation hσ]
  exact InformationTheory.klDiv_withDensity_ne_top
    (measurable_uncurry_awgnDensity constellation σ)
    (measurable_snd_awgnMixtureDensity constellation σ)
    (fun z ↦ awgnDensity_nonneg σ (constellation z.1) z.2)
    (fun z ↦ awgnMixtureDensity_pos hσ constellation z.2)
    (integrable_awgn_log_div_mixture_prod constellation hσ)

/-- Exact identification of `airSDDSW constellation σ` with the base-$2$ mutual information
`InformationTheory.mutualInfo (awgnJointLaw constellation σ).toReal / Real.log 2`. -/
theorem toReal_mutualInfo_awgnJointLaw [MeasurableSpace X] [MeasurableSingletonClass X]
    (constellation : X ↪ ℂ) {σ : ℝ} (hσ : 0 < σ) :
    (InformationTheory.mutualInfo (awgnJointLaw constellation σ)).toReal / Real.log 2 =
      airSDDSW constellation σ := by
  have hint := integrable_awgn_log_div_mixture_prod constellation hσ
  have hprob1 : IsProbabilityMeasure
      (((PMF.uniformFintype X).toMeasure.prod (volume : Measure ℂ)).withDensity
        (fun z ↦ ENNReal.ofReal (awgnDensity σ (constellation z.1) z.2))) := by
    rw [← awgnJointLaw_eq_withDensity constellation hσ]
    infer_instance
  have hprob2 : IsProbabilityMeasure
      (((PMF.uniformFintype X).toMeasure.prod (volume : Measure ℂ)).withDensity
        (fun z ↦ ENNReal.ofReal (awgnMixtureDensity σ constellation z.2))) := by
    rw [← fst_prod_snd_awgnJointLaw_eq_withDensity constellation hσ]
    infer_instance
  rw [InformationTheory.mutualInfo_def, fst_prod_snd_awgnJointLaw_eq_withDensity constellation hσ,
    awgnJointLaw_eq_withDensity constellation hσ,
    InformationTheory.toReal_klDiv_withDensity_eq_densityKLDiv
      (measurable_uncurry_awgnDensity constellation σ)
      (measurable_snd_awgnMixtureDensity constellation σ)
      (fun z ↦ awgnDensity_nonneg σ (constellation z.1) z.2)
      (fun z ↦ awgnMixtureDensity_pos hσ constellation z.2) hint,
    InformationTheory.densityKLDiv_def, integral_prod _ hint, integral_uniformFintype,
    airSDDSW_def]
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [← integral_div]
  congr 1
  ext y
  dsimp only [Real.logb]
  ring

end AWGNMutualInfoBridge

/-! ### 3. Hard-Detection Pushforward, Data Processing Inequality, and AIR Hierarchy -/

section HardDetectionDPI

variable {X : Type*} [Fintype X] [Nonempty X]

/-- Borel measurability of the maximum-likelihood hard detector `mlHardDetector constellation`
into any measurable space `[MeasurableSpace X]`. -/
theorem measurable_mlHardDetector [MeasurableSpace X] (constellation : X ↪ ℂ) :
    Measurable (mlHardDetector constellation) := by
  intro s _
  have heq : mlHardDetector constellation ⁻¹' s =
      ⋃ xHat ∈ s, voronoiCell constellation xHat := by
    ext y
    simp [mem_voronoiCell_iff]
  rw [heq]
  exact (Set.toFinite s).measurableSet_biUnion fun xHat _ ↦
    measurableSet_voronoiCell constellation xHat

/-- Pushing forward the complex AWGN law `awgnComplexLaw (constellation x) (2 * σ ^ 2)` along
`mlHardDetector constellation` produces `hardDecisionDMC constellation σ hσ x`. -/
theorem map_mlHardDetector_awgnComplexLaw [MeasurableSpace X] [MeasurableSingletonClass X]
    (constellation : X ↪ ℂ) {σ : ℝ} (hσ : 0 < σ) (x : X) :
    (awgnComplexLaw (constellation x) (2 * σ ^ 2)).map (mlHardDetector constellation) =
      (hardDecisionDMC constellation σ hσ x).toMeasure := by
  refine Measure.ext_of_singleton fun xHat ↦ ?_
  have hpre : mlHardDetector constellation ⁻¹' {xHat} = voronoiCell constellation xHat := by
    ext y
    simp [mem_voronoiCell_iff]
  rw [Measure.map_apply (measurable_mlHardDetector constellation) (measurableSet_singleton xHat),
    hpre, awgnComplexLaw_eq_withDensity (constellation x) hσ,
    withDensity_apply _ (measurableSet_voronoiCell constellation xHat),
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_awgnDensity hσ (constellation x)).integrableOn)
      (ae_of_all _ fun y ↦ awgnDensity_nonneg σ (constellation x) y),
    PMF.toMeasure_apply_singleton _ xHat (measurableSet_singleton xHat),
    hardDecisionDMC_apply]

/-- Pushing forward the continuous joint AWGN law along `Prod.map id (mlHardDetector constellation)`
produces the joint PMF law of `hardDecisionDMC constellation σ hσ` under uniform input. -/
theorem map_mlHardDetector_awgnJointLaw [MeasurableSpace X] [MeasurableSingletonClass X]
    (constellation : X ↪ ℂ) {σ : ℝ} (hσ : 0 < σ) :
    (awgnJointLaw constellation σ).map (Prod.map id (mlHardDetector constellation)) =
      (InformationTheory.channelJointPMF (PMF.uniformFintype X)
        (hardDecisionDMC constellation σ hσ)).toMeasure := by
  refine Measure.ext_of_singleton fun ⟨x, xHat⟩ ↦ ?_
  have hpre : Prod.map (id : X → X) (mlHardDetector constellation) ⁻¹' {(x, xHat)} =
      {x} ×ˢ voronoiCell constellation xHat := by
    ext ⟨a, y⟩
    simp [mem_voronoiCell_iff]
  have hmap_meas : Measurable (Prod.map (id : X → X) (mlHardDetector constellation)) :=
    measurable_id.prodMap (measurable_mlHardDetector constellation)
  rw [Measure.map_apply hmap_meas (measurableSet_singleton _), hpre,
    awgnJointLaw_apply_prod constellation hσ (measurableSet_singleton x)
      (measurableSet_voronoiCell constellation xHat),
    MeasureTheory.lintegral_singleton,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_awgnDensity hσ (constellation x)).integrableOn)
      (ae_of_all _ fun y ↦ awgnDensity_nonneg σ (constellation x) y),
    PMF.toMeasure_apply_singleton _ (x, xHat) (measurableSet_singleton _),
    InformationTheory.channelJointPMF_apply, PMF.toMeasure_apply_singleton _ x
      (measurableSet_singleton x),
    hardDecisionDMC_apply, mul_comm]

/-- **Data processing inequality between symbol-wise HdChaD and SDD**: for every constellation
`constellation : X ↪ ℂ` and AWGN noise `σ > 0`,
$$I_{\mathsf{HdChaD-SW}}(\mathrm{hardDecisionDMC}) \le I_{\mathsf{SDD-SW}}.$$ -/
theorem awgnAirHdChaDSW_le_airSDDSW (constellation : X ↪ ℂ) (σ : ℝ) (hσ : 0 < σ) :
    awgnAirHdChaDSW constellation σ hσ ≤ airSDDSW constellation σ := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hdpi := InformationTheory.mutualInfo_map_prodMap_le
    (awgnJointLaw constellation σ) measurable_id (measurable_mlHardDetector constellation)
  rw [map_mlHardDetector_awgnJointLaw constellation hσ] at hdpi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htr := ENNReal.toReal_mono (mutualInfo_awgnJointLaw_ne_top constellation hσ) hdpi
  have hdiv := div_le_div_of_nonneg_right htr hlog2_pos.le
  rw [InformationTheory.toReal_mutualInfo_channelJointPMF,
    toReal_mutualInfo_awgnJointLaw constellation hσ] at hdiv
  exact hdiv

private lemma mul_log_sub_mul_log_ge_sub_kl {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log p - p * Real.log q := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [hq.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    rw [Real.log_div hq.ne' hp_pos.ne'] at hmul
    have hrhs : p * (q / p - 1) = q - p := by field_simp [hp_pos.ne']
    linarith

/-- Nonnegativity of `gmiHDDSWClosedForm M δ` for `2 ≤ M` and `0 ≤ δ ≤ 1`. -/
theorem gmiHDDSWClosedForm_nonneg {M : ℕ} (hM : 2 ≤ M) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 ≤ gmiHDDSWClosedForm M δ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM; linarith
  have hq0 : 0 < (M : ℝ)⁻¹ := inv_pos.mpr hM_pos
  have hq1 : 0 < ((M : ℝ) - 1) / (M : ℝ) := div_pos hM1_pos hM_pos
  have h1m : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have hkl0 := mul_log_sub_mul_log_ge_sub_kl h1m hq0
  have hkl1 := mul_log_sub_mul_log_ge_sub_kl hδ0 hq1
  have hq_sum : (M : ℝ)⁻¹ + ((M : ℝ) - 1) / (M : ℝ) = 1 := by
    field_simp [hM_pos.ne']; ring
  have hsum : 0 ≤ ((1 - δ) * Real.log (1 - δ) - (1 - δ) * Real.log (M : ℝ)⁻¹) +
      (δ * Real.log δ - δ * Real.log (((M : ℝ) - 1) / (M : ℝ))) := by
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : gmiHDDSWClosedForm M δ =
      (((1 - δ) * Real.log (1 - δ) - (1 - δ) * Real.log (M : ℝ)⁻¹) +
        (δ * Real.log δ - δ * Real.log (((M : ℝ) - 1) / (M : ℝ)))) / Real.log 2 := by
    rw [gmiHDDSWClosedForm_def, binaryEntropy2_eq_neg_mul_logb_sub, Real.log_inv,
      Real.log_div hM1_pos.ne' hM_pos.ne']
    dsimp [Real.logb]
    ring
  rw [heq]
  exact div_nonneg hsum hlog2_pos.le

/-- **Complete symbol-wise AIR hierarchy** over the complex AWGN channel: for any injective
constellation `constellation : X ↪ ℂ` with `2 ≤ Fintype.card X` and any `0 < σ`,
$$0 \le I_{\mathsf{HDD-SW}}^{\mathsf{gmi}} \le I_{\mathsf{HdChaD-SW}} \le
  I_{\mathsf{SDD-SW}} \le \log_2 M.$$ -/
theorem symbolWise_air_hierarchy (constellation : X ↪ ℂ) (hM : 2 ≤ Fintype.card X)
    (σ : ℝ) (hσ : 0 < σ) :
    0 ≤ gmiHDDSWClosedForm (Fintype.card X) (symbolErrorProb (hardDecisionDMC constellation σ hσ)) ∧
      gmiHDDSWClosedForm (Fintype.card X) (symbolErrorProb (hardDecisionDMC constellation σ hσ)) ≤
        awgnAirHdChaDSW constellation σ hσ ∧
      awgnAirHdChaDSW constellation σ hσ ≤ airSDDSW constellation σ ∧
      airSDDSW constellation σ ≤ Real.logb 2 (Fintype.card X) := by
  let W := hardDecisionDMC constellation σ hσ
  refine ⟨gmiHDDSWClosedForm_nonneg hM (symbolErrorProb_nonneg W) (symbolErrorProb_le_one W),
    gmiHDDSWClosedForm_hardDecisionDMC_le_awgnAirHdChaDSW constellation hM σ hσ,
    awgnAirHdChaDSW_le_airSDDSW constellation σ hσ,
    airSDDSW_le_logb_card constellation hσ⟩

end HardDetectionDPI

end Papers.arxiv_1705_07011
