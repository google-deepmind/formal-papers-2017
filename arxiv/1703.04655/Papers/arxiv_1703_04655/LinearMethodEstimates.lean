module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Babenko, Svitlana Konareva,
   "Inequalities of Jackson–Stechkin type for approximation of elements of Hilbert space
   (in Russian)", arXiv:1703.04655v1, https://arxiv.org/abs/1703.04655. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import Papers.arxiv_1703_04655.ModulusOfContinuity
public import Papers.arxiv_1703_04655.OperatorInequalities
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Linear Approximation Method Estimates and Jackson-Stechkin Inequalities

Formalization of Sections 5 and 6 (including Theorem 2, Theorem 3, Corollary 2, and counterexamples
for the Section 6 constant expression) of Babenko and Konareva,
*Inequalities of Jackson–Stechkin type for approximation of elements of Hilbert space
(in Russian)*, `arXiv:1703.04655v1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
on canonical `TauCeti.ProjValMeasure ℝ H` and `TauCeti.BoundedBorelFunction ℝ` carriers.

## Main declarations

- Spectral subspaces and best approximation: `spectralSubspace`, `bestSpectralApprox`,
  `bestSpectralApprox_eq_norm_sub_proj`, `bestSpectralApprox_eq_norm_proj_compl`,
  `bestSpectralApprox_sq_eq_diag`.
- Admissible linear approximation methods and bounded Borel symbols: `IsAdmissibleLambda`,
  `lambdaSymbol`, `approxMethod`, `thetaSymbol`, `sqrtGammaSymbol`, `ratioSymbol`,
  `conjThetaDivGammaSymbol`.
- Theorem 2 (functional estimates and sharpness): `theorem_2_ineq`, `theorem_2_sharp`,
  `theorem_2_proj`, `theorem_2_proj_sharp`.
- Theorem 3 and Corollary 2 (Jackson-Stechkin inequalities and sharpness): `exactMethodConst`,
  `theorem_3_norm_le`, `theorem_3_norm_eq`, `theorem_3_ineq`, `theorem_3_sharp`,
  `theorem_3_inf_const`, `theorem_3_bestApprox`, `theorem_3_bestApprox_sharp`,
  `corollary_2_lp`, `corollary_2_sup`.
- Concrete counterexamples on `L²(ℝ)` for the Section 6 constant formula:
  `erratum_HFunc_vanishes`, `erratum_separated_bound_not_sharp`.
-/

public section

namespace Papers.arxiv_1703_04655

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

/-! ### 1. Spectral Subspace and Best Approximation -/

section SpectralSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complement of `(-σ, σ)` as the outer spectral set `{t : ℝ | σ ≤ |t|}`. -/
theorem compl_Ioo_neg_eq_abs_ge (σ : ℝ) : (Set.Ioo (-σ) σ)ᶜ = {t : ℝ | σ ≤ |t|} := by
  ext t; simp only [Set.mem_compl_iff, Set.mem_Ioo, Set.mem_ofPred_eq, abs_lt.symm, not_lt]

/-- Spectral subspace `W_σ = E((-σ, σ))(H)` associated with a projection-valued measure `P`. -/
noncomputable def spectralSubspace (P : TauCeti.ProjValMeasure ℝ H) (σ : ℝ) : Submodule ℂ H :=
  (P.proj (Set.Ioo (-σ) σ) measurableSet_Ioo).range

/-- Definitional unfolding of `spectralSubspace`. -/
theorem spectralSubspace_def (P : TauCeti.ProjValMeasure ℝ H) (σ : ℝ) :
    spectralSubspace P σ = (P.proj (Set.Ioo (-σ) σ) measurableSet_Ioo).range := by rfl

/-- Membership in `spectralSubspace P σ` holds if and only if `P.proj (-σ, σ)` fixes `x`. -/
@[simp]
theorem mem_spectralSubspace_iff (P : TauCeti.ProjValMeasure ℝ H) (σ : ℝ) (x : H) :
    x ∈ spectralSubspace P σ ↔ P.proj (Set.Ioo (-σ) σ) measurableSet_Ioo x = x := by
  rw [spectralSubspace_def, LinearMap.mem_range]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ P.proj_apply_proj _ _ y, fun hx ↦ ⟨x, hx⟩⟩

/-- Every `spectralSubspace P σ` is closed in `H`. -/
theorem isClosed_spectralSubspace (P : TauCeti.ProjValMeasure ℝ H) (σ : ℝ) :
    IsClosed (spectralSubspace P σ : Set H) := by
  have heq : (spectralSubspace P σ : Set H) =
      {x : H | P.proj (Set.Ioo (-σ) σ) measurableSet_Ioo x = x} := by
    ext x; exact mem_spectralSubspace_iff P σ x
  rw [heq]
  exact isClosed_eq (P.proj (Set.Ioo (-σ) σ) measurableSet_Ioo).continuous continuous_id

/-- Best approximation `E_σ(x) = inf_{y ∈ W_σ} ‖x - y‖` of `x` by `spectralSubspace P σ`. -/
noncomputable def bestSpectralApprox (P : TauCeti.ProjValMeasure ℝ H) (σ : ℝ) (x : H) : ℝ :=
  Metric.infDist x (spectralSubspace P σ : Set H)

/-- Definitional unfolding of `bestSpectralApprox`. -/
theorem bestSpectralApprox_def (P : TauCeti.ProjValMeasure ℝ H) (σ : ℝ) (x : H) :
    bestSpectralApprox P σ x = Metric.infDist x (spectralSubspace P σ : Set H) := by rfl

/-- Nonnegativity of `bestSpectralApprox`. -/
theorem bestSpectralApprox_nonneg (P : TauCeti.ProjValMeasure ℝ H) (σ : ℝ) (x : H) :
    0 ≤ bestSpectralApprox P σ x := by
  rw [bestSpectralApprox_def]; exact Metric.infDist_nonneg

/-- Hilbert-space orthogonal projection formula `E_σ(x) = ‖x - E((-σ, σ)) x‖`. -/
theorem bestSpectralApprox_eq_norm_sub_proj (P : TauCeti.ProjValMeasure ℝ H) (σ : ℝ) (x : H) :
    bestSpectralApprox P σ x = ‖x - P.proj (Set.Ioo (-σ) σ) measurableSet_Ioo x‖ := by
  rw [bestSpectralApprox_def]
  set Q := P.proj (Set.Ioo (-σ) σ) measurableSet_Ioo
  have hmem : Q x ∈ (spectralSubspace P σ : Set H) := by
    rw [SetLike.mem_coe, mem_spectralSubspace_iff]
    exact P.proj_apply_proj (Set.Ioo (-σ) σ) measurableSet_Ioo x
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hmem).trans_eq (dist_eq_norm x (Q x))) ?_
  refine (Metric.le_infDist ⟨Q x, hmem⟩).mpr fun y hy => ?_
  rw [dist_eq_norm]
  have hyQ : Q y = y := (mem_spectralSubspace_iff P σ y).mp hy
  have horth : ⟪x - Q x, Q x - y⟫_ℂ = 0 := by
    have hQy : Q (Q x - y) = Q x - y := by rw [map_sub, P.proj_apply_proj, hyQ]
    have hstar : Q.adjoint = Q := by
      rw [← ContinuousLinearMap.star_eq_adjoint, (P.isSelfAdjoint_proj _ _).star_eq]
    rw [← hQy, ← ContinuousLinearMap.adjoint_inner_left, hstar, map_sub, P.proj_apply_proj,
      sub_self, inner_zero_left]
  have hsplit : x - y = (x - Q x) + (Q x - y) := by abel
  have hpyth : ‖x - y‖ ^ 2 = ‖x - Q x‖ ^ 2 + ‖Q x - y‖ ^ 2 := by
    rw [hsplit, norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
  nlinarith [sq_nonneg ‖Q x - y‖, norm_nonneg (x - Q x), norm_nonneg (x - y)]

/-- Complementary projection formula `E_σ(x) = ‖E(ℝ \ (-σ, σ)) x‖`. -/
theorem bestSpectralApprox_eq_norm_proj_compl (P : TauCeti.ProjValMeasure ℝ H) (σ : ℝ) (x : H) :
    bestSpectralApprox P σ x = ‖P.proj (Set.Ioo (-σ) σ)ᶜ measurableSet_Ioo.compl x‖ := by
  rw [bestSpectralApprox_eq_norm_sub_proj, P.proj_compl]; rfl

/-- Spectral measure formula `E_σ(x)² = (P.diag x)({t | σ ≤ |t|}).toReal`. -/
theorem bestSpectralApprox_sq_eq_diag (P : TauCeti.ProjValMeasure ℝ H) (σ : ℝ) (x : H) :
    bestSpectralApprox P σ x ^ 2 = ((P.diag x) (Set.Ioo (-σ) σ)ᶜ).toReal := by
  rw [bestSpectralApprox_eq_norm_proj_compl, P.norm_sq_proj_apply]

end SpectralSubspace

/-! ### 2. Admissible Linear Approximation Methods and Spectral Symbols -/

section LinearMethods

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Admissibility of `lam : ℝ → ℂ` on `(-σ, σ)`: continuous and bounded on `(-σ, σ)` and
identically `1` on `(-ε, ε)` for some `0 < ε < σ`. -/
def IsAdmissibleLambda (σ : ℝ) (lam : ℝ → ℂ) : Prop :=
  ContinuousOn lam (Set.Ioo (-σ) σ) ∧ Bornology.IsBounded (lam '' Set.Ioo (-σ) σ) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε < σ ∧ ∀ t ∈ Set.Ioo (-ε) ε, lam t = 1

/-- Definitional unfolding of `IsAdmissibleLambda`. -/
theorem isAdmissibleLambda_def (σ : ℝ) (lam : ℝ → ℂ) :
    IsAdmissibleLambda σ lam =
      (ContinuousOn lam (Set.Ioo (-σ) σ) ∧ Bornology.IsBounded (lam '' Set.Ioo (-σ) σ) ∧
        ∃ ε : ℝ, 0 < ε ∧ ε < σ ∧ ∀ t ∈ Set.Ioo (-ε) ε, lam t = 1) := by rfl

/-- Logical characterization of `IsAdmissibleLambda`. -/
theorem isAdmissibleLambda_iff {σ : ℝ} {lam : ℝ → ℂ} :
    IsAdmissibleLambda σ lam ↔
      ContinuousOn lam (Set.Ioo (-σ) σ) ∧ Bornology.IsBounded (lam '' Set.Ioo (-σ) σ) ∧
        ∃ ε : ℝ, 0 < ε ∧ ε < σ ∧ ∀ t ∈ Set.Ioo (-ε) ε, lam t = 1 := Iff.rfl

/-- Continuity of an admissible `lam` on `(-σ, σ)`. -/
theorem IsAdmissibleLambda.continuousOn {σ : ℝ} {lam : ℝ → ℂ} (hlam : IsAdmissibleLambda σ lam) :
    ContinuousOn lam (Set.Ioo (-σ) σ) := hlam.1

/-- Boundedness of an admissible `lam` on `(-σ, σ)`. -/
theorem IsAdmissibleLambda.isBounded {σ : ℝ} {lam : ℝ → ℂ} (hlam : IsAdmissibleLambda σ lam) :
    Bornology.IsBounded (lam '' Set.Ioo (-σ) σ) := hlam.2.1

/-- Local constancy of an admissible `lam` around `0`. -/
theorem IsAdmissibleLambda.exists_eq_one_Ioo {σ : ℝ} {lam : ℝ → ℂ}
    (hlam : IsAdmissibleLambda σ lam) :
    ∃ ε : ℝ, 0 < ε ∧ ε < σ ∧ ∀ t ∈ Set.Ioo (-ε) ε, lam t = 1 := hlam.2.2

/-- Every admissible `lam` implies `0 < σ`. -/
theorem IsAdmissibleLambda.sigma_pos {σ : ℝ} {lam : ℝ → ℂ} (hlam : IsAdmissibleLambda σ lam) :
    0 < σ := by
  obtain ⟨ε, hε0, hεσ, _⟩ := hlam.exists_eq_one_Ioo; exact hε0.trans hεσ

/-- The constant function `1` is admissible on `(-σ, σ)` whenever `0 < σ`. -/
theorem isAdmissibleLambda_const_one {σ : ℝ} (hσ : 0 < σ) :
    IsAdmissibleLambda σ (fun _ : ℝ ↦ (1 : ℂ)) := by
  rw [isAdmissibleLambda_iff]
  refine ⟨continuousOn_const, ?_, σ / 2, half_pos hσ, half_lt_self hσ, fun _ _ ↦ rfl⟩
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨1, fun _ ⟨_, _, hy⟩ ↦ by simp [← hy]⟩

private lemma measurable_indicator_of_continuousOn {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℂ}
    (hf : ContinuousOn f s) : Measurable (s.indicator f) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hopen : IsOpen (s ∩ f ⁻¹' U) := hf.isOpen_inter_preimage hs hU
  by_cases h0 : (0 : ℂ) ∈ U
  · have hpre : s.indicator f ⁻¹' U = (s ∩ f ⁻¹' U) ∪ sᶜ := by
      ext t; by_cases ht : t ∈ s <;> simp [ht, h0]
    rw [hpre]; exact hopen.measurableSet.union hs.measurableSet.compl
  · have hpre : s.indicator f ⁻¹' U = s ∩ f ⁻¹' U := by
      ext t; by_cases ht : t ∈ s <;> simp [ht, h0]
    rw [hpre]; exact hopen.measurableSet

/-- Bounded Borel symbol `t ↦ 1_{(-σ, σ)}(t) λ(t)` of an admissible approximation method. -/
noncomputable def lambdaSymbol (σ : ℝ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction ((Set.Ioo (-σ) σ).indicator lam)
    (measurable_indicator_of_continuousOn isOpen_Ioo hlam.continuousOn)
    (by
      obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hlam.isBounded
      refine ⟨max M 0, le_max_right M 0, fun t ↦ ?_⟩
      by_cases ht : t ∈ Set.Ioo (-σ) σ
      · rw [Set.indicator_of_mem ht]
        have hmem : lam t ∈ Metric.closedBall (0 : ℂ) M := hM ⟨t, ht, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact hmem.trans (le_max_left M 0)
      · rw [Set.indicator_of_notMem ht, norm_zero]; exact le_max_right M 0)

/-- Pointwise evaluation of `lambdaSymbol`. -/
@[simp]
theorem lambdaSymbol_apply (σ : ℝ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) (t : ℝ) :
    lambdaSymbol σ lam hlam t = (Set.Ioo (-σ) σ).indicator lam t :=
  TauCeti.BoundedBorelFunction.ofFunction_apply _ _ _ t

/-- Linear approximation operator `Λ = ∫_{|t| < σ} λ(t) dE(t)`. -/
noncomputable def approxMethod (P : TauCeti.ProjValMeasure ℝ H) (σ : ℝ) (lam : ℝ → ℂ)
    (hlam : IsAdmissibleLambda σ lam) : H →L[ℂ] H :=
  P.integral (lambdaSymbol σ lam hlam)

/-- Definitional unfolding of `approxMethod`. -/
theorem approxMethod_def (P : TauCeti.ProjValMeasure ℝ H) (σ : ℝ) (lam : ℝ → ℂ)
    (hlam : IsAdmissibleLambda σ lam) :
    approxMethod P σ lam hlam = P.integral (lambdaSymbol σ lam hlam) := by rfl

/-- Every value of `approxMethod P σ lam hlam` lies in `spectralSubspace P σ`. -/
theorem approxMethod_mem_spectralSubspace (P : TauCeti.ProjValMeasure ℝ H) (σ : ℝ) (lam : ℝ → ℂ)
    (hlam : IsAdmissibleLambda σ lam) (x : H) :
    approxMethod P σ lam hlam x ∈ spectralSubspace P σ := by
  rw [mem_spectralSubspace_iff, approxMethod_def, ← P.integral_indicator measurableSet_Ioo]
  have hmul : TauCeti.BoundedBorelFunction.indicator (Set.Ioo (-σ) σ) measurableSet_Ioo 1 *
      lambdaSymbol σ lam hlam = lambdaSymbol σ lam hlam := by
    ext t
    simp only [TauCeti.BoundedBorelFunction.mul_apply,
      TauCeti.BoundedBorelFunction.indicator_apply, lambdaSymbol_apply]
    by_cases ht : t ∈ Set.Ioo (-σ) σ <;> simp [ht]
  simpa [map_mul] using congrArg (fun g ↦ P.integral g x) hmul

/-- For `λ ≡ 1`, `approxMethod` coincides with the spectral projection `P.proj (-σ, σ)`. -/
theorem approxMethod_const_one (P : TauCeti.ProjValMeasure ℝ H) {σ : ℝ} (hσ : 0 < σ) :
    approxMethod P σ (fun _ : ℝ ↦ (1 : ℂ)) (isAdmissibleLambda_const_one hσ) =
      P.proj (Set.Ioo (-σ) σ) measurableSet_Ioo := by
  rw [approxMethod_def, ← P.integral_indicator measurableSet_Ioo]
  congr 1; ext t
  by_cases ht : t ∈ Set.Ioo (-σ) σ <;>
    simp [TauCeti.BoundedBorelFunction.indicator_apply, ht]

/-- Remainder symbol `θ(t) = 1 - 1_{(-σ, σ)}(t) λ(t)`. -/
noncomputable def thetaSymbol (σ : ℝ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    TauCeti.BoundedBorelFunction ℝ :=
  1 - lambdaSymbol σ lam hlam

/-- Definitional unfolding of `thetaSymbol`. -/
theorem thetaSymbol_def (σ : ℝ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    thetaSymbol σ lam hlam = 1 - lambdaSymbol σ lam hlam := by rfl

/-- Pointwise evaluation of `thetaSymbol`. -/
@[simp]
theorem thetaSymbol_apply (σ : ℝ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) (t : ℝ) :
    thetaSymbol σ lam hlam t = 1 - (Set.Ioo (-σ) σ).indicator lam t := by
  rw [thetaSymbol_def, TauCeti.BoundedBorelFunction.sub_apply,
    TauCeti.BoundedBorelFunction.one_apply, lambdaSymbol_apply]

/-- Inside `(-σ, σ)`, `thetaSymbol σ lam hlam t = 1 - lam t`. -/
theorem thetaSymbol_apply_of_lt {σ : ℝ} {lam : ℝ → ℂ} (hlam : IsAdmissibleLambda σ lam)
    {t : ℝ} (ht : |t| < σ) : thetaSymbol σ lam hlam t = 1 - lam t := by
  rw [thetaSymbol_apply, Set.indicator_of_mem (abs_lt.mp ht)]

/-- Outside `(-σ, σ)`, `thetaSymbol σ lam hlam t = 1`. -/
theorem thetaSymbol_apply_of_ge {σ : ℝ} {lam : ℝ → ℂ} (hlam : IsAdmissibleLambda σ lam)
    {t : ℝ} (ht : σ ≤ |t|) : thetaSymbol σ lam hlam t = 1 := by
  have hnot : t ∉ Set.Ioo (-σ) σ := by rw [Set.mem_Ioo, ← abs_lt]; exact not_lt.mpr ht
  rw [thetaSymbol_apply, Set.indicator_of_notMem hnot, sub_zero]

/-- For `λ ≡ 1`, `thetaSymbol` is the indicator of `(-σ, σ)ᶜ`. -/
theorem thetaSymbol_const_one {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    thetaSymbol σ (fun _ : ℝ ↦ (1 : ℂ)) (isAdmissibleLambda_const_one hσ) t =
      (Set.Ioo (-σ) σ)ᶜ.indicator 1 t := by
  by_cases ht : t ∈ Set.Ioo (-σ) σ <;> simp [thetaSymbol_apply, ht]

/-- Remainder operator identity `I - Λ = ∫ θ(t) dE(t)`. -/
theorem id_sub_approxMethod (P : TauCeti.ProjValMeasure ℝ H) (σ : ℝ) (lam : ℝ → ℂ)
    (hlam : IsAdmissibleLambda σ lam) :
    ContinuousLinearMap.id ℂ H - approxMethod P σ lam hlam =
      P.integral (thetaSymbol σ lam hlam) := by
  rw [thetaSymbol_def, map_sub, map_one, approxMethod_def]; rfl

private lemma measurable_gammaComp (ψ V : ℝ → ℝ) (hψ : InPhiClass ψ) (hV : IsWeight V) (δ : ℝ) :
    Measurable (fun t : ℝ ↦ gammaKernel ψ V (δ * t)) :=
  (continuous_gammaKernel hψ hV).measurable.comp (measurable_const.mul measurable_id)

private lemma theta_zero_of_lt_eps {σ ε t : ℝ} {lam : ℝ → ℂ} (hlam : IsAdmissibleLambda σ lam)
    (hεσ : ε < σ) (hε1 : ∀ u ∈ Set.Ioo (-ε) ε, lam u = 1) (ht : |t| < ε) :
    thetaSymbol σ lam hlam t = 0 := by
  rw [thetaSymbol_apply_of_lt hlam (ht.trans hεσ), hε1 t (abs_lt.mp ht), sub_self]

private lemma gamma_pos_of_theta_ne_zero {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V)
    {δ σ t : ℝ} (hδ : 0 < δ) {lam : ℝ → ℂ} (hlam : IsAdmissibleLambda σ lam)
    (hθ : thetaSymbol σ lam hlam t ≠ 0) : 0 < gammaKernel ψ V (δ * t) := by
  refine gammaKernel_pos_of_ne_zero hψ hV fun h0 ↦ ?_
  rcases mul_eq_zero.mp h0 with hδ0 | ht0
  · exact hδ.ne' hδ0
  · obtain ⟨ε, hε0, hεσ, hε1⟩ := hlam.exists_eq_one_Ioo
    exact hθ (theta_zero_of_lt_eps hlam hεσ hε1 (by simpa [ht0] using hε0))

/-- Square-root averaging kernel symbol `t ↦ √(Γ(V; δ t))`. -/
noncomputable def sqrtGammaSymbol (ψ V : ℝ → ℝ) (hψ : InPhiClass ψ) (hV : IsWeight V) (δ : ℝ) :
    TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun t : ℝ ↦ ((Real.sqrt (gammaKernel ψ V (δ * t)) : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (measurable_gammaComp ψ V hψ hV δ)))
    (by
      obtain ⟨M, _, hM⟩ := gammaKernel_le_bound hψ hV
      refine ⟨Real.sqrt M, Real.sqrt_nonneg M, fun t ↦ ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hM (δ * t)))

/-- Pointwise evaluation of `sqrtGammaSymbol`. -/
@[simp]
theorem sqrtGammaSymbol_apply (ψ V : ℝ → ℝ) (hψ : InPhiClass ψ) (hV : IsWeight V) (δ t : ℝ) :
    sqrtGammaSymbol ψ V hψ hV δ t = ((Real.sqrt (gammaKernel ψ V (δ * t)) : ℝ) : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply _ _ _ t

/-- `sqrtGammaSymbol` is self-adjoint (`star`-invariant) as a real-valued symbol. -/
@[simp]
theorem star_sqrtGammaSymbol (ψ V : ℝ → ℝ) (hψ : InPhiClass ψ) (hV : IsWeight V) (δ : ℝ) :
    star (sqrtGammaSymbol ψ V hψ hV δ) = sqrtGammaSymbol ψ V hψ hV δ := by ext t; simp

/-- Ratio symbol `t ↦ θ(t) / √(Γ(V; δ t))` (with `0 / 0 = 0` near the origin). -/
noncomputable def ratioSymbol (ψ V : ℝ → ℝ) (hψ : InPhiClass ψ) (hV : IsWeight V)
    {δ σ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun t : ℝ ↦ thetaSymbol σ lam hlam t / ((Real.sqrt (gammaKernel ψ V (δ * t)) : ℝ) : ℂ))
    ((thetaSymbol σ lam hlam).measurable.div
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp (measurable_gammaComp ψ V hψ hV δ))))
    (by
      obtain ⟨ε, hε0, hεσ, hε1⟩ := hlam.exists_eq_one_Ioo
      obtain ⟨c, hc0, hc⟩ := exists_pos_le_gammaKernel hψ hV (mul_pos hδ hε0)
      refine ⟨‖thetaSymbol σ lam hlam‖ / Real.sqrt c,
        div_nonneg (norm_nonneg _) (Real.sqrt_nonneg c), fun t ↦ ?_⟩
      by_cases ht : |t| < ε
      · rw [theta_zero_of_lt_eps hlam hεσ hε1 ht, zero_div, norm_zero]
        exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg c)
      · have hδt : δ * ε ≤ |δ * t| := by
          rw [abs_mul, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_left (not_lt.mp ht) hδ.le
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact div_le_div₀ (norm_nonneg _) ((thetaSymbol σ lam hlam).norm_coe_le_norm t)
          (Real.sqrt_pos.mpr hc0) (Real.sqrt_le_sqrt (hc (δ * t) hδt)))

/-- Pointwise evaluation of `ratioSymbol`. -/
@[simp]
theorem ratioSymbol_apply (ψ V : ℝ → ℝ) (hψ : InPhiClass ψ) (hV : IsWeight V)
    {δ σ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) (t : ℝ) :
    ratioSymbol ψ V hψ hV hδ lam hlam t =
      thetaSymbol σ lam hlam t / ((Real.sqrt (gammaKernel ψ V (δ * t)) : ℝ) : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply _ _ _ t

/-- Extremal symbol `t ↦ conj(θ(t)) / Γ(V; δ t)` (with `0 / 0 = 0` near the origin). -/
noncomputable def conjThetaDivGammaSymbol (ψ V : ℝ → ℝ) (hψ : InPhiClass ψ) (hV : IsWeight V)
    {δ σ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun t : ℝ ↦ star (thetaSymbol σ lam hlam t) / ((gammaKernel ψ V (δ * t) : ℝ) : ℂ))
    ((star (thetaSymbol σ lam hlam)).measurable.div
      (Complex.continuous_ofReal.measurable.comp (measurable_gammaComp ψ V hψ hV δ)))
    (by
      obtain ⟨ε, hε0, hεσ, hε1⟩ := hlam.exists_eq_one_Ioo
      obtain ⟨c, hc0, hc⟩ := exists_pos_le_gammaKernel hψ hV (mul_pos hδ hε0)
      refine ⟨‖thetaSymbol σ lam hlam‖ / c, div_nonneg (norm_nonneg _) hc0.le, fun t ↦ ?_⟩
      by_cases ht : |t| < ε
      · rw [theta_zero_of_lt_eps hlam hεσ hε1 ht, star_zero, zero_div, norm_zero]
        exact div_nonneg (norm_nonneg _) hc0.le
      · have hδt : δ * ε ≤ |δ * t| := by
          rw [abs_mul, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_left (not_lt.mp ht) hδ.le
        have hγ : c ≤ gammaKernel ψ V (δ * t) := hc (δ * t) hδt
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (hc0.le.trans hγ)]
        exact div_le_div₀ (norm_nonneg _) ((thetaSymbol σ lam hlam).norm_coe_le_norm t) hc0 hγ)

/-- Pointwise evaluation of `conjThetaDivGammaSymbol`. -/
@[simp]
theorem conjThetaDivGammaSymbol_apply (ψ V : ℝ → ℝ) (hψ : InPhiClass ψ) (hV : IsWeight V)
    {δ σ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) (t : ℝ) :
    conjThetaDivGammaSymbol ψ V hψ hV hδ lam hlam t =
      star (thetaSymbol σ lam hlam t) / ((gammaKernel ψ V (δ * t) : ℝ) : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply _ _ _ t

private noncomputable def invSqrtGammaCutoffSymbol (ψ V : ℝ → ℝ) (hψ : InPhiClass ψ)
    (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun t ↦ if thetaSymbol σ lam hlam t = 0 then 0
      else (((Real.sqrt (gammaKernel ψ V (δ * t)) : ℝ) : ℂ))⁻¹)
    (Measurable.ite (measurableSet_eq_fun (thetaSymbol σ lam hlam).measurable measurable_const)
      measurable_const
      ((Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp (measurable_gammaComp ψ V hψ hV δ))).inv))
    (by
      obtain ⟨ε, hε0, hεσ, hε1⟩ := hlam.exists_eq_one_Ioo
      obtain ⟨c, hc0, hc⟩ := exists_pos_le_gammaKernel hψ hV (mul_pos hδ hε0)
      refine ⟨(Real.sqrt c)⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg c), fun t ↦ ?_⟩
      by_cases hθ : thetaSymbol σ lam hlam t = 0
      · simp [hθ, inv_nonneg.mpr (Real.sqrt_nonneg c)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hθ), norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have ht_ge : ε ≤ |t| := not_lt.mp fun ht ↦ hθ (theta_zero_of_lt_eps hlam hεσ hε1 ht)
        have hδt : δ * ε ≤ |δ * t| := by
          rw [abs_mul, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_left ht_ge hδ.le
        exact inv_anti₀ (Real.sqrt_pos.mpr hc0) (Real.sqrt_le_sqrt (hc (δ * t) hδt)))

private noncomputable def conjPhaseDivGammaSymbol (ψ V : ℝ → ℝ) (hψ : InPhiClass ψ)
    (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun t ↦ if thetaSymbol σ lam hlam t = 0 then 0
      else star (thetaSymbol σ lam hlam t) /
        (thetaSymbol σ lam hlam t * ((gammaKernel ψ V (δ * t) : ℝ) : ℂ)))
    (Measurable.ite (measurableSet_eq_fun (thetaSymbol σ lam hlam).measurable measurable_const)
      measurable_const
      ((star (thetaSymbol σ lam hlam)).measurable.div
        ((thetaSymbol σ lam hlam).measurable.mul
          (Complex.continuous_ofReal.measurable.comp (measurable_gammaComp ψ V hψ hV δ)))))
    (by
      obtain ⟨ε, hε0, hεσ, hε1⟩ := hlam.exists_eq_one_Ioo
      obtain ⟨c, hc0, hc⟩ := exists_pos_le_gammaKernel hψ hV (mul_pos hδ hε0)
      refine ⟨c⁻¹, inv_nonneg.mpr hc0.le, fun t ↦ ?_⟩
      by_cases hθ : thetaSymbol σ lam hlam t = 0
      · simp [hθ, inv_nonneg.mpr hc0.le]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hθ), norm_div, norm_mul, norm_star,
          Complex.norm_real]
        have ht_ge : ε ≤ |t| := not_lt.mp fun ht ↦ hθ (theta_zero_of_lt_eps hlam hεσ hε1 ht)
        have hδt : δ * ε ≤ |δ * t| := by
          rw [abs_mul, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_left ht_ge hδ.le
        have hγ : c ≤ gammaKernel ψ V (δ * t) := hc (δ * t) hδt
        rw [Real.norm_of_nonneg (hc0.le.trans hγ), div_mul_eq_div_div,
          div_self (norm_ne_zero_iff.mpr hθ), one_div]
        exact inv_anti₀ hc0 hγ)

/-- Commutativity of `P.integral (sqrtGammaSymbol ...)` and `I - approxMethod`. -/
theorem commute_sqrtGamma_id_sub_approxMethod (P : TauCeti.ProjValMeasure ℝ H)
    {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) (δ σ : ℝ) (lam : ℝ → ℂ)
    (hlam : IsAdmissibleLambda σ lam) :
    (P.integral (sqrtGammaSymbol ψ V hψ hV δ)).comp
        (ContinuousLinearMap.id ℂ H - approxMethod P σ lam hlam) =
      (ContinuousLinearMap.id ℂ H - approxMethod P σ lam hlam).comp
        (P.integral (sqrtGammaSymbol ψ V hψ hV δ)) := by
  rw [id_sub_approxMethod]
  change P.integral (sqrtGammaSymbol ψ V hψ hV δ) * P.integral (thetaSymbol σ lam hlam) =
    P.integral (thetaSymbol σ lam hlam) * P.integral (sqrtGammaSymbol ψ V hψ hV δ)
  rw [← map_mul, ← map_mul, mul_comm]

private theorem mul_sqrtGamma_ratio (ψ V : ℝ → ℝ) (hψ : InPhiClass ψ) (hV : IsWeight V)
    {δ σ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    sqrtGammaSymbol ψ V hψ hV δ * ratioSymbol ψ V hψ hV hδ lam hlam =
      thetaSymbol σ lam hlam := by
  ext t
  rw [TauCeti.BoundedBorelFunction.mul_apply, sqrtGammaSymbol_apply, ratioSymbol_apply]
  by_cases hθ : thetaSymbol σ lam hlam t = 0
  · simp [hθ]
  · have hsne : ((Real.sqrt (gammaKernel ψ V (δ * t)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (gamma_pos_of_theta_ne_zero hψ hV hδ hlam hθ)).ne'
    exact mul_div_cancel₀ _ hsne

private theorem mul_theta_invSqrtGammaCutoff (ψ V : ℝ → ℝ) (hψ : InPhiClass ψ) (hV : IsWeight V)
    {δ σ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    thetaSymbol σ lam hlam * invSqrtGammaCutoffSymbol ψ V hψ hV hδ lam hlam =
      ratioSymbol ψ V hψ hV hδ lam hlam := by
  ext t
  rw [TauCeti.BoundedBorelFunction.mul_apply, invSqrtGammaCutoffSymbol,
    TauCeti.BoundedBorelFunction.ofFunction_apply, ratioSymbol_apply]
  by_cases hθ : thetaSymbol σ lam hlam t = 0
  · simp [hθ]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hθ), div_eq_mul_inv]

private lemma comp_sqrtGamma_ratio_spec (P : TauCeti.ProjValMeasure ℝ H)
    {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ)
    (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    (P.integral (sqrtGammaSymbol ψ V hψ hV δ)).comp
        (P.integral (ratioSymbol ψ V hψ hV hδ lam hlam)) =
      ContinuousLinearMap.id ℂ H - approxMethod P σ lam hlam ∧
    ∀ x, P.integral (ratioSymbol ψ V hψ hV hδ lam hlam) x ∈
      (ContinuousLinearMap.id ℂ H - approxMethod P σ lam hlam).range := by
  refine ⟨?_, fun x ↦ ⟨P.integral (invSqrtGammaCutoffSymbol ψ V hψ hV hδ lam hlam) x, ?_⟩⟩
  · change P.integral _ * P.integral _ = _
    rw [← map_mul, mul_sqrtGamma_ratio ψ V hψ hV hδ lam hlam, id_sub_approxMethod]
  · change ((ContinuousLinearMap.id ℂ H - approxMethod P σ lam hlam) * P.integral _) x = _
    rw [id_sub_approxMethod, ← map_mul, mul_theta_invSqrtGammaCutoff ψ V hψ hV hδ lam hlam]

/-- Bounded restricted inverse condition `HasBoundedRestrictedInvComp S (I - Λ)` for the spectral
operators `S = Γ(V; δ ·)^{1/2}(A)` and `T = I - Λ`. -/
theorem hasBoundedRestrictedInvComp_spectral (P : TauCeti.ProjValMeasure ℝ H)
    {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ)
    (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    HasBoundedRestrictedInvComp (P.integral (sqrtGammaSymbol ψ V hψ hV δ))
      (ContinuousLinearMap.id ℂ H - approxMethod P σ lam hlam) := by
  rw [hasBoundedRestrictedInvComp_iff]
  obtain ⟨hcomp, hmem⟩ := comp_sqrtGamma_ratio_spec P hψ hV hδ lam hlam
  refine ⟨?_, P.integral (ratioSymbol ψ V hψ hV hδ lam hlam), hcomp, hmem⟩
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ huv
  set S := P.integral (sqrtGammaSymbol ψ V hψ hV δ)
  set T := ContinuousLinearMap.id ℂ H - approxMethod P σ lam hlam
  have hzero : S (T (u - v)) = 0 := by
    rw [map_sub, map_sub, show S (T u) = S (T v) from huv, sub_self]
  have hprod : P.integral (sqrtGammaSymbol ψ V hψ hV δ * thetaSymbol σ lam hlam) (u - v) = 0 := by
    rw [map_mul]; simpa [S, T, id_sub_approxMethod] using hzero
  have hae_θ : ⇑(thetaSymbol σ lam hlam) =ᵐ[P.diag (u - v)] 0 := by
    filter_upwards [(P.integral_apply_eq_zero_iff _ (u - v)).mp hprod] with t ht
    simp only [TauCeti.BoundedBorelFunction.mul_apply, sqrtGammaSymbol_apply, Pi.zero_apply,
      mul_eq_zero] at ht
    rcases ht with hs0 | hθ0
    · by_contra hθ_ne
      have hsne : ((Real.sqrt (gammaKernel ψ V (δ * t)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (gamma_pos_of_theta_ne_zero hψ hV hδ hlam hθ_ne)).ne'
      exact hsne hs0
    · exact hθ0
  have hT0 : T (u - v) = 0 := by
    rw [show T = P.integral (thetaSymbol σ lam hlam) from id_sub_approxMethod P σ lam hlam]
    exact (P.integral_apply_eq_zero_iff _ (u - v)).mpr hae_θ
  exact sub_eq_zero.mp (by rw [← map_sub]; exact hT0)

/-- Identification `(S|_{T(H)})⁻¹ T = P.integral (ratioSymbol ...)`. -/
theorem restrictedInvComp_spectral_eq (P : TauCeti.ProjValMeasure ℝ H)
    {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ)
    (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    restrictedInvComp (P.integral (sqrtGammaSymbol ψ V hψ hV δ))
        (ContinuousLinearMap.id ℂ H - approxMethod P σ lam hlam)
        (hasBoundedRestrictedInvComp_spectral P hψ hV hδ lam hlam) =
      P.integral (ratioSymbol ψ V hψ hV hδ lam hlam) := by
  obtain ⟨hcomp, hmem⟩ := comp_sqrtGamma_ratio_spec P hψ hV hδ lam hlam
  exact restrictedInvComp_eq_of_spec (hasBoundedRestrictedInvComp_spectral P hψ hV hδ lam hlam)
    hcomp hmem

/-- Adjoint formula `(P.integral g).adjoint = P.integral (star g)`. -/
theorem adjoint_integral_eq_integral_star (P : TauCeti.ProjValMeasure ℝ H)
    (g : TauCeti.BoundedBorelFunction ℝ) :
    (P.integral g).adjoint = P.integral (star g) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, map_star]

private theorem mul_theta_conjPhaseDivGamma (ψ V : ℝ → ℝ) (hψ : InPhiClass ψ) (hV : IsWeight V)
    {δ σ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    thetaSymbol σ lam hlam * conjPhaseDivGammaSymbol ψ V hψ hV hδ lam hlam =
      conjThetaDivGammaSymbol ψ V hψ hV hδ lam hlam := by
  ext t
  rw [TauCeti.BoundedBorelFunction.mul_apply, conjPhaseDivGammaSymbol,
    TauCeti.BoundedBorelFunction.ofFunction_apply, conjThetaDivGammaSymbol_apply]
  by_cases hθ : thetaSymbol σ lam hlam t = 0
  · simp [hθ]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hθ)]; field_simp [hθ]

private theorem mul_sqrtGamma_conjThetaDivGamma (ψ V : ℝ → ℝ) (hψ : InPhiClass ψ)
    (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    sqrtGammaSymbol ψ V hψ hV δ * conjThetaDivGammaSymbol ψ V hψ hV hδ lam hlam =
      star (ratioSymbol ψ V hψ hV hδ lam hlam) := by
  ext t
  rw [TauCeti.BoundedBorelFunction.mul_apply, sqrtGammaSymbol_apply,
    conjThetaDivGammaSymbol_apply, TauCeti.BoundedBorelFunction.star_apply, ratioSymbol_apply,
    star_div₀, Complex.star_def, Complex.conj_ofReal]
  by_cases hθ : thetaSymbol σ lam hlam t = 0
  · simp [hθ]
  · have hpos : 0 < gammaKernel ψ V (δ * t) := gamma_pos_of_theta_ne_zero hψ hV hδ hlam hθ
    have hsq : ((gammaKernel ψ V (δ * t) : ℝ) : ℂ) =
        ((Real.sqrt (gammaKernel ψ V (δ * t)) : ℝ) : ℂ) *
          ((Real.sqrt (gammaKernel ψ V (δ * t)) : ℝ) : ℂ) := by
      norm_cast; exact (Real.mul_self_sqrt hpos.le).symm
    have hsne : ((Real.sqrt (gammaKernel ψ V (δ * t)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    rw [hsq]; field_simp [hsne]

/-- The adjoint range condition `((S|_{T(H)})⁻¹ T)†(H) ⊆ S(T(H))` holds automatically for all
admissible spectral methods. -/
theorem adjointRangeCondition_spectral (P : TauCeti.ProjValMeasure ℝ H)
    {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ)
    (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    AdjointRangeCondition (P.integral (sqrtGammaSymbol ψ V hψ hV δ))
      (ContinuousLinearMap.id ℂ H - approxMethod P σ lam hlam)
      (hasBoundedRestrictedInvComp_spectral P hψ hV hδ lam hlam) := by
  rw [adjointRangeCondition_iff]
  intro f
  rw [restrictedInvComp_spectral_eq P hψ hV hδ lam hlam, adjoint_integral_eq_integral_star]
  refine ⟨P.integral (conjPhaseDivGammaSymbol ψ V hψ hV hδ lam hlam) f, ?_⟩
  change (P.integral _ * ((ContinuousLinearMap.id ℂ H - approxMethod P σ lam hlam) *
    P.integral _)) f = _
  rw [id_sub_approxMethod, ← map_mul, mul_theta_conjPhaseDivGamma ψ V hψ hV hδ lam hlam,
    ← map_mul, mul_sqrtGamma_conjThetaDivGamma ψ V hψ hV hδ lam hlam]

/-- Identification of `extremalElement` with `P.integral (conjThetaDivGammaSymbol ...) f`. -/
theorem extremalElement_spectral_eq (P : TauCeti.ProjValMeasure ℝ H)
    {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ)
    (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) (f : H) :
    extremalElement (hasBoundedRestrictedInvComp_spectral P hψ hV hδ lam hlam)
        (adjointRangeCondition_spectral P hψ hV hδ lam hlam) f =
      P.integral (conjThetaDivGammaSymbol ψ V hψ hV hδ lam hlam) f := by
  refine extremalElement_eq_of_spec
    (hasBoundedRestrictedInvComp_spectral P hψ hV hδ lam hlam)
    (adjointRangeCondition_spectral P hψ hV hδ lam hlam) f
    ⟨P.integral (conjPhaseDivGammaSymbol ψ V hψ hV hδ lam hlam) f, ?_⟩ ?_
  · change ((ContinuousLinearMap.id ℂ H - approxMethod P σ lam hlam) * P.integral _) f = _
    rw [id_sub_approxMethod, ← map_mul, mul_theta_conjPhaseDivGamma ψ V hψ hV hδ lam hlam]
  · rw [restrictedInvComp_spectral_eq P hψ hV hδ lam hlam, adjoint_integral_eq_integral_star]
    change (P.integral _ * P.integral _) f = _
    rw [← map_mul, mul_sqrtGamma_conjThetaDivGamma ψ V hψ hV hδ lam hlam]

/-- Spectral norm identity `‖Γ(V; δ ·)^{1/2}(A) x‖² = ω_φ(x; L_{2,V}([0, δ]))²`. -/
theorem norm_sq_sqrtGamma_eq_weightedGenModulus_sq (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) (x : H) {δ : ℝ} (hδ : 0 < δ) :
    ‖P.integral (sqrtGammaSymbol (AssociatedPsi φ) V hψ hV δ) x‖ ^ 2 =
      weightedGenModulus P φ hφ 2 V x δ ^ 2 := by
  rw [P.norm_sq_integral_apply, weightedGenModulus_two_sq P hφ hψ hV x hδ]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [sqrtGammaSymbol_apply, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (gammaKernel_nonneg hψ hV (δ * t))]

/-- Norm form `‖Γ(V; δ ·)^{1/2}(A) x‖ = ω_φ(x; L_{2,V}([0, δ]))`. -/
theorem norm_sqrtGamma_eq_weightedGenModulus (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) (x : H) {δ : ℝ} (hδ : 0 < δ) :
    ‖P.integral (sqrtGammaSymbol (AssociatedPsi φ) V hψ hV δ) x‖ =
      weightedGenModulus P φ hφ 2 V x δ := by
  nlinarith [norm_sq_sqrtGamma_eq_weightedGenModulus_sq P hφ hψ hV x hδ,
    norm_nonneg (P.integral (sqrtGammaSymbol (AssociatedPsi φ) V hψ hV δ) x),
    weightedGenModulus_nonneg P φ hφ 2 hV x hδ.le]

/-- Spectral norm identity for the adjoint of `P.integral (ratioSymbol ...)`:
`‖((S|_{T(H)})⁻¹ T)† f‖² = ∫ ‖θ(t)‖² / Γ(V; δ t) d(P.diag f)(t)`. -/
theorem norm_sq_adjoint_ratio_apply (P : TauCeti.ProjValMeasure ℝ H)
    {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ)
    (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) (f : H) :
    ‖(P.integral (ratioSymbol ψ V hψ hV hδ lam hlam)).adjoint f‖ ^ 2 =
      ∫ t, ‖thetaSymbol σ lam hlam t‖ ^ 2 / gammaKernel ψ V (δ * t) ∂(P.diag f) := by
  rw [adjoint_integral_eq_integral_star, P.norm_sq_integral_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [TauCeti.BoundedBorelFunction.star_apply, norm_star, ratioSymbol_apply, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt (gammaKernel_nonneg hψ hV (δ * t))]

private lemma norm_adjoint_restrictedInvComp_spectral (P : TauCeti.ProjValMeasure ℝ H)
    {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ)
    (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) (f : H) :
    ‖(restrictedInvComp (P.integral (sqrtGammaSymbol ψ V hψ hV δ))
        (ContinuousLinearMap.id ℂ H - approxMethod P σ lam hlam)
        (hasBoundedRestrictedInvComp_spectral P hψ hV hδ lam hlam)).adjoint f‖ =
      Real.sqrt (∫ t, ‖thetaSymbol σ lam hlam t‖ ^ 2 / gammaKernel ψ V (δ * t) ∂(P.diag f)) := by
  rw [restrictedInvComp_spectral_eq P hψ hV hδ lam hlam, ← Real.sqrt_sq (norm_nonneg _),
    norm_sq_adjoint_ratio_apply P hψ hV hδ lam hlam f]

/-- Nontrivial unitary-orbit witness: whenever `weightedGenModulus P φ hφ 2 V x δ > 0`, there
exists `t : ℝ` such that `x ≠ U_t x`. -/
theorem exists_ne_pvmUnitaryGroup_of_weightedGenModulus_pos (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {x : H} {δ : ℝ} (hδ : 0 < δ)
    (hpos : 0 < weightedGenModulus P φ hφ 2 V x δ) :
    ∃ t : ℝ, x ≠ TauCeti.ProjValMeasure.pvmUnitaryGroup P t x := by
  by_contra hfix; push Not at hfix
  have hdiag_compl : (P.diag x) ({0} : Set ℝ)ᶜ = 0 := by
    have hcov : ({0} : Set ℝ)ᶜ =
        ⋃ n : ℕ, {s : ℝ | (1 / ((n : ℝ) + 1)) ≤ |s| ∧ |s| ≤ (n : ℝ) + 1} := by
      ext s
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun hs ↦ ?_, fun ⟨n, hn1, _⟩ hs0 ↦ ?_⟩
      · obtain ⟨N, hN⟩ := exists_nat_gt (max (|s|⁻¹) |s|)
        have hinv : |s|⁻¹ < (N : ℝ) + 1 :=
          (le_max_left _ _).trans_lt (hN.trans (lt_add_one (N : ℝ)))
        refine ⟨N, ?_, by linarith [(le_max_right (|s|⁻¹) |s|).trans hN.le]⟩
        rw [one_div]; exact ((inv_lt_comm₀ (abs_pos.mpr hs) (by positivity)).mp hinv).le
      · rw [hs0, abs_zero] at hn1; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [hcov]
    refine MeasureTheory.measure_iUnion_null_iff.mpr fun n ↦ ?_
    set t₀ : ℝ := 1 / ((n : ℝ) + 1)
    have ht₀_pos : 0 < t₀ := by positivity
    have hsym_zero : P.integral (TauCeti.ProjValMeasure.expISymbol t₀ - 1) x = 0 := by
      rw [map_sub, map_one, sub_apply, one_apply_eq_self,
        ← TauCeti.ProjValMeasure.pvmUnitaryGroup_apply, ← hfix t₀, sub_self]
    refine MeasureTheory.measure_mono_null (fun s hs ↦ ?_)
      ((P.integral_apply_eq_zero_iff _ x).mp hsym_zero)
    simp only [Set.mem_ofPred_eq] at hs ⊢
    intro hzero
    change (TauCeti.ProjValMeasure.expISymbol t₀ - 1) s = 0 at hzero
    rw [TauCeti.BoundedBorelFunction.sub_apply, TauCeti.ProjValMeasure.expISymbol_apply,
      TauCeti.BoundedBorelFunction.one_apply, sub_eq_zero] at hzero
    have hprod_pos : 0 < t₀ * |s| := mul_pos ht₀_pos (lt_of_lt_of_le ht₀_pos hs.1)
    have hprod_le_one : t₀ * |s| ≤ 1 := by
      dsimp [t₀]; rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]; exact hs.2
    have hre : (Complex.exp (Complex.I * (t₀ : ℂ) * (s : ℂ))).re = Real.cos (t₀ * s) := by
      rw [show Complex.I * (t₀ : ℂ) * (s : ℂ) = ((t₀ * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    have hcos_eq_one : Real.cos (t₀ * |s|) = 1 := by
      have h1 := congrArg Complex.re hzero; rw [hre, Complex.one_re] at h1
      rcases le_total 0 s with hs0 | hs0
      · rwa [abs_of_nonneg hs0]
      · rw [abs_of_nonpos hs0, mul_neg, Real.cos_neg]; exact h1
    have hbd := Real.cos_le_one_sub_mul_cos_sq (x := t₀ * |s|)
      (by rw [abs_of_pos hprod_pos]; linarith [Real.two_le_pi])
    linarith [mul_pos (div_pos zero_lt_two (sq_pos_of_pos Real.pi_pos)) (sq_pos_of_pos hprod_pos)]
  have hmod_zero : weightedGenModulus P φ hφ 2 V x δ ^ 2 = 0 := by
    rw [weightedGenModulus_two_sq P hφ hψ hV x hδ]
    have hae : (fun s : ℝ ↦ gammaKernel (AssociatedPsi φ) V (δ * s)) =ᵐ[P.diag x] 0 := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
      refine MeasureTheory.measure_mono_null (fun s hs ↦ ?_) hdiag_compl
      intro hs0; rw [Set.mem_singleton_iff] at hs0; exact hs (by simp [hs0, gammaKernel_zero hψ])
    rw [MeasureTheory.integral_congr_ae hae]; simp
  nlinarith

/-! ### 3. Theorem 2: Functional Estimates for Linear Approximation Methods -/

/-- **Theorem 2** (`Теорема 2`, `arXiv:1703.04655v1`, Section 5, `main.tex:396-408`, Eq. (12)):
functional estimate bounding `‖⟪x - Λ x, f⟫_ℂ‖` by the `P.diag f`-weighted `L²` norm of
`θ(t) / √(Γ(V; δ t))` times `ω_φ(x; L_{2,V}([0, δ]))`. -/
theorem theorem_2_ineq (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ)
    (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) (x f : H) :
    ‖⟪x - approxMethod P σ lam hlam x, f⟫_ℂ‖ ≤
      Real.sqrt (∫ t, ‖thetaSymbol σ lam hlam t‖ ^ 2 /
          gammaKernel (AssociatedPsi φ) V (δ * t) ∂(P.diag f)) *
        weightedGenModulus P φ hφ 2 V x δ := by
  have h1 := theorem_1_ineq
    (commute_sqrtGamma_id_sub_approxMethod P hψ hV δ σ lam hlam)
    (hasBoundedRestrictedInvComp_spectral P hψ hV hδ lam hlam) x f
  rwa [sub_apply, ContinuousLinearMap.id_apply,
    norm_sqrtGamma_eq_weightedGenModulus P hφ hψ hV x hδ,
    norm_adjoint_restrictedInvComp_spectral P hψ hV hδ lam hlam f, mul_comm] at h1

/-- **Theorem 2** sharpness (`Теорема 2`, `arXiv:1703.04655v1`, Section 5, `main.tex:386-408`,
Eq. (12)): for every `f ∈ H`, equality holds at `x̃ = ∫ (conj(θ(t)) / Γ(V; δ t)) dE(t) f`, and
whenever the `f`-factor is positive, `x̃ ≠ U_t x̃` for some `t : ℝ`. -/
theorem theorem_2_sharp (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ)
    (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) (f : H) :
    let xtilde := P.integral (conjThetaDivGammaSymbol (AssociatedPsi φ) V hψ hV hδ lam hlam) f
    ‖⟪xtilde - approxMethod P σ lam hlam xtilde, f⟫_ℂ‖ =
      Real.sqrt (∫ t, ‖thetaSymbol σ lam hlam t‖ ^ 2 /
          gammaKernel (AssociatedPsi φ) V (δ * t) ∂(P.diag f)) *
        weightedGenModulus P φ hφ 2 V xtilde δ ∧
      (0 < ∫ t, ‖thetaSymbol σ lam hlam t‖ ^ 2 /
          gammaKernel (AssociatedPsi φ) V (δ * t) ∂(P.diag f) →
        ∃ t : ℝ, xtilde ≠ TauCeti.ProjValMeasure.pvmUnitaryGroup P t xtilde) := by
  dsimp only
  set xtilde := P.integral (conjThetaDivGammaSymbol (AssociatedPsi φ) V hψ hV hδ lam hlam) f
  have hxtilde_eq : extremalElement (hasBoundedRestrictedInvComp_spectral P hψ hV hδ lam hlam)
      (adjointRangeCondition_spectral P hψ hV hδ lam hlam) f = xtilde :=
    extremalElement_spectral_eq P hψ hV hδ lam hlam f
  have hsharp := theorem_1_sharp
    (commute_sqrtGamma_id_sub_approxMethod P hψ hV δ σ lam hlam)
    (hasBoundedRestrictedInvComp_spectral P hψ hV hδ lam hlam)
    (adjointRangeCondition_spectral P hψ hV hδ lam hlam) f
  dsimp only at hsharp
  rw [hxtilde_eq, sub_apply, ContinuousLinearMap.id_apply,
    norm_sqrtGamma_eq_weightedGenModulus P hφ hψ hV xtilde hδ,
    norm_adjoint_restrictedInvComp_spectral P hψ hV hδ lam hlam f, mul_comm] at hsharp
  refine ⟨hsharp, fun hIpos ↦ exists_ne_pvmUnitaryGroup_of_weightedGenModulus_pos P hφ hψ hV hδ ?_⟩
  rw [← norm_sqrtGamma_eq_weightedGenModulus P hφ hψ hV xtilde hδ, ← hxtilde_eq,
    apply_extremalElement, norm_adjoint_restrictedInvComp_spectral P hψ hV hδ lam hlam f]
  exact Real.sqrt_pos.mpr hIpos

private lemma integral_theta_const_one_eq {ψ V : ℝ → ℝ} {δ σ : ℝ} (hσ : 0 < σ)
    (μ : Measure ℝ) :
    ∫ t, ‖thetaSymbol σ (fun _ ↦ (1 : ℂ)) (isAdmissibleLambda_const_one hσ) t‖ ^ 2 /
        gammaKernel ψ V (δ * t) ∂μ =
      ∫ t in {t : ℝ | σ ≤ |t|}, (gammaKernel ψ V (δ * t))⁻¹ ∂μ := by
  rw [← compl_Ioo_neg_eq_abs_ge σ, ← MeasureTheory.integral_indicator measurableSet_Ioo.compl]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioo (-σ) σ <;>
    simp [thetaSymbol_const_one hσ t, ht, div_eq_mul_inv]

/-- **Theorem 2** projection case (`Теорема 2`, `arXiv:1703.04655v1`, Section 5,
`main.tex:402-408`): specialization to the orthogonal spectral projection `λ ≡ 1` onto `W_σ`. -/
theorem theorem_2_proj (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (x f : H) :
    ‖⟪x - P.proj (Set.Ioo (-σ) σ) measurableSet_Ioo x, f⟫_ℂ‖ ≤
      Real.sqrt (∫ t in {t : ℝ | σ ≤ |t|},
          (gammaKernel (AssociatedPsi φ) V (δ * t))⁻¹ ∂(P.diag f)) *
        weightedGenModulus P φ hφ 2 V x δ := by
  have h := theorem_2_ineq P hφ hψ hV hδ (fun _ ↦ (1 : ℂ)) (isAdmissibleLambda_const_one hσ) x f
  rwa [approxMethod_const_one P hσ, integral_theta_const_one_eq hσ (P.diag f)] at h

/-- **Theorem 2** projection sharpness (`Теорема 2`, `arXiv:1703.04655v1`, Section 5,
`main.tex:402-408`): equality in `theorem_2_proj`. -/
theorem theorem_2_proj_sharp (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (f : H) :
    let xtilde := P.integral
      (conjThetaDivGammaSymbol (AssociatedPsi φ) V hψ hV hδ (fun _ ↦ (1 : ℂ))
        (isAdmissibleLambda_const_one hσ)) f
    ‖⟪xtilde - P.proj (Set.Ioo (-σ) σ) measurableSet_Ioo xtilde, f⟫_ℂ‖ =
      Real.sqrt (∫ t in {t : ℝ | σ ≤ |t|},
          (gammaKernel (AssociatedPsi φ) V (δ * t))⁻¹ ∂(P.diag f)) *
        weightedGenModulus P φ hφ 2 V xtilde δ := by
  dsimp only
  have h := (theorem_2_sharp P hφ hψ hV hδ (fun _ ↦ (1 : ℂ))
    (isAdmissibleLambda_const_one hσ) f).1
  rwa [approxMethod_const_one P hσ, integral_theta_const_one_eq hσ (P.diag f)] at h

end LinearMethods

/-! ### 4. Theorem 3 and Corollary 2: Jackson-Stechkin Inequalities -/

section JacksonStechkin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact squared operator-norm constant
`max (sup_{|t| < σ} (‖1 - λ(t)‖² / Γ(V; δ t)), 1 / 𝒢(V, δ, σ))` for `Λ`. -/
noncomputable def exactMethodConst (ψ V : ℝ → ℝ) (δ σ : ℝ) (lam : ℝ → ℂ) : ℝ :=
  max (sSup ((fun t : ℝ ↦ ‖1 - lam t‖ ^ 2 / gammaKernel ψ V (δ * t)) '' Set.Ioo (-σ) σ))
    (1 / GFunc ψ V δ σ)

/-- Definitional unfolding of `exactMethodConst`. -/
theorem exactMethodConst_def (ψ V : ℝ → ℝ) (δ σ : ℝ) (lam : ℝ → ℂ) :
    exactMethodConst ψ V δ σ lam =
      max (sSup ((fun t : ℝ ↦ ‖1 - lam t‖ ^ 2 / gammaKernel ψ V (δ * t)) '' Set.Ioo (-σ) σ))
        (1 / GFunc ψ V δ σ) := by rfl

/-- Strict positivity of `exactMethodConst` when `0 < δ` and `0 < σ`. -/
theorem exactMethodConst_pos {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (lam : ℝ → ℂ) :
    0 < exactMethodConst ψ V δ σ lam := by
  rw [exactMethodConst_def]
  exact lt_of_lt_of_le (one_div_pos.mpr (GFunc_pos hψ hV hδ hσ)) (le_max_right _ _)

/-- For `λ ≡ 1`, `exactMethodConst ψ V δ σ (fun _ ↦ 1) = 1 / GFunc ψ V δ σ`. -/
theorem exactMethodConst_const_one {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    exactMethodConst ψ V δ σ (fun _ : ℝ ↦ (1 : ℂ)) = 1 / GFunc ψ V δ σ := by
  rw [exactMethodConst_def, max_eq_right_iff]
  have himg : ((fun t : ℝ ↦ ‖1 - (1 : ℂ)‖ ^ 2 / gammaKernel ψ V (δ * t)) '' Set.Ioo (-σ) σ) =
      {0} := by
    ext y
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, Set.mem_image, Set.mem_Ioo, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, ⟨by linarith, hσ⟩, hy.symm⟩⟩
  rw [himg, csSup_singleton]
  exact (one_div_pos.mpr (GFunc_pos hψ hV hδ hσ)).le

private theorem bddAbove_innerRatioImage {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V)
    {δ σ : ℝ} (hδ : 0 < δ) {lam : ℝ → ℂ} (hlam : IsAdmissibleLambda σ lam) :
    BddAbove ((fun t : ℝ ↦ ‖1 - lam t‖ ^ 2 / gammaKernel ψ V (δ * t)) '' Set.Ioo (-σ) σ) := by
  obtain ⟨ε, hε0, _, hε1⟩ := hlam.exists_eq_one_Ioo
  obtain ⟨c, hc0, hc⟩ := exists_pos_le_gammaKernel hψ hV (mul_pos hδ hε0)
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hlam.isBounded
  refine ⟨(1 + max M 0) ^ 2 / c, ?_⟩
  rintro _ ⟨t, ht, rfl⟩; dsimp only
  by_cases htε : |t| < ε
  · rw [hε1 t (abs_lt.mp htε), sub_self, norm_zero, zero_pow two_ne_zero, zero_div]
    exact div_nonneg (sq_nonneg _) hc0.le
  · have hδt : δ * ε ≤ |δ * t| := by
      rw [abs_mul, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_left (not_lt.mp htε) hδ.le
    have hlam_bd : ‖lam t‖ ≤ max M 0 := by
      have hmem := hM ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left M 0)
    have hnum_le : ‖1 - lam t‖ ≤ 1 + max M 0 := by
      have htri := norm_sub_le (1 : ℂ) (lam t)
      rw [norm_one] at htri; linarith
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hnum_le 2) hc0
      (hc (δ * t) hδt)

/-- Pointwise symbol bound `‖ratioSymbol ... t‖² ≤ exactMethodConst ψ V δ σ lam`. -/
theorem norm_sq_ratioSymbol_le_exactMethodConst {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ)
    (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam)
    (t : ℝ) :
    ‖ratioSymbol ψ V hψ hV hδ lam hlam t‖ ^ 2 ≤ exactMethodConst ψ V δ σ lam := by
  rw [ratioSymbol_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt (gammaKernel_nonneg hψ hV (δ * t)), exactMethodConst_def]
  rcases lt_or_ge |t| σ with ht | ht
  · rw [thetaSymbol_apply_of_lt hlam ht]
    exact (le_csSup (bddAbove_innerRatioImage hψ hV hδ hlam) ⟨t, abs_lt.mp ht, rfl⟩).trans
      (le_max_left _ _)
  · rw [thetaSymbol_apply_of_ge hlam ht, norm_one, one_pow]
    exact (one_div_le_one_div_of_le (GFunc_pos hψ hV hδ hlam.sigma_pos)
      (GFunc_le_gammaKernel hψ hV δ σ ht)).trans (le_max_right _ _)

/-- Operator-norm upper bound
`‖((S|_{T(H)})⁻¹ T)†‖² ≤ exactMethodConst (AssociatedPsi φ) V δ σ lam`. -/
theorem theorem_3_norm_le (P : TauCeti.ProjValMeasure ℝ H)
    {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ)
    (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) :
    ‖(P.integral (ratioSymbol ψ V hψ hV hδ lam hlam)).adjoint‖ ^ 2 ≤
      exactMethodConst ψ V δ σ lam := by
  have hC_pos : 0 < exactMethodConst ψ V δ σ lam :=
    exactMethodConst_pos hψ hV hδ hlam.sigma_pos lam
  have hle : ‖(P.integral (ratioSymbol ψ V hψ hV hδ lam hlam)).adjoint‖ ≤
      Real.sqrt (exactMethodConst ψ V δ σ lam) := by
    rw [adjoint_integral_eq_integral_star]
    refine P.norm_integral_le (Real.sqrt_nonneg _) fun t ↦ ?_
    rw [TauCeti.BoundedBorelFunction.star_apply, norm_star, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (norm_sq_ratioSymbol_le_exactMethodConst hψ hV hδ lam hlam t)
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt hC_pos.le)

private lemma exists_unit_mem_proj_range (P : TauCeti.ProjValMeasure ℝ H) {B : Set ℝ}
    (hB : MeasurableSet B) (hne : P.proj B hB ≠ 0) :
    ∃ f : H, ‖f‖ = 1 ∧ ((P.diag f) B).toReal = 1 := by
  have hex : ∃ v : H, P.proj B hB v ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (ContinuousLinearMap.ext fun v ↦ hall v)
  obtain ⟨v, hv⟩ := hex
  set w := P.proj B hB v
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hv
  set f := (‖w‖⁻¹ : ℂ) • w
  have hf_norm : ‖f‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      inv_mul_cancel₀ hw_pos.ne']
  have hPf : P.proj B hB f = f := by dsimp [f, w]; rw [map_smul, P.proj_apply_proj]
  have hsq := P.norm_sq_proj_apply B hB f
  rw [hPf, hf_norm, one_pow] at hsq
  exact ⟨f, hf_norm, hsq.symm⟩

/-- Exact norm identity (repaired Section 6 formula): when `P.proj [t, t + ε] ≠ 0` for all
`t ∈ ℝ` and `ε > 0`, `‖((S|_{T(H)})⁻¹ T)†‖² = exactMethodConst ψ V δ σ lam`. -/
theorem theorem_3_norm_eq (P : TauCeti.ProjValMeasure ℝ H)
    {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ)
    (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam)
    (hsupp : ∀ (t ε : ℝ), 0 < ε → P.proj (Set.Icc t (t + ε)) measurableSet_Icc ≠ 0) :
    ‖(P.integral (ratioSymbol ψ V hψ hV hδ lam hlam)).adjoint‖ ^ 2 =
      exactMethodConst ψ V δ σ lam := by
  refine le_antisymm (theorem_3_norm_le P hψ hV hδ lam hlam) ?_
  rw [exactMethodConst_def, max_le_iff]
  set Rstar := (P.integral (ratioSymbol ψ V hψ hV hδ lam hlam)).adjoint
  have hlow_interval : ∀ (a γ c : ℝ), 0 < γ → 0 ≤ c →
      (∀ t ∈ Set.Icc a (a + γ), c ≤ ‖thetaSymbol σ lam hlam t‖ ^ 2 / gammaKernel ψ V (δ * t)) →
      c ≤ ‖Rstar‖ ^ 2 := by
    intro a γ c hγ _ hpt
    obtain ⟨f, hf_norm, hf_B⟩ := exists_unit_mem_proj_range P measurableSet_Icc (hsupp a γ hγ)
    have hint : Integrable (fun t : ℝ ↦
        ‖thetaSymbol σ lam hlam t‖ ^ 2 / gammaKernel ψ V (δ * t)) (P.diag f) := by
      have heq : (fun t : ℝ ↦ ‖thetaSymbol σ lam hlam t‖ ^ 2 / gammaKernel ψ V (δ * t)) =
          fun t : ℝ ↦ ‖(star (ratioSymbol ψ V hψ hV hδ lam hlam)) t‖ ^ 2 := by
        ext t
        rw [TauCeti.BoundedBorelFunction.star_apply, norm_star, ratioSymbol_apply, norm_div,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
          Real.sq_sqrt (gammaKernel_nonneg hψ hV (δ * t))]
      rw [heq]
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ ↦ ‖(star (ratioSymbol ψ V hψ hV hδ lam hlam)) t‖ ^ 2) (P.diag f) :=
        ((star (ratioSymbol ψ V hψ hV hδ lam hlam)).measurable.norm.pow_const
          2).aestronglyMeasurable
      refine Integrable.of_bound hmeas (‖star (ratioSymbol ψ V hψ hV hδ lam hlam)‖ ^ 2)
        (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((star (ratioSymbol ψ V hψ hV hδ lam hlam)).norm_coe_le_norm t) 2
    have hae_le : (Set.Icc a (a + γ)).indicator (fun _ : ℝ ↦ c) ≤ᵐ[P.diag f]
        fun t : ℝ ↦ ‖thetaSymbol σ lam hlam t‖ ^ 2 / gammaKernel ψ V (δ * t) := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      by_cases ht : t ∈ Set.Icc a (a + γ)
      · rw [Set.indicator_of_mem ht]; exact hpt t ht
      · rw [Set.indicator_of_notMem ht]; exact div_nonneg (sq_nonneg _) (gammaKernel_nonneg hψ hV _)
    have hmono := MeasureTheory.integral_mono_ae
      ((integrable_const c).indicator measurableSet_Icc) hint hae_le
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
      Measure.real_def, hf_B, one_smul] at hmono
    calc c ≤ ∫ t, ‖thetaSymbol σ lam hlam t‖ ^ 2 / gammaKernel ψ V (δ * t) ∂(P.diag f) := hmono
      _ = ‖Rstar f‖ ^ 2 := (norm_sq_adjoint_ratio_apply P hψ hV hδ lam hlam f).symm
      _ ≤ (‖Rstar‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (Rstar.le_opNorm f) 2
      _ = ‖Rstar‖ ^ 2 := by rw [hf_norm, mul_one]
  constructor
  · have hne : ((fun t : ℝ ↦ ‖1 - lam t‖ ^ 2 / gammaKernel ψ V (δ * t)) ''
        Set.Ioo (-σ) σ).Nonempty := by
      refine ⟨0, 0, ⟨by linarith [hlam.sigma_pos], hlam.sigma_pos⟩, ?_⟩
      obtain ⟨ε, hε0, _, hε1⟩ := hlam.exists_eq_one_Ioo
      dsimp only
      rw [hε1 0 ⟨by linarith, hε0⟩, sub_self, norm_zero, zero_pow two_ne_zero, zero_div]
    refine csSup_le hne ?_
    rintro _ ⟨t₀, ht₀, rfl⟩
    set val := ‖1 - lam t₀‖ ^ 2 / gammaKernel ψ V (δ * t₀)
    by_cases hval : val ≤ 0
    · exact hval.trans (sq_nonneg _)
    · push Not at hval
      have ht₀_ne : t₀ ≠ 0 := fun h0 ↦ by
        obtain ⟨ε, hε0, _, hε1⟩ := hlam.exists_eq_one_Ioo
        have hval0 : val = 0 := by
          dsimp [val]
          rw [hε1 t₀ (by simpa [h0] using hε0), sub_self, norm_zero, zero_pow two_ne_zero, zero_div]
        linarith
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      set η' := min (η / 2) (val / 2)
      have hcont_at : ContinuousWithinAt
          (fun t : ℝ ↦ ‖1 - lam t‖ ^ 2 / gammaKernel ψ V (δ * t)) (Set.Ioo (-σ) σ) t₀ :=
        (((continuous_const.continuousWithinAt.sub (hlam.continuousOn t₀ ht₀)).norm).pow 2).div
          (((continuous_gammaKernel hψ hV).comp
            (continuous_const.mul continuous_id)).continuousWithinAt)
          ((gammaKernel_pos_of_ne_zero hψ hV (mul_ne_zero hδ.ne' ht₀_ne)).ne')
      obtain ⟨r, hr_pos, hr⟩ :=
        Metric.continuousWithinAt_iff.mp hcont_at η' (lt_min (half_pos hη) (half_pos hval))
      set γ := min (r / 2) ((σ - t₀) / 2)
      have hγ_pos : 0 < γ := lt_min (half_pos hr_pos) (half_pos (by linarith [ht₀.2]))
      have hc_le : val - η' ≤ ‖Rstar‖ ^ 2 := by
        refine hlow_interval t₀ γ (val - η') hγ_pos (by linarith [min_le_right (η / 2) (val / 2)])
          fun t ht ↦ ?_
        have ht_Ioo : t ∈ Set.Ioo (-σ) σ :=
          ⟨by linarith [ht₀.1, ht.1],
            by linarith [ht.2, ht₀.2, min_le_right (r / 2) ((σ - t₀) / 2)]⟩
        have hdist : dist t t₀ < r := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
          linarith [ht.2, min_le_left (r / 2) ((σ - t₀) / 2)]
        have hclose := hr ht_Ioo hdist
        rw [Real.dist_eq] at hclose
        rw [thetaSymbol_apply_of_lt hlam (abs_lt.mpr ht_Ioo)]
        linarith [(abs_lt.mp hclose).1]
      linarith [min_le_left (η / 2) (val / 2)]
  · have hG_pos : 0 < GFunc ψ V δ σ := GFunc_pos hψ hV hδ hlam.sigma_pos
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    set G := GFunc ψ V δ σ
    set ε := (η * G ^ 2) / 4
    have hε_pos : 0 < ε := div_pos (mul_pos hη (sq_pos_of_pos hG_pos)) (by norm_num)
    have hInf_lt : sInf ((fun t : ℝ ↦ gammaKernel ψ V (δ * t)) '' {t : ℝ | σ ≤ |t|}) < G + ε := by
      rw [← GFunc_def]; linarith
    have hbdd_below : BddBelow ((fun t : ℝ ↦ gammaKernel ψ V (δ * t)) '' {t : ℝ | σ ≤ |t|}) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact gammaKernel_nonneg hψ hV _⟩
    have hne_outer : ((fun t : ℝ ↦ gammaKernel ψ V (δ * t)) '' {t : ℝ | σ ≤ |t|}).Nonempty :=
      ⟨gammaKernel ψ V (δ * σ), σ, by simp [abs_of_pos hlam.sigma_pos], rfl⟩
    obtain ⟨_, ⟨t_ε, ht_ε, rfl⟩, ht_lt⟩ := (csInf_lt_iff hbdd_below hne_outer).mp hInf_lt
    have hcont : ContinuousAt (fun t : ℝ ↦ gammaKernel ψ V (δ * t)) t_ε :=
      ((continuous_gammaKernel hψ hV).comp (continuous_const.mul continuous_id)).continuousAt
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont ε hε_pos
    set γ := r / 2
    have hγ_pos : 0 < γ := half_pos hr_pos
    have hγ_lt_r : γ < r := half_lt_self hr_pos
    set a := if 0 ≤ t_ε then t_ε else t_ε - γ
    have hsub_ge : ∀ t ∈ Set.Icc a (a + γ), σ ≤ |t| ∧ dist t t_ε < r := by
      intro t ht
      by_cases hsign : 0 ≤ t_ε
      · rw [show a = t_ε from ite_eq_left_iff.mpr fun h ↦ absurd hsign h] at ht
        have ht_ge_σ : σ ≤ t := by
          have : σ ≤ |t_ε| := ht_ε; rw [abs_of_nonneg hsign] at this; linarith [ht.1]
        refine ⟨le_trans ht_ge_σ (le_abs_self t), ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2, hγ_lt_r]
      · rw [show a = t_ε - γ from ite_eq_right_iff.mpr fun h ↦ absurd h hsign] at ht
        push Not at hsign
        have ht_le_neg_σ : t ≤ -σ := by
          have : σ ≤ |t_ε| := ht_ε; rw [abs_of_neg hsign] at this; linarith [ht.2]
        refine ⟨by rw [abs_of_neg (by linarith [hlam.sigma_pos])]; linarith, ?_⟩
        rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1, hγ_lt_r]
    have hbound_R : 1 / (G + 2 * ε) ≤ ‖Rstar‖ ^ 2 := by
      refine hlow_interval a γ (1 / (G + 2 * ε)) hγ_pos (by positivity) fun t ht ↦ ?_
      obtain ⟨ht_σ, hdist⟩ := hsub_ge t ht
      have hclose := hr hdist; rw [Real.dist_eq] at hclose
      rw [thetaSymbol_apply_of_ge hlam ht_σ, norm_one, one_pow]
      exact one_div_le_one_div_of_le
        (lt_of_lt_of_le hG_pos (GFunc_le_gammaKernel hψ hV δ σ ht_σ))
        (by linarith [(abs_lt.mp hclose).2, ht_lt])
    have hdiff : 1 / G - 1 / (G + 2 * ε) ≤ η / 2 := by
      have hden_pos : 0 < G * (G + 2 * ε) := by positivity
      have hsub_eq : 1 / G - 1 / (G + 2 * ε) = (2 * ε) / (G * (G + 2 * ε)) := by
        have hG_ne : G ≠ 0 := hG_pos.ne'
        have hG2_ne : G + 2 * ε ≠ 0 := by positivity
        field_simp [hG_ne, hG2_ne]; ring
      rw [hsub_eq, div_le_iff₀ hden_pos]
      have h2ε : 2 * ε = (η / 2) * G ^ 2 := by dsimp [ε]; ring
      nlinarith
    linarith

/-- **Theorem 3** (`Теорема 3`, `arXiv:1703.04655v1`, Section 6, `main.tex:472-488`, Eq. (14),
repaired constant):
`‖x - Λ x‖² ≤ exactMethodConst (AssociatedPsi φ) V δ σ lam * ω_φ(x; L_{2,V}([0, δ]))²`. -/
theorem theorem_3_ineq (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ)
    (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam) (x : H) :
    ‖x - approxMethod P σ lam hlam x‖ ^ 2 ≤
      exactMethodConst (AssociatedPsi φ) V δ σ lam *
        weightedGenModulus P φ hφ 2 V x δ ^ 2 := by
  have hcor := corollary_1_ineq
    (commute_sqrtGamma_id_sub_approxMethod P hψ hV δ σ lam hlam)
    (hasBoundedRestrictedInvComp_spectral P hψ hV hδ lam hlam) x
  rw [sub_apply, ContinuousLinearMap.id_apply,
    norm_sqrtGamma_eq_weightedGenModulus P hφ hψ hV x hδ,
    restrictedInvComp_spectral_eq P hψ hV hδ lam hlam] at hcor
  calc ‖x - approxMethod P σ lam hlam x‖ ^ 2
      ≤ ‖(P.integral (ratioSymbol (AssociatedPsi φ) V hψ hV hδ lam hlam)).adjoint‖ ^ 2 *
          weightedGenModulus P φ hφ 2 V x δ ^ 2 := by
        linarith [pow_le_pow_left₀ (norm_nonneg _) hcor 2]
    _ ≤ exactMethodConst (AssociatedPsi φ) V δ σ lam *
          weightedGenModulus P φ hφ 2 V x δ ^ 2 :=
        mul_le_mul_of_nonneg_right (theorem_3_norm_le P hψ hV hδ lam hlam) (sq_nonneg _)

/-- **Theorem 3** sharpness (`Теорема 3`, `arXiv:1703.04655v1`, Section 6, `main.tex:472-488`,
Eq. (14)): when `P.proj [t, t + ε] ≠ 0` for all `t ∈ ℝ` and `ε > 0`, no constant
`0 ≤ c < exactMethodConst` bounds `‖x - Λ x‖² / ω_φ(...)²`. -/
theorem theorem_3_sharp (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ)
    (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam)
    (hsupp : ∀ (t ε : ℝ), 0 < ε → P.proj (Set.Icc t (t + ε)) measurableSet_Icc ≠ 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < exactMethodConst (AssociatedPsi φ) V δ σ lam) :
    ∃ x : H, (∃ t : ℝ, x ≠ TauCeti.ProjValMeasure.pvmUnitaryGroup P t x) ∧
      c * weightedGenModulus P φ hφ 2 V x δ ^ 2 < ‖x - approxMethod P σ lam hlam x‖ ^ 2 := by
  have hcsqrt : Real.sqrt c <
      ‖(restrictedInvComp
        (P.integral (sqrtGammaSymbol (AssociatedPsi φ) V hψ hV δ))
        (ContinuousLinearMap.id ℂ H - approxMethod P σ lam hlam)
        (hasBoundedRestrictedInvComp_spectral P hψ hV hδ lam hlam)).adjoint‖ := by
    rw [restrictedInvComp_spectral_eq P hψ hV hδ lam hlam, ← Real.sqrt_sq (norm_nonneg _),
      theorem_3_norm_eq P hψ hV hδ lam hlam hsupp]
    exact Real.sqrt_lt_sqrt hc0 hc
  obtain ⟨x, hx⟩ := corollary_1_sharp
    (commute_sqrtGamma_id_sub_approxMethod P hψ hV δ σ lam hlam)
    (hasBoundedRestrictedInvComp_spectral P hψ hV hδ lam hlam)
    (adjointRangeCondition_spectral P hψ hV hδ lam hlam) (Real.sqrt_nonneg c) hcsqrt
  rw [sub_apply, ContinuousLinearMap.id_apply,
    norm_sqrtGamma_eq_weightedGenModulus P hφ hψ hV x hδ] at hx
  have hmod_pos : 0 < weightedGenModulus P φ hφ 2 V x δ := by
    by_contra hle
    have hmod_zero : weightedGenModulus P φ hφ 2 V x δ = 0 :=
      le_antisymm (not_lt.mp hle) (weightedGenModulus_nonneg P φ hφ 2 hV x hδ.le)
    have hTx_zero := theorem_3_ineq P hφ hψ hV hδ lam hlam x
    rw [hmod_zero, zero_pow two_ne_zero, mul_zero] at hTx_zero
    have hTx_eq : ‖x - approxMethod P σ lam hlam x‖ = 0 :=
      by nlinarith [norm_nonneg (x - approxMethod P σ lam hlam x)]
    rw [hmod_zero, mul_zero, hTx_eq] at hx
    exact lt_irrefl 0 hx
  refine ⟨x, exists_ne_pvmUnitaryGroup_of_weightedGenModulus_pos P hφ hψ hV hδ hmod_pos, ?_⟩
  have hsq := pow_lt_pow_left₀ hx (mul_nonneg (Real.sqrt_nonneg c) hmod_pos.le) two_ne_zero
  rwa [mul_pow, Real.sq_sqrt hc0] at hsq

/-- **Theorem 3** infimum constant (`Теорема 3`, `arXiv:1703.04655v1`, Section 6,
`main.tex:472-488`): exact infimum characterization of `exactMethodConst`. -/
theorem theorem_3_inf_const (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ)
    (lam : ℝ → ℂ) (hlam : IsAdmissibleLambda σ lam)
    (hsupp : ∀ (t ε : ℝ), 0 < ε → P.proj (Set.Icc t (t + ε)) measurableSet_Icc ≠ 0) :
    sInf {C : ℝ | 0 ≤ C ∧ ∀ x : H,
      ‖x - approxMethod P σ lam hlam x‖ ^ 2 ≤
        C * weightedGenModulus P φ hφ 2 V x δ ^ 2} =
      exactMethodConst (AssociatedPsi φ) V δ σ lam := by
  refine IsLeast.csInf_eq ⟨⟨(exactMethodConst_pos hψ hV hδ hlam.sigma_pos lam).le,
    fun x ↦ theorem_3_ineq P hφ hψ hV hδ lam hlam x⟩, ?_⟩
  rintro C ⟨hC0, hC⟩
  by_contra hlt
  obtain ⟨x, _, hx⟩ := theorem_3_sharp P hφ hψ hV hδ lam hlam hsupp hC0 (lt_of_not_ge hlt)
  exact not_lt_of_ge (hC x) hx

/-- **Theorem 3** best approximation (`Теорема 3`, `arXiv:1703.04655v1`, Section 6,
`main.tex:472-488`, Eq. (15)): `E_σ(x)² ≤ (1 / 𝒢(V, δ, σ)) * ω_φ(x; L_{2,V}([0, δ]))²`. -/
theorem theorem_3_bestApprox (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (x : H) :
    bestSpectralApprox P σ x ^ 2 ≤
      (1 / GFunc (AssociatedPsi φ) V δ σ) * weightedGenModulus P φ hφ 2 V x δ ^ 2 := by
  rw [bestSpectralApprox_eq_norm_sub_proj, ← approxMethod_const_one P hσ,
    ← exactMethodConst_const_one hψ hV hδ hσ]
  exact theorem_3_ineq P hφ hψ hV hδ (fun _ ↦ (1 : ℂ)) (isAdmissibleLambda_const_one hσ) x

/-- **Theorem 3** best-approximation sharpness (`Теорема 3`, `arXiv:1703.04655v1`, Section 6,
`main.tex:472-488`, Eq. (15)): under full support, `1 / 𝒢(V, δ, σ)` is sharp. -/
theorem theorem_3_bestApprox_sharp (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hsupp : ∀ (t ε : ℝ), 0 < ε → P.proj (Set.Icc t (t + ε)) measurableSet_Icc ≠ 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / GFunc (AssociatedPsi φ) V δ σ) :
    ∃ x : H, (∃ t : ℝ, x ≠ TauCeti.ProjValMeasure.pvmUnitaryGroup P t x) ∧
      c * weightedGenModulus P φ hφ 2 V x δ ^ 2 < bestSpectralApprox P σ x ^ 2 := by
  rw [← exactMethodConst_const_one hψ hV hδ hσ] at hc
  obtain ⟨x, horb, hx⟩ := theorem_3_sharp P hφ hψ hV hδ (fun _ ↦ (1 : ℂ))
    (isAdmissibleLambda_const_one hσ) hsupp hc0 hc
  rw [approxMethod_const_one P hσ, ← bestSpectralApprox_eq_norm_sub_proj] at hx
  exact ⟨x, horb, hx⟩

private theorem bestSpectralApprox_le_l2 (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsWeight V) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (x : H) :
    bestSpectralApprox P σ x ≤
      (1 / Real.sqrt (GFunc (AssociatedPsi φ) V δ σ)) *
        weightedGenModulus P φ hφ 2 V x δ := by
  have hG_pos : 0 < GFunc (AssociatedPsi φ) V δ σ := GFunc_pos hψ hV hδ hσ
  rw [← Real.sqrt_sq (bestSpectralApprox_nonneg P σ x)]
  calc Real.sqrt (bestSpectralApprox P σ x ^ 2)
      ≤ Real.sqrt ((1 / GFunc (AssociatedPsi φ) V δ σ) *
          weightedGenModulus P φ hφ 2 V x δ ^ 2) :=
        Real.sqrt_le_sqrt (theorem_3_bestApprox P hφ hψ hV hδ hσ x)
    _ = (1 / Real.sqrt (GFunc (AssociatedPsi φ) V δ σ)) *
          weightedGenModulus P φ hφ 2 V x δ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
          Real.sqrt_sq (weightedGenModulus_nonneg P φ hφ 2 hV x hδ.le)]

/-- **Corollary 2** (`Следствие 2`, `2 ≤ p < ∞`, `arXiv:1703.04655v1`, Section 6,
`main.tex:491-497`, Eq. (16)): `E_σ(x) ≤ (1 / √(𝒢(V, δ, σ))) * ω_φ(x; L_{p,V}([0, δ]))`. -/
theorem corollary_2_lp (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsNormalizedWeight V) {δ σ p : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hp : 2 ≤ p) (x : H) :
    bestSpectralApprox P σ x ≤
      (1 / Real.sqrt (GFunc (AssociatedPsi φ) V δ σ)) *
        weightedGenModulus P φ hφ p V x δ := by
  have hG_pos : 0 < GFunc (AssociatedPsi φ) V δ σ := GFunc_pos hψ hV.isWeight hδ hσ
  exact (bestSpectralApprox_le_l2 P hφ hψ hV.isWeight hδ hσ x).trans
    (mul_le_mul_of_nonneg_left (weightedGenModulus_two_le P hφ hV x hδ hp) (by positivity))

/-- **Corollary 2** (`Следствие 2`, `p = ∞`, `arXiv:1703.04655v1`, Section 6,
`main.tex:491-497`, Eq. (16)): `E_σ(x) ≤ (1 / √(𝒢(V, δ, σ))) * ω_φ(x; δ)`. -/
theorem corollary_2_sup (P : TauCeti.ProjValMeasure ℝ H)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hψ : InPhiClass (AssociatedPsi φ))
    {V : ℝ → ℝ} (hV : IsNormalizedWeight V) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (x : H) :
    bestSpectralApprox P σ x ≤
      (1 / Real.sqrt (GFunc (AssociatedPsi φ) V δ σ)) * genModulus P φ hφ x δ := by
  have hG_pos : 0 < GFunc (AssociatedPsi φ) V δ σ := GFunc_pos hψ hV.isWeight hδ hσ
  exact (bestSpectralApprox_le_l2 P hφ hψ hV.isWeight hδ hσ x).trans
    (mul_le_mul_of_nonneg_left (weightedGenModulus_two_le_genModulus P hφ hV x hδ)
      (by positivity))

end JacksonStechkin

/-! ### 5. Concrete Counterexamples for the Section 6 Constant Expression -/

section Counterexamples

/-- For every `ψ ∈ InPhiClass`, weight `V`, `δ > 0`, and `σ > 0`, `HFunc ψ V δ σ = 0`. -/
theorem erratum_HFunc_vanishes {ψ V : ℝ → ℝ} (hψ : InPhiClass ψ) (hV : IsWeight V)
    {δ σ : ℝ} (_hδ : 0 < δ) (hσ : 0 < σ) : HFunc ψ V δ σ = 0 :=
  HFunc_eq_zero hψ hV δ hσ.le

/-- Classical first-difference generator `φ₀(z) = z - 1`. -/
def firstDiffPhi (z : ℂ) : ℂ := z - 1

/-- Definitional unfolding of `firstDiffPhi`. -/
theorem firstDiffPhi_def : firstDiffPhi = fun z : ℂ ↦ z - 1 := by rfl

/-- Pointwise evaluation of `firstDiffPhi`. -/
@[simp]
theorem firstDiffPhi_apply (z : ℂ) : firstDiffPhi z = z - 1 := by rfl

/-- Continuity of `firstDiffPhi`. -/
theorem continuous_firstDiffPhi : Continuous firstDiffPhi := by
  rw [firstDiffPhi_def]; exact continuous_id.sub continuous_const

/-- Explicit cosine formula `AssociatedPsi firstDiffPhi t = 2 * (1 - Real.cos t)`. -/
theorem associatedPsi_firstDiffPhi_eq (t : ℝ) :
    AssociatedPsi firstDiffPhi t = 2 * (1 - Real.cos t) := by
  rw [associatedPsi_apply, firstDiffPhi_apply, Complex.sq_norm, Complex.normSq_apply]
  have hre : (Complex.exp (Complex.I * (t : ℂ)) - 1).re = Real.cos t - 1 := by
    rw [Complex.sub_re, mul_comm, Complex.exp_ofReal_mul_I_re, Complex.one_re]
  have him : (Complex.exp (Complex.I * (t : ℂ)) - 1).im = Real.sin t := by
    rw [Complex.sub_im, mul_comm, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
  rw [hre, him]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- `AssociatedPsi firstDiffPhi` belongs to `InPhiClass`. -/
theorem inPhiClass_associatedPsi_firstDiffPhi :
    InPhiClass (AssociatedPsi firstDiffPhi) := by
  rw [inPhiClass_iff]
  refine ⟨AssociatedPsi.continuous continuous_firstDiffPhi, AssociatedPsi.nonneg firstDiffPhi,
    AssociatedPsi.periodic firstDiffPhi, ?_, ?_⟩
  · have hclosed : IsClosed {t : ℝ | AssociatedPsi firstDiffPhi t = 0} :=
      isClosed_singleton.preimage (AssociatedPsi.continuous continuous_firstDiffPhi)
    rw [hclosed.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
    intro t₀ ht₀
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ht₀
    obtain ⟨r, hr_pos, hr⟩ := ht₀
    set δ₀ := min (r / 2) 1
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr_pos) zero_lt_one
    have hmem1 := hr (Metric.mem_ball_self hr_pos)
    have hmem2 : t₀ + δ₀ ∈ {t : ℝ | AssociatedPsi firstDiffPhi t = 0} := by
      refine hr ?_
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    simp only [Set.mem_ofPred_eq, associatedPsi_firstDiffPhi_eq] at hmem1 hmem2
    have hcos1 : Real.cos t₀ = 1 := by linarith
    have hsin1 : Real.sin t₀ = 0 := by nlinarith [Real.sin_sq_add_cos_sq t₀]
    have hcosδ : Real.cos δ₀ = 1 := by
      have : Real.cos (t₀ + δ₀) = Real.cos δ₀ := by rw [Real.cos_add, hcos1, hsin1]; ring
      linarith
    have hbd := Real.cos_le_one_sub_mul_cos_sq (x := δ₀)
      (by rw [abs_of_pos hδ₀_pos]; linarith [min_le_right (r / 2) 1, Real.two_le_pi])
    linarith [mul_pos (div_pos zero_lt_two (sq_pos_of_pos Real.pi_pos)) (sq_pos_of_pos hδ₀_pos)]
  · rw [associatedPsi_firstDiffPhi_eq, Real.cos_zero]; ring

/-- Unit constant weight `V ≡ 1` is a normalized weight on `[0, 1]`. -/
theorem isNormalizedWeight_const_one : IsNormalizedWeight (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [isNormalizedWeight_iff, isWeight_iff]
  exact ⟨⟨integrableOn_const (hs := by simp [Real.volume_Icc]),
    fun _ _ ↦ zero_le_one, Filter.Eventually.of_forall fun _ ↦ one_ne_zero⟩, by simp⟩

private lemma gammaKernel_firstDiffPhi_const_one_eq {t : ℝ} (ht : t ≠ 0) :
    gammaKernel (AssociatedPsi firstDiffPhi) (fun _ : ℝ ↦ (1 : ℝ)) t =
      2 * (1 - Real.sin t / t) := by
  rw [gammaKernel_def]
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) volume 0 1 := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun s : ℝ ↦ 2 * Real.cos (t * s)) volume 0 1 :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hcongr : ∫ s in (0 : ℝ)..1, AssociatedPsi firstDiffPhi (t * s) * 1 =
      (∫ _s in (0 : ℝ)..1, (2 : ℝ)) - 2 * ∫ s in (0 : ℝ)..1, Real.cos (t * s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [associatedPsi_firstDiffPhi_eq]; ring
  have hmul := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun u : ℝ ↦ Real.cos u) ht
  rw [mul_zero, mul_one, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul, inv_mul_eq_div] at hmul
  rw [hcongr, show (∫ _s in (0 : ℝ)..1, (2 : ℝ)) = 2 by simp, hmul]; ring

/-- Full spectral support of the multiplication PVM `mulRealLpPVM volume id` on `L²(ℝ)`. -/
theorem mulRealLpPVM_id_proj_Icc_ne_zero (t ε : ℝ) (hε : 0 < ε) :
    (MeasureTheory.mulRealLpPVM (MeasureTheory.volume : MeasureTheory.Measure ℝ) id
      measurable_id).proj (Set.Icc t (t + ε)) measurableSet_Icc ≠ 0 := by
  intro hzero
  set s : Set ℝ := Set.Icc t (t + ε)
  have hs_meas : MeasurableSet s := measurableSet_Icc
  have hmem : MemLp (s.indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 (volume : Measure ℝ) :=
    memLp_indicator_const 2 hs_meas.nullMeasurableSet (1 : ℂ)
      (Or.inr (by simp [s, Real.volume_Icc]))
  set g : Lp ℂ 2 (volume : Measure ℝ) := hmem.toLp (s.indicator (fun _ : ℝ ↦ (1 : ℂ)))
  have hfix : (MeasureTheory.mulRealLpPVM (volume : Measure ℝ) id measurable_id).proj s hs_meas g =
      g := by
    apply Lp.ext
    filter_upwards [MeasureTheory.mulRealLpPVM_proj_apply_ae (volume : Measure ℝ) id measurable_id
      hs_meas g, hmem.coeFn_toLp] with ξ hξ hg
    rw [hξ, Set.preimage_id]
    by_cases hmemξ : ξ ∈ s
    · exact Set.indicator_of_mem hmemξ _
    · rw [Set.indicator_of_notMem hmemξ, hg, Set.indicator_of_notMem hmemξ]
  have hg_zero : g = 0 := by rw [← hfix, hzero, zero_apply]
  have hnorm_zero : eLpNorm (s.indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 (volume : Measure ℝ) = 0 := by
    have h1 : eLpNorm (g : ℝ → ℂ) 2 (volume : Measure ℝ) = 0 := by
      rw [hg_zero]
      exact (eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))).trans eLpNorm_zero
    exact (eLpNorm_congr_ae hmem.coeFn_toLp.symm).trans h1
  have hnorm_eq : eLpNorm (s.indicator (fun _ : ℝ ↦ (1 : ℂ))) 2 (volume : Measure ℝ) =
      ‖(1 : ℂ)‖ₑ * (volume s) ^ (1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_indicator_const hs_meas.nullMeasurableSet (by norm_num) (by norm_num)
  rw [hnorm_eq, eNorm_one, one_mul] at hnorm_zero
  have hvol_pos : (0 : ℝ≥0∞) < volume s := by
    rw [Real.volume_Icc, add_sub_cancel_left]; exact ENNReal.ofReal_pos.mpr hε
  exact (ENNReal.rpow_pos_of_nonneg hvol_pos (by norm_num)).ne' hnorm_zero

/-- Explicit admissible approximation symbol `lam(t) = 1 + 10 * max (|t| - 3/2) 0` on `(-2, 2)`. -/
noncomputable def counterexampleLambda (t : ℝ) : ℂ :=
  ((1 + 10 * max (|t| - 3 / 2) 0 : ℝ) : ℂ)

/-- Definitional unfolding of `counterexampleLambda`. -/
theorem counterexampleLambda_def :
    counterexampleLambda = fun t : ℝ ↦ ((1 + 10 * max (|t| - 3 / 2) 0 : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation of `counterexampleLambda`. -/
@[simp]
theorem counterexampleLambda_apply (t : ℝ) :
    counterexampleLambda t = ((1 + 10 * max (|t| - 3 / 2) 0 : ℝ) : ℂ) := by rfl

/-- `counterexampleLambda` is admissible on `(-2, 2)` with `ε = 1 / 2`. -/
theorem isAdmissibleLambda_counterexampleLambda :
    IsAdmissibleLambda 2 counterexampleLambda := by
  rw [isAdmissibleLambda_iff]
  have hcont : Continuous counterexampleLambda := by rw [counterexampleLambda_def]; fun_prop
  refine ⟨hcont.continuousOn, ?_, 1 / 2, by norm_num, by norm_num, fun t ht ↦ ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨6, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, counterexampleLambda_apply, Complex.norm_real]
    have habs : |t| < 2 := abs_lt.mpr ht
    have hmax_nn : 0 ≤ max (|t| - 3 / 2) 0 := le_max_right _ _
    have hmax_le : max (|t| - 3 / 2) 0 ≤ 1 / 2 := max_le (by linarith) (by norm_num)
    rw [Real.norm_of_nonneg (by linarith)]; linarith
  · rw [counterexampleLambda_apply]
    have habs : |t| < 1 / 2 := abs_lt.mpr ht
    rw [max_eq_right (by linarith)]; simp

/-- Concrete `L²(ℝ)` counterexample showing that even if `HFunc` in Section 6 were replaced by
`inf_{ε ≤ |t| ≤ σ} Γ(V; δ t)` and the numerator replaced by `sup_{|t| < σ} ‖1 - λ(t)‖²`, the
separated ratio strictly exceeds the true squared adjoint operator norm `‖((S|_{T(H)})⁻¹ T)†‖²`. -/
theorem erratum_separated_bound_not_sharp :
    let P := MeasureTheory.mulRealLpPVM (MeasureTheory.volume : MeasureTheory.Measure ℝ) id
      measurable_id
    let ψ := AssociatedPsi firstDiffPhi
    let V : ℝ → ℝ := fun _ ↦ 1
    ‖(P.integral (ratioSymbol ψ V inPhiClass_associatedPsi_firstDiffPhi
        isNormalizedWeight_const_one.isWeight zero_lt_one counterexampleLambda
        isAdmissibleLambda_counterexampleLambda)).adjoint‖ ^ 2 <
      max
        (sSup ((fun t : ℝ ↦ ‖1 - counterexampleLambda t‖ ^ 2) '' Set.Ioo (-2) 2) /
          sInf ((fun t : ℝ ↦ gammaKernel ψ V (1 * t)) '' {t : ℝ | 1 / 2 ≤ |t| ∧ |t| ≤ 2}))
        (1 / GFunc ψ V 1 2) := by
  dsimp only
  set P := MeasureTheory.mulRealLpPVM (MeasureTheory.volume : MeasureTheory.Measure ℝ) id
    measurable_id
  set ψ := AssociatedPsi firstDiffPhi
  set V : ℝ → ℝ := fun _ ↦ 1
  have hψ : InPhiClass ψ := inPhiClass_associatedPsi_firstDiffPhi
  have hV : IsWeight V := isNormalizedWeight_const_one.isWeight
  rw [theorem_3_norm_eq P hψ hV zero_lt_one counterexampleLambda
    isAdmissibleLambda_counterexampleLambda mulRealLpPVM_id_proj_Icc_ne_zero]
  have heven_ψ : ∀ u : ℝ, ψ (-u) = ψ u := fun u ↦ by
    dsimp [ψ]; rw [associatedPsi_firstDiffPhi_eq, associatedPsi_firstDiffPhi_eq, Real.cos_neg]
  have heven_γ : ∀ t : ℝ, gammaKernel ψ V t = gammaKernel ψ V |t| := fun t ↦ by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, gammaKernel_neg_of_even heven_ψ]
  have hexact_le : exactMethodConst ψ V 1 2 counterexampleLambda ≤ 75 / 2 := by
    rw [exactMethodConst_def, max_le_iff]
    constructor
    · have hne : ((fun t : ℝ ↦ ‖1 - counterexampleLambda t‖ ^ 2 / gammaKernel ψ V (1 * t)) ''
          Set.Ioo (-2) 2).Nonempty := by
        refine ⟨0, 0, by norm_num, ?_⟩
        dsimp only
        have h0 : 1 - counterexampleLambda 0 = 0 := by norm_num [counterexampleLambda_apply]
        rw [h0, norm_zero, zero_pow two_ne_zero, zero_div]
      refine csSup_le hne ?_
      rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [one_mul]
      have habs_lt : |t| < 2 := abs_lt.mpr ht
      by_cases ht32 : |t| ≤ 3 / 2
      · have h1 : 1 - counterexampleLambda t = 0 := by
          simp [counterexampleLambda_apply, max_eq_right (by linarith : |t| - 3 / 2 ≤ 0)]
        rw [h1, norm_zero, zero_pow two_ne_zero, zero_div]; norm_num
      · push Not at ht32
        have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at ht32; linarith
        have hnum_le : ‖1 - counterexampleLambda t‖ ^ 2 ≤ 25 := by
          have hsub : 1 - counterexampleLambda t = -((10 * (|t| - 3 / 2) : ℝ) : ℂ) := by
            rw [counterexampleLambda_apply, max_eq_left (by linarith)]; push_cast; ring
          rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; nlinarith
        have hden_ge : 2 / 3 ≤ gammaKernel ψ V t := by
          rw [heven_γ t, gammaKernel_firstDiffPhi_const_one_eq (abs_pos.mpr ht_ne).ne']
          have hdiv_le : Real.sin |t| / |t| ≤ 2 / 3 := by
            rw [div_le_iff₀ (by linarith)]; linarith [Real.sin_le_one |t|]
          linarith
        exact (div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge).trans_eq (by norm_num)
    · have hG_ge_one : 1 ≤ GFunc ψ V 1 2 := by
        rw [le_GFunc_iff hψ hV 1 2 1]; intro t ht; rw [one_mul]
        have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at ht; linarith
        rw [heven_γ t, gammaKernel_firstDiffPhi_const_one_eq (abs_pos.mpr ht_ne).ne']
        have hdiv_le : Real.sin |t| / |t| ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith [Real.sin_le_one |t|]
        linarith
      exact (one_div_le_one_div_of_le zero_lt_one hG_ge_one).trans (by norm_num)
  have hsup_ge : 16 ≤ sSup ((fun t : ℝ ↦ ‖1 - counterexampleLambda t‖ ^ 2) '' Set.Ioo (-2) 2) := by
    have hbdd : BddAbove ((fun t : ℝ ↦ ‖1 - counterexampleLambda t‖ ^ 2) '' Set.Ioo (-2) 2) := by
      refine ⟨25, ?_⟩; rintro _ ⟨t, ht, rfl⟩; dsimp only
      have habs : |t| < 2 := abs_lt.mpr ht
      have hmax_le : max (|t| - 3 / 2) 0 ≤ 1 / 2 := max_le (by linarith) (by norm_num)
      have hmax_nn : 0 ≤ max (|t| - 3 / 2) 0 := le_max_right _ _
      have hsub : 1 - counterexampleLambda t = -((10 * max (|t| - 3 / 2) 0 : ℝ) : ℂ) := by
        rw [counterexampleLambda_apply]; push_cast; ring
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; nlinarith
    refine le_csSup hbdd ⟨19 / 10, by norm_num, ?_⟩; dsimp only
    have hsub : 1 - counterexampleLambda (19 / 10) = -(4 : ℂ) := by
      rw [counterexampleLambda_apply, show |(19 / 10 : ℝ)| = 19 / 10 by norm_num,
        max_eq_left (by norm_num)]; norm_num
    rw [hsub, norm_neg]; norm_num
  have hinf_pos : 0 < sInf ((fun t : ℝ ↦ gammaKernel ψ V (1 * t)) ''
      {t : ℝ | 1 / 2 ≤ |t| ∧ |t| ≤ 2}) := by
    obtain ⟨c, hc0, hc⟩ := exists_pos_le_gammaKernel hψ hV (by norm_num : (0 : ℝ) < 1 / 2)
    refine lt_of_lt_of_le hc0
      (le_csInf ⟨gammaKernel ψ V (1 * (1 / 2)), 1 / 2, by norm_num, rfl⟩ ?_)
    rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [one_mul]; exact hc t ht.1
  have hinf_le : sInf ((fun t : ℝ ↦ gammaKernel ψ V (1 * t)) ''
      {t : ℝ | 1 / 2 ≤ |t| ∧ |t| ≤ 2}) ≤ 1 / 12 := by
    have hbdd : BddBelow ((fun t : ℝ ↦ gammaKernel ψ V (1 * t)) ''
        {t : ℝ | 1 / 2 ≤ |t| ∧ |t| ≤ 2}) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact gammaKernel_nonneg hψ hV _⟩
    refine (csInf_le hbdd ⟨1 / 2, by norm_num, rfl⟩).trans ?_
    dsimp only; rw [one_mul, gammaKernel_def]
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ ψ (1 / 2 * s) * V s) volume 0 1 :=
      ((hψ.continuous.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun s _ ↦ by
      dsimp only [ψ, V]; rw [associatedPsi_firstDiffPhi_eq, mul_one]
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := 1 / 2 * s)]
    have hquad : ∫ s in (0 : ℝ)..1, (1 / 4 : ℝ) * s ^ 2 = 1 / 12 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
    linarith
  have hsup_nn : 0 ≤ sSup ((fun t : ℝ ↦ ‖1 - counterexampleLambda t‖ ^ 2) '' Set.Ioo (-2) 2) :=
    by linarith
  have hsep_ge : 192 ≤ sSup ((fun t : ℝ ↦ ‖1 - counterexampleLambda t‖ ^ 2) '' Set.Ioo (-2) 2) /
      sInf ((fun t : ℝ ↦ gammaKernel ψ V (1 * t)) '' {t : ℝ | 1 / 2 ≤ |t| ∧ |t| ≤ 2}) :=
    (by norm_num : (192 : ℝ) = 16 / (1 / 12)).trans_le
      (div_le_div₀ hsup_nn hsup_ge hinf_pos hinf_le)
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

end Counterexamples

end Papers.arxiv_1703_04655

end
