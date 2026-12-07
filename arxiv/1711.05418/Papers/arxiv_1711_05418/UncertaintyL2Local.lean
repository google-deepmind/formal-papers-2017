module

public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Papers.arxiv_1711_05418.Defs
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten

import Papers.arxiv_1711_05418.SchattenCriteria
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Local $L^2$ Uncertainty Principles and Faris-Type Bounds

Hilbert–Schmidt localization estimates, Donoho–Stark concentration bounds, Faris-type local
uncertainty inequalities, Benedicks–Amrein–Berthier support bounds, essential-support dispersion
inequalities, and global/localized Heisenberg-type uncertainty principles on $L^2(\Omega, \mu)$
for Fourier-like integral transforms, proved under standard Lean axioms.

## Source correspondence

Formalized from S. Ghobber, *Fourier-like multipliers and applications for integral operators*
(`arXiv:1711.05418v1`), Section 3.1 (`main.tex:684-718`, Theorem 3.1, Theorem 3.2, and Equations
`(3.1)`–`(3.5)`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace ComplexInnerProductSpace

namespace Papers.arxiv_1711_05418

/-! ### 0. Internal Real/Extended-Real Helpers -/

section Helpers

private lemma rpow_pos_of_pos {x : ℝ≥0∞} {p : ℝ} (hx : 0 < x) (hp : 0 < p) : 0 < x ^ p := by
  by_cases h : x = ∞ <;> [simp [h, ENNReal.top_rpow_of_pos hp]; exact ENNReal.rpow_pos hx h]

private lemma enorm_rpow_ofReal {x : ℝ≥0∞} (hx : x ≠ ∞) {p : ℝ} (hp : 0 ≤ p) :
    x ^ p = ENNReal.ofReal (x.toReal ^ p) := by
  have h := ENNReal.ofReal_rpow_of_nonneg (ENNReal.toReal_nonneg (a := x)) hp
  rwa [ENNReal.ofReal_toReal hx] at h

private lemma lp_enorm_rpow_ofReal {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (g : Lp ℂ 2 μ) {p : ℝ} (hp : 0 ≤ p) : ‖g‖ₑ ^ p = ENNReal.ofReal (‖g‖ ^ p) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

private lemma ofReal_sq_eq {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal x ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
  rw [← Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg hx zero_le_two]

private lemma sqrt_mul_rpow_two {c r p : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    Real.sqrt (c * r ^ (2 * p)) = Real.sqrt c * r ^ p := by
  rw [Real.sqrt_mul hc]; congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]; congr 1; ring

private lemma ae_ne_zero {d : ℕ} (hcm : HomogeneousConeMeasure d) :
    ∀ᵐ x ∂hcm.measure, x ≠ 0 :=
  compl_mem_ae_iff.mpr hcm.measure_singleton_zero

private lemma enorm_Lp_sq_eq_lintegral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (g : Lp ℂ 2 μ) : ‖g‖ₑ ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable g)]
  simp only [ENNReal.toReal_ofNat, one_div]; exact ENNReal.rpow_inv_rpow two_ne_zero _

private lemma balance_rpow {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B) :
    let t := (B / A) ^ (a + b)⁻¹
    0 < t ∧ t ^ a * A = A ^ (b / (a + b)) * B ^ (a / (a + b)) ∧
      t ^ (-b) * B = A ^ (b / (a + b)) * B ^ (a / (a + b)) := by
  intro t; have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hB hA) _
  have hs : t = B ^ (a + b)⁻¹ * A ^ (-(a + b)⁻¹) := by
    dsimp only [t]; rw [Real.div_rpow hB.le hA.le, div_eq_mul_inv, ← Real.rpow_neg hA.le]
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  refine ⟨ht, ?_, ?_⟩
  · rw [hs, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB.le,
      ← Real.rpow_mul hA.le, mul_assoc, ← Real.rpow_add_one hA.ne', mul_comm (B ^ _)]
    congr 1 <;> [congr 1; congr 1] <;> field_simp [hab]; ring
  · rw [hs, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB.le,
      ← Real.rpow_mul hA.le, mul_right_comm, ← Real.rpow_add_one hB.ne', mul_comm (B ^ _)]
    congr 1 <;> [congr 1; congr 1] <;> field_simp [hab]; ring

private lemma mul_enorm_bounds {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ≥0∞}
    (h1 : a₁ * b₁ ≤ c₁ * d₁) (h2 : a₂ * b₂ ≤ c₂ * d₂) :
    (a₁ * a₂) * (b₁ * b₂) ≤ (c₁ * c₂) * (d₁ * d₂) := by
  calc (a₁ * a₂) * (b₁ * b₂) = (a₁ * b₁) * (a₂ * b₂) := by ring
    _ ≤ (c₁ * d₁) * (c₂ * d₂) := mul_le_mul' h1 h2
    _ = (c₁ * c₂) * (d₁ * d₂) := by ring

end Helpers

/-! ### 1. Hilbert–Schmidt Property and Norm of Frequency-Time Limiting Compositions -/

namespace FourierLikeTransform

section HilbertSchmidt

variable {d : ℕ} (T : FourierLikeTransform d)

private lemma integrable_timeLimitingOp {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hS_fin : T.hcm.measure S ≠ ∞) (g : Lp ℂ 2 T.hcm.measure) :
    Integrable (timeLimitingOp T.hcm.measure S hS g : EuclideanSpace ℝ (Fin d) → ℂ)
      T.hcm.measure := by
  have : Fact (T.hcm.measure S < ∞) := ⟨hS_fin.lt_top⟩
  exact ((integrable_indicator_iff hS).mpr (memLp_one_iff_integrable.mp
    (((Lp.memLp g).restrict S).mono_exponent one_le_two))).congr
    (coeFn_timeLimitingOp T.hcm.measure S hS g).symm

private lemma integral_norm_kernel_sq_le {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_fin : T.hcm.measure S ≠ ∞) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ T.hcm.cone) :
    ∫ x in S, ‖T.kernel x ξ‖ ^ 2 ∂T.hcm.measure ≤ T.cK ^ 2 * T.hcm.measure.real S := by
  have : Fact (T.hcm.measure S < ∞) := ⟨hS_fin.lt_top⟩
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) (integrable_const _)
    (ae_restrict_of_ae (T.hcm.ae_mem_cone.mono fun x hx ↦
      pow_le_pow_left₀ (norm_nonneg _) (T.kernel_bound x hx ξ hξ) 2))).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, mul_comm])

private lemma memLp_kernelSliceLp {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hS_fin : T.hcm.measure S ≠ ∞) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ T.hcm.cone) :
    MemLp (S.indicator fun x ↦ star (T.kernel x ξ)) 2 T.hcm.measure := by
  have : Fact (T.hcm.measure S < ∞) := ⟨hS_fin.lt_top⟩
  refine (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr (MemLp.of_bound ?_ T.cK ?_)
  · have hres : T.hcm.measure.restrict S = (T.hcm.measure.restrict T.hcm.cone).restrict S := by
      rw [T.hcm.measure_restrict_cone]
    have hker : ContinuousOn (fun x ↦ star (T.kernel x ξ)) T.hcm.cone :=
      continuous_star.comp_continuousOn
        (T.kernel_continuous.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hx ↦ ⟨hx, hξ⟩)
    rw [hres]
    exact (hker.aestronglyMeasurable T.hcm.cone_measurableSet).restrict
  · exact ae_restrict_of_ae (T.hcm.ae_mem_cone.mono fun x hx ↦ by
      change ‖star (T.kernel x ξ)‖ ≤ T.cK; rw [norm_star]; exact T.kernel_bound x hx ξ hξ)

private def kernelSliceLp {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hS_fin : T.hcm.measure S ≠ ∞) (ξ : EuclideanSpace ℝ (Fin d)) : Lp ℂ 2 T.hcm.measure := by
  classical
  exact if hξ : ξ ∈ T.hcm.cone then
    (T.memLp_kernelSliceLp hS hS_fin hξ).toLp (S.indicator fun x ↦ star (T.kernel x ξ))
  else 0

private lemma coeFn_kernelSliceLp {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hS_fin : T.hcm.measure S ≠ ∞) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ T.hcm.cone) :
    (T.kernelSliceLp hS hS_fin ξ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[T.hcm.measure]
      S.indicator fun x ↦ star (T.kernel x ξ) := by
  classical
  simpa only [kernelSliceLp, hξ, ↓reduceDIte] using (T.memLp_kernelSliceLp hS hS_fin hξ).coeFn_toLp

private lemma inner_kernelSliceLp_eq_integralOp {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hS_fin : T.hcm.measure S ≠ ∞) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ T.hcm.cone) (g : Lp ℂ 2 T.hcm.measure) :
    inner ℂ (T.kernelSliceLp hS hS_fin ξ) g =
      T.integralOp (S.indicator (g : EuclideanSpace ℝ (Fin d) → ℂ)) ξ := by
  rw [L2.inner_def, T.integralOp_def]
  refine integral_congr_ae ((T.coeFn_kernelSliceLp hS hS_fin hξ).mono fun x hx ↦ ?_)
  dsimp only; rw [hx]; by_cases hxS : x ∈ S <;> simp [hxS, mul_comm]

private lemma norm_sq_kernelSliceLp {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hS_fin : T.hcm.measure S ≠ ∞) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ T.hcm.cone) :
    ‖T.kernelSliceLp hS hS_fin ξ‖ ^ 2 = ∫ x in S, ‖T.kernel x ξ‖ ^ 2 ∂T.hcm.measure := by
  have h1 := congrArg (RCLike.reCLM (K := ℂ))
    (L2.inner_def (𝕜 := ℂ) (T.kernelSliceLp hS hS_fin ξ) (T.kernelSliceLp hS hS_fin ξ))
  change RCLike.re (inner ℂ _ _) = _ at h1
  rw [inner_self_eq_norm_sq (𝕜 := ℂ),
    ← (RCLike.reCLM (K := ℂ)).integral_comp_comm (L2.integrable_inner _ _)] at h1
  rw [h1, ← integral_indicator hS]
  refine integral_congr_ae ((T.coeFn_kernelSliceLp hS hS_fin hξ).mono fun x hx ↦ ?_)
  change RCLike.re (inner ℂ _ _) = _; rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [hx]; by_cases hxS : x ∈ S <;> simp [hxS]

private lemma hilbertSchmidtEnergy_freqLimitingOp_comp_timeLimitingOp
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_fin : T.hcm.measure S ≠ ∞) {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 T.hcm.measure)) :
    (T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS).hilbertSchmidtEnergy b =
      ∫⁻ ξ in F, ENNReal.ofReal (∫ x in S, ‖T.kernel x ξ‖ ^ 2 ∂T.hcm.measure) ∂T.hcm.measure := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have hcount : Countable ι := Pairwise.countable_of_isOpen_disjoint
    (fun i j hij ↦ Metric.ball_disjoint_ball (by
      rw [dist_eq_norm]
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
        simp; norm_num
      nlinarith [norm_nonneg (b i - b j)]))
    (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩)
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hterm (g : Lp ℂ 2 T.hcm.measure) :
      ‖(T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS) g‖ₑ ^ 2 =
        ∫⁻ ξ in F, ‖inner ℂ (T.kernelSliceLp hS hS_fin ξ) g‖ₑ ^ (2 : ℝ) ∂T.hcm.measure := by
    let h := timeLimitingOp T.hcm.measure S hS g
    have hnorm : ‖(T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS) g‖ₑ =
        ‖timeLimitingOp T.hcm.measure F hF (T.transform h)‖ₑ := by
      rw [ContinuousLinearMap.comp_apply, ← ofReal_norm, ← ofReal_norm, T.norm_freqLimitingOp_apply]
    rw [← ENNReal.rpow_two, hnorm, enorm_Lp_sq_eq_lintegral, ← lintegral_indicator hF]
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_timeLimitingOp T.hcm.measure F hF (T.transform h),
      T.transform_eq_integral h (T.integrable_timeLimitingOp hS hS_fin g),
      T.hcm.ae_mem_cone] with ξ h1 h2 hξ_cone
    have h3 : ∫ x, h x * T.kernel x ξ ∂T.hcm.measure =
        inner ℂ (T.kernelSliceLp hS hS_fin ξ) g := by
      rw [T.inner_kernelSliceLp_eq_integralOp hS hS_fin hξ_cone g, T.integralOp_def]
      exact integral_congr_ae ((coeFn_timeLimitingOp T.hcm.measure S hS g).mono fun x hx ↦ by
        dsimp only [h]; rw [hx])
    rw [h1]; by_cases hξ : ξ ∈ F <;> simp [hξ, h2, h3]
  simp_rw [hterm]
  have hmeas (i : ι) : AEMeasurable
      (fun ξ ↦ ‖inner ℂ (T.kernelSliceLp hS hS_fin ξ) (b i)‖ₑ ^ (2 : ℝ))
      (T.hcm.measure.restrict F) := by
    have hint := (T.integrable_timeLimitingOp hS hS_fin (b i)).congr
      (coeFn_timeLimitingOp T.hcm.measure S hS (b i))
    have hcont : ContinuousOn
        (fun ξ ↦ ‖inner ℂ (T.kernelSliceLp hS hS_fin ξ) (b i)‖ₑ ^ (2 : ℝ)) T.hcm.cone := by
      refine ENNReal.continuous_rpow_const.comp_continuousOn
        ((T.continuous_integralOp hint).eNorm.congr ?_)
      intro ξ hξ
      simp [T.inner_kernelSliceLp_eq_integralOp hS hS_fin hξ (b i)]
    have hres : T.hcm.measure.restrict F = (T.hcm.measure.restrict T.hcm.cone).restrict F := by
      rw [T.hcm.measure_restrict_cone]
    rw [hres]
    exact (hcont.aestronglyMeasurable T.hcm.cone_measurableSet).aemeasurable.restrict
  rw [← lintegral_tsum hmeas]
  refine lintegral_congr_ae (ae_restrict_of_ae (T.hcm.ae_mem_cone.mono fun ξ hξ_cone ↦ ?_))
  have hparseval := lp.hasSum_norm (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (b.repr (T.kernelSliceLp hS hS_fin ξ))
  simp only [ENNReal.toReal_ofNat, b.repr_apply_apply, b.repr.norm_map, Real.rpow_two] at hparseval
  have hpt (i : ι) : ‖inner ℂ (T.kernelSliceLp hS hS_fin ξ) (b i)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (‖inner ℂ (b i) (T.kernelSliceLp hS hS_fin ξ)‖ ^ 2) := by
    rw [← ofReal_norm, norm_inner_symm, ofReal_sq_eq (norm_nonneg _)]
  simp_rw [hpt]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hparseval.summable, hparseval.tsum_eq,
    T.norm_sq_kernelSliceLp hS hS_fin hξ_cone]

/-- When $S$ and $F$ have finite $\mu$-measure, $F_F \circ E_S$ is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_freqLimitingOp_comp_timeLimitingOp
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_fin : T.hcm.measure S ≠ ∞) (hF_fin : T.hcm.measure F ≠ ∞) :
    (T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS).IsHilbertSchmidt := by
  let b := (exists_hilbertBasis ℂ (Lp ℂ 2 T.hcm.measure)).choose_spec.choose
  rw [ContinuousLinearMap.isHilbertSchmidt_iff,
    T.hilbertSchmidtEnergy_freqLimitingOp_comp_timeLimitingOp hS hF hS_fin b]
  have hle : ∫⁻ ξ in F, ENNReal.ofReal (∫ x in S, ‖T.kernel x ξ‖ ^ 2 ∂T.hcm.measure)
        ∂T.hcm.measure ≤ ENNReal.ofReal (T.cK ^ 2 * T.hcm.measure.real S) * T.hcm.measure F :=
    (lintegral_mono_ae (ae_restrict_of_ae (T.hcm.ae_mem_cone.mono fun ξ hξ ↦
      ENNReal.ofReal_le_ofReal (T.integral_norm_kernel_sq_le hS_fin hξ)))).trans_eq
      (setLIntegral_const _ _)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF_fin) hle

/-- Squared Schatten-$2$ norm identity $\|F_F \circ E_S\|_{S_2}^2 =
\int_F \int_S |\mathcal{K}(x, \xi)|^2\,\mathrm{d}\mu(x)\,\mathrm{d}\mu(\xi)$. -/
theorem sq_toReal_gauge_schatten_two_freqLimitingOp_comp_timeLimitingOp
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_fin : T.hcm.measure S ≠ ∞) (hF_fin : T.hcm.measure F ≠ ∞) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
      (T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS)).toReal ^ 2 =
      ∫ ξ in F, ∫ x in S, ‖T.kernel x ξ‖ ^ 2 ∂T.hcm.measure ∂T.hcm.measure := by
  let b := (exists_hilbertBasis ℂ (Lp ℂ 2 T.hcm.measure)).choose_spec.choose
  have hHS := T.isHilbertSchmidt_freqLimitingOp_comp_timeLimitingOp hS hF hS_fin hF_fin
  rw [sq_toReal_gauge_schatten_two_eq_tsum hHS b, hHS.tsum_norm_sq_apply b,
    ContinuousLinearMap.sq_hilbertSchmidtNorm _ b,
    T.hilbertSchmidtEnergy_freqLimitingOp_comp_timeLimitingOp hS hF hS_fin b]
  have : Fact (T.hcm.measure S < ∞) := ⟨hS_fin.lt_top⟩
  have hresS : T.hcm.measure.restrict S = (T.hcm.measure.restrict T.hcm.cone).restrict S := by
    rw [T.hcm.measure_restrict_cone]
  have hφ_cont : ContinuousOn (fun ξ ↦ ∫ x in S, ‖T.kernel x ξ‖ ^ 2 ∂T.hcm.measure)
      T.hcm.cone := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated (bound := fun _ ↦ T.cK ^ 2) ?_ ?_ (integrable_const _) ?_
    · intro ξ
      have hker : ContinuousOn (fun x ↦ ‖T.kernel x ξ.1‖ ^ 2) T.hcm.cone :=
        (T.kernel_continuous.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hx ↦ ⟨hx, ξ.2⟩).norm.pow 2
      rw [hresS]
      exact (hker.aestronglyMeasurable T.hcm.cone_measurableSet).restrict
    · intro ξ
      filter_upwards [ae_restrict_of_ae T.hcm.ae_mem_cone] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (T.kernel_bound x hx ξ.1 ξ.2) 2
    · filter_upwards [ae_restrict_of_ae T.hcm.ae_mem_cone] with x hx
      exact continuousOn_iff_continuous_domRestrict.mp
        ((T.kernel_continuous.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ hξ ↦ ⟨hx, hξ⟩).norm.pow 2)
  have hresF : T.hcm.measure.restrict F = (T.hcm.measure.restrict T.hcm.cone).restrict F := by
    rw [T.hcm.measure_restrict_cone]
  have hφ_meas : AEStronglyMeasurable (fun ξ ↦ ∫ x in S, ‖T.kernel x ξ‖ ^ 2 ∂T.hcm.measure)
      (T.hcm.measure.restrict F) := by
    rw [hresF]
    exact (hφ_cont.aestronglyMeasurable T.hcm.cone_measurableSet).restrict
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hφ_meas).symm

/-- Upper bound $\|F_F \circ E_S\|_{S_2}^2 \le c_{\mathcal{K}}^2 \mu(S) \mu(F)$. -/
theorem sq_toReal_gauge_schatten_two_freqLimitingOp_comp_timeLimitingOp_le
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_fin : T.hcm.measure S ≠ ∞) (hF_fin : T.hcm.measure F ≠ ∞) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
      (T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS)).toReal ^ 2 ≤
      T.cK ^ 2 * T.hcm.measure.real S * T.hcm.measure.real F := by
  have : Fact (T.hcm.measure F < ∞) := ⟨hF_fin.lt_top⟩
  rw [T.sq_toReal_gauge_schatten_two_freqLimitingOp_comp_timeLimitingOp hS hF hS_fin hF_fin]
  exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (integrable_const _) (ae_restrict_of_ae (T.hcm.ae_mem_cone.mono fun _ hξ ↦
      T.integral_norm_kernel_sq_le hS_fin hξ))).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, mul_comm, mul_assoc])

/-- Operator norm bound $\|F_F \circ E_S\|^2 \le c_{\mathcal{K}}^2 \mu(S) \mu(F)$. -/
theorem norm_sq_freqLimitingOp_comp_timeLimitingOp_le
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_fin : T.hcm.measure S ≠ ∞) (hF_fin : T.hcm.measure F ≠ ∞) :
    ‖T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS‖ ^ 2 ≤
      T.cK ^ 2 * T.hcm.measure.real S * T.hcm.measure.real F := by
  set A := T.freqLimitingOp F hF ∘L timeLimitingOp T.hcm.measure S hS
  have hHS := T.isHilbertSchmidt_freqLimitingOp_comp_timeLimitingOp hS hF hS_fin hF_fin
  let b := (exists_hilbertBasis ℂ (Lp ℂ 2 T.hcm.measure)).choose_spec.choose
  have htop : (TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge A ≠ ∞ := by
    rw [TauCeti.OperatorIdealFamily.schatten_two,
      TauCeti.OperatorIdealFamily.gauge_hilbertSchmidt A b]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (hHS.hilbertSchmidtEnergy_ne_top b)
  have h1 := ENNReal.toReal_mono htop (enorm_le_gauge_schatten one_le_two A)
  rw [toReal_eNorm] at h1
  exact (pow_le_pow_left₀ (norm_nonneg A) h1 2).trans
    (T.sq_toReal_gauge_schatten_two_freqLimitingOp_comp_timeLimitingOp_le hS hF hS_fin hF_fin)

end HilbertSchmidt

end FourierLikeTransform

/-! ### 2. Donoho–Stark Uncertainty Principle on $L^2(\varepsilon_1, \varepsilon_2, S, F)$ -/

section DonohoStark

private lemma selfAdjoint_idempotent_unit_decomp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hsa : IsSelfAdjoint R)
    (hid : R ∘L R = R) {g : H} (hg : ‖g‖ = 1) :
    ∃ u : H, R g = ((‖R g‖ ^ 2 : ℝ) : ℂ) • g + u ∧ inner ℂ g u = 0 ∧
      ‖R g‖ ^ 2 + ‖R g - g‖ ^ 2 = 1 ∧ ‖u‖ = ‖R g‖ * ‖R g - g‖ := by
  have hRR : R (R g) = R g := congrArg (fun L : H →L[ℂ] H ↦ L g) hid
  have hinn : inner ℂ (R g) g = ((‖R g‖ ^ 2 : ℝ) : ℂ) := by
    calc inner ℂ (R g) g = inner ℂ (R (R g)) g := by rw [hRR]
      _ = inner ℂ (R g) (ContinuousLinearMap.adjoint R g) :=
          (ContinuousLinearMap.adjoint_inner_right R (R g) g).symm
      _ = ((‖R g‖ ^ 2 : ℝ) : ℂ) := by
          rw [← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq, inner_self_eq_norm_sq_to_K]; simp
  have horth : inner ℂ (R g) (g - R g) = 0 := by
    rw [inner_sub_right, hinn, inner_self_eq_norm_sq_to_K]; simp
  have hpyth : ‖R g‖ ^ 2 + ‖R g - g‖ ^ 2 = 1 := by
    have h1 := norm_add_sq (𝕜 := ℂ) (R g) (g - R g)
    rwa [add_sub_cancel, hg, one_pow, horth, map_zero, mul_zero, add_zero, norm_sub_rev, eq_comm]
      at h1
  set u := R g - ((‖R g‖ ^ 2 : ℝ) : ℂ) • g
  have hgu : inner ℂ g u = 0 := by
    have hgp : inner ℂ g (R g) = ((‖R g‖ ^ 2 : ℝ) : ℂ) := by rw [← inner_conj_symm, hinn]; simp
    rw [inner_sub_right, inner_smul_right, hgp, inner_self_eq_norm_sq_to_K, hg]; simp
  have hsq := norm_add_sq (𝕜 := ℂ) (((‖R g‖ ^ 2 : ℝ) : ℂ) • g) u
  rw [add_sub_cancel, inner_smul_left, hgu, mul_zero, map_zero, mul_zero, add_zero, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hg, mul_one] at hsq
  exact ⟨u, by rw [add_sub_cancel], hgu, hpyth,
    (sq_eq_sq₀ (norm_nonneg u) (by positivity)).mp (by nlinarith)⟩

private lemma opNorm_comp_ge_of_unit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P Q : H →L[ℂ] H}
    (hP_sa : IsSelfAdjoint P) (hP_idem : P ∘L P = P) (hQ_sa : IsSelfAdjoint Q)
    (hQ_idem : Q ∘L Q = Q) {ε₁ ε₂ : ℝ} (hε : ε₁ ^ 2 + ε₂ ^ 2 < 1) {g : H} (hg : ‖g‖ = 1)
    (hgP : ‖P g - g‖ ≤ ε₁) (hgQ : ‖Q g - g‖ ≤ ε₂) : 1 - Real.sqrt (ε₁ ^ 2 + ε₂ ^ 2) ≤ ‖Q ∘L P‖ := by
  have hε₁ : 0 ≤ ε₁ := (norm_nonneg _).trans hgP
  obtain ⟨u, hP_eq, hgu, hp_sq, hu_norm⟩ := selfAdjoint_idempotent_unit_decomp hP_sa hP_idem hg
  obtain ⟨v, hQ_eq, hgv, hq_sq, hv_norm⟩ := selfAdjoint_idempotent_unit_decomp hQ_sa hQ_idem hg
  set p := ‖P g‖; set p' := ‖P g - g‖; set q := ‖Q g‖; set q' := ‖Q g - g‖
  have hp_pos : 0 < p := by
    have : 0 < p ^ 2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg (P g - g)) hgP 2, sq_nonneg ε₂]
    nlinarith [norm_nonneg (P g)]
  have hq_pos : 0 < q := by
    have : 0 < q ^ 2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg (Q g - g)) hgQ 2, sq_nonneg ε₁]
    nlinarith [norm_nonneg (Q g)]
  have hQP_in : inner ℂ (Q g) (P g) = ((p ^ 2 * q ^ 2 : ℝ) : ℂ) + inner ℂ v u := by
    have hvg : inner ℂ v g = 0 := by rw [← inner_conj_symm, hgv, map_zero]
    have hgg : inner ℂ g g = 1 := by rw [inner_self_eq_norm_sq_to_K, hg]; simp
    rw [hP_eq, hQ_eq, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, hgu, hvg, hgg]; simp; ring
  have hlow : p * q * (p * q - p' * q') ≤ ‖inner ℂ (Q g) (P g)‖ := by
    have hre : p ^ 2 * q ^ 2 - ‖v‖ * ‖u‖ ≤ RCLike.re (inner ℂ (Q g) (P g)) := by
      rw [hQP_in, map_add]; simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
      linarith [(abs_le.mp (Complex.abs_re_le_norm (inner ℂ v u))).1,
        norm_inner_le_norm (𝕜 := ℂ) v u]
    rw [hu_norm, hv_norm] at hre; linarith [RCLike.re_le_norm (inner ℂ (Q g) (P g))]
  have hupp : ‖inner ℂ (Q g) (P g)‖ ≤ ‖Q ∘L P‖ * (p * q) := by
    have hQQ : Q (Q g) = Q g := congrArg (fun L : H →L[ℂ] H ↦ L g) hQ_idem
    have hPP : P (P g) = P g := congrArg (fun L : H →L[ℂ] H ↦ L g) hP_idem
    have h1 : inner ℂ (Q g) (P g) = inner ℂ (Q g) ((Q ∘L P) (P g)) := by
      calc inner ℂ (Q g) (P g) = inner ℂ (Q (Q g)) (P g) := by rw [hQQ]
        _ = inner ℂ (Q g) (ContinuousLinearMap.adjoint Q (P g)) :=
            (ContinuousLinearMap.adjoint_inner_right Q (Q g) (P g)).symm
        _ = inner ℂ (Q g) ((Q ∘L P) (P g)) := by
            rw [← ContinuousLinearMap.star_eq_adjoint, hQ_sa.star_eq,
              ContinuousLinearMap.comp_apply, hPP]
    rw [h1]
    exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ((mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_opNorm (Q ∘L P) (P g)) hq_pos.le).trans_eq (by ring))
  have hpq_diff : p * q - p' * q' ≤ ‖Q ∘L P‖ :=
    le_of_mul_le_mul_right (by linarith) (mul_pos hp_pos hq_pos)
  have hp_ge : Real.sqrt (1 - ε₁ ^ 2) ≤ p := Real.sqrt_le_iff.mpr
    ⟨hp_pos.le, by nlinarith [pow_le_pow_left₀ (norm_nonneg (P g - g)) hgP 2]⟩
  have hq_ge : Real.sqrt (1 - ε₂ ^ 2) ≤ q := Real.sqrt_le_iff.mpr
    ⟨hq_pos.le, by nlinarith [pow_le_pow_left₀ (norm_nonneg (Q g - g)) hgQ 2]⟩
  have htrig : 1 - Real.sqrt (ε₁ ^ 2 + ε₂ ^ 2) + ε₁ * ε₂ ≤
      Real.sqrt (1 - ε₁ ^ 2) * Real.sqrt (1 - ε₂ ^ 2) := by
    have hr_nn : 0 ≤ Real.sqrt (ε₁ ^ 2 + ε₂ ^ 2) := Real.sqrt_nonneg _
    have hr_sq : Real.sqrt (ε₁ ^ 2 + ε₂ ^ 2) ^ 2 = ε₁ ^ 2 + ε₂ ^ 2 := Real.sq_sqrt (by positivity)
    have hr_lt : Real.sqrt (ε₁ ^ 2 + ε₂ ^ 2) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) hε
    generalize Real.sqrt (ε₁ ^ 2 + ε₂ ^ 2) = r at hr_nn hr_sq hr_lt ⊢
    rw [← Real.sqrt_mul (by linarith [sq_nonneg ε₂])]
    refine Real.le_sqrt_of_sq_le ?_
    have hdiff : (1 - ε₁ ^ 2) * (1 - ε₂ ^ 2) - (1 - r + ε₁ * ε₂) ^ 2 =
        (1 - r) * (r * (2 - r) + (ε₁ - ε₂) ^ 2) := by linear_combination (2 - r) * hr_sq
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - r)
      (add_nonneg (mul_nonneg hr_nn (by linarith : 0 ≤ 2 - r)) (sq_nonneg (ε₁ - ε₂)))]
  linarith [mul_le_mul hp_ge hq_ge (Real.sqrt_nonneg _) hp_pos.le,
    mul_le_mul hgP hgQ (norm_nonneg _) hε₁]

/-- Any set on which a nonzero $L^2$ function is $\varepsilon$-concentrated ($\varepsilon < 1$)
has strictly positive measure. -/
theorem measure_pos_of_isEpsConcentrated {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {ε : ℝ} (hε : ε < 1) {S : Set E} (hS : MeasurableSet S)
    {f : Lp ℂ 2 μ} (hf : IsEpsConcentrated μ ε S hS f) : 0 < μ S := by
  obtain ⟨hf_ne, hfP⟩ :=
    (isEpsLocalized_iff _ _ _).mp ((isEpsConcentrated_iff_isEpsLocalized μ ε S hS f).mp hf)
  rw [pos_iff_ne_zero]; intro h0
  have hzero : timeLimitingOp μ S hS f = 0 := Lp.ext ((coeFn_timeLimitingOp μ S hS f).trans
    ((Filter.EventuallyEq.symm (by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) h0
      by_contra hxS; exact hx (Set.indicator_of_notMem hxS _).symm)).trans
      (Lp.coeFn_zero ℂ 2 μ).symm))
  rw [hzero, zero_sub, norm_neg] at hfP; nlinarith [norm_pos_iff.mpr hf_ne]

namespace FourierLikeTransform

variable {d : ℕ} (T : FourierLikeTransform d)

/-- Any set on which a nonzero $L^2$ function is $\varepsilon$-bandlimited ($\varepsilon < 1$)
has strictly positive measure. -/
theorem measure_pos_of_isEpsBandlimited {ε : ℝ} (hε : ε < 1)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {f : Lp ℂ 2 T.hcm.measure} (hf : T.IsEpsBandlimited ε F hF f) : 0 < T.hcm.measure F :=
  measure_pos_of_isEpsConcentrated hε hF
    ((T.isEpsBandlimited_iff_transform_isEpsConcentrated ε F hF f).mp hf)

/-- Theorem 3.1 (Eq. `(3.1)`, Eq. `(1.13)`, `main.tex:381-385`, `main.tex:687-692`):
Donoho–Stark uncertainty inequality on $L^2(\varepsilon_1, \varepsilon_2, S, F)$ in
$\mathbb{R}_{\ge 0}^\infty$:
$c_{\mathcal{K}}^{-2} (1 - \sqrt{\varepsilon_1^2 + \varepsilon_2^2})^2 \le \mu(S)\,\mu(F)$ whenever
$\varepsilon_1^2 + \varepsilon_2^2 < 1$. -/
theorem donoho_stark_measure_mul_ge {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hε : ε₁ ^ 2 + ε₂ ^ 2 < 1) {S F : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hF : MeasurableSet F) {f : Lp ℂ 2 T.hcm.measure}
    (hf : f ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF) :
    ENNReal.ofReal (T.cK⁻¹ ^ 2 * (1 - Real.sqrt (ε₁ ^ 2 + ε₂ ^ 2)) ^ 2) ≤
      T.hcm.measure S * T.hcm.measure F := by
  obtain ⟨hfS, hfF⟩ := (T.mem_L2LocalizedSet_iff ε₁ ε₂ S F hS hF f).mp hf
  have hμS_pos := measure_pos_of_isEpsConcentrated (by nlinarith [sq_nonneg ε₂]) hS hfS
  have hμF_pos := T.measure_pos_of_isEpsBandlimited (by nlinarith [sq_nonneg ε₁]) hF hfF
  by_cases hS_top : T.hcm.measure S = ∞
  · rw [hS_top, ENNReal.top_mul hμF_pos.ne']; exact le_top
  by_cases hF_top : T.hcm.measure F = ∞
  · rw [hF_top, ENNReal.mul_top hμS_pos.ne']; exact le_top
  obtain ⟨hf_ne, hfP⟩ := (isEpsLocalized_iff _ _ _).mp
    ((isEpsConcentrated_iff_isEpsLocalized T.hcm.measure ε₁ S hS f).mp hfS)
  obtain ⟨-, hfQ⟩ := (isEpsLocalized_iff _ _ _).mp
    ((T.isEpsBandlimited_iff_isEpsLocalized ε₂ F hF f).mp hfF)
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  let g : Lp ℂ 2 T.hcm.measure := ((‖f‖⁻¹ : ℝ) : ℂ) • f
  have hg : ‖g‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hfnorm.le),
      inv_mul_cancel₀ hfnorm.ne']
  have hscale (R : Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure) {ε : ℝ}
      (hR : ‖R f - f‖ ≤ ε * ‖f‖) : ‖R g - g‖ ≤ ε := by
    have h1 : R g - g = ((‖f‖⁻¹ : ℝ) : ℂ) • (R f - f) := by dsimp only [g]; rw [map_smul, smul_sub]
    rw [h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hfnorm.le)]
    exact (mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr hfnorm.le)).trans_eq
      (by field_simp [hfnorm.ne'])
  have hop := opNorm_comp_ge_of_unit (isSelfAdjoint_timeLimitingOp T.hcm.measure S hS)
    (timeLimitingOp_comp_self T.hcm.measure S hS) (T.isSelfAdjoint_freqLimitingOp F hF)
    (T.freqLimitingOp_comp_self F hF) hε hg (hscale _ hfP) (hscale _ hfQ)
  have h1_nn : 0 ≤ 1 - Real.sqrt (ε₁ ^ 2 + ε₂ ^ 2) := by
    linarith [Real.sqrt_lt_sqrt (by positivity) hε, Real.sqrt_one]
  have hsq := (pow_le_pow_left₀ h1_nn hop 2).trans
    (T.norm_sq_freqLimitingOp_comp_timeLimitingOp_le hS hF hS_top hF_top)
  have hreal : T.cK⁻¹ ^ 2 * (1 - Real.sqrt (ε₁ ^ 2 + ε₂ ^ 2)) ^ 2 ≤
      T.hcm.measure.real S * T.hcm.measure.real F :=
    (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp [T.hcK.ne'])
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  rw [Measure.real, Measure.real, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hS_top, ENNReal.ofReal_toReal hF_top]

/-- Theorem 3.1 (Eq. `(3.1)`, `main.tex:687-692`), real-measure form: Donoho–Stark uncertainty
inequality on $L^2(\varepsilon_1, \varepsilon_2, S, F)$ for finite-measure sets $S$ and $F$. -/
theorem donoho_stark_measureReal_mul_ge {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hε : ε₁ ^ 2 + ε₂ ^ 2 < 1) {S F : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_fin : T.hcm.measure S ≠ ∞) (hF_fin : T.hcm.measure F ≠ ∞)
    {f : Lp ℂ 2 T.hcm.measure} (hf : f ∈ T.L2LocalizedSet ε₁ ε₂ S F hS hF) :
    T.cK⁻¹ ^ 2 * (1 - Real.sqrt (ε₁ ^ 2 + ε₂ ^ 2)) ^ 2 ≤
      T.hcm.measure.real S * T.hcm.measure.real F := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hS_fin hF_fin)
    (T.donoho_stark_measure_mul_ge hε₁ hε₂ hε hS hF hf)
  rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
    at h

end FourierLikeTransform

end DonohoStark

/-! ### 3. Weighted $L^2$ Dispersion Scaling, Positivity, and Local Faris-Type Bounds -/

section LocalUncertainty

/-- For any nonzero $f \in L^2(\Omega, \mu)$ and $s \in \mathbb{R}$, the weighted $L^2$ dispersion
$\||x|^s f\|_{2,\mu}$ is strictly positive. -/
theorem weightedL2ENorm_pos_of_ne_zero {d : ℕ} (hcm : HomogeneousConeMeasure d) (s : ℝ)
    {f : Lp ℂ 2 hcm.measure} (hf : f ≠ 0) : 0 < weightedL2ENorm hcm.measure s f := by
  rw [pos_iff_ne_zero, weightedL2ENorm_def, ne_eq, eLpNorm_eq_zero_iff two_ne_zero]
  intro hae; refine hf (Lp.ext ?_)
  filter_upwards [hae, ae_ne_zero hcm, Lp.coeFn_zero ℂ 2 hcm.measure] with x hx hx0 hz
  rw [hz, Pi.zero_apply]
  exact (smul_eq_zero.mp hx).resolve_left (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) s).ne'

private lemma weightedL2ENorm_sq_eq_lintegral {d : ℕ} (hcm : HomogeneousConeMeasure d) (s : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : AEStronglyMeasurable f hcm.measure) :
    weightedL2ENorm hcm.measure s f ^ (2 : ℝ) =
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * s)) * ‖f x‖ₑ ^ (2 : ℝ) ∂hcm.measure := by
  rw [weightedL2ENorm_def]
  have hm : AEStronglyMeasurable (fun x ↦ (‖x‖ ^ s : ℝ) • f x) hcm.measure := by
    change AEStronglyMeasurable (fun x ↦ ((‖x‖ ^ s : ℝ) : ℂ) * f x) hcm.measure
    exact (Complex.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.pow_const s)).aestronglyMeasurable.mul hf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := (2 : ℝ≥0∞)) two_ne_zero ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat, one_div]; rw [ENNReal.rpow_inv_rpow two_ne_zero]
  refine lintegral_congr_ae ((ae_ne_zero hcm).mono fun x hx0 ↦ ?_)
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0; dsimp only
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ofReal_norm,
    Real.norm_of_nonneg (Real.rpow_nonneg hxp.le s),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hxp s), ← Real.rpow_mul hxp.le, mul_comm s 2]

/-- Eq. `(3.4)` (`main.tex:710-713`): multiplicative $L^2$ interpolation bound
$\||x|^{a - a\varepsilon} f\|_{2,\mu} \le
\|f\|_{2,\mu}^{\varepsilon}\,\||x|^a f\|_{2,\mu}^{1 - \varepsilon}$ for $\varepsilon \in (0, 1)$. -/
theorem weightedL2ENorm_sub_mul_le {d : ℕ} (hcm : HomogeneousConeMeasure d) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (f : Lp ℂ 2 hcm.measure) :
    weightedL2ENorm hcm.measure (hcm.a - hcm.a * ε) f ≤
      ‖f‖ₑ ^ ε * weightedL2ENorm hcm.measure hcm.a f ^ (1 - ε) := by
  have hpq : (ε⁻¹).HolderConjugate ((1 - ε)⁻¹) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ hε₀).mpr hε₁, by simp⟩
  let u : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ‖f x‖ₑ ^ (2 * ε)
  let v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (‖x‖ ^ (2 * hcm.a * (1 - ε))) * ‖f x‖ₑ ^ (2 * (1 - ε))
  have hu : AEMeasurable u hcm.measure := (Lp.aestronglyMeasurable f).eNorm.pow_const _
  have hv : AEMeasurable v hcm.measure :=
    (ENNReal.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.pow_const _)).aemeasurable.mul
      ((Lp.aestronglyMeasurable f).eNorm.pow_const _)
  have hsq : weightedL2ENorm hcm.measure (hcm.a - hcm.a * ε) f ^ (2 : ℝ) ≤
      (‖f‖ₑ ^ ε * weightedL2ENorm hcm.measure hcm.a f ^ (1 - ε)) ^ (2 : ℝ) := by
    rw [weightedL2ENorm_sq_eq_lintegral hcm _ (Lp.aestronglyMeasurable f),
      show (∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 * (hcm.a - hcm.a * ε))) * ‖f x‖ₑ ^ (2 : ℝ)
        ∂hcm.measure) = ∫⁻ x, (u * v) x ∂hcm.measure from lintegral_congr fun x ↦ by
          dsimp only [Pi.mul_apply, u, v]
          rw [mul_left_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by linarith),
            show 2 * ε + 2 * (1 - ε) = (2 : ℝ) by ring,
            show 2 * (hcm.a - hcm.a * ε) = 2 * hcm.a * (1 - ε) by ring, mul_comm]]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq hcm.measure hpq hu hv).trans_eq ?_
    have hu_int : ∫⁻ x, u x ^ ε⁻¹ ∂hcm.measure = ‖f‖ₑ ^ (2 : ℝ) := by
      rw [enorm_Lp_sq_eq_lintegral]
      exact lintegral_congr fun x ↦ by
        rw [← ENNReal.rpow_mul, mul_assoc, mul_inv_cancel₀ hε₀.ne', mul_one]
    have hv_int : ∫⁻ x, v x ^ (1 - ε)⁻¹ ∂hcm.measure =
        weightedL2ENorm hcm.measure hcm.a f ^ (2 : ℝ) := by
      rw [weightedL2ENorm_sq_eq_lintegral hcm hcm.a (Lp.aestronglyMeasurable f)]
      refine lintegral_congr_ae ((ae_ne_zero hcm).mono fun x hx0 ↦ ?_)
      have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0; have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
      dsimp only [v]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr h1e.le), ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hxp _), ← Real.rpow_mul hxp.le,
        mul_assoc (2 * hcm.a), mul_inv_cancel₀ h1e.ne', mul_one, mul_assoc (2 : ℝ),
        mul_inv_cancel₀ h1e.ne', mul_one]
    rw [hu_int, hv_int, one_div, inv_inv, one_div, inv_inv,
      ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm 2 ε, mul_comm 2 (1 - ε)]
  simpa only [ENNReal.rpow_rpow_inv two_ne_zero] using
    ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 2⁻¹)

namespace FourierLikeTransform

variable {d : ℕ} (T : FourierLikeTransform d)

/-- Dilation scaling of weighted $L^2$ dispersion:
$\||x|^s (D_t f)\|_{2,\mu} = t^s \||x|^s f\|_{2,\mu}$ for $t > 0$. -/
theorem weightedL2ENorm_dilationOp {t : ℝ} (ht : 0 < t) (s : ℝ) (f : Lp ℂ 2 T.hcm.measure) :
    weightedL2ENorm T.hcm.measure s (T.dilationOp ht f) =
      ENNReal.ofReal (t ^ s) * weightedL2ENorm T.hcm.measure s f := by
  have hsq : weightedL2ENorm T.hcm.measure s (T.dilationOp ht f) ^ (2 : ℝ) =
      (ENNReal.ofReal (t ^ s) * weightedL2ENorm T.hcm.measure s f) ^ (2 : ℝ) := by
    rw [weightedL2ENorm_sq_eq_lintegral T.hcm s (Lp.aestronglyMeasurable _),
      ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      weightedL2ENorm_sq_eq_lintegral T.hcm s (Lp.aestronglyMeasurable f)]
    have hgm : AEMeasurable (fun y ↦ ENNReal.ofReal (‖t • y‖ ^ (2 * s)) * ‖f y‖ₑ ^ (2 : ℝ))
        (Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x) T.hcm.measure) := by
      rw [T.hcm.map_smul_eq (inv_pos.mpr ht)]
      exact ((ENNReal.continuous_ofReal.measurable.comp
        ((measurable_id.const_smul t).norm.pow_const _)).aemeasurable.mul
        ((Lp.aestronglyMeasurable f).eNorm.pow_const _)).smul_measure _
    have hpt : ∀ᵐ x ∂T.hcm.measure,
        ENNReal.ofReal (‖x‖ ^ (2 * s)) *
          ‖(T.dilationOp ht f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (t ^ (-(2 * T.hcm.a))) *
          (ENNReal.ofReal (‖t • (t⁻¹ • x)‖ ^ (2 * s)) * ‖f (t⁻¹ • x)‖ₑ ^ (2 : ℝ)) := by
      filter_upwards [T.coeFn_dilationOp ht f] with x hx
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, hx, eNorm_mul,
        ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le,
        show -T.hcm.a * 2 = -(2 * T.hcm.a) by ring, mul_left_comm]
    have hmap := lintegral_map' hgm (measurable_id.const_smul t⁻¹).aemeasurable
    rw [T.hcm.map_smul_eq (inv_pos.mpr ht), lintegral_smul_measure, smul_eq_mul,
      Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv] at hmap
    rw [lintegral_congr_ae hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hmap]
    have hsmul : ∫⁻ y, ENNReal.ofReal (‖t • y‖ ^ (2 * s)) * ‖f y‖ₑ ^ (2 : ℝ) ∂T.hcm.measure =
        ENNReal.ofReal (t ^ (2 * s)) *
          ∫⁻ y, ENNReal.ofReal (‖y‖ ^ (2 * s)) * ‖f y‖ₑ ^ (2 : ℝ) ∂T.hcm.measure := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr_ae ((ae_ne_zero T.hcm).mono fun y _ ↦ by
        dsimp only; rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg y),
          ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), mul_assoc])
    rw [hsmul, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht s), ← Real.rpow_mul ht.le, mul_comm s 2]
  simpa only [ENNReal.rpow_rpow_inv two_ne_zero] using congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)⁻¹) hsq

private lemma norm_freqLimitingOp_le_integral {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : MeasurableSet F) (hF_fin : T.hcm.measure F ≠ ∞) {g : Lp ℂ 2 T.hcm.measure}
    (hg : Integrable (g : EuclideanSpace ℝ (Fin d) → ℂ) T.hcm.measure) :
    ‖T.freqLimitingOp F hF g‖ ≤
      T.cK * Real.sqrt (T.hcm.measure.real F) * ∫ x, ‖g x‖ ∂T.hcm.measure := by
  set K := T.cK * ∫ x, ‖g x‖ ∂T.hcm.measure
  have hK : 0 ≤ K := mul_nonneg T.hcK.le (integral_nonneg fun _ ↦ norm_nonneg _)
  have hsq : ENNReal.ofReal (‖T.freqLimitingOp F hF g‖ ^ 2) ≤
      ENNReal.ofReal ((T.cK * Real.sqrt (T.hcm.measure.real F) *
        ∫ x, ‖g x‖ ∂T.hcm.measure) ^ 2) := by
    rw [T.norm_freqLimitingOp_apply, ← Real.rpow_two, ← lp_enorm_rpow_ofReal _ zero_le_two,
      enorm_Lp_sq_eq_lintegral]
    have hae : ∀ᵐ ξ ∂T.hcm.measure,
        ‖(timeLimitingOp T.hcm.measure F hF (T.transform g) :
          EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ₑ ^ (2 : ℝ) ≤
          F.indicator (fun _ ↦ ENNReal.ofReal (K ^ 2)) ξ := by
      filter_upwards [coeFn_timeLimitingOp T.hcm.measure F hF (T.transform g),
        T.transform_eq_integral g hg, T.hcm.ae_mem_cone] with ξ h1 h2 hξ_cone
      rw [h1]; by_cases hξ : ξ ∈ F
      · simp only [Set.indicator_of_mem hξ, ← ofReal_sq_eq hK]
        exact ENNReal.rpow_le_rpow (by
          rw [h2, ← T.integralOp_def, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (T.norm_integralOp_le hg ξ hξ_cone)) zero_le_two
      · simp [hξ]
    refine (lintegral_mono_ae hae).trans_eq ?_
    rw [lintegral_indicator hF, setLIntegral_const, ← ENNReal.ofReal_toReal hF_fin,
      ← ENNReal.ofReal_mul (sq_nonneg K), ← Measure.real]
    congr 1; dsimp only [K]; rw [mul_right_comm T.cK, mul_pow, mul_pow,
      Real.sq_sqrt measureReal_nonneg]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg T.hcK.le (Real.sqrt_nonneg _))
    (integral_nonneg fun _ ↦ norm_nonneg _))).mp
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hsq)

private lemma setLIntegral_enorm_mul_rpow_le {r s : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hInt : ∫⁻ x in S, ENNReal.ofReal (‖x‖ ^ (-(2 * s))) ∂T.hcm.measure = ENNReal.ofReal r)
    (hr : 0 ≤ r) (f : Lp ℂ 2 T.hcm.measure) :
    ∫⁻ x in S, ‖f x‖ₑ ∂T.hcm.measure ≤
      ENNReal.ofReal (Real.sqrt r) * weightedL2ENorm T.hcm.measure s f := by
  let u : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖x‖ ^ (-s))
  let v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖x‖ ^ s) * ‖f x‖ₑ
  have hu : AEMeasurable u (T.hcm.measure.restrict S) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.pow_const _)).aemeasurable
  have hv : AEMeasurable v (T.hcm.measure.restrict S) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.pow_const _)).aemeasurable.mul
      (Lp.aestronglyMeasurable f).eNorm.restrict
  have h0 : ∀ᵐ x ∂T.hcm.measure.restrict S, x ≠ 0 := ae_restrict_of_ae (ae_ne_zero T.hcm)
  rw [show (∫⁻ x in S, ‖f x‖ₑ ∂T.hcm.measure) = ∫⁻ x in S, (u * v) x ∂T.hcm.measure from
    lintegral_congr_ae (h0.mono fun x hx0 ↦ by
      have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0; dsimp only [Pi.mul_apply, u, v]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hxp.le _), ← Real.rpow_add hxp,
        neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul])]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hu hv).trans ?_
  have hu2 : ∫⁻ x in S, u x ^ (2 : ℝ) ∂T.hcm.measure = ENNReal.ofReal r := by
    rw [← hInt]; refine lintegral_congr_ae (h0.mono fun x hx0 ↦ ?_)
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0; dsimp only [u]
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hxp _), ← Real.rpow_mul hxp.le,
      show -s * 2 = -(2 * s) by ring]
  have hv2 : ∫⁻ x in S, v x ^ (2 : ℝ) ∂T.hcm.measure ≤
      weightedL2ENorm T.hcm.measure s f ^ (2 : ℝ) := by
    rw [weightedL2ENorm_sq_eq_lintegral T.hcm s (Lp.aestronglyMeasurable f)]
    refine (lintegral_congr_ae (h0.mono fun x hx0 ↦ ?_)).trans_le (setLIntegral_le_lintegral S _)
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0; dsimp only [v]
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hxp _), ← Real.rpow_mul hxp.le,
      mul_comm s 2]
  rw [hu2, ENNReal.ofReal_rpow_of_nonneg hr (by positivity), ← Real.sqrt_eq_rpow, one_div]
  exact mul_le_mul_right ((ENNReal.rpow_le_rpow hv2 (by positivity : (0 : ℝ) ≤ 2⁻¹)).trans_eq
    (ENNReal.rpow_rpow_inv two_ne_zero _)) _

theorem enorm_timeLimitingOp_compl_closedBall_sq_le {s r : ℝ} (hr : 0 < r) (hs : 0 < s)
    (f : Lp ℂ 2 T.hcm.measure) :
    ‖timeLimitingOp T.hcm.measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ
      measurableSet_closedBall.compl f‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (r ^ (-s * 2)) * weightedL2ENorm T.hcm.measure s f ^ (2 : ℝ) := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r
  rw [enorm_Lp_sq_eq_lintegral, weightedL2ENorm_sq_eq_lintegral T.hcm s (Lp.aestronglyMeasurable f),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((coeFn_timeLimitingOp T.hcm.measure Bᶜ
    measurableSet_closedBall.compl f).mono fun x hx ↦ ?_)
  rw [hx]; by_cases hxB : x ∈ Bᶜ
  · simp only [Set.indicator_of_mem hxB]
    have hxr : r < ‖x‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hxB
    have h1_le : (1 : ℝ) ≤ r ^ (-s * 2) * ‖x‖ ^ (2 * s) :=
      (by rw [← Real.rpow_add hr, show -s * 2 + 2 * s = 0 by ring, Real.rpow_zero] :
        (1 : ℝ) = r ^ (-s * 2) * r ^ (2 * s)).le.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hxr.le (by positivity)) (by positivity))
    calc ‖f x‖ₑ ^ (2 : ℝ) = 1 * ‖f x‖ₑ ^ (2 : ℝ) := (one_mul _).symm
      _ ≤ ENNReal.ofReal (r ^ (-s * 2) * ‖x‖ ^ (2 * s)) * ‖f x‖ₑ ^ (2 : ℝ) :=
          mul_le_mul_left (ENNReal.one_le_ofReal.mpr h1_le) _
      _ = ENNReal.ofReal (r ^ (-s * 2)) *
            (ENNReal.ofReal (‖x‖ ^ (2 * s)) * ‖f x‖ₑ ^ (2 : ℝ)) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), mul_assoc]
  · simp [hxB]

/-- Theorem 3.2(1) (Eq. `(3.2)`, `main.tex:694-702`), subcritical ($0 < s < a$):
$\|F_F f\|_{2,\mu}^2 \le C\,\mu(F)^{s/a}\,\||x|^s f\|_{2,\mu}^2$. -/
theorem enorm_freqLimitingOp_sq_le_of_lt {s : ℝ} (hs₀ : 0 < s) (hs : s < T.hcm.a) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure) (F : Set (EuclideanSpace ℝ (Fin d)))
      (hF : MeasurableSet F), 0 < T.hcm.measure F → T.hcm.measure F < ∞ →
      ‖T.freqLimitingOp F hF f‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal C * T.hcm.measure F ^ (s / T.hcm.a) *
          weightedL2ENorm T.hcm.measure s f ^ (2 : ℝ) := by
  have ha := T.hcm.ha; have hcK := T.hcK; have hCQ := T.hcm.radialConst_pos
  have has_pos : 0 < T.hcm.a - s := sub_pos.mpr hs
  set c₀ := Real.sqrt (T.hcm.radialConst / (2 * (T.hcm.a - s)))
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  have hC_pos : 0 < (T.cK * c₀ + 1) ^ 2 := by positivity
  refine ⟨(T.cK * c₀ + 1) ^ 2, hC_pos, fun f F hF hF₀ hF_lt ↦ ?_⟩
  by_cases hf0 : f = 0; · simp [hf0]
  have hF_fin : T.hcm.measure F ≠ ∞ := hF_lt.ne
  have hm : 0 < T.hcm.measure.real F := ENNReal.toReal_pos hF₀.ne' hF_fin
  by_cases hW_top : weightedL2ENorm T.hcm.measure s f = ∞
  · rw [hW_top, ENNReal.top_rpow_of_pos zero_lt_two,
      ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hC_pos).ne'
        (rpow_pos_of_pos hF₀ (by positivity)).ne')]
    exact le_top
  set W := (weightedL2ENorm T.hcm.measure s f).toReal
  have hW : 0 < W := ENNReal.toReal_pos (weightedL2ENorm_pos_of_ne_zero T.hcm s hf0).ne' hW_top
  let r : ℝ := T.hcm.measure.real F ^ (-(2 * T.hcm.a)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hm _
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r
  let f₁ := timeLimitingOp T.hcm.measure B measurableSet_closedBall f
  let f₂ := timeLimitingOp T.hcm.measure Bᶜ measurableSet_closedBall.compl f
  have hf_sum : f = f₁ + f₂ := by
    simpa [f₁, f₂] using (congrArg (fun L : Lp ℂ 2 T.hcm.measure →L[ℂ] Lp ℂ 2 T.hcm.measure ↦ L f)
      (timeLimitingOp_add_compl T.hcm.measure B measurableSet_closedBall)).symm
  have hf1_int := T.integrable_timeLimitingOp measurableSet_closedBall
    (T.hcm.measure_closedBall_zero_ne_top hr) f
  have h1_L1 : ∫ x, ‖f₁ x‖ ∂T.hcm.measure ≤ c₀ * r ^ (T.hcm.a - s) * W := by
    have hcs := T.setLIntegral_enorm_mul_rpow_le (T.hcm.setLIntegral_norm_rpow_closedBall hr hs)
      (by positivity) f
    rw [sqrt_mul_rpow_two (by positivity) hr, ← ENNReal.ofReal_toReal hW_top,
      ← ENNReal.ofReal_mul (by positivity)] at hcs
    have hl : ENNReal.ofReal (∫ x, ‖f₁ x‖ ∂T.hcm.measure) = ∫⁻ x in B, ‖f x‖ₑ ∂T.hcm.measure := by
      rw [ofReal_integral_norm_eq_lintegral_eNorm hf1_int,
        ← lintegral_indicator measurableSet_closedBall]
      refine lintegral_congr_ae ((coeFn_timeLimitingOp T.hcm.measure B measurableSet_closedBall
        f).mono fun x hx ↦ ?_)
      dsimp only [f₁] at hx ⊢; rw [hx]; by_cases hxB : x ∈ B <;> simp [B, hxB]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hl ▸ hcs)
  have h1 : ‖T.freqLimitingOp F hF f₁‖ ≤
      T.cK * c₀ * T.hcm.measure.real F ^ (s / (2 * T.hcm.a)) * W := by
    refine (T.norm_freqLimitingOp_le_integral hF hF_fin hf1_int).trans
      ((mul_le_mul_of_nonneg_left h1_L1 (by positivity)).trans_eq ?_)
    have hr_eq : Real.sqrt (T.hcm.measure.real F) * r ^ (T.hcm.a - s) =
        T.hcm.measure.real F ^ (s / (2 * T.hcm.a)) := by
      dsimp only [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm.le, ← Real.rpow_add hm]
      congr 1; field_simp [ha.ne']; ring
    linear_combination T.cK * c₀ * W * hr_eq
  have h2 : ‖T.freqLimitingOp F hF f₂‖ ≤ T.hcm.measure.real F ^ (s / (2 * T.hcm.a)) * W := by
    have hle_f2 : ‖T.freqLimitingOp F hF f₂‖ ≤ ‖f₂‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right (T.norm_freqLimitingOp_le F hF) (norm_nonneg _)).trans_eq
          (one_mul _))
    have hf2_sq := T.enorm_timeLimitingOp_compl_closedBall_sq_le hr hs₀ f
    rw [lp_enorm_rpow_ofReal _ zero_le_two, Real.rpow_two, enorm_rpow_ofReal hW_top zero_le_two,
      Real.rpow_two, ← ENNReal.ofReal_mul (by positivity)] at hf2_sq
    have hr_eq : r ^ (-s) = T.hcm.measure.real F ^ (s / (2 * T.hcm.a)) := by
      dsimp only [r]; rw [← Real.rpow_mul hm.le]; congr 1; field_simp [ha.ne']
    have hsq2 : ‖f₂‖ ^ 2 ≤ (r ^ (-s) * W) ^ 2 :=
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hf2_sq).trans_eq
        (by rw [mul_pow, ← Real.rpow_two (r ^ (-s)), ← Real.rpow_mul hr.le])
    exact hle_f2.trans (((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq2).trans_eq
      (by rw [hr_eq]))
  have hnorm_le : ‖T.freqLimitingOp F hF f‖ ≤
      (T.cK * c₀ + 1) * T.hcm.measure.real F ^ (s / (2 * T.hcm.a)) * W := by
    calc ‖T.freqLimitingOp F hF f‖ ≤ ‖T.freqLimitingOp F hF f₁‖ + ‖T.freqLimitingOp F hF f₂‖ := by
          conv_lhs => rw [hf_sum, map_add]
          exact norm_add_le _ _
      _ ≤ _ := (add_le_add h1 h2).trans_eq (by ring)
  have hsq_real : ‖T.freqLimitingOp F hF f‖ ^ 2 ≤
      (T.cK * c₀ + 1) ^ 2 * T.hcm.measure.real F ^ (s / T.hcm.a) * W ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.rpow_two (T.hcm.measure.real F ^ _), ← Real.rpow_mul hm.le,
      show s / (2 * T.hcm.a) * 2 = s / T.hcm.a by field_simp [ha.ne']]
  rw [lp_enorm_rpow_ofReal _ zero_le_two, Real.rpow_two,
    enorm_rpow_ofReal hF_fin (by positivity), ← Measure.real,
    enorm_rpow_ofReal hW_top zero_le_two, Real.rpow_two,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hsq_real

/-- Theorem 3.2(2) (Eq. `(3.3)`, `main.tex:703-706`), supercritical ($s > a$):
$\|F_F f\|_{2,\mu}^2 \le C\,\mu(F)\,\|f\|_{2,\mu}^{2 - 2a/s}\,\||x|^s f\|_{2,\mu}^{2a/s}$. -/
theorem enorm_freqLimitingOp_sq_le_of_gt {s : ℝ} (hs : T.hcm.a < s) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure) (F : Set (EuclideanSpace ℝ (Fin d)))
      (hF : MeasurableSet F), 0 < T.hcm.measure F → T.hcm.measure F < ∞ →
      ‖T.freqLimitingOp F hF f‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal C * T.hcm.measure F * ‖f‖ₑ ^ (2 - 2 * T.hcm.a / s) *
          weightedL2ENorm T.hcm.measure s f ^ (2 * T.hcm.a / s) := by
  have ha := T.hcm.ha; have hcK := T.hcK; have hs₀ : 0 < s := ha.trans hs
  have hCQ := T.hcm.radialConst_pos; have hsa_pos : 0 < s - T.hcm.a := sub_pos.mpr hs
  have hexp1 : 0 < 2 - 2 * T.hcm.a / s := by
    have : 2 * T.hcm.a / s < 2 := (div_lt_iff₀ hs₀).mpr (by linarith); linarith
  set k₁ := Real.sqrt (T.hcm.radialConst / (2 * T.hcm.a))
  set k₂ := Real.sqrt (T.hcm.radialConst / (2 * (s - T.hcm.a)))
  have hk₁_pos : 0 < k₁ := Real.sqrt_pos.mpr (by positivity)
  have hk₂_pos : 0 < k₂ := Real.sqrt_pos.mpr (by positivity)
  have hkpos : 0 < T.cK * (k₁ + k₂) := by positivity
  refine ⟨(T.cK * (k₁ + k₂)) ^ 2, sq_pos_of_pos hkpos, fun f F hF hF₀ hF_lt ↦ ?_⟩
  by_cases hf0 : f = 0; · simp [hf0]
  have hF_fin : T.hcm.measure F ≠ ∞ := hF_lt.ne
  have hm : 0 < T.hcm.measure.real F := ENNReal.toReal_pos hF₀.ne' hF_fin
  have hW_pos := weightedL2ENorm_pos_of_ne_zero T.hcm s hf0
  by_cases hW_top : weightedL2ENorm T.hcm.measure s f = ∞
  · rw [hW_top, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top
      (mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hkpos)).ne' hF₀.ne')
        (rpow_pos_of_pos (eNorm_pos.mpr hf0) hexp1).ne')]
    exact le_top
  set A := ‖f‖; set B := (weightedL2ENorm T.hcm.measure s f).toReal
  have hA : 0 < A := norm_pos_iff.mpr hf0; have hB : 0 < B := ENNReal.toReal_pos hW_pos.ne' hW_top
  obtain ⟨hr, hrA, hrB⟩ := balance_rpow ha hsa_pos hA hB
  set r := (B / A) ^ (T.hcm.a + (s - T.hcm.a))⁻¹
  have hsub_eq : (s - T.hcm.a) / (T.hcm.a + (s - T.hcm.a)) = 1 - T.hcm.a / s := by
    field_simp [hs₀.ne']; ring
  have hadd_eq : T.hcm.a + (s - T.hcm.a) = s := by ring
  rw [hsub_eq, hadd_eq] at hrA hrB
  let Br := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r
  have hint_Br : ∫⁻ x in Br, ‖f x‖ₑ ∂T.hcm.measure ≤ ENNReal.ofReal (k₁ * r ^ T.hcm.a * A) := by
    have h0 := T.setLIntegral_enorm_mul_rpow_le (s := 0)
      (by simpa using T.hcm.setLIntegral_norm_rpow_closedBall hr ha) (by positivity) f
    have hw0 : weightedL2ENorm T.hcm.measure 0 f = ENNReal.ofReal A := by
      rw [weightedL2ENorm_def]
      have h1 : (fun x ↦ (‖x‖ ^ (0 : ℝ) : ℝ) • (f : EuclideanSpace ℝ (Fin d) → ℂ) x) = f := by
        ext x; simp
      rw [h1, ← Lp.eNorm_def, ofReal_norm]
    rwa [sqrt_mul_rpow_two (by positivity) hr, hw0, ← ENNReal.ofReal_mul (by positivity)] at h0
  have hint_Brc : ∫⁻ x in Brᶜ, ‖f x‖ₑ ∂T.hcm.measure ≤
      ENNReal.ofReal (k₂ * r ^ (-(s - T.hcm.a)) * B) := by
    have h1 := T.setLIntegral_enorm_mul_rpow_le
      (T.hcm.setLIntegral_norm_rpow_compl_closedBall hr hs) (by positivity) f
    rwa [show -(2 * (s - T.hcm.a)) = 2 * -(s - T.hcm.a) by ring,
      sqrt_mul_rpow_two (by positivity) hr, ← ENNReal.ofReal_toReal hW_top,
      ← ENNReal.ofReal_mul (by positivity)] at h1
  have hL1 : ∫⁻ x, ‖f x‖ₑ ∂T.hcm.measure ≤
      ENNReal.ofReal ((k₁ + k₂) * A ^ (1 - T.hcm.a / s) * B ^ (T.hcm.a / s)) := by
    rw [← lintegral_add_compl _ measurableSet_closedBall]
    exact (add_le_add hint_Br hint_Brc).trans_eq (by
      rw [mul_assoc k₁, hrA, mul_assoc k₂, hrB, ← ENNReal.ofReal_add (by positivity)
        (by positivity)]; congr 1; ring)
  have hf_int : Integrable (f : EuclideanSpace ℝ (Fin d) → ℂ) T.hcm.measure :=
    ⟨Lp.aestronglyMeasurable f, hL1.trans_lt ENNReal.ofReal_lt_top⟩
  have hL1_real : ∫ x, ‖f x‖ ∂T.hcm.measure ≤
      (k₁ + k₂) * A ^ (1 - T.hcm.a / s) * B ^ (T.hcm.a / s) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      (ofReal_integral_norm_eq_lintegral_eNorm hf_int ▸ hL1)
  have hsq_real : ‖T.freqLimitingOp F hF f‖ ^ 2 ≤
      (T.cK * (k₁ + k₂)) ^ 2 * T.hcm.measure.real F * A ^ (2 - 2 * T.hcm.a / s) *
        B ^ (2 * T.hcm.a / s) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ((T.norm_freqLimitingOp_le_integral hF hF_fin
      hf_int).trans (mul_le_mul_of_nonneg_left hL1_real (by positivity))) 2).trans_eq ?_
    have hA2 : (A ^ (1 - T.hcm.a / s)) ^ 2 = A ^ (2 - 2 * T.hcm.a / s) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hA.le]; congr 1; ring
    have hB2 : (B ^ (T.hcm.a / s)) ^ 2 = B ^ (2 * T.hcm.a / s) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hB.le]; congr 1; ring
    calc (T.cK * Real.sqrt (T.hcm.measure.real F) *
            ((k₁ + k₂) * A ^ (1 - T.hcm.a / s) * B ^ (T.hcm.a / s))) ^ 2
        = (T.cK * (k₁ + k₂)) ^ 2 * Real.sqrt (T.hcm.measure.real F) ^ 2 *
            (A ^ (1 - T.hcm.a / s)) ^ 2 * (B ^ (T.hcm.a / s)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hm.le, hA2, hB2]
  rw [lp_enorm_rpow_ofReal _ zero_le_two, Real.rpow_two, ← ENNReal.ofReal_toReal hF_fin,
    ← Measure.real, lp_enorm_rpow_ofReal f hexp1.le, enorm_rpow_ofReal hW_top (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hsq_real

/-- Theorem 3.2(3) (Eq. `(3.5)`, `main.tex:711-718`), critical ($s = a$): for
$\varepsilon \in (0, 1)$, $\|F_F f\|_{2,\mu}^2 \le C\,\mu(F)^{1 - \varepsilon}\,
\|f\|_{2,\mu}^{2\varepsilon}\,\||x|^a f\|_{2,\mu}^{2 - 2\varepsilon}$. -/
theorem enorm_freqLimitingOp_sq_le_critical {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure) (F : Set (EuclideanSpace ℝ (Fin d)))
      (hF : MeasurableSet F), 0 < T.hcm.measure F → T.hcm.measure F < ∞ →
      ‖T.freqLimitingOp F hF f‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal C * T.hcm.measure F ^ (1 - ε) * ‖f‖ₑ ^ (2 * ε) *
          weightedL2ENorm T.hcm.measure T.hcm.a f ^ (2 - 2 * ε) := by
  have ha := T.hcm.ha
  obtain ⟨C, hC, hsub⟩ := T.enorm_freqLimitingOp_sq_le_of_lt (s := T.hcm.a - T.hcm.a * ε)
    (by nlinarith) (by nlinarith)
  refine ⟨C, hC, fun f F hF hF₀ hF_lt ↦ ?_⟩
  have hdiv : (T.hcm.a - T.hcm.a * ε) / T.hcm.a = 1 - ε := by field_simp [ha.ne']
  have hinterp := ENNReal.rpow_le_rpow (weightedL2ENorm_sub_mul_le T.hcm hε₀ hε₁ f) zero_le_two
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_comm ε 2, show (1 - ε) * 2 = 2 - 2 * ε by ring] at hinterp
  exact ((show ‖T.freqLimitingOp F hF f‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal C * T.hcm.measure F ^ (1 - ε) *
        weightedL2ENorm T.hcm.measure (T.hcm.a - T.hcm.a * ε) f ^ (2 : ℝ) by
      simpa only [hdiv] using hsub f F hF hF₀ hF_lt).trans
    (mul_le_mul_right hinterp _)).trans_eq (by rw [← mul_assoc])

end FourierLikeTransform

end LocalUncertainty


end Papers.arxiv_1711_05418
