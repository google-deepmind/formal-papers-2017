module

public import Papers.arxiv_1711_05418.Defs

/-!
# Uncertainty Principles on $L^1(\Omega, \mu) \cap L^2(\Omega, \mu)$

Donoho–Stark, Carlson, Nash, local, support, and Heisenberg-type uncertainty inequalities on
$L^1(\Omega, \mu) \cap L^2(\Omega, \mu)$ and $L^1 \cap L^2(\varepsilon_1, \varepsilon_2, S, F)$
for Fourier-like integral transforms on $(\Omega, \mu)$, proved under standard Lean axioms.

## Main declarations

* `HomogeneousConeMeasure.weightedL1ENorm_pos`, `HomogeneousConeMeasure.weightedL2ENorm_pos`,
  `FourierLikeTransform.weightedL2ENorm_transform_pos`.
* `FourierLikeTransform.le_measure_left_of_mem_L1L2LocalizedSet`,
  `le_measure_right_of_mem_L1L2LocalizedSet`, `le_measure_mul_of_mem_L1L2LocalizedSet`,
  `le_measureReal_left_of_mem_L1L2LocalizedSet`, `le_measureReal_right_of_mem_L1L2LocalizedSet`,
  `le_measureReal_mul_of_mem_L1L2LocalizedSet`.
* `FourierLikeTransform.exists_carlson_inequality`, `exists_nash_inequality`,
  `exists_le_weightedL1ENorm`, `exists_le_weightedL2ENorm_transform`,
  `exists_heisenberg_L1L2_rpow`, `exists_heisenberg_L1L2_add`.
* `FourierLikeTransform.exists_sq_enorm_freqLimitingOp_le`,
  `exists_sq_eLpNorm_one_indicator_le`,
  `exists_le_measure_mul_weightedL1ENorm_of_freqLimitingOp_eq`,
  `exists_le_measure_support_transform_mul_weightedL1ENorm`,
  `exists_le_measure_mul_weightedL2ENorm_of_timeLimitingOp_eq`,
  `exists_le_measure_support_mul_weightedL2ENorm`.
* `FourierLikeTransform.exists_le_measure_rpow_mul_weightedL2ENorm_of_isEpsTimelimited`,
  `exists_le_measure_rpow_mul_weightedL1ENorm_of_isEpsBandlimited`,
  `exists_heisenberg_L1L2LocalizedSet`, `exists_le_measure_of_isEpsTimelimited`,
  `exists_le_measure_of_isEpsBandlimited`, `exists_le_measure_mul_of_mem_L1L2LocalizedSet`.

## Source correspondence

Formalized from S. Ghobber, *Fourier-like multipliers and applications for integral operators*
(`arXiv:1711.05418v1`), Section 1 (Theorem 1.1(2) `main.tex:297-302`, Theorem B(2)
`main.tex:413-424`, Equations `(1.13)`–`(1.18)` `main.tex:381-420`) and Section 3.2 (Theorems
3.8–3.9, Corollaries 3.10 and 3.12, Remarks 3.11 and 3.13, `main.tex:869-1015`).
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace ComplexInnerProductSpace

namespace Papers.arxiv_1711_05418

/-! ### 1. Dispersion Positivity and Auxiliary Estimates -/

namespace HomogeneousConeMeasure
variable {d : ℕ} (hcm : HomogeneousConeMeasure d)

private lemma weightedENorm_pos_aux {p : ℝ≥0∞} (hp : p ≠ 0) (s : ℝ) {f : Lp ℂ 2 hcm.measure}
    (hf : f ≠ 0) : 0 < eLpNorm (fun x ↦ (‖x‖ ^ s : ℝ) • f x) p hcm.measure := by
  rw [pos_iff_ne_zero]; intro h0; rw [eLpNorm_eq_zero_iff hp] at h0
  have hz : ∀ᵐ x ∂hcm.measure, x ≠ (0 : EuclideanSpace ℝ (Fin d)) := by rw [ae_iff]; simp
  have hf0 : (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[hcm.measure] 0 := by
    filter_upwards [h0, hz] with x hx hx0
    exact (smul_eq_zero.mp hx).resolve_left (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) s).ne'
  exact hf (Lp.ext (hf0.trans (Lp.coeFn_zero ℂ 2 hcm.measure).symm))

/-- Strict positivity of $\||x|^s f\|_{1,\mu}$ for nonzero $f \in L^2(\Omega, \mu)$. -/
theorem weightedL1ENorm_pos (s : ℝ) {f : Lp ℂ 2 hcm.measure} (hf : f ≠ 0) :
    0 < weightedL1ENorm hcm.measure s f := by
  rw [weightedL1ENorm_def]; exact hcm.weightedENorm_pos_aux one_ne_zero s hf

/-- Strict positivity of $\||x|^\beta f\|_{2,\mu}$ for nonzero $f \in L^2(\Omega, \mu)$. -/
theorem weightedL2ENorm_pos (β : ℝ) {f : Lp ℂ 2 hcm.measure} (hf : f ≠ 0) :
    0 < weightedL2ENorm hcm.measure β f := by
  rw [weightedL2ENorm_def]; exact hcm.weightedENorm_pos_aux two_ne_zero β hf
end HomogeneousConeMeasure

private lemma ofReal_sq_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (x ^ 2) = ENNReal.ofReal x ^ (2 : ℝ) := by
  rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg hx zero_le_two]
private lemma ofReal_rpow_rpow {u r s : ℝ} (hu : 0 < u) :
    ENNReal.ofReal (u ^ r) ^ s = ENNReal.ofReal (u ^ (r * s)) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hu r), ← Real.rpow_mul hu.le]
private lemma mul_inv_ofReal_cancel {C : ℝ} (hC : 0 < C) :
    ENNReal.ofReal C * ENNReal.ofReal C⁻¹ = 1 := by
  rw [← ENNReal.ofReal_mul hC.le, mul_inv_cancel₀ hC.ne', ENNReal.ofReal_one]
private lemma mul_rpow_cancel_le {a b x : ℝ≥0∞} {p : ℝ} (hx0 : x ≠ 0) (hxt : x ≠ ∞) (hp : 0 ≤ p)
    (h : a * x ^ p ≤ b * x ^ p) : a ≤ b :=
  (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hx0) hxt).ne'
    (ENNReal.rpow_lt_top_of_nonneg hp hxt).ne).mp h
private lemma ofReal_div_le_of_mul_le {a b : ℝ} {m : ℝ≥0∞} (ha : 0 ≤ a) (hb : 0 < b)
    (h : ENNReal.ofReal a ≤ m * ENNReal.ofReal b) : ENNReal.ofReal (a / b) ≤ m := by
  rw [div_eq_mul_inv, ENNReal.ofReal_mul ha]
  exact (mul_le_mul_of_nonneg_right h zero_le).trans_eq
    (by rw [mul_assoc, mul_inv_ofReal_cancel hb, mul_one])
private lemma ofReal_integral_norm_eq_eLpNorm_one {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {g : E → ℂ} (hg : Integrable g μ) : ENNReal.ofReal (∫ x, ‖g x‖ ∂μ) = eLpNorm g 1 μ := by
  rw [ofReal_integral_norm_eq_lintegral_eNorm hg,
    eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
private lemma eLpNorm_one_pos_of_ne_zero {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : Lp ℂ 2 μ} (hf : f ≠ 0) : 0 < eLpNorm f 1 μ := by
  rw [pos_iff_ne_zero]; intro h0; rw [eLpNorm_eq_zero_iff one_ne_zero] at h0
  exact hf (Lp.ext (h0.trans (Lp.coeFn_zero ℂ 2 μ).symm))
private lemma sq_eLpNorm_two_eq_lintegral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {g : E → ℂ} (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by ring, ENNReal.rpow_one]
private lemma aestronglyMeasurable_norm_rpow_smul {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (s : ℝ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : AEStronglyMeasurable g μ) : AEStronglyMeasurable (fun x ↦ (‖x‖ ^ s : ℝ) • g x) μ :=
  (continuous_norm.measurable.pow_const s).aestronglyMeasurable.smul hg
private lemma le_add_of_sq_le_add_sq {x y z : ℝ≥0∞}
    (h : x ^ (2 : ℝ) ≤ y ^ (2 : ℝ) + z ^ (2 : ℝ)) : x ≤ y + z := by
  have hle : x ^ (2 : ℝ) ≤ (y + z) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, ENNReal.rpow_two, sq, sq (y + z), add_mul, mul_add, mul_add]
    rw [ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.rpow_two, sq, sq, sq] at h
    exact h.trans (add_le_add le_self_add le_add_self)
  have h2 := ENNReal.rpow_le_rpow hle (by positivity : (0 : ℝ) ≤ 1 / 2)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by ring,
    ENNReal.rpow_one, ENNReal.rpow_one] at h2
private lemma eLpNorm_one_indicator_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {S : Set E} (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    eLpNorm (S.indicator f) 1 μ ≤ μ S ^ (1 / 2 : ℝ) * ‖f‖ₑ := by
  have hind : eLpNorm (S.indicator f) 1 μ = ∫⁻ x, (S.indicator 1 x : ℝ≥0∞) * ‖f x‖ₑ ∂μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm ((Lp.aestronglyMeasurable f).indicator hS)]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]
  have hg₁ : ∫⁻ x, (S.indicator 1 x : ℝ≥0∞) ^ (2 : ℝ) ∂μ = μ S := by
    rw [← lintegral_indicator_one hS]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]
  have hg₂ : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ‖f‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)]; simp
  rw [hind, ← hg₁, ← hg₂]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (measurable_const.indicator hS).aemeasurable (Lp.aestronglyMeasurable f).eNorm
private lemma sq_eLpNorm_one_indicator_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {S : Set E} (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    eLpNorm (S.indicator f) 1 μ ^ (2 : ℝ) ≤ μ S * ‖f‖ₑ ^ (2 : ℝ) := by
  refine (ENNReal.rpow_le_rpow (eLpNorm_one_indicator_le μ hS f) zero_le_two).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by ring, ENNReal.rpow_one]
private lemma sq_timelimited_le {E : Type*} [MeasurableSpace E] {μ : Measure E} {ε : ℝ}
    (hε : ε < 1) {S : Set E} (hS : MeasurableSet S) {g : E → ℂ} (htl : IsEpsTimelimited μ ε S g) :
    ENNReal.ofReal ((1 - ε) ^ 2) * eLpNorm g 1 μ ^ (2 : ℝ) ≤
      eLpNorm (S.indicator g) 1 μ ^ (2 : ℝ) := by
  rcases (isEpsTimelimited_iff μ ε S g).mp htl with ⟨hg, _, hg_sc⟩
  have hsplit := integral_add_compl hS hg.norm
  have hS_eq : ENNReal.ofReal (∫ x in S, ‖g x‖ ∂μ) = eLpNorm (S.indicator g) 1 μ := by
    rw [← ofReal_integral_norm_eq_eLpNorm_one (hg.indicator hS), ← integral_indicator hS]
    congr 1; exact integral_congr_ae (.of_forall fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])
  rw [← ofReal_integral_norm_eq_eLpNorm_one hg, ← hS_eq, ofReal_sq_eq_rpow (by linarith),
    ← ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) zero_le_two
private lemma setLIntegral_compl_closedBall_rpow_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {r s p : ℝ} (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ, ‖g x‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (r ^ (-(p * s))) * ∫⁻ x, ‖(‖x‖ ^ s : ℝ) • g x‖ₑ ^ p ∂μ := by
  rw [← lintegral_const_mul'' _ ((aestronglyMeasurable_norm_rpow_smul s hg).eNorm.pow_const p)]
  refine (setLIntegral_mono' measurableSet_closedBall.compl fun x hx ↦ ?_).trans
    (setLIntegral_le_lintegral _ _)
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hle : 1 ≤ r ^ (-(p * s)) * (‖x‖ ^ s) ^ p := by
    rw [← Real.rpow_mul (by positivity), mul_comm s p, Real.rpow_neg hr.le,
      le_inv_mul_iff₀ (Real.rpow_pos_of_pos hr _), mul_one]
    exact Real.rpow_le_rpow hr.le hx.le (by positivity)
  calc ‖g x‖ₑ ^ p = ENNReal.ofReal 1 * ‖g x‖ₑ ^ p := by simp
    _ ≤ ENNReal.ofReal (r ^ (-(p * s)) * (‖x‖ ^ s) ^ p) * ‖g x‖ₑ ^ p :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) zero_le
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc, eNorm_smul,
        ENNReal.mul_rpow_of_nonneg _ _ hp.le, Real.eNorm_eq_ofReal (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
private lemma rpow_le_of_forall_pos_le_ennreal {a b c : ℝ} {A B X : ℝ≥0∞} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 ≤ c) (hX_top : X ≠ ∞) (hA_top : A ≠ ∞) (hA0 : X ≠ 0 → A ≠ 0)
    (hB0 : X ≠ 0 → B ≠ 0)
    (h : ∀ r > 0, X ≤ ENNReal.ofReal (c * r ^ a) * A + ENNReal.ofReal (r ^ (-b)) * B) :
    X ^ (1 + b / a) ≤ ENNReal.ofReal ((c + 1) ^ (1 + b / a)) * A ^ (b / a) * B := by
  rcases eq_or_ne X 0 with rfl | hX0
  · rw [ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
  rcases eq_or_ne B ∞ with rfl | hB_top
  · rw [ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (hA0 hX0)) hA_top).ne')]; exact le_top
  let aR := A.toReal; let bR := B.toReal
  have haR : 0 < aR := ENNReal.toReal_pos (hA0 hX0) hA_top
  have hbR : 0 < bR := ENNReal.toReal_pos (hB0 hX0) hB_top
  let r := (bR / aR) ^ (1 / (a + b)); have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hbR haR) _
  have hr_pow : r ^ (a + b) = bR / aR := by
    rw [← Real.rpow_mul (div_nonneg hbR.le haR.le),
      one_div_mul_cancel (by linarith), Real.rpow_one]
  have hxr : X.toReal ≤ (c + 1) * (r ^ a * aR) := by
    have h1 := h r hr
    rw [← ENNReal.ofReal_toReal hA_top, ← ENNReal.ofReal_toReal hB_top, ← ENNReal.ofReal_mul
      (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans_eq ?_
    change c * r ^ a * aR + r ^ (-b) * bR = _
    rw [show bR = r ^ (a + b) * aR by rw [hr_pow, div_mul_cancel₀ _ haR.ne'], ← mul_assoc (r ^ _),
      ← Real.rpow_add hr, show -b + (a + b) = a by ring]; ring
  have hreal : X.toReal ^ (1 + b / a) ≤ (c + 1) ^ (1 + b / a) * aR ^ (b / a) * bR := by
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hxr (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by linarith) (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hr.le _) haR.le, ← Real.rpow_mul hr.le,
      show a * (1 + b / a) = a + b by field_simp, hr_pow, Real.rpow_add haR, Real.rpow_one]
    field_simp
  rw [← ENNReal.ofReal_toReal hX_top,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg haR.le (by positivity),
    ENNReal.ofReal_toReal hA_top, ENNReal.ofReal_toReal hB_top]
private lemma div_rpow_mul_le_of_rpow_le {x y w : ℝ≥0∞} {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hx_top : x ≠ ∞) (hy0 : x ≠ 0 → y ≠ 0) (hy_top : y ≠ ∞)
    (h : x ^ (1 + r) ≤ ENNReal.ofReal C * y ^ r * w) :
    ENNReal.ofReal C⁻¹ * (x / y) ^ r * x ≤ w := by
  rcases eq_or_ne x 0 with rfl | hx0; · rw [mul_zero]; exact zero_le
  refine mul_rpow_cancel_le (hy0 hx0) hy_top hr.le ?_
  have h1 := mul_le_mul_of_nonneg_left h (zero_le : 0 ≤ ENNReal.ofReal C⁻¹)
  refine (le_of_eq ?_).trans (h1.trans_eq ?_)
  · rw [show ENNReal.ofReal C⁻¹ * (x / y) ^ r * x * y ^ r =
      ENNReal.ofReal C⁻¹ * ((x / y) ^ r * y ^ r * x) by ring,
      ← ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.div_mul_cancel (hy0 hx0) hy_top, add_comm,
      ENNReal.rpow_add _ _ hx0 hx_top, ENNReal.rpow_one, mul_comm (x ^ r) x]
  · rw [← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal C⁻¹), mul_inv_ofReal_cancel hC]; ring
private lemma sq_le_of_rpow_one_add_div {a u C : ℝ} {x y w : ℝ≥0∞} (ha : 0 < a) (hu : 0 < u)
    (hC : 0 < C) (h : x ^ (1 + u / a) ≤ ENNReal.ofReal C * y ^ (u / a) * w) :
    x ^ (2 : ℝ) ≤ ENNReal.ofReal (C ^ (2 * a / (a + u))) *
      y ^ (2 * u / (a + u)) * w ^ (2 * a / (a + u)) := by
  let p := 2 * a / (a + u); have hp : 0 < p := by positivity
  have h1 := ENNReal.rpow_le_rpow h hp.le
  rwa [← ENNReal.rpow_mul, show (1 + u / a) * p = 2 by dsimp [p]; field_simp,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos hC, ← ENNReal.rpow_mul y,
    show u / a * p = 2 * u / (a + u) by dsimp [p]; field_simp] at h1
private lemma cancel_local_rpow {a b C : ℝ} {e x m w : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b)
    (hC : 0 < C) (hx_top : x ≠ ∞) (h : e * x ^ (2 : ℝ) ≤
      ENNReal.ofReal C * m * x ^ (2 * b / (a + b)) * w ^ (2 * a / (a + b))) :
    ENNReal.ofReal C⁻¹ * e * x ^ (2 * a / (a + b)) ≤ m * w ^ (2 * a / (a + b)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ENNReal.zero_rpow_of_pos (by positivity), mul_zero]; exact zero_le
  refine mul_rpow_cancel_le hx0 hx_top (by positivity : 0 ≤ 2 * b / (a + b)) ?_
  have h1 := mul_le_mul_of_nonneg_left h (zero_le : 0 ≤ ENNReal.ofReal C⁻¹)
  refine (le_of_eq ?_).trans (h1.trans_eq ?_)
  · rw [mul_assoc (ENNReal.ofReal C⁻¹ * e), ← ENNReal.rpow_add _ _ hx0 hx_top,
      show 2 * a / (a + b) + 2 * b / (a + b) = 2 by field_simp, mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal C⁻¹),
      mul_inv_ofReal_cancel hC]; ring
private lemma le_rpow_mul_of_sq_le {a b C u : ℝ} {x m w : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b)
    (hC : 0 < C) (hu : 0 < u) (hx_top : x ≠ ∞) (h : ENNReal.ofReal u * x ^ (2 : ℝ) ≤
      ENNReal.ofReal C * m * x ^ (2 * b / (a + b)) * w ^ (2 * a / (a + b))) :
    ENNReal.ofReal (C⁻¹ ^ ((a + b) / (2 * a))) *
      ENNReal.ofReal (u ^ ((a + b) / (2 * a))) * x ≤ m ^ ((a + b) / (2 * a)) * w := by
  let q := (a + b) / (2 * a); have hq : 0 < q := by positivity
  have hpow := ENNReal.rpow_le_rpow (cancel_local_rpow ha hb hC hx_top h) hq.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hC),
    ENNReal.ofReal_rpow_of_pos hu, ← ENNReal.rpow_mul x, ← ENNReal.rpow_mul w,
    show 2 * a / (a + b) * q = 1 by dsimp [q]; field_simp,
    ENNReal.rpow_one, ENNReal.rpow_one] at hpow
private lemma div_rpow_le_of_le_rpow_mul (p q : ℝ) {C e : ℝ} {x w m : ℝ≥0∞} (hp : 0 < p)
    (hpq : q * p = 1) (hC : 0 < C) (hw0 : w ≠ 0)
    (h : ENNReal.ofReal C * ENNReal.ofReal e ^ q * x ≤ m ^ q * w) :
    ENNReal.ofReal (C ^ p) * (x / w) ^ p * ENNReal.ofReal e ≤ m := by
  rcases eq_or_ne w ∞ with rfl | hw_top
  · rw [ENNReal.div_top, ENNReal.zero_rpow_of_pos hp, mul_zero, zero_mul]; exact zero_le
  have hstep : ENNReal.ofReal C * ENNReal.ofReal e ^ q * (x / w) ≤ m ^ q := by
    rwa [← ENNReal.mul_le_mul_iff_left hw0 hw_top, mul_assoc, ENNReal.div_mul_cancel hw0 hw_top]
  have hpow := ENNReal.rpow_le_rpow hstep hp.le
  rw [← ENNReal.rpow_mul m, hpq, ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos hC,
    ← ENNReal.rpow_mul, hpq, ENNReal.rpow_one] at hpow
  exact (le_of_eq (by ring)).trans hpow

namespace FourierLikeTransform
variable {d : ℕ} (T : FourierLikeTransform d)

/-- Strict positivity of $\||\xi|^\beta \mathcal{T} f\|_{2,\mu}$ for nonzero $f \in L^2$. -/
theorem weightedL2ENorm_transform_pos (β : ℝ) {f : Lp ℂ 2 T.hcm.measure} (hf : f ≠ 0) :
    0 < weightedL2ENorm T.hcm.measure β (T.transform f) :=
  T.hcm.weightedL2ENorm_pos β (by simpa using hf)

private lemma sq_enorm_freqLimitingOp_eq {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : MeasurableSet F) (f : Lp ℂ 2 T.hcm.measure) :
    ‖T.freqLimitingOp F hF f‖ₑ ^ (2 : ℝ) =
      ∫⁻ ξ in F, ‖T.transform f ξ‖ₑ ^ (2 : ℝ) ∂T.hcm.measure := by
  rw [← ofReal_norm, T.norm_freqLimitingOp_apply, ofReal_norm, Lp.eNorm_def,
    eLpNorm_congr_ae (coeFn_timeLimitingOp T.hcm.measure F hF (T.transform f)),
    sq_eLpNorm_two_eq_lintegral ((Lp.aestronglyMeasurable (T.transform f)).indicator hF),
    ← lintegral_indicator hF]
  exact lintegral_congr fun ξ ↦ by by_cases hξ : ξ ∈ F <;> simp [hξ]
private lemma sq_enorm_freqLimitingOp_le {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : MeasurableSet F) (f : Lp ℂ 2 T.hcm.measure) (hf : Integrable f T.hcm.measure) :
    ‖T.freqLimitingOp F hF f‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (T.cK ^ 2) * T.hcm.measure F * eLpNorm f 1 T.hcm.measure ^ (2 : ℝ) := by
  have hae : ∀ᵐ ξ ∂T.hcm.measure,
      ‖T.transform f ξ‖ₑ ≤ ENNReal.ofReal T.cK * eLpNorm f 1 T.hcm.measure :=
    (ae_le_eLpNormEssSup (f := (T.transform f : _ → ℂ))).mono fun ξ hξ ↦
      hξ.trans ((eLpNorm_exponent_top (Lp.aestronglyMeasurable _)).symm.trans_le
        (T.eLpNorm_top_transform_le f hf))
  rw [T.sq_enorm_freqLimitingOp_eq hF f]
  refine (lintegral_mono_ae (ae_restrict_of_ae (hae.mono fun _ hξ ↦
    ENNReal.rpow_le_rpow hξ zero_le_two))).trans_eq ?_
  rw [setLIntegral_const, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    ← ofReal_sq_eq_rpow T.hcK.le]; ring
private lemma sq_bandlimited_le {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F) {f : Lp ℂ 2 T.hcm.measure}
    (hbl : T.IsEpsBandlimited ε F hF f) :
    ENNReal.ofReal (1 - ε ^ 2) * ‖f‖ₑ ^ (2 : ℝ) ≤ ‖T.freqLimitingOp F hF f‖ₑ ^ (2 : ℝ) := by
  rw [T.isEpsBandlimited_iff] at hbl
  have hfc : ‖T.freqLimitingOp Fᶜ hF.compl f‖ ^ 2 ≤ ε ^ 2 * ‖f‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hbl.2 2).trans_eq (by ring)
  have hpyth := T.norm_sq_eq_freqLimitingOp_add_compl F hF f
  calc ENNReal.ofReal (1 - ε ^ 2) * ‖f‖ₑ ^ (2 : ℝ)
      = ENNReal.ofReal ((1 - ε ^ 2) * ‖f‖ ^ 2) := by
        rw [ENNReal.ofReal_mul (by nlinarith), ofReal_sq_eq_rpow (norm_nonneg _), ofReal_norm]
    _ ≤ ENNReal.ofReal (‖T.freqLimitingOp F hF f‖ ^ 2) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ‖T.freqLimitingOp F hF f‖ₑ ^ (2 : ℝ) := by
        rw [ofReal_sq_eq_rpow (norm_nonneg _), ofReal_norm]

/-! ### 2. Donoho–Stark Measure Bounds on $L^1 \cap L^2(\varepsilon_1, \varepsilon_2, S, F)$ -/

/-- Theorem 3.8 (Eq. `(3.22)`, `main.tex:869-878`): lower bound on $\mu(S)$ for
$f \in L^1 \cap L^2(\varepsilon_1, \varepsilon_2, S, F)$. -/
theorem le_measure_left_of_mem_L1L2LocalizedSet {ε₁ ε₂ : ℝ} (hε₁ : ε₁ < 1)
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    {f : Lp ℂ 2 T.hcm.measure} (hf : f ∈ T.L1L2LocalizedSet ε₁ ε₂ S F hF) :
    ENNReal.ofReal ((∫ x, ‖f x‖ ∂T.hcm.measure) ^ 2 / ‖f‖ ^ 2 * (1 - ε₁) ^ 2) ≤
      T.hcm.measure S := by
  rw [T.mem_L1L2LocalizedSet_iff] at hf; have htl := (isEpsTimelimited_iff _ _ _ _).mp hf.1
  have hfn2 := sq_pos_of_pos (norm_pos_iff.mpr ((T.isEpsBandlimited_iff ε₂ F hF f).mp hf.2).1)
  rw [show (∫ x, ‖f x‖ ∂T.hcm.measure) ^ 2 / ‖f‖ ^ 2 * (1 - ε₁) ^ 2 =
    ((1 - ε₁) ^ 2 * (∫ x, ‖f x‖ ∂T.hcm.measure) ^ 2) / ‖f‖ ^ 2 by ring]
  refine ofReal_div_le_of_mul_le (by positivity) hfn2 ?_
  rw [ENNReal.ofReal_mul (by positivity), ofReal_sq_eq_rpow (integral_nonneg fun _ ↦
    norm_nonneg _), ofReal_integral_norm_eq_eLpNorm_one htl.1,
    ofReal_sq_eq_rpow (norm_nonneg _), ofReal_norm]
  exact (sq_timelimited_le hε₁ hS hf.1).trans (sq_eLpNorm_one_indicator_le T.hcm.measure hS f)

/-- Theorem 3.8 (Eq. `(3.22)`, `main.tex:869-878`): lower bound on $\mu(F)$ for
$f \in L^1 \cap L^2(\varepsilon_1, \varepsilon_2, S, F)$. -/
theorem le_measure_right_of_mem_L1L2LocalizedSet {ε₁ ε₂ : ℝ} (hε₂₀ : 0 ≤ ε₂) (hε₂ : ε₂ < 1)
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F) {f : Lp ℂ 2 T.hcm.measure}
    (hf : f ∈ T.L1L2LocalizedSet ε₁ ε₂ S F hF) :
    ENNReal.ofReal (T.cK⁻¹ ^ 2 * (‖f‖ ^ 2 / (∫ x, ‖f x‖ ∂T.hcm.measure) ^ 2) * (1 - ε₂ ^ 2)) ≤
      T.hcm.measure F := by
  rw [T.mem_L1L2LocalizedSet_iff, isEpsTimelimited_iff] at hf
  rcases hf with ⟨⟨hf_int, hf_l1_ne, _⟩, hbl⟩
  have hcI : 0 < T.cK ^ 2 * (∫ x, ‖f x‖ ∂T.hcm.measure) ^ 2 :=
    mul_pos (pow_pos T.hcK 2) (sq_pos_of_ne_zero hf_l1_ne)
  rw [show T.cK⁻¹ ^ 2 * (‖f‖ ^ 2 / (∫ x, ‖f x‖ ∂T.hcm.measure) ^ 2) * (1 - ε₂ ^ 2) =
    ((1 - ε₂ ^ 2) * ‖f‖ ^ 2) / (T.cK ^ 2 * (∫ x, ‖f x‖ ∂T.hcm.measure) ^ 2) by field_simp]
  refine ofReal_div_le_of_mul_le (mul_nonneg (by nlinarith) (sq_nonneg ‖f‖)) hcI ?_
  rw [ENNReal.ofReal_mul (by nlinarith), ofReal_sq_eq_rpow (norm_nonneg _), ofReal_norm]
  refine (T.sq_bandlimited_le hε₂₀ hε₂ hF hbl).trans
    ((T.sq_enorm_freqLimitingOp_le hF f hf_int).trans_eq ?_)
  rw [← ofReal_integral_norm_eq_eLpNorm_one hf_int,
    ← ofReal_sq_eq_rpow (integral_nonneg fun _ ↦ norm_nonneg _),
    ENNReal.ofReal_mul (by positivity)]; ring

/-- Theorem 3.8 (Eq. `(3.23)`, Eq. `(1.14)`, `main.tex:386-391`, `main.tex:869-878`): product
Donoho–Stark lower bound on $\mu(S)\,\mu(F)$ on $L^1 \cap L^2$. -/
theorem le_measure_mul_of_mem_L1L2LocalizedSet {ε₁ ε₂ : ℝ} (hε₁ : ε₁ < 1) (hε₂₀ : 0 ≤ ε₂)
    (hε₂ : ε₂ < 1) {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hF : MeasurableSet F) {f : Lp ℂ 2 T.hcm.measure} (hf : f ∈ T.L1L2LocalizedSet ε₁ ε₂ S F hF) :
    ENNReal.ofReal (T.cK⁻¹ ^ 2 * (1 - ε₁) ^ 2 * (1 - ε₂ ^ 2)) ≤
      T.hcm.measure S * T.hcm.measure F := by
  have h1 := T.le_measure_left_of_mem_L1L2LocalizedSet hε₁ hS hF hf
  have h2 := T.le_measure_right_of_mem_L1L2LocalizedSet hε₂₀ hε₂ hF hf
  rw [T.mem_L1L2LocalizedSet_iff, isEpsTimelimited_iff, T.isEpsBandlimited_iff] at hf
  have hfnorm_ne : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf.2.1; have hl1_ne := hf.1.2.1
  refine (le_of_eq ?_).trans (mul_le_mul' h1 h2)
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp

/-- Theorem 3.8 (`main.tex:869-878`): real-measure lower bound on $\mu.\mathrm{real}(S)$
when $\mu(S) < \infty$. -/
theorem le_measureReal_left_of_mem_L1L2LocalizedSet {ε₁ ε₂ : ℝ} (hε₁ : ε₁ < 1)
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hS_fin : T.hcm.measure S ≠ ∞) {f : Lp ℂ 2 T.hcm.measure}
    (hf : f ∈ T.L1L2LocalizedSet ε₁ ε₂ S F hF) :
    (∫ x, ‖f x‖ ∂T.hcm.measure) ^ 2 / ‖f‖ ^ 2 * (1 - ε₁) ^ 2 ≤ T.hcm.measure.real S :=
  (ENNReal.ofReal_le_iff_le_toReal hS_fin).mp
    (T.le_measure_left_of_mem_L1L2LocalizedSet hε₁ hS hF hf)

/-- Theorem 3.8 (`main.tex:869-878`): real-measure lower bound on $\mu.\mathrm{real}(F)$
when $\mu(F) < \infty$. -/
theorem le_measureReal_right_of_mem_L1L2LocalizedSet {ε₁ ε₂ : ℝ} (hε₂₀ : 0 ≤ ε₂) (hε₂ : ε₂ < 1)
    {S F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F) (hF_fin : T.hcm.measure F ≠ ∞)
    {f : Lp ℂ 2 T.hcm.measure} (hf : f ∈ T.L1L2LocalizedSet ε₁ ε₂ S F hF) :
    T.cK⁻¹ ^ 2 * (‖f‖ ^ 2 / (∫ x, ‖f x‖ ∂T.hcm.measure) ^ 2) * (1 - ε₂ ^ 2) ≤
      T.hcm.measure.real F :=
  (ENNReal.ofReal_le_iff_le_toReal hF_fin).mp
    (T.le_measure_right_of_mem_L1L2LocalizedSet hε₂₀ hε₂ hF hf)

/-- Theorem 3.8 (`main.tex:869-878`): real-measure product Donoho–Stark lower bound when
$\mu(S), \mu(F) < \infty$. -/
theorem le_measureReal_mul_of_mem_L1L2LocalizedSet {ε₁ ε₂ : ℝ} (hε₁ : ε₁ < 1) (hε₂₀ : 0 ≤ ε₂)
    (hε₂ : ε₂ < 1) {S F : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hF : MeasurableSet F) (hS_fin : T.hcm.measure S ≠ ∞) (hF_fin : T.hcm.measure F ≠ ∞)
    {f : Lp ℂ 2 T.hcm.measure} (hf : f ∈ T.L1L2LocalizedSet ε₁ ε₂ S F hF) :
    T.cK⁻¹ ^ 2 * (1 - ε₁) ^ 2 * (1 - ε₂ ^ 2) ≤ T.hcm.measure.real S * T.hcm.measure.real F := by
  rw [Measure.real, Measure.real, ← ENNReal.toReal_mul]
  exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hS_fin hF_fin)).mp
    (T.le_measure_mul_of_mem_L1L2LocalizedSet hε₁ hε₂₀ hε₂ hS hF hf)

/-! ### 3. Carlson-Type and Nash-Type Inequalities -/

/-- Theorem 3.9(1) (Eq. `(3.24)`, `main.tex:883-891`): Carlson-type inequality on
$L^1(\Omega, \mu) \cap L^2(\Omega, \mu)$ for $s > 0$. -/
theorem exists_carlson_inequality {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure), Integrable f T.hcm.measure →
      eLpNorm f 1 T.hcm.measure ^ (1 + s / T.hcm.a) ≤
        ENNReal.ofReal C * ‖f‖ₑ ^ (s / T.hcm.a) * weightedL1ENorm T.hcm.measure s f := by
  have ha := T.hcm.ha; have hrad := T.hcm.radialConst_pos
  let c₀ := Real.sqrt (T.hcm.radialConst / (2 * T.hcm.a))
  refine ⟨(c₀ + 1) ^ (1 + s / T.hcm.a), by positivity, fun f hf ↦ ?_⟩
  have hf0 : eLpNorm f 1 T.hcm.measure ≠ 0 → f ≠ 0 := fun h0 h ↦
    h0 ((eLpNorm_eq_zero_iff one_ne_zero).mpr (h ▸ Lp.coeFn_zero ℂ 2 T.hcm.measure))
  refine rpow_le_of_forall_pos_le_ennreal ha hs (Real.sqrt_nonneg _)
    (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top.ne eNorm_lt_top.ne
    (fun h0 ↦ (eNorm_pos.mpr (hf0 h0)).ne')
    (fun h0 ↦ (T.hcm.weightedL1ENorm_pos s (hf0 h0)).ne') fun r hr ↦ ?_
  have hball : ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r, ‖f x‖ₑ ∂T.hcm.measure ≤
      ENNReal.ofReal (c₀ * r ^ T.hcm.a) * ‖f‖ₑ := by
    rw [show ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r, ‖f x‖ₑ ∂T.hcm.measure =
        eLpNorm ((Metric.closedBall 0 r).indicator f) 1 T.hcm.measure by
      rw [eLpNorm_one_eq_lintegral_eNorm (hf.aestronglyMeasurable.indicator
        measurableSet_closedBall), ← lintegral_indicator measurableSet_closedBall]
      exact lintegral_congr fun x ↦ by
        by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r <;> simp [hx]]
    refine (eLpNorm_one_indicator_le T.hcm.measure measurableSet_closedBall f).trans_eq ?_
    rw [T.hcm.measure_closedBall_zero hr, ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by positivity), Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow,
      ← Real.rpow_mul hr.le, show 2 * T.hcm.a * (1 / 2 : ℝ) = T.hcm.a by ring]
  have htail : ∫⁻ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
      ‖f x‖ₑ ∂T.hcm.measure ≤ ENNReal.ofReal (r ^ (-s)) * weightedL1ENorm T.hcm.measure s f := by
    simpa only [ENNReal.rpow_one, one_mul, weightedL1ENorm_def, eLpNorm_one_eq_lintegral_eNorm
      (aestronglyMeasurable_norm_rpow_smul s hf.aestronglyMeasurable)] using
      setLIntegral_compl_closedBall_rpow_le T.hcm.measure hr hs zero_lt_one
        hf.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← lintegral_add_compl _ measurableSet_closedBall]; exact add_le_add hball htail

/-- Theorem 3.9(2) (Eq. `(3.25)`, `main.tex:892-898`): Nash-type inequality on
$L^1(\Omega, \mu) \cap L^2(\Omega, \mu)$ for $\beta > 0$. -/
theorem exists_nash_inequality {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure), Integrable f T.hcm.measure →
      ‖f‖ₑ ^ (1 + β / T.hcm.a) ≤ ENNReal.ofReal C *
        eLpNorm f 1 T.hcm.measure ^ (β / T.hcm.a) *
        weightedL2ENorm T.hcm.measure β (T.transform f) := by
  have ha := T.hcm.ha; have hrad := T.hcm.radialConst_pos; have hcK := T.hcK
  let c₁ := Real.sqrt (T.hcm.radialConst / (2 * T.hcm.a)) * T.cK
  have hc₁ : 0 < c₁ := mul_pos (Real.sqrt_pos.mpr (by positivity)) hcK
  refine ⟨(c₁ + 1) ^ (1 + β / T.hcm.a), by positivity, fun f hf ↦ ?_⟩
  have hf0 : ‖f‖ₑ ≠ 0 → f ≠ 0 := by intro h0; rintro rfl; simp at h0
  refine rpow_le_of_forall_pos_le_ennreal ha hβ hc₁.le eNorm_lt_top.ne
    (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top.ne
    (fun h0 ↦ (eLpNorm_one_pos_of_ne_zero (hf0 h0)).ne')
    (fun h0 ↦ (T.weightedL2ENorm_transform_pos β (hf0 h0)).ne') fun r hr ↦
    le_add_of_sq_le_add_sq ?_
  have hBr : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) :=
    measurableSet_closedBall
  have hball : ‖T.freqLimitingOp (Metric.closedBall 0 r) hBr f‖ₑ ^ (2 : ℝ) ≤
      (ENNReal.ofReal (c₁ * r ^ T.hcm.a) * eLpNorm f 1 T.hcm.measure) ^ (2 : ℝ) := by
    refine (T.sq_enorm_freqLimitingOp_le hBr f hf).trans_eq ?_
    rw [T.hcm.measure_closedBall_zero hr, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ← ofReal_sq_eq_rpow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2; dsimp only [c₁]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      ← Real.rpow_two (r ^ _), ← Real.rpow_mul hr.le]; ring
  have htail : ‖T.freqLimitingOp (Metric.closedBall 0 r)ᶜ hBr.compl f‖ₑ ^ (2 : ℝ) ≤
      (ENNReal.ofReal (r ^ (-β)) *
        weightedL2ENorm T.hcm.measure β (T.transform f)) ^ (2 : ℝ) := by
    rw [T.sq_enorm_freqLimitingOp_eq hBr.compl f, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ofReal_rpow_rpow hr, show -β * 2 = -(2 * β) by ring, weightedL2ENorm_def,
      sq_eLpNorm_two_eq_lintegral
        (aestronglyMeasurable_norm_rpow_smul β (Lp.aestronglyMeasurable (T.transform f)))]
    exact setLIntegral_compl_closedBall_rpow_le T.hcm.measure hr hβ zero_lt_two
      (Lp.aestronglyMeasurable (T.transform f))
  rw [show ‖f‖ₑ ^ (2 : ℝ) = ‖T.freqLimitingOp (Metric.closedBall 0 r) hBr f‖ₑ ^ (2 : ℝ) +
      ‖T.freqLimitingOp (Metric.closedBall 0 r)ᶜ hBr.compl f‖ₑ ^ (2 : ℝ) by
    simp_rw [← ofReal_norm, ← ofReal_sq_eq_rpow (norm_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      T.norm_sq_eq_freqLimitingOp_add_compl _ hBr f]]; exact add_le_add hball htail

/-- Theorem 3.9 (Eq. `(3.26)`, `main.tex:899-903`): signal-dependent lower bound on
$\||x|^s f\|_{1,\mu}$ for $s > 0$. -/
theorem exists_le_weightedL1ENorm {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure), Integrable f T.hcm.measure →
      ENNReal.ofReal C * (eLpNorm f 1 T.hcm.measure / ‖f‖ₑ) ^ (s / T.hcm.a) *
        eLpNorm f 1 T.hcm.measure ≤ weightedL1ENorm T.hcm.measure s f := by
  obtain ⟨C₁, hC₁, hcarl⟩ := T.exists_carlson_inequality hs; have ha := T.hcm.ha
  refine ⟨C₁⁻¹, inv_pos.mpr hC₁, fun f hf ↦ div_rpow_mul_le_of_rpow_le hC₁ (by positivity)
    (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top.ne ?_ eNorm_lt_top.ne (hcarl f hf)⟩
  intro h0; refine (eNorm_pos.mpr ?_).ne'
  rintro rfl; exact h0 ((eLpNorm_eq_zero_iff one_ne_zero).mpr (Lp.coeFn_zero ℂ 2 T.hcm.measure))

/-- Theorem 3.9 (Eq. `(3.26)`, `main.tex:899-903`): signal-dependent lower bound on
$\||\xi|^\beta \mathcal{T} f\|_{2,\mu}$ for $\beta > 0$. -/
theorem exists_le_weightedL2ENorm_transform {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure), Integrable f T.hcm.measure →
      ENNReal.ofReal C * (‖f‖ₑ / eLpNorm f 1 T.hcm.measure) ^ (β / T.hcm.a) * ‖f‖ₑ ≤
        weightedL2ENorm T.hcm.measure β (T.transform f) := by
  obtain ⟨C₂, hC₂, hnash⟩ := T.exists_nash_inequality hβ; have ha := T.hcm.ha
  refine ⟨C₂⁻¹, inv_pos.mpr hC₂, fun f hf ↦ div_rpow_mul_le_of_rpow_le hC₂ (by positivity)
    eNorm_lt_top.ne (fun h0 ↦ (eLpNorm_one_pos_of_ne_zero (by rintro rfl; simp at h0)).ne')
    (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top.ne (hnash f hf)⟩

/-! ### 4. Local, Support, and Heisenberg-Type Uncertainty Inequalities on $L^1 \cap L^2$ -/

private lemma exists_heisenberg_L1L2_gen {s β p q p₁ q₁ : ℝ} (hs : 0 < s) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) (hp₁ : 0 < p₁)
    (heq₁ : p₁ + q * (β / T.hcm.a) = p * (1 + s / T.hcm.a))
    (heq₂ : q₁ + p * (s / T.hcm.a) = q * (1 + β / T.hcm.a)) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure), Integrable f T.hcm.measure →
      ENNReal.ofReal C * eLpNorm f 1 T.hcm.measure ^ p₁ * ‖f‖ₑ ^ q₁ ≤
        weightedL1ENorm T.hcm.measure s f ^ p *
          weightedL2ENorm T.hcm.measure β (T.transform f) ^ q := by
  obtain ⟨C₁, hC₁, hcarl⟩ := T.exists_carlson_inequality hs
  obtain ⟨C₂, hC₂, hnash⟩ := T.exists_nash_inequality hβ
  have ha := T.hcm.ha; let C₀ := C₁ ^ p * C₂ ^ q
  have hC₀ : 0 < C₀ := mul_pos (Real.rpow_pos_of_pos hC₁ p) (Real.rpow_pos_of_pos hC₂ q)
  refine ⟨C₀⁻¹, inv_pos.mpr hC₀, fun f hf ↦ ?_⟩
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [(eLpNorm_eq_zero_iff one_ne_zero).mpr (Lp.coeFn_zero ℂ 2 T.hcm.measure),
      ENNReal.zero_rpow_of_pos hp₁, mul_zero, zero_mul]; exact zero_le
  let N₁ := eLpNorm f 1 T.hcm.measure
  have hN₁0 : N₁ ≠ 0 := (eLpNorm_one_pos_of_ne_zero hf0).ne'
  have hN₁t : N₁ ≠ ∞ := (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top.ne
  have hN₂0 : ‖f‖ₑ ≠ 0 := (eNorm_pos.mpr hf0).ne'
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul' (ENNReal.rpow_le_rpow (hcarl f hf) hp.le)
    (ENNReal.rpow_le_rpow (hnash f hf) hq.le)) (zero_le : 0 ≤ ENNReal.ofReal C₀⁻¹)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm (1 + s / T.hcm.a) p,
    mul_comm (1 + β / T.hcm.a) q, ← heq₁, ← heq₂, ENNReal.rpow_add _ _ hN₁0 hN₁t,
    ENNReal.rpow_add _ _ hN₂0 eNorm_lt_top.ne, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul ‖f‖ₑ, ← ENNReal.rpow_mul N₁,
    mul_comm (s / T.hcm.a) p, mul_comm (β / T.hcm.a) q, ENNReal.ofReal_rpow_of_pos hC₁,
    ENNReal.ofReal_rpow_of_pos hC₂] at hmul
  refine mul_rpow_cancel_le hN₁0 hN₁t (by positivity : 0 ≤ q * (β / T.hcm.a))
    (mul_rpow_cancel_le hN₂0 eNorm_lt_top.ne (by positivity : 0 ≤ p * (s / T.hcm.a)) ?_)
  refine (le_of_eq (by ring)).trans (hmul.trans_eq ?_)
  have hcancel :
      ENNReal.ofReal C₀⁻¹ * (ENNReal.ofReal (C₁ ^ p) * ENNReal.ofReal (C₂ ^ q)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), show C₁ ^ p * C₂ ^ q = C₀ from rfl, mul_comm,
      mul_inv_ofReal_cancel hC₀]
  calc ENNReal.ofReal C₀⁻¹ * (ENNReal.ofReal (C₁ ^ p) * ‖f‖ₑ ^ (p * (s / T.hcm.a)) *
          weightedL1ENorm T.hcm.measure s f ^ p * (ENNReal.ofReal (C₂ ^ q) *
          N₁ ^ (q * (β / T.hcm.a)) * weightedL2ENorm T.hcm.measure β (T.transform f) ^ q))
      = (ENNReal.ofReal C₀⁻¹ * (ENNReal.ofReal (C₁ ^ p) * ENNReal.ofReal (C₂ ^ q))) *
          (weightedL1ENorm T.hcm.measure s f ^ p *
            weightedL2ENorm T.hcm.measure β (T.transform f) ^ q *
            ‖f‖ₑ ^ (p * (s / T.hcm.a)) * N₁ ^ (q * (β / T.hcm.a))) := by ring
    _ = _ := by rw [hcancel, one_mul]; ring

/-- Corollary 3.10(1) (Eq. `(3.27)`, `main.tex:904-910`): Heisenberg-type uncertainty
inequality on $L^1 \cap L^2$ with exponents $(\beta, s)$. -/
theorem exists_heisenberg_L1L2_rpow {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure), Integrable f T.hcm.measure →
      ENNReal.ofReal C * eLpNorm f 1 T.hcm.measure ^ β * ‖f‖ₑ ^ s ≤
        weightedL1ENorm T.hcm.measure s f ^ β *
          weightedL2ENorm T.hcm.measure β (T.transform f) ^ s :=
  T.exists_heisenberg_L1L2_gen hs hβ hβ hs hβ (by ring) (by ring)
/-- Corollary 3.10(2) (Eq. `(3.28)`, `main.tex:911-917`): frequency-local uncertainty
inequality on $L^1 \cap L^2$ for $s > 0$. -/
theorem exists_sq_enorm_freqLimitingOp_le {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure), Integrable f T.hcm.measure →
      ∀ (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F),
        ‖T.freqLimitingOp F hF f‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal C * T.hcm.measure F *
          ‖f‖ₑ ^ (2 * s / (T.hcm.a + s)) *
          weightedL1ENorm T.hcm.measure s f ^ (2 * T.hcm.a / (T.hcm.a + s)) := by
  obtain ⟨C₁, hC₁, hcarl⟩ := T.exists_carlson_inequality hs
  refine ⟨T.cK ^ 2 * C₁ ^ (2 * T.hcm.a / (T.hcm.a + s)),
    mul_pos (pow_pos T.hcK 2) (Real.rpow_pos_of_pos hC₁ _), fun f hf F hF ↦ ?_⟩
  refine (T.sq_enorm_freqLimitingOp_le hF f hf).trans ((mul_le_mul_of_nonneg_left
    (sq_le_of_rpow_one_add_div T.hcm.ha hs hC₁ (hcarl f hf)) zero_le).trans_eq ?_)
  rw [ENNReal.ofReal_mul (pow_nonneg T.hcK.le 2)]; ring
/-- Corollary 3.10(2) (Eq. `(3.29)`, `main.tex:918-924`): time-local uncertainty
inequality on $L^1 \cap L^2$ for $\beta > 0$. -/
theorem exists_sq_eLpNorm_one_indicator_le {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure), Integrable f T.hcm.measure →
      ∀ (S : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet S →
        eLpNorm (S.indicator f) 1 T.hcm.measure ^ (2 : ℝ) ≤ ENNReal.ofReal C * T.hcm.measure S *
          eLpNorm f 1 T.hcm.measure ^ (2 * β / (T.hcm.a + β)) *
          weightedL2ENorm T.hcm.measure β (T.transform f) ^ (2 * T.hcm.a / (T.hcm.a + β)) := by
  obtain ⟨C₂, hC₂, hnash⟩ := T.exists_nash_inequality hβ
  refine ⟨C₂ ^ (2 * T.hcm.a / (T.hcm.a + β)), Real.rpow_pos_of_pos hC₂ _, fun f hf S hS ↦ ?_⟩
  exact (sq_eLpNorm_one_indicator_le T.hcm.measure hS f).trans ((mul_le_mul_of_nonneg_left
    (sq_le_of_rpow_one_add_div T.hcm.ha hβ hC₂ (hnash f hf)) zero_le).trans_eq (by ring))
/-- Corollary 3.10(3) (Eq. `(3.30)`, `main.tex:925-933`): frequency-support dispersion
bound when $F_F f = f$ ($s > 0$). -/
theorem exists_le_measure_mul_weightedL1ENorm_of_freqLimitingOp_eq {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure), Integrable f T.hcm.measure →
      ∀ (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F), T.freqLimitingOp F hF f = f →
        ENNReal.ofReal C * ‖f‖ₑ ^ (2 * T.hcm.a / (T.hcm.a + s)) ≤ T.hcm.measure F *
          weightedL1ENorm T.hcm.measure s f ^ (2 * T.hcm.a / (T.hcm.a + s)) := by
  obtain ⟨C₂, hC₂, hloc⟩ := T.exists_sq_enorm_freqLimitingOp_le hs
  refine ⟨C₂⁻¹, inv_pos.mpr hC₂, fun f hf F hF hFf ↦ ?_⟩
  simpa only [mul_one] using cancel_local_rpow T.hcm.ha hs hC₂ (e := 1) eNorm_lt_top.ne
    (by simpa only [one_mul, hFf] using hloc f hf F hF)
/-- Corollary 3.10(3) (Eq. `(3.30)`, `main.tex:925-933`): frequency-support dispersion
bound on $\mathrm{supp}\,\mathcal{T} f$ ($s > 0$). -/
theorem exists_le_measure_support_transform_mul_weightedL1ENorm {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure), Integrable f T.hcm.measure →
      ENNReal.ofReal C * ‖f‖ₑ ^ (2 * T.hcm.a / (T.hcm.a + s)) ≤
        T.hcm.measure (Function.support (T.transform f)) *
          weightedL1ENorm T.hcm.measure s f ^ (2 * T.hcm.a / (T.hcm.a + s)) := by
  obtain ⟨C, hC, hF⟩ := T.exists_le_measure_mul_weightedL1ENorm_of_freqLimitingOp_eq hs
  refine ⟨C, hC, fun f hf ↦ ?_⟩; let F := Function.support (T.transform f)
  have hFm : MeasurableSet F := (Lp.stronglyMeasurable (T.transform f)).measurableSet_support
  refine hF f hf F hFm (T.transform.injective ?_); rw [T.transform_freqLimitingOp]; apply Lp.ext
  filter_upwards [coeFn_timeLimitingOp T.hcm.measure F hFm (T.transform f)] with ξ hξ
  rw [hξ]; exact congrFun Set.indicator_support ξ
/-- Corollary 3.10(3) (Eq. `(3.31)`, `main.tex:934-948`): time-support dispersion bound
when $E_S f = f$ ($\beta > 0$). -/
theorem exists_le_measure_mul_weightedL2ENorm_of_timeLimitingOp_eq {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure), Integrable f T.hcm.measure →
      ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S),
        timeLimitingOp T.hcm.measure S hS f = f →
          ENNReal.ofReal C * eLpNorm f 1 T.hcm.measure ^ (2 * T.hcm.a / (T.hcm.a + β)) ≤
            T.hcm.measure S * weightedL2ENorm T.hcm.measure β (T.transform f) ^
              (2 * T.hcm.a / (T.hcm.a + β)) := by
  obtain ⟨C₃, hC₃, hloc⟩ := T.exists_sq_eLpNorm_one_indicator_le hβ
  refine ⟨C₃⁻¹, inv_pos.mpr hC₃, fun f hf S hS hEf ↦ ?_⟩; have h1 := hloc f hf S hS
  rw [← eLpNorm_congr_ae (coeFn_timeLimitingOp T.hcm.measure S hS f), hEf] at h1
  simpa only [mul_one] using cancel_local_rpow T.hcm.ha hβ hC₃ (e := 1)
    (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top.ne (by simpa only [one_mul] using h1)
/-- Corollary 3.10(3) (Eq. `(3.31)`, `main.tex:934-948`): time-support dispersion bound
on $\mathrm{supp}\,f$ ($\beta > 0$). -/
theorem exists_le_measure_support_mul_weightedL2ENorm {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure), Integrable f T.hcm.measure →
      ENNReal.ofReal C * eLpNorm f 1 T.hcm.measure ^ (2 * T.hcm.a / (T.hcm.a + β)) ≤
        T.hcm.measure (Function.support f) *
          weightedL2ENorm T.hcm.measure β (T.transform f) ^ (2 * T.hcm.a / (T.hcm.a + β)) := by
  obtain ⟨C, hC, hS⟩ := T.exists_le_measure_mul_weightedL2ENorm_of_timeLimitingOp_eq hβ
  refine ⟨C, hC, fun f hf ↦ ?_⟩; let S := Function.support (f : EuclideanSpace ℝ (Fin d) → ℂ)
  have hSm : MeasurableSet S := (Lp.stronglyMeasurable f).measurableSet_support
  refine hS f hf S hSm (Lp.ext ?_)
  filter_upwards [coeFn_timeLimitingOp T.hcm.measure S hSm f] with x hx
  rw [hx]; exact congrFun Set.indicator_support x
/-- Remark 3.11 / Theorem 1.1(2) (Eq. `(3.32)`, Eq. `(1.10)`, `main.tex:297-303`,
`main.tex:949-955`): $L^1 \cap L^2$ Heisenberg inequality with exponents $(a+\beta, a+s)$. -/
theorem exists_heisenberg_L1L2_add {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 T.hcm.measure), Integrable f T.hcm.measure →
      ENNReal.ofReal C * eLpNorm f 1 T.hcm.measure ^ (T.hcm.a + s) * ‖f‖ₑ ^ (T.hcm.a + β) ≤
        weightedL1ENorm T.hcm.measure s f ^ (T.hcm.a + β) *
          weightedL2ENorm T.hcm.measure β (T.transform f) ^ (T.hcm.a + s) := by
  have ha := T.hcm.ha
  exact T.exists_heisenberg_L1L2_gen hs hβ (by positivity) (by positivity) (by positivity)
    (by field_simp) (by field_simp)

/-! ### 5. Quantitative $\varepsilon$-Localized Dispersion and Measure Bounds -/

/-- Corollary 3.12(1) / Theorem B(2) (Eq. `(3.33)`, Eq. `(1.17)`, `main.tex:413-424`,
`main.tex:956-965`): frequency dispersion bound for $\varepsilon_1$-timelimited functions. -/
theorem exists_le_measure_rpow_mul_weightedL2ENorm_of_isEpsTimelimited {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ {ε₁ : ℝ}, 0 ≤ ε₁ → ε₁ < 1 → ∀ {S : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → ∀ (f : Lp ℂ 2 T.hcm.measure), IsEpsTimelimited T.hcm.measure ε₁ S f →
        ENNReal.ofReal C * ENNReal.ofReal ((1 - ε₁) ^ ((T.hcm.a + β) / T.hcm.a)) *
          eLpNorm f 1 T.hcm.measure ≤ T.hcm.measure S ^ ((T.hcm.a + β) / (2 * T.hcm.a)) *
            weightedL2ENorm T.hcm.measure β (T.transform f) := by
  obtain ⟨C₃, hC₃, hloc⟩ := T.exists_sq_eLpNorm_one_indicator_le hβ; have ha := T.hcm.ha
  refine ⟨C₃⁻¹ ^ ((T.hcm.a + β) / (2 * T.hcm.a)), Real.rpow_pos_of_pos (inv_pos.mpr hC₃) _, ?_⟩
  intro ε₁ _ hε₁ S hS f htl
  have hf_int := ((isEpsTimelimited_iff T.hcm.measure ε₁ S _).mp htl).1
  have h1 := le_rpow_mul_of_sq_le ha hβ hC₃ (sq_pos_of_pos (by linarith))
    (memLp_one_iff_integrable.mpr hf_int).eLpNorm_lt_top.ne
    ((sq_timelimited_le hε₁ hS htl).trans (hloc f hf_int S hS))
  rwa [← Real.rpow_two (1 - ε₁), ← Real.rpow_mul (by linarith : 0 ≤ 1 - ε₁),
    show 2 * ((T.hcm.a + β) / (2 * T.hcm.a)) = (T.hcm.a + β) / T.hcm.a by field_simp] at h1
/-- Corollary 3.12(2) / Theorem B(2) (Eq. `(3.34)`, Eq. `(1.18)`, `main.tex:413-424`,
`main.tex:966-975`): time dispersion bound for $\varepsilon_2$-bandlimited functions. -/
theorem exists_le_measure_rpow_mul_weightedL1ENorm_of_isEpsBandlimited {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ {ε₂ : ℝ}, 0 ≤ ε₂ → ε₂ < 1 →
      ∀ {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F) (f : Lp ℂ 2 T.hcm.measure),
        Integrable f T.hcm.measure → T.IsEpsBandlimited ε₂ F hF f →
          ENNReal.ofReal C * ENNReal.ofReal ((1 - ε₂ ^ 2) ^ ((T.hcm.a + s) / (2 * T.hcm.a))) *
            ‖f‖ₑ ≤ T.hcm.measure F ^ ((T.hcm.a + s) / (2 * T.hcm.a)) *
              weightedL1ENorm T.hcm.measure s f := by
  obtain ⟨C₂, hC₂, hloc⟩ := T.exists_sq_enorm_freqLimitingOp_le hs
  refine ⟨C₂⁻¹ ^ ((T.hcm.a + s) / (2 * T.hcm.a)), Real.rpow_pos_of_pos (inv_pos.mpr hC₂) _, ?_⟩
  intro ε₂ hε₂₀ hε₂ F hF f hf_int hbl
  exact le_rpow_mul_of_sq_le T.hcm.ha hs hC₂ (by nlinarith) eNorm_lt_top.ne
    ((T.sq_bandlimited_le hε₂₀ hε₂ hF hbl).trans (hloc f hf_int F hF))

/-- Corollary 3.12(3) (Eq. `(3.35)`, Eq. `(1.20)`, `main.tex:432-435`, `main.tex:976-986`):
$L^1 \cap L^2(\varepsilon_1, \varepsilon_2, S, F)$ Heisenberg inequality ($s, \beta > 0$). -/
theorem exists_heisenberg_L1L2LocalizedSet {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ}, 0 ≤ ε₁ → ε₁ < 1 → 0 ≤ ε₂ → ε₂ < 1 →
      ∀ {S F : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet S →
      ∀ (hF : MeasurableSet F) (f : Lp ℂ 2 T.hcm.measure), f ∈ T.L1L2LocalizedSet ε₁ ε₂ S F hF →
        ENNReal.ofReal C * (ENNReal.ofReal ((1 - ε₁) ^ 2 * (1 - ε₂ ^ 2)) /
            (T.hcm.measure S * T.hcm.measure F)) ^
            ((T.hcm.a + s) * (T.hcm.a + β) / (2 * T.hcm.a)) *
          eLpNorm f 1 T.hcm.measure ^ (T.hcm.a + s) * ‖f‖ₑ ^ (T.hcm.a + β) ≤
          weightedL1ENorm T.hcm.measure s f ^ (T.hcm.a + β) *
            weightedL2ENorm T.hcm.measure β (T.transform f) ^ (T.hcm.a + s) := by
  obtain ⟨C₁, hC₁, htl⟩ := T.exists_le_measure_rpow_mul_weightedL2ENorm_of_isEpsTimelimited hβ
  obtain ⟨C₂, hC₂, hbl⟩ := T.exists_le_measure_rpow_mul_weightedL1ENorm_of_isEpsBandlimited hs
  have ha := T.hcm.ha; have has : 0 < T.hcm.a + s := by positivity
  have haβ : 0 < T.hcm.a + β := by positivity
  let q := (T.hcm.a + s) * (T.hcm.a + β) / (2 * T.hcm.a); have hq : 0 < q := by positivity
  refine ⟨C₁ ^ (T.hcm.a + s) * C₂ ^ (T.hcm.a + β),
    mul_pos (Real.rpow_pos_of_pos hC₁ _) (Real.rpow_pos_of_pos hC₂ _), ?_⟩
  intro ε₁ ε₂ hε₁₀ hε₁ hε₂₀ hε₂ S F hS hF f hf
  by_cases hMt : T.hcm.measure S * T.hcm.measure F = ∞
  · rw [hMt, ENNReal.div_top, ENNReal.zero_rpow_of_pos hq, mul_zero, zero_mul, zero_mul]
    exact zero_le
  have hM0 : T.hcm.measure S * T.hcm.measure F ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr
    (mul_pos (mul_pos (pow_pos (inv_pos.mpr T.hcK) 2) (sq_pos_of_pos (by linarith)))
      (by nlinarith))) (T.le_measure_mul_of_mem_L1L2LocalizedSet hε₁ hε₂₀ hε₂ hS hF hf)).ne'
  rw [T.mem_L1L2LocalizedSet_iff] at hf
  have h1 := ENNReal.rpow_le_rpow (htl hε₁₀ hε₁ hS f hf.1) has.le
  have h2 := ENNReal.rpow_le_rpow
    (hbl hε₂₀ hε₂ hF f ((isEpsTimelimited_iff _ _ _ _).mp hf.1).1 hf.2) haβ.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ has.le, ENNReal.mul_rpow_of_nonneg _ _ has.le,
    ENNReal.mul_rpow_of_nonneg _ _ has.le, ENNReal.ofReal_rpow_of_pos hC₁,
    ofReal_rpow_rpow (by linarith), show (T.hcm.a + β) / T.hcm.a * (T.hcm.a + s) = 2 * q by
      dsimp [q]; field_simp, Real.rpow_mul (by linarith), Real.rpow_two,
    ← ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos (by linarith)),
    ← ENNReal.rpow_mul (T.hcm.measure S),
    show (T.hcm.a + β) / (2 * T.hcm.a) * (T.hcm.a + s) = q by dsimp [q]; ring] at h1
  rw [ENNReal.mul_rpow_of_nonneg _ _ haβ.le, ENNReal.mul_rpow_of_nonneg _ _ haβ.le,
    ENNReal.mul_rpow_of_nonneg _ _ haβ.le, ENNReal.ofReal_rpow_of_pos hC₂,
    ofReal_rpow_rpow (by nlinarith), ← ENNReal.ofReal_rpow_of_pos (by nlinarith : 0 < 1 - ε₂ ^ 2),
    ← ENNReal.rpow_mul (T.hcm.measure F),
    show (T.hcm.a + s) / (2 * T.hcm.a) * (T.hcm.a + β) = q by dsimp [q]; ring] at h2
  refine mul_rpow_cancel_le hM0 hMt hq.le ((le_of_eq ?_).trans ((mul_le_mul' h1 h2).trans_eq ?_))
  · let M := T.hcm.measure S * T.hcm.measure F
    calc ENNReal.ofReal (C₁ ^ (T.hcm.a + s) * C₂ ^ (T.hcm.a + β)) *
            (ENNReal.ofReal ((1 - ε₁) ^ 2 * (1 - ε₂ ^ 2)) / M) ^ q *
            eLpNorm f 1 T.hcm.measure ^ (T.hcm.a + s) * ‖f‖ₑ ^ (T.hcm.a + β) * M ^ q
        = ENNReal.ofReal (C₁ ^ (T.hcm.a + s) * C₂ ^ (T.hcm.a + β)) *
            ((ENNReal.ofReal ((1 - ε₁) ^ 2 * (1 - ε₂ ^ 2)) / M) ^ q * M ^ q) *
            (eLpNorm f 1 T.hcm.measure ^ (T.hcm.a + s) * ‖f‖ₑ ^ (T.hcm.a + β)) := by ring
      _ = _ := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.div_mul_cancel hM0 hMt,
            ENNReal.ofReal_mul (Real.rpow_nonneg hC₁.le _),
            ENNReal.ofReal_mul (sq_nonneg (1 - ε₁)), ENNReal.mul_rpow_of_nonneg _ _ hq.le]; ring
  · rw [ENNReal.mul_rpow_of_nonneg (T.hcm.measure S) (T.hcm.measure F) hq.le]; ring

/-- Remark 3.13(1) (Eq. `(3.36)`, `main.tex:987-995`): signal-dependent lower bound on
$\mu(S)$ for $\varepsilon_1$-timelimited functions. -/
theorem exists_le_measure_of_isEpsTimelimited {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ {ε₁ : ℝ}, 0 ≤ ε₁ → ε₁ < 1 → ∀ {S : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → ∀ (f : Lp ℂ 2 T.hcm.measure), IsEpsTimelimited T.hcm.measure ε₁ S f →
        ENNReal.ofReal C *
          (eLpNorm f 1 T.hcm.measure / weightedL2ENorm T.hcm.measure β (T.transform f)) ^
            (2 * T.hcm.a / (T.hcm.a + β)) * ENNReal.ofReal ((1 - ε₁) ^ 2) ≤ T.hcm.measure S := by
  obtain ⟨C₁, hC₁, htl⟩ := T.exists_le_measure_rpow_mul_weightedL2ENorm_of_isEpsTimelimited hβ
  have ha := T.hcm.ha; refine ⟨C₁ ^ (2 * T.hcm.a / (T.hcm.a + β)), Real.rpow_pos_of_pos hC₁ _, ?_⟩
  intro ε₁ hε₁₀ hε₁ S hS f hf
  have hf_ne : f ≠ 0 := by
    rintro rfl; refine ((isEpsTimelimited_iff _ _ _ _).mp hf).2.1 (integral_eq_zero_of_ae ?_)
    exact (Lp.coeFn_zero ℂ 2 T.hcm.measure).mono fun _ hx ↦ by
      dsimp only; rw [hx, Pi.zero_apply, norm_zero]; rfl
  have he : ENNReal.ofReal ((1 - ε₁) ^ 2) ^ ((T.hcm.a + β) / (2 * T.hcm.a)) =
      ENNReal.ofReal ((1 - ε₁) ^ ((T.hcm.a + β) / T.hcm.a)) := by
    rw [← Real.rpow_two, ofReal_rpow_rpow (by linarith)]; congr 2; field_simp
  exact div_rpow_le_of_le_rpow_mul (2 * T.hcm.a / (T.hcm.a + β)) ((T.hcm.a + β) / (2 * T.hcm.a))
    (by positivity) (by field_simp) hC₁ (T.weightedL2ENorm_transform_pos β hf_ne).ne'
    (by rw [he]; exact htl hε₁₀ hε₁ hS f hf)

/-- Remark 3.13(2) (Eq. `(3.37)`, `main.tex:996-1005`): signal-dependent lower bound on
$\mu(F)$ for $\varepsilon_2$-bandlimited functions. -/
theorem exists_le_measure_of_isEpsBandlimited {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ {ε₂ : ℝ}, 0 ≤ ε₂ → ε₂ < 1 →
      ∀ {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F) (f : Lp ℂ 2 T.hcm.measure),
        Integrable f T.hcm.measure → T.IsEpsBandlimited ε₂ F hF f →
          ENNReal.ofReal C * (‖f‖ₑ / weightedL1ENorm T.hcm.measure s f) ^
            (2 * T.hcm.a / (T.hcm.a + s)) * ENNReal.ofReal (1 - ε₂ ^ 2) ≤ T.hcm.measure F := by
  obtain ⟨C₂, hC₂, hbl⟩ := T.exists_le_measure_rpow_mul_weightedL1ENorm_of_isEpsBandlimited hs
  have ha := T.hcm.ha; refine ⟨C₂ ^ (2 * T.hcm.a / (T.hcm.a + s)), Real.rpow_pos_of_pos hC₂ _, ?_⟩
  intro ε₂ hε₂₀ hε₂ F hF f hf_int hf
  exact div_rpow_le_of_le_rpow_mul (2 * T.hcm.a / (T.hcm.a + s)) ((T.hcm.a + s) / (2 * T.hcm.a))
    (by positivity) (by field_simp) hC₂
    (T.hcm.weightedL1ENorm_pos s ((T.isEpsBandlimited_iff ε₂ F hF f).mp hf).1).ne'
    (by rw [ENNReal.ofReal_rpow_of_pos (by nlinarith)]; exact hbl hε₂₀ hε₂ hF f hf_int hf)

/-- Remark 3.13(3) (Eq. `(3.38)`, `main.tex:1006-1015`): signal-dependent product lower
bound on $\mu(S)\,\mu(F)$ on $L^1 \cap L^2$. -/
theorem exists_le_measure_mul_of_mem_L1L2LocalizedSet {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    ∃ C > 0, ∀ {ε₁ ε₂ : ℝ}, 0 ≤ ε₁ → ε₁ < 1 → 0 ≤ ε₂ → ε₂ < 1 →
      ∀ {S F : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet S →
      ∀ (hF : MeasurableSet F) (f : Lp ℂ 2 T.hcm.measure), f ∈ T.L1L2LocalizedSet ε₁ ε₂ S F hF →
        ENNReal.ofReal C * ((eLpNorm f 1 T.hcm.measure ^ (T.hcm.a + s) * ‖f‖ₑ ^ (T.hcm.a + β)) /
            (weightedL1ENorm T.hcm.measure s f ^ (T.hcm.a + β) *
              weightedL2ENorm T.hcm.measure β (T.transform f) ^ (T.hcm.a + s))) ^
            (2 * T.hcm.a / ((T.hcm.a + β) * (T.hcm.a + s))) *
          ENNReal.ofReal ((1 - ε₁) ^ 2 * (1 - ε₂ ^ 2)) ≤ T.hcm.measure S * T.hcm.measure F := by
  obtain ⟨C, hC, hheis⟩ := T.exists_heisenberg_L1L2LocalizedSet hs hβ; have ha := T.hcm.ha
  let q := (T.hcm.a + s) * (T.hcm.a + β) / (2 * T.hcm.a); have hq : 0 < q := by positivity
  refine ⟨C ^ (2 * T.hcm.a / ((T.hcm.a + β) * (T.hcm.a + s))), Real.rpow_pos_of_pos hC _, ?_⟩
  intro ε₁ ε₂ hε₁₀ hε₁ hε₂₀ hε₂ S F hS hF f hf
  by_cases hMt : T.hcm.measure S * T.hcm.measure F = ∞; · rw [hMt]; exact le_top
  have hM0 : T.hcm.measure S * T.hcm.measure F ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr
    (mul_pos (mul_pos (pow_pos (inv_pos.mpr T.hcK) 2) (sq_pos_of_pos (by linarith)))
      (by nlinarith))) (T.le_measure_mul_of_mem_L1L2LocalizedSet hε₁ hε₂₀ hε₂ hS hF hf)).ne'
  have hf_ne : f ≠ 0 :=
    ((T.isEpsBandlimited_iff ε₂ F hF f).mp ((T.mem_L1L2LocalizedSet_iff _ _ _ _ _ _).mp hf).2).1
  have hW_ne : weightedL1ENorm T.hcm.measure s f ^ (T.hcm.a + β) *
      weightedL2ENorm T.hcm.measure β (T.transform f) ^ (T.hcm.a + s) ≠ 0 :=
    mul_ne_zero (ENNReal.rpow_pos_of_nonneg (T.hcm.weightedL1ENorm_pos s hf_ne)
      (by positivity)).ne' (ENNReal.rpow_pos_of_nonneg
      (T.weightedL2ENorm_transform_pos β hf_ne) (by positivity)).ne'
  refine div_rpow_le_of_le_rpow_mul (2 * T.hcm.a / ((T.hcm.a + β) * (T.hcm.a + s))) q
    (by positivity) (by dsimp [q]; field_simp) hC hW_ne ?_
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
    (hheis hε₁₀ hε₁ hε₂₀ hε₂ hS hF f hf) (zero_le : 0 ≤ (T.hcm.measure S * T.hcm.measure F) ^ q))
  let M := T.hcm.measure S * T.hcm.measure F
  let E := ENNReal.ofReal ((1 - ε₁) ^ 2 * (1 - ε₂ ^ 2))
  calc ENNReal.ofReal C * E ^ q *
          (eLpNorm f 1 T.hcm.measure ^ (T.hcm.a + s) * ‖f‖ₑ ^ (T.hcm.a + β))
      = ENNReal.ofReal C * ((E / M * M) ^ q) *
          (eLpNorm f 1 T.hcm.measure ^ (T.hcm.a + s) * ‖f‖ₑ ^ (T.hcm.a + β)) := by
        rw [ENNReal.div_mul_cancel hM0 hMt]
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]; ring

end FourierLikeTransform
end Papers.arxiv_1711_05418
