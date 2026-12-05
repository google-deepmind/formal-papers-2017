module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Mobini, Mohammadali Mohammadi, Himal
   A. Suraweera, Zhiguo Ding, "Full-duplex Multi-Antenna Relay Assisted Cooperative
   Non-Orthogonal Multiple Access", arXiv:1708.03919 (v1), https://arxiv.org/abs/1708.03919.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1708_03919.ChannelModel
public import Papers.arxiv_1708_03919.SpatialModel
public import Papers.arxiv_1708_03919.PPPAndQuadrature
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Near-User Outage Probability under RNRF Selection (Section III-A)

Formalizes Section III-A of `arXiv:1708.03919v1` (Eqs. (13)–(19), Proposition 1, Corollary 1,
and Proposition 1 boundary errata counterexamples at $\tau_2 = a_{2,i} / a_{1,i}$) under standard
Lean axioms:
* Eqs. (13), (15)–(16): `rateThreshold`, `b₀Param`, `b₀Param_def`, `b₁Param`, `b₁Param_def`,
  `zetaParam`, `muParam`, `nearDecode_success_iff_gt_mu`, `nearDecode_outage_iff_le_mu`,
  `nearDecode_impossible_of_ratio_le`.
* Proposition 1, Eqs. (14), (17): `nearPointwiseOutage`, `integral_exp_nearPointwiseOutage`,
  `rnrfNearOutageIntegral`, `rnrfNearOutageIntegral_indep_theta_r`, `rnrfNearOutageTZF`,
  `rnrfNearOutage_prob_eq`, `rnrfNearOutage_randomBeamformer_prob_eq`, and
  `rnrfNearOutage_tzf_prob_eq`.
* Boundary errata at $\tau_2 = a_2 / a_1$: `prop1_boundary_zeta_eq_zero`,
  `prop1_boundary_true_outage_eq_one`, `prop1_boundary_naive_formula_lt_one`.
* Corollary 1, Eqs. (18)–(19): `nearDirectionalOutage`, `rnrfNearOutageBoundIntegral`,
  `rnrfNearOutageChebyshev`, `rnrfNearOutageBoundIntegral_neg_one_le_integral`,
  `rnrfNearOutageIntegral_le_boundIntegral_one`, and `tendsto_rnrfNearOutageChebyshev_atTop`.
-/

public section

namespace Papers.arxiv_1708_03919

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Real Topology Interval

/-! ### Section 1: Near-User SINR Threshold Parameters and Decoding Event Reduction -/

/-- Target SINR threshold $\tau = 2^{\mathcal{R}} - 1$ for target rate $\mathcal{R}$. -/
noncomputable def rateThreshold (rate : ℝ) : ℝ := (2 : ℝ) ^ rate - 1
theorem rateThreshold_def (rate : ℝ) : rateThreshold rate = (2 : ℝ) ^ rate - 1 := by rfl

/-- For any positive target rate $\mathcal{R} > 0$, `rateThreshold rate` is strictly positive. -/
theorem rateThreshold_pos {rate : ℝ} (hr : 0 < rate) : 0 < rateThreshold rate := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ rate := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hr
  unfold rateThreshold; linarith

/-- Scaled base-station power allocation parameter $b_0 = \rho_s a_2$ for the far-user symbol. -/
def b₀Param (ρ_s a₂ : ℝ) : ℝ := ρ_s * a₂
theorem b₀Param_def (ρ_s a₂ : ℝ) : b₀Param ρ_s a₂ = ρ_s * a₂ := by rfl

/-- Scaled base-station power allocation parameter $b_1 = \rho_s a_1$ for the near-user symbol. -/
def b₁Param (ρ_s a₁ : ℝ) : ℝ := ρ_s * a₁
theorem b₁Param_def (ρ_s a₁ : ℝ) : b₁Param ρ_s a₁ = ρ_s * a₁ := by rfl

/-- Auxiliary threshold parameter $\zeta = \frac{\rho_s a_2 - \rho_s a_1 \tau_2}{\tau_2}$. -/
noncomputable def zetaParam (ρ_s a₁ a₂ τ₂ : ℝ) : ℝ := (ρ_s * a₂ - ρ_s * a₁ * τ₂) / τ₂
theorem zetaParam_def (ρ_s a₁ a₂ τ₂ : ℝ) :
    zetaParam ρ_s a₁ a₂ τ₂ = (ρ_s * a₂ - ρ_s * a₁ * τ₂) / τ₂ := by rfl

/-- Combined near-user threshold parameter $\mu = \max(1 / \zeta, \tau_1 / (\rho_s a_1))$. -/
noncomputable def muParam (ρ_s a₁ a₂ τ₁ τ₂ : ℝ) : ℝ :=
  max (1 / zetaParam ρ_s a₁ a₂ τ₂) (τ₁ / (ρ_s * a₁))
theorem muParam_def (ρ_s a₁ a₂ τ₁ τ₂ : ℝ) :
    muParam ρ_s a₁ a₂ τ₁ τ₂ = max (1 / zetaParam ρ_s a₁ a₂ τ₂) (τ₁ / (ρ_s * a₁)) := by rfl

/-- In the feasible NOMA regime $0 < \tau_2 < a_2 / a_1$ with $\rho_s, a_1 > 0$, $\zeta > 0$. -/
theorem zetaParam_pos {ρ_s a₁ a₂ τ₂ : ℝ} (hρs : 0 < ρ_s) (ha₁ : 0 < a₁) (hτ₂ : 0 < τ₂)
    (hratio : τ₂ < a₂ / a₁) : 0 < zetaParam ρ_s a₁ a₂ τ₂ := by
  have hlt : a₁ * τ₂ < a₂ := by linarith [(lt_div_iff₀ ha₁).mp hratio]
  unfold zetaParam; rw [show ρ_s * a₂ - ρ_s * a₁ * τ₂ = ρ_s * (a₂ - a₁ * τ₂) by ring]
  exact div_pos (mul_pos hρs (sub_pos.mpr hlt)) hτ₂

/-- When $\rho_s, a_1, \tau_1 > 0$, the combined threshold parameter $\mu$ is strictly positive. -/
theorem muParam_pos {ρ_s a₁ a₂ τ₁ τ₂ : ℝ} (hρs : 0 < ρ_s) (ha₁ : 0 < a₁) (hτ₁ : 0 < τ₁) :
    0 < muParam ρ_s a₁ a₂ τ₁ τ₂ :=
  lt_of_lt_of_le (div_pos hτ₁ (mul_pos hρs ha₁)) (le_max_right _ _)

/-- In the infeasible regime $\tau_2 > a_2 / a_1$ with $\rho_s, a_1, \tau_2 > 0$, $\zeta < 0$. -/
theorem zetaParam_neg {ρ_s a₁ a₂ τ₂ : ℝ} (hρs : 0 < ρ_s) (ha₁ : 0 < a₁) (hτ₂ : 0 < τ₂)
    (hratio : a₂ / a₁ < τ₂) : zetaParam ρ_s a₁ a₂ τ₂ < 0 := by
  have hgt : a₂ < a₁ * τ₂ := by linarith [(div_lt_iff₀ ha₁).mp hratio]
  unfold zetaParam; rw [show ρ_s * a₂ - ρ_s * a₁ * τ₂ = ρ_s * (a₂ - a₁ * τ₂) by ring]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hρs (sub_neg.mpr hgt)) hτ₂

private lemma scaled_rpow_lt_iff {D c r α Y₁ : ℝ} (hc : 0 < c) (hr : 0 < r) :
    D < c * r ^ (-α) * Y₁ ↔ D * (1 / c) * r ^ α < Y₁ := by
  have hr_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hr_neg : 0 < r ^ (-α) := Real.rpow_pos_of_pos hr (-α)
  have hr_mul : r ^ (-α) * r ^ α = 1 := by rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  constructor <;> intro h
  · have h' := mul_lt_mul_of_pos_right h (mul_pos (inv_pos.mpr hc) hr_pos)
    have h2 : (c * r ^ (-α) * Y₁) * (c⁻¹ * r ^ α) = Y₁ := by
      calc (c * r ^ (-α) * Y₁) * (c⁻¹ * r ^ α) = Y₁ * ((c * c⁻¹) * (r ^ (-α) * r ^ α)) := by ring
        _ = Y₁ := by rw [mul_inv_cancel₀ hc.ne', hr_mul, mul_one, mul_one]
    rwa [show D * (1 / c) * r ^ α = D * (c⁻¹ * r ^ α) by rw [one_div]; ring, ← h2]
  · have h' := mul_lt_mul_of_pos_right h (mul_pos hc hr_neg)
    have h1 : D = (D * (1 / c) * r ^ α) * (c * r ^ (-α)) := by
      calc D = D * ((c⁻¹ * c) * (r ^ α * r ^ (-α))) := by
            rw [inv_mul_cancel₀ hc.ne', mul_comm (r ^ α), hr_mul, mul_one, mul_one]
        _ = (D * (1 / c) * r ^ α) * (c * r ^ (-α)) := by rw [one_div]; ring
    rwa [h1, ← show Y₁ * (c * r ^ (-α)) = c * r ^ (-α) * Y₁ by ring]

/-- In $0 < \tau_2 < a_2 / a_1$, joint successful decoding at the near user is equivalent to
$(\rho_r d^{-\alpha} Y_0 + 1) \mu r^\alpha < Y_1$. -/
theorem nearDecode_success_iff_gt_mu {ρ_s ρ_r a₁ a₂ τ₁ τ₂ r d α Y₁ Y₀ : ℝ}
    (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 < τ₂)
    (hratio : τ₂ < a₂ / a₁) (hr : 0 < r) (hd : 0 ≤ d) (hY₀ : 0 ≤ Y₀) :
    (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ r d α Y₁ Y₀ ∧
      τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ r d α Y₁ Y₀) ↔
      (ρ_r * d ^ (-α) * Y₀ + 1) * muParam ρ_s a₁ a₂ τ₁ τ₂ * r ^ α < Y₁ := by
  have hdpow : 0 ≤ d ^ (-α) := Real.rpow_nonneg hd (-α)
  have hD : 0 < ρ_r * d ^ (-α) * Y₀ + 1 := by positivity
  have hr_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hρa₁ : 0 < ρ_s * a₁ := mul_pos hρs ha₁
  have hzeta : 0 < zetaParam ρ_s a₁ a₂ τ₂ := zetaParam_pos hρs ha₁ hτ₂ hratio
  have hown_iff : τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ r d α Y₁ Y₀ ↔
      (ρ_r * d ^ (-α) * Y₀ + 1) * (τ₁ / (ρ_s * a₁)) * r ^ α < Y₁ := by
    rw [nearDecodeOwnSINR_def, lt_div_iff₀ hD,
      show (ρ_r * d ^ (-α) * Y₀ + 1) * (τ₁ / (ρ_s * a₁)) * r ^ α =
        (τ₁ * (ρ_r * d ^ (-α) * Y₀ + 1)) * (1 / (ρ_s * a₁)) * r ^ α by ring]
    exact scaled_rpow_lt_iff hρa₁ hr
  have hfar_iff_of_Y₁ (hY₁ : 0 ≤ Y₁) : τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ r d α Y₁ Y₀ ↔
      (ρ_r * d ^ (-α) * Y₀ + 1) * (1 / zetaParam ρ_s a₁ a₂ τ₂) * r ^ α < Y₁ := by
    rw [nearDecodeFarSINR_def,
      lt_div_iff₀ (by positivity : 0 < ρ_s * a₁ * r ^ (-α) * Y₁ + ρ_r * d ^ (-α) * Y₀ + 1)]
    have hsub_pos : 0 < ρ_s * a₂ - ρ_s * a₁ * τ₂ := by
      have h := mul_pos hzeta hτ₂; unfold zetaParam at h; rwa [div_mul_cancel₀ _ hτ₂.ne'] at h
    have hlin : τ₂ * (ρ_s * a₁ * r ^ (-α) * Y₁ + ρ_r * d ^ (-α) * Y₀ +
      1) < ρ_s * a₂ * r ^ (-α) * Y₁ ↔
        (τ₂ * (ρ_r * d ^ (-α) * Y₀ + 1)) * (1 / (ρ_s * a₂ - ρ_s * a₁ * τ₂)) * r ^ α < Y₁ := by
      rw [← scaled_rpow_lt_iff hsub_pos hr]; constructor <;> intro h <;> linarith
    rw [hlin, zetaParam_def, one_div_div]; constructor <;> intro h <;> convert h using 2 <;> ring
  have hmax_iff : (ρ_r * d ^ (-α) * Y₀ + 1) * muParam ρ_s a₁ a₂ τ₁ τ₂ * r ^ α < Y₁ ↔
      (ρ_r * d ^ (-α) * Y₀ + 1) * (1 / zetaParam ρ_s a₁ a₂ τ₂) * r ^ α < Y₁ ∧
        (ρ_r * d ^ (-α) * Y₀ + 1) * (τ₁ / (ρ_s * a₁)) * r ^ α < Y₁ := by
    unfold muParam
    have hreorg : ∀ x : ℝ, (ρ_r * d ^ (-α) * Y₀ + 1) * x * r ^ α =
        ((ρ_r * d ^ (-α) * Y₀ + 1) * r ^ α) * x := fun x ↦ by ring
    rw [hreorg _, hreorg _, hreorg _, mul_max_of_nonneg _ _ (mul_pos hD hr_pos).le, max_lt_iff]
  rw [hmax_iff, hown_iff]
  constructor <;> (rintro ⟨hfar, hown⟩; have hY₁ : 0 ≤ Y₁ := le_trans (by positivity) hown.le)
  · exact ⟨(hfar_iff_of_Y₁ hY₁).mp hfar, hown⟩
  · exact ⟨(hfar_iff_of_Y₁ hY₁).mpr hfar, hown⟩

/-- Complementary outage-event equivalence at the near user in $0 < \tau_2 < a_2 / a_1$. -/
theorem nearDecode_outage_iff_le_mu {ρ_s ρ_r a₁ a₂ τ₁ τ₂ r d α Y₁ Y₀ : ℝ}
    (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 < τ₂)
    (hratio : τ₂ < a₂ / a₁) (hr : 0 < r) (hd : 0 ≤ d) (hY₀ : 0 ≤ Y₀) :
    ¬ (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ r d α Y₁ Y₀ ∧
        τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ r d α Y₁ Y₀) ↔
      Y₁ ≤ (ρ_r * d ^ (-α) * Y₀ + 1) * muParam ρ_s a₁ a₂ τ₁ τ₂ * r ^ α := by
  rw [nearDecode_success_iff_gt_mu hρs hρr ha₁ hτ₁ hτ₂ hratio hr hd hY₀, not_lt]

/-- In the infeasible regime $a_2 / a_1 \le \tau_2$, the near user can never decode $x_{2,i}$. -/
theorem nearDecode_impossible_of_ratio_le {ρ_s ρ_r a₁ a₂ τ₁ τ₂ r d α Y₁ Y₀ : ℝ}
    (hρs : 0 ≤ ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hY₁ : 0 ≤ Y₁) (hY₀ : 0 ≤ Y₀) (hratio : a₂ / a₁ ≤ τ₂) :
    ¬ (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ r d α Y₁ Y₀ ∧
        τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ r d α Y₁ Y₀) := by
  rintro ⟨hfar, _⟩; linarith [nearDecodeFarSINR_lt_ratio (α := α) hρs hρr ha₁ ha₂ hr hd hY₁ hY₀]

/-! ### Section 2: Laplace Averaging and Proposition 1 on a Probability Space -/

private lemma one_sub_div_one_add_mem_unit {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) :
    0 ≤ 1 - a / (1 + b) ∧ 1 - a / (1 + b) ≤ 1 := by
  have h1 : 0 ≤ a / (1 + b) := div_nonneg ha0 (by linarith)
  have h2 : a / (1 + b) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma integral_const_pi (c : ℝ) : (∫ _ in (-Real.pi)..Real.pi, c) = 2 * Real.pi * c := by
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma intervalIntegrable_of_Ioc_bounds {f : ℝ → ℝ} {a b : ℝ} (C : ℝ) (hab : a ≤ b)
    (hm : Measurable f) (hb : ∀ x ∈ Set.Ioc a b, 0 ≤ f x ∧ f x ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    hm.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' measurableSet_Ioc]; refine ae_of_all _ fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hb x hx).1]; exact (hb x hx).2

/-- Conditional near-user outage kernel given polar coordinates $(r, \theta_i)$ after
averaging over $Y_1 \sim \mathrm{Exp}(1)$ and $Y_0 \sim \mathrm{Exp}(1/q_r)$. -/
noncomputable def nearPointwiseOutage (μ q_r ρ_r R₁ α r θ_r θ_i : ℝ) : ℝ :=
  1 - Real.exp (-μ * r ^ α) /
    (1 + q_r * ρ_r * μ * (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i)) ^ (-α / 2) * r ^ α)

theorem nearPointwiseOutage_def (μ q_r ρ_r R₁ α r θ_r θ_i : ℝ) :
    nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i = 1 - Real.exp (-μ * r ^ α) /
      (1 + q_r * ρ_r * μ *
        (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i)) ^ (-α / 2) * r ^ α) := by rfl

/-- Under perfect inter-user interference cancellation ($q_r = 0$), `nearPointwiseOutage` reduces
to the standard exponential CDF $1 - e^{-\mu r^\alpha}$. -/
@[simp, grind =]
theorem nearPointwiseOutage_zero_qr (μ ρ_r R₁ α r θ_r θ_i : ℝ) :
    nearPointwiseOutage μ 0 ρ_r R₁ α r θ_r θ_i = 1 - Real.exp (-μ * r ^ α) := by
  simp [nearPointwiseOutage]

/-- For nonnegative parameters $\mu, q_r, \rho_r, r \ge 0$, `nearPointwiseOutage` is in $[0, 1]$. -/
theorem nearPointwiseOutage_bounds {μ q_r ρ_r R₁ α r θ_r θ_i : ℝ}
    (hμ : 0 ≤ μ) (hq : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hr : 0 ≤ r) :
    0 ≤ nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i ∧
      nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i ≤ 1 := by
  unfold nearPointwiseOutage
  have hdist : 0 ≤ R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i) := by
    have h := relayUserDistSq_nonneg R₁ r θ_r θ_i; rw [relayUserDistSq_def] at h; linarith
  have := Real.rpow_nonneg hdist (-α / 2); have := Real.rpow_nonneg hr α
  exact one_sub_div_one_add_mem_unit (Real.exp_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith)) (by positivity)

private lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    (∫ y in Ioi (0 : ℝ), Real.exp (-(c * y))) = 1 / c := by
  have hcongr : (∫ y in Ioi (0 : ℝ), Real.exp (-(c * y))) =
      ∫ y in Ioi (0 : ℝ), y ^ ((1 : ℝ) - 1) * Real.exp (-(c * y)) :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [sub_self, Real.rpow_zero, one_mul]
  rw [hcongr, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul zero_lt_one hc, Real.Gamma_one, mul_one,
    Real.rpow_neg_one, one_div]

private lemma integral_Ioi_exp_laplace {q_r A B : ℝ} (hq : 0 < q_r) (hB : 0 ≤ B) :
    (∫ y in Ioi (0 : ℝ), (1 / q_r) * (1 - Real.exp (-(A + B * y))) * Real.exp (-y / q_r)) =
      1 - Real.exp (-A) / (1 + q_r * B) := by
  have hc1 : 0 < 1 / q_r := one_div_pos.mpr hq
  have hc2 : 0 < B + 1 / q_r := add_pos_of_nonneg_of_pos hB hc1
  have hint (c : ℝ) (hc : 0 < c) : IntegrableOn (fun y : ℝ ↦ Real.exp (-(c * y))) (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_one hc le_rfl).congr_fun
      (fun y _ ↦ by dsimp only; rw [sub_self, Real.rpow_zero, one_mul]) measurableSet_Ioi
  have hcongr :
      (∫ y in Ioi (0 : ℝ), (1 / q_r) * (1 - Real.exp (-(A + B * y))) * Real.exp (-y / q_r)) =
      ∫ y in Ioi (0 : ℝ), ((1 / q_r) * Real.exp (-((1 / q_r) * y)) -
        ((1 / q_r) * Real.exp (-A)) * Real.exp (-((B + 1 / q_r) * y))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hexp1 : Real.exp (-y / q_r) = Real.exp (-((1 / q_r) * y)) := by congr 1; ring
    have hexp2 : Real.exp (-(A + B * y)) * Real.exp (-((1 / q_r) * y)) =
        Real.exp (-A) * Real.exp (-((B + 1 / q_r) * y)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp1]; linear_combination -(1 / q_r) * hexp2
  rw [hcongr, integral_sub ((hint _ hc1).const_mul _) ((hint _ hc2).const_mul _),
    integral_const_mul, integral_const_mul, integral_Ioi_exp_neg_mul hc1,
    integral_Ioi_exp_neg_mul hc2]
  have hden_pos : 0 < 1 + q_r * B := by positivity
  field_simp [hq.ne', hden_pos.ne', hc2.ne']; ring

/-- Exact Laplace integral evaluation of the conditional near-user outage probability over the
exponential interference channel gain $Y_0 \sim \mathrm{Exp}(1/q_r)$ on $(0, \infty)$. -/
theorem integral_exp_nearPointwiseOutage {μ q_r ρ_r R₁ α r θ_r θ_i : ℝ}
    (hq : 0 < q_r) (hμ : 0 ≤ μ) (hρr : 0 ≤ ρ_r) (hr : 0 ≤ r)
    (hdist : 0 < R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i)) :
    (∫ y in Set.Ioi (0 : ℝ), (1 / q_r) *
      (1 - Real.exp (-(μ * (ρ_r * (relayUserDist R₁ r θ_r θ_i) ^ (-α) * y + 1) * r ^ α))) *
      Real.exp (-y / q_r)) = nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i := by
  have hd_eq : (relayUserDist R₁ r θ_r θ_i) ^ (-α) =
      (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i)) ^ (-α / 2) := by
    rw [relayUserDist_def,
      show R₁ ^ 2 + r ^ 2 - 2 * R₁ * r * Real.cos (θ_r - θ_i) =
        R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i) by ring,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hdist.le]; congr 1; ring
  let A : ℝ := μ * r ^ α
  let B : ℝ := ρ_r * μ * (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i)) ^ (-α / 2) * r ^ α
  have hB : 0 ≤ B := by
    dsimp [B]; have := Real.rpow_nonneg hdist.le (-α / 2); have := Real.rpow_nonneg hr α; positivity
  have hcongr : (∫ y in Set.Ioi (0 : ℝ), (1 / q_r) *
        (1 - Real.exp (-(μ * (ρ_r * (relayUserDist R₁ r θ_r θ_i) ^ (-α) * y + 1) * r ^ α))) *
        Real.exp (-y / q_r)) =
      ∫ y in Set.Ioi (0 : ℝ), (1 / q_r) * (1 - Real.exp (-(A + B * y))) * Real.exp (-y / q_r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [hd_eq]; dsimp only [A, B]; congr 2; ring
  rw [hcongr, integral_Ioi_exp_laplace hq hB]; unfold nearPointwiseOutage
  dsimp only [A, B]; congr 2 <;> ring

/-- Double polar integral expression for the RNRF near-user outage in $\tau_2 < a_2 / a_1$. -/
noncomputable def rnrfNearOutageIntegral (μ q_r ρ_r R₁ α θ_r : ℝ) : ℝ :=
  (1 / (Real.pi * R₁ ^ 2)) * ∫ r in (0 : ℝ)..R₁,
    (∫ θ_i in (-Real.pi)..Real.pi, nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) * r

theorem rnrfNearOutageIntegral_def (μ q_r ρ_r R₁ α θ_r : ℝ) :
    rnrfNearOutageIntegral μ q_r ρ_r R₁ α θ_r = (1 / (Real.pi * R₁ ^ 2)) *
      ∫ r in (0 : ℝ)..R₁,
        (∫ θ_i in (-Real.pi)..Real.pi, nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) * r := by rfl

/-- Rotational invariance of `rnrfNearOutageIntegral`: integrating over $\theta_i \in [-\pi, \pi]$
eliminates dependence on the relay angle $\theta_r$. -/
theorem rnrfNearOutageIntegral_indep_theta_r (μ q_r ρ_r R₁ α θ_r : ℝ) :
    rnrfNearOutageIntegral μ q_r ρ_r R₁ α θ_r =
      rnrfNearOutageIntegral μ q_r ρ_r R₁ α 0 := by
  rw [rnrfNearOutageIntegral_def, rnrfNearOutageIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  congr 1
  let g : ℝ → ℝ := fun t ↦ nearPointwiseOutage μ q_r ρ_r R₁ α r 0 t
  have hper : Function.Periodic g (2 * Real.pi) := fun t ↦ by
    dsimp [g]
    unfold nearPointwiseOutage
    rw [show (0 : ℝ) - (t + 2 * Real.pi) = (0 - t) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
  have harg : (fun θ_i ↦ nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) =
      fun θ_i ↦ g (θ_i - θ_r) := by
    funext θ_i
    dsimp [g]
    unfold nearPointwiseOutage
    rw [show (0 : ℝ) - (θ_i - θ_r) = θ_r - θ_i by ring]
  rw [harg, intervalIntegral.integral_comp_sub_right g θ_r,
    show Real.pi - θ_r = (-Real.pi - θ_r) + 2 * Real.pi by ring,
    hper.intervalIntegral_add_eq (-Real.pi - θ_r) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]

/-- Repaired piecewise RNRF near-user outage probability under TZF beamforming using the strict
NOMA feasibility threshold $\tau_2 < a_2 / a_1$. -/
noncomputable def rnrfNearOutageTZF (ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ) : ℝ :=
  if τ₂ < a₂ / a₁ then rnrfNearOutageIntegral (muParam ρ_s a₁ a₂ τ₁ τ₂) q_r ρ_r R₁ α θ_r else 1

theorem rnrfNearOutageTZF_def (ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ) :
    rnrfNearOutageTZF ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r =
      if τ₂ < a₂ / a₁ then
        rnrfNearOutageIntegral (muParam ρ_s a₁ a₂ τ₁ τ₂) q_r ρ_r R₁ α θ_r else 1 := by rfl

/-- In $\tau_2 < a_2 / a_1$, `rnrfNearOutageTZF` equals `rnrfNearOutageIntegral`. -/
theorem rnrfNearOutageTZF_of_lt {ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ} (h : τ₂ < a₂ / a₁) :
    rnrfNearOutageTZF ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r =
      rnrfNearOutageIntegral (muParam ρ_s a₁ a₂ τ₁ τ₂) q_r ρ_r R₁ α θ_r := by
  rw [rnrfNearOutageTZF_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- In $a_2 / a_1 \le \tau_2$, `rnrfNearOutageTZF` equals $1$. -/
theorem rnrfNearOutageTZF_of_ge {ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ} (h : a₂ / a₁ ≤ τ₂) :
    rnrfNearOutageTZF ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r = 1 := by
  rw [rnrfNearOutageTZF_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)]

private noncomputable def nearDiscKernel (μ q_r ρ_r R₁ α θ_r : ℝ)
    (pt : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - Real.exp (-μ * ‖pt‖ ^ α) /
    (1 + q_r * ρ_r * μ * (dist (polarPoint R₁ θ_r) pt) ^ (-α) * ‖pt‖ ^ α)

private lemma nearDiscKernel_polarPoint {μ q_r ρ_r R₁ α r : ℝ} (hr : 0 ≤ r) (hlt : r < R₁)
    (θ_r θ_i : ℝ) :
    nearDiscKernel μ q_r ρ_r R₁ α θ_r (polarPoint r θ_i) =
      nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i := by
  unfold nearDiscKernel nearPointwiseOutage
  rw [norm_polarPoint hr, dist_polarPoint_eq_relayUserDist]
  have hdist_sq : 0 < R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i) := by
    have h1 := (sub_pos_and_le_relayUserDist hr hlt θ_r θ_i).1
    have h2 := sub_sq_le_relayUserDistSq (le_trans hr hlt.le) hr θ_r θ_i
    rw [relayUserDistSq_def] at h2; nlinarith
  rw [relayUserDist_def,
    show R₁ ^ 2 + r ^ 2 - 2 * R₁ * r * Real.cos (θ_r - θ_i) =
      R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i) by ring,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hdist_sq.le]; congr 4; ring

private lemma nearDiscKernel_bounds {μ q_r ρ_r R₁ α θ_r : ℝ}
    (hμ : 0 ≤ μ) (hq : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (pt : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ nearDiscKernel μ q_r ρ_r R₁ α θ_r pt ∧ nearDiscKernel μ q_r ρ_r R₁ α θ_r pt ≤ 1 := by
  unfold nearDiscKernel
  have := Real.rpow_nonneg (dist_nonneg (x := polarPoint R₁ θ_r) (y := pt)) (-α)
  have := Real.rpow_nonneg (norm_nonneg pt) α
  exact one_sub_div_one_add_mem_unit (Real.exp_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith)) (by positivity)

private lemma exp_prod_outage_slice_measureReal {μ q_r ρ_r d r α : ℝ}
    (hμ : 0 < μ) (hq : 0 < q_r) (hρr : 0 ≤ ρ_r) (hd : 0 ≤ d) (hr : 0 < r) :
    ((expMeasure 1).prod (expMeasure (1 / q_r))).real
        {q : ℝ × ℝ | q.1 ≤ (ρ_r * d ^ (-α) * q.2 + 1) * μ * r ^ α} =
      1 - Real.exp (-μ * r ^ α) / (1 + q_r * ρ_r * μ * d ^ (-α) * r ^ α) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure (1 / q_r)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hq)
  have : IsProbabilityMeasure ((expMeasure (1 : ℝ)).prod (expMeasure (1 / q_r))) :=
    Measure.prod.instIsProbabilityMeasure _ _
  let S : Set (ℝ × ℝ) := {q | q.1 ≤ (ρ_r * d ^ (-α) * q.2 + 1) * μ * r ^ α}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_fst (by fun_prop)
  have hdpow : 0 ≤ d ^ (-α) := Real.rpow_nonneg hd (-α)
  have hrpow : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  let g : ℝ → ℝ := fun y₀ ↦ 1 - Real.exp (-((ρ_r * d ^ (-α) * y₀ + 1) * μ * r ^ α))
  have hg_ae : ∀ᵐ y₀ ∂(expMeasure (1 / q_r)), 0 ≤ g y₀ ∧ g y₀ ≤ 1 := by
    filter_upwards [ae_pos_expMeasure (1 / q_r)] with y₀ (hy₀ : 0 < y₀)
    have hu_nn : 0 ≤ (ρ_r * d ^ (-α) * y₀ + 1) * μ * r ^ α := by positivity
    dsimp [g]; exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),
      sub_le_self _ (Real.exp_nonneg _)⟩
  have hg_int : Integrable g (expMeasure (1 / q_r)) :=
    Integrable.of_bound (by dsimp [g]; fun_prop : Measurable g).aestronglyMeasurable 1
      (hg_ae.mono fun y₀ ⟨h0, h1⟩ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  have hprod_eq : ((expMeasure (1 : ℝ)).prod (expMeasure (1 / q_r))) S =
      ENNReal.ofReal (∫ y₀, g y₀ ∂expMeasure (1 / q_r)) := by
    rw [Measure.prod_apply_symm hS_meas,
      ofReal_integral_eq_lintegral_ofReal hg_int (hg_ae.mono fun _ h ↦ h.1)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_expMeasure (1 / q_r)] with y₀ (hy₀ : 0 < y₀)
    have hu_nn : 0 ≤ (ρ_r * d ^ (-α) * y₀ + 1) * μ * r ^ α := by positivity
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
      show (fun y₁ ↦ (y₁, y₀)) ⁻¹' S = Set.Iic ((ρ_r * d ^ (-α) * y₀ + 1) * μ * r ^ α) from rfl,
      ← Measure.real_def, measureReal_Iic_expMeasure_eq zero_lt_one hu_nn, one_mul]
  rw [Measure.real_def, hprod_eq,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (hg_ae.mono fun _ h ↦ h.1)),
    integral_expMeasure_eq_integral_Ioi (one_div_pos.mpr hq)]
  have hcongr : (∫ y₀ in Ioi (0 : ℝ), ((1 / q_r) * Real.exp (-((1 / q_r) * y₀))) • g y₀) =
      ∫ y₀ in Ioi (0 : ℝ), (1 / q_r) * (1 - Real.exp (-((μ * r ^ α) +
        (ρ_r * μ * d ^ (-α) * r ^ α) * y₀))) * Real.exp (-y₀ / q_r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y₀ _ ↦ ?_
    simp only [smul_eq_mul, g]
    rw [show -((1 / q_r) * y₀) = -y₀ / q_r by ring,
      show -((ρ_r * d ^ (-α) * y₀ + 1) * μ * r ^ α) =
        -((μ * r ^ α) + (ρ_r * μ * d ^ (-α) * r ^ α) * y₀) by ring]; ring
  rw [hcongr, integral_Ioi_exp_laplace hq (by positivity)]; congr 2 <;> ring

private lemma rnrfNearOutage_prob_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ}
    (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hq : 0 < q_r) (hR₁ : 0 < R₁)
    {x : Ω → EuclideanSpace ℝ (Fin 2)} {Y₁ Y₀ : Ω → ℝ}
    (hY₁_nn : ∀ ω, 0 ≤ Y₁ ω) (hY₀_nn : ∀ ω, 0 ≤ Y₀ ω)
    (hjoint : HasLaw (fun ω ↦ (x ω, (Y₁ ω, Y₀ ω)))
      ((uniformDiscMeasure R₁).prod ((expMeasure 1).prod (expMeasure (1 / q_r)))) P) :
    P.real {ω | ¬ (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ ‖x ω‖
          (dist (polarPoint R₁ θ_r) (x ω)) α (Y₁ ω) (Y₀ ω) ∧
        τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ ‖x ω‖
          (dist (polarPoint R₁ θ_r) (x ω)) α (Y₁ ω) (Y₀ ω))} =
      rnrfNearOutageTZF ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r := by
  rcases lt_or_ge τ₂ (a₂ / a₁) with hratio | hratio
  · rw [rnrfNearOutageTZF_of_lt hratio]
    set μ : ℝ := muParam ρ_s a₁ a₂ τ₁ τ₂
    have hμ : 0 < μ := muParam_pos hρs ha₁ hτ₁
    let E : Set (EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ)) :=
      {p | ¬ (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ ‖p.1‖
          (dist (polarPoint R₁ θ_r) p.1) α p.2.1 p.2.2 ∧
        τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ ‖p.1‖
          (dist (polarPoint R₁ θ_r) p.1) α p.2.1 p.2.2)}
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
        nearDecodeFarSINR ρ_s ρ_r a₁ a₂ ‖p.1‖ (dist (polarPoint R₁ θ_r) p.1) α p.2.1 p.2.2) := by
      simp_rw [nearDecodeFarSINR_def]; fun_prop
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
        nearDecodeOwnSINR ρ_s ρ_r a₁ ‖p.1‖ (dist (polarPoint R₁ θ_r) p.1) α p.2.1 p.2.2) := by
      simp_rw [nearDecodeOwnSINR_def]; fun_prop
    have hE_meas : MeasurableSet E :=
      ((measurableSet_lt measurable_const hm1).inter (measurableSet_lt measurable_const hm2)).compl
    have : IsProbabilityMeasure (uniformDiscMeasure R₁) :=
      isProbabilityMeasure_uniformDiscMeasure hR₁
    have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
    have : IsProbabilityMeasure (expMeasure (1 / q_r)) :=
      isProbabilityMeasure_expMeasure (one_div_pos.mpr hq)
    have : IsProbabilityMeasure ((expMeasure (1 : ℝ)).prod (expMeasure (1 / q_r))) :=
      Measure.prod.instIsProbabilityMeasure _ _
    have : IsProbabilityMeasure
        ((uniformDiscMeasure R₁).prod ((expMeasure 1).prod (expMeasure (1 / q_r)))) :=
      Measure.prod.instIsProbabilityMeasure _ _
    have hk_meas : Measurable (nearDiscKernel μ q_r ρ_r R₁ α θ_r) := by
      unfold nearDiscKernel; fun_prop
    have hk_int : Integrable (nearDiscKernel μ q_r ρ_r R₁ α θ_r) (uniformDiscMeasure R₁) :=
      Integrable.of_bound hk_meas.aestronglyMeasurable 1 (ae_of_all _ fun pt ↦ by
        obtain ⟨h0, h1⟩ := nearDiscKernel_bounds hμ.le hq.le hρr pt
        rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
    have hae_q2 : ∀ᵐ q : ℝ × ℝ ∂(expMeasure 1).prod (expMeasure (1 / q_r)), 0 < q.2 := by
      rw [ae_iff, show {q : ℝ × ℝ | ¬0 < q.2} = Set.univ ×ˢ {y₀ : ℝ | ¬0 < y₀} by ext q; simp,
        Measure.prod_prod, ae_iff.mp (ae_pos_expMeasure (1 / q_r)), mul_zero]
    have hprod_E : ((uniformDiscMeasure R₁).prod ((expMeasure 1).prod (expMeasure (1 / q_r)))) E =
        ENNReal.ofReal (∫ pt, nearDiscKernel μ q_r ρ_r R₁ α θ_r pt ∂uniformDiscMeasure R₁) := by
      rw [Measure.prod_apply hE_meas, ofReal_integral_eq_lintegral_ofReal hk_int
        (ae_of_all _ fun pt ↦ (nearDiscKernel_bounds hμ.le hq.le hρr pt).1)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_pos_norm_uniformDiscMeasure R₁] with pt ⟨hr_pos, _⟩
      have hslice_eq : Prod.mk pt ⁻¹' E =ᵐ[(expMeasure 1).prod (expMeasure (1 / q_r))]
          {q : ℝ × ℝ | q.1 ≤
            (ρ_r * (dist (polarPoint R₁ θ_r) pt) ^ (-α) * q.2 + 1) * μ * ‖pt‖ ^ α} := by
        filter_upwards [hae_q2] with q hq2
        change (¬(τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ ‖pt‖ (dist (polarPoint R₁ θ_r) pt) α q.1 q.2
            ∧ τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ ‖pt‖ (dist (polarPoint R₁ θ_r) pt) α q.1 q.2)) ↔
          q.1 ≤ (ρ_r * dist (polarPoint R₁ θ_r) pt ^ (-α) * q.2 + 1) * μ * ‖pt‖ ^ α
        exact nearDecode_outage_iff_le_mu hρs hρr ha₁ hτ₁.le hτ₂ hratio hr_pos
          (dist_nonneg (x := polarPoint R₁ θ_r) (y := pt)) hq2.le
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def,
        measureReal_congr hslice_eq,
        exp_prod_outage_slice_measureReal hμ hq hρr dist_nonneg hr_pos, nearDiscKernel]
    have hpre_eq : {ω | ¬ (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ ‖x ω‖
          (dist (polarPoint R₁ θ_r) (x ω)) α (Y₁ ω) (Y₀ ω) ∧
        τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ ‖x ω‖
          (dist (polarPoint R₁ θ_r) (x ω)) α (Y₁ ω) (Y₀ ω))} =
        (fun ω ↦ (x ω, (Y₁ ω, Y₀ ω))) ⁻¹' E := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, E]
    rw [hpre_eq, Measure.real_def,
      (Measure.map_apply_of_aemeasurable hjoint.aemeasurable hE_meas).symm.trans
        (congrFun (congrArg DFunLike.coe hjoint.map_eq) E), hprod_E,
      ENNReal.toReal_ofReal (integral_nonneg fun pt ↦ (nearDiscKernel_bounds hμ.le hq.le hρr pt).1)]
    have hk_intOn : IntegrableOn (nearDiscKernel μ q_r ρ_r R₁ α θ_r) (nearUserDisc R₁) volume :=
      IntegrableOn.of_bound (by rw [volume_nearUserDisc hR₁.le]; exact ENNReal.ofReal_lt_top)
        hk_meas.aestronglyMeasurable 1 (ae_of_all _ fun pt ↦ by
          obtain ⟨h0, h1⟩ := nearDiscKernel_bounds hμ.le hq.le hρr pt
          rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
    rw [integral_uniformDiscMeasure_eq_polar hR₁ hk_intOn, rnrfNearOutageIntegral_def]
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {r : ℝ | ¬r ≠ R₁} = 0)] with r hr_ne hr_mem
    rw [Set.uIoc_of_le hR₁.le] at hr_mem; congr 1
    exact intervalIntegral.integral_congr fun θ_i _ ↦
      nearDiscKernel_polarPoint hr_mem.1.le (lt_of_le_of_ne hr_mem.2 hr_ne) θ_r θ_i
  · rw [rnrfNearOutageTZF_of_ge hratio]
    have huniv : {ω | ¬ (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ ‖x ω‖
          (dist (polarPoint R₁ θ_r) (x ω)) α (Y₁ ω) (Y₀ ω) ∧
        τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ ‖x ω‖
          (dist (polarPoint R₁ θ_r) (x ω)) α (Y₁ ω) (Y₀ ω))} =
        Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact nearDecode_impossible_of_ratio_le (τ₁ := τ₁) (τ₂ := τ₂) (r := ‖x ω‖)
        (d := dist (polarPoint R₁ θ_r) (x ω)) (α := α) (Y₁ := Y₁ ω) (Y₀ := Y₀ ω)
        hρs.le hρr ha₁ ha₂ (norm_nonneg _) dist_nonneg (hY₁_nn ω) (hY₀_nn ω) hratio
    rw [huniv, probReal_univ]

/-- Proposition 1 (Eq. (14)): On any probability space with independent near-user uniform disc
location $x \sim \mathrm{Unif}(D_n)$, scalar Rayleigh fading $h_{1,i} \sim \mathcal{CN}(0, 1)$,
and residual interference vector $\mathbf{f}_{1,i} \sim \mathcal{CN}(0, q_r I_{N_T})$ projected
onto any unit beamformer $\|\mathbf{w}_t\| = 1$, the exact near-user outage probability equals
`rnrfNearOutageTZF`. -/
theorem rnrfNearOutage_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_T : ℕ} {ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ}
    (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hq : 0 < q_r) (hR₁ : 0 < R₁)
    (w_t : EuclideanSpace ℂ (Fin N_T)) (hw : ‖w_t‖ = 1)
    {x : Ω → EuclideanSpace ℝ (Fin 2)} (hx : HasLaw x (uniformDiscMeasure R₁) P)
    {h₁ : Ω → Fin 1 → ℂ}
    (hh₁ : HasLaw h₁ (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) P)
    {f₁ : Ω → Fin N_T → ℂ}
    (hf₁ : HasLaw f₁
      (properComplexGaussianMeasure 0 ((q_r : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ))) P)
    (hind_x_hf : IndepFun x (fun ω ↦ (h₁ ω, f₁ ω)) P) (hind_hf : IndepFun h₁ f₁ P) :
    P.real {ω | ¬ (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ ‖x ω‖
        (dist (polarPoint R₁ θ_r) (x ω)) α (‖h₁ ω 0‖ ^ 2) (‖f₁ ω ⬝ᵥ w_t.ofLp‖ ^ 2) ∧
      τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ ‖x ω‖
        (dist (polarPoint R₁ θ_r) (x ω)) α (‖h₁ ω 0‖ ^ 2) (‖f₁ ω ⬝ᵥ w_t.ofLp‖ ^ 2))} =
      rnrfNearOutageTZF ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r := by
  let g₁ : (Fin 1 → ℂ) → ℝ := fun z ↦ ‖z 0‖ ^ 2
  let g₀ : (Fin N_T → ℂ) → ℝ := fun f ↦ ‖f ⬝ᵥ w_t.ofLp‖ ^ 2
  have hg₁_m : Measurable g₁ := by dsimp [g₁]; fun_prop
  have hg₀_m : Measurable g₀ := by dsimp [g₀]; fun_prop
  have hY₁_law : HasLaw (fun ω ↦ g₁ (h₁ ω)) (expMeasure 1) P :=
    hasLaw_norm_sq_properComplexGaussian_one hh₁
  have hY₀_law : HasLaw (fun ω ↦ g₀ (f₁ ω)) (expMeasure (1 / q_r)) P :=
    hasLaw_norm_sq_dotProduct_unit_properComplexGaussian hq w_t hw hf₁
  have hY_prod : P.map (fun ω ↦ (g₁ (h₁ ω), g₀ (f₁ ω))) =
      (expMeasure 1).prod (expMeasure (1 / q_r)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hY₁_law.aemeasurable
      hY₀_law.aemeasurable).mp (hind_hf.comp hg₁_m hg₀_m), hY₁_law.map_eq, hY₀_law.map_eq]
  have hjoint : HasLaw (fun ω ↦ (x ω, (g₁ (h₁ ω), g₀ (f₁ ω))))
      ((uniformDiscMeasure R₁).prod ((expMeasure 1).prod (expMeasure (1 / q_r)))) P := by
    refine ⟨hx.aemeasurable.prodMk (hY₁_law.aemeasurable.prodMk hY₀_law.aemeasurable), ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable
      (hY₁_law.aemeasurable.prodMk hY₀_law.aemeasurable)).mp
      (hind_x_hf.comp measurable_id (hg₁_m.prodMap hg₀_m)), hx.map_eq, hY_prod]
  exact rnrfNearOutage_prob_eq_of_hasLaw hρs hρr ha₁ ha₂ hτ₁ hτ₂ hq hR₁
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) hjoint

/-- Near-user outage probability with an almost-surely unit random beamformer jointly independent
of the near-user location and channels: the exact outage probability equals
`rnrfNearOutageTZF`. -/
theorem rnrfNearOutage_randomBeamformer_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_T : ℕ} {ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ}
    (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hq : 0 < q_r) (hR₁ : 0 < R₁)
    {w_t : Ω → EuclideanSpace ℂ (Fin N_T)} (hw_meas : AEMeasurable w_t P)
    (hw_unit : ∀ᵐ ω ∂P, ‖w_t ω‖ = 1)
    {x : Ω → EuclideanSpace ℝ (Fin 2)} (hx : HasLaw x (uniformDiscMeasure R₁) P)
    {h₁ : Ω → Fin 1 → ℂ}
    (hh₁ : HasLaw h₁ (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) P)
    {f₁ : Ω → Fin N_T → ℂ}
    (hf₁ : HasLaw f₁
      (properComplexGaussianMeasure 0 ((q_r : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ))) P)
    (hind_x_h1 : IndepFun x h₁ P)
    (hind_xh1_f1 : IndepFun (fun ω ↦ (x ω, h₁ ω)) f₁ P)
    (hind_xh1f1_w : IndepFun (fun ω ↦ ((x ω, h₁ ω), f₁ ω)) w_t P) :
    P.real {ω | ¬ (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ ‖x ω‖
          (dist (polarPoint R₁ θ_r) (x ω)) α (‖h₁ ω 0‖ ^ 2) (‖f₁ ω ⬝ᵥ (w_t ω).ofLp‖ ^ 2) ∧
        τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ ‖x ω‖
          (dist (polarPoint R₁ θ_r) (x ω)) α (‖h₁ ω 0‖ ^ 2) (‖f₁ ω ⬝ᵥ (w_t ω).ofLp‖ ^ 2))} =
      rnrfNearOutageTZF ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r := by
  let μh : Measure (Fin 1 → ℂ) := properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let μZ : Measure (EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℂ)) := (uniformDiscMeasure R₁).prod μh
  have : IsProbabilityMeasure (uniformDiscMeasure R₁) :=
    isProbabilityMeasure_uniformDiscMeasure hR₁
  have : IsProbabilityMeasure μh := isProbabilityMeasure_properComplexGaussianMeasure _ _
  have : IsProbabilityMeasure μZ := Measure.prod.instIsProbabilityMeasure _ _
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure (1 / q_r)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hq)
  have hZ : HasLaw (fun ω ↦ (x ω, h₁ ω)) μZ P := by
    refine ⟨hx.aemeasurable.prodMk hh₁.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hh₁.aemeasurable).mp hind_x_h1,
      hx.map_eq, hh₁.map_eq]
  have hZY := hasLaw_prod_dotProduct_random_unit_properComplexGaussian hq hZ hf₁ hw_meas hw_unit
    hind_xh1_f1 hind_xh1f1_w
  let g₁ : (Fin 1 → ℂ) → ℝ := fun z ↦ ‖z 0‖ ^ 2
  have hg₁_m : Measurable g₁ := by dsimp [g₁]; fun_prop
  have hg₁_map : μh.map g₁ = expMeasure 1 :=
    (hasLaw_norm_sq_properComplexGaussian_one ⟨aemeasurable_id, Measure.map_id⟩).map_eq
  let φ₁ : (EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℂ)) × ℝ →
      (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ := Prod.map (Prod.map id g₁) id
  have hφ₁_m : Measurable φ₁ := (measurable_id.prodMap hg₁_m).prodMap measurable_id
  have hmap₁ : (μZ.prod (expMeasure (1 / q_r))).map φ₁ =
      ((uniformDiscMeasure R₁).prod (expMeasure 1)).prod (expMeasure (1 / q_r)) := by
    dsimp only [φ₁, μZ]
    rw [← Measure.map_prod_map ((uniformDiscMeasure R₁).prod μh) (expMeasure (1 / q_r))
        (measurable_id.prodMap hg₁_m) measurable_id,
      ← Measure.map_prod_map (uniformDiscMeasure R₁) μh measurable_id hg₁_m,
      Measure.map_id, Measure.map_id, hg₁_map]
  have hmap₂ :
      (((uniformDiscMeasure R₁).prod (expMeasure 1)).prod (expMeasure (1 / q_r))).map
          (⇑MeasurableEquiv.prodAssoc) =
        (uniformDiscMeasure R₁).prod ((expMeasure 1).prod (expMeasure (1 / q_r))) :=
    (measurePreserving_prodAssoc (uniformDiscMeasure R₁) (expMeasure 1)
      (expMeasure (1 / q_r))).map_eq
  have hjoint : HasLaw
      (fun ω ↦ (x ω, (‖h₁ ω 0‖ ^ 2, ‖f₁ ω ⬝ᵥ (w_t ω).ofLp‖ ^ 2)))
      ((uniformDiscMeasure R₁).prod ((expMeasure 1).prod (expMeasure (1 / q_r)))) P := by
    have h1 : HasLaw (fun ω ↦ ((x ω, ‖h₁ ω 0‖ ^ 2), ‖f₁ ω ⬝ᵥ (w_t ω).ofLp‖ ^ 2))
        (((uniformDiscMeasure R₁).prod (expMeasure 1)).prod (expMeasure (1 / q_r))) P :=
      HasLaw.comp ⟨hφ₁_m.aemeasurable, hmap₁⟩ hZY
    exact HasLaw.comp ⟨MeasurableEquiv.prodAssoc.measurable.aemeasurable, hmap₂⟩ h1
  exact rnrfNearOutage_prob_eq_of_hasLaw hρs hρr ha₁ ha₂ hτ₁ hτ₂ hq hR₁
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) hjoint

private lemma measurable_tzfProj_near {N_T : ℕ} :
    Measurable (fun p : EuclideanSpace ℂ (Fin N_T) × EuclideanSpace ℂ (Fin N_T) ↦
      tzfProj p.1 p.2) := by
  simp_rw [tzfProj_def]
  have hinner : Measurable
      (fun p : EuclideanSpace ℂ (Fin N_T) × EuclideanSpace ℂ (Fin N_T) ↦ inner ℂ p.1 p.2) :=
    continuous_inner.measurable
  have hnorm : Measurable
      (fun p : EuclideanSpace ℂ (Fin N_T) × EuclideanSpace ℂ (Fin N_T) ↦ (‖p.1‖ : ℂ) ^ 2) :=
    ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_fst)).pow 2).measurable
  exact measurable_snd.sub ((hinner.div hnorm).smul measurable_fst)

private lemma measurable_tzfBeamformerOfMatrix_near {N_R N_T : ℕ}
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) :
    Measurable (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦
      tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)) := by
  have heff : Measurable (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦
      effectiveSIChannel H_RR (WithLp.toLp 2 p.1)) := by
    simp_rw [effectiveSIChannel_def]
    have hmul : Measurable (fun z : Fin N_R → ℂ ↦ H_RR.conjTranspose.mulVec z) := by
      refine Measurable.of_eval fun j ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (measurable_pi_apply i)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin N_T ↦ ℂ)).measurable.comp
      (hmul.comp measurable_fst)
  have hstar : Measurable (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦
      (WithLp.toLp 2 (star p.2) : EuclideanSpace ℂ (Fin N_T))) := by
    have hcont : Continuous (fun z : Fin N_T → ℂ ↦ star z) :=
      continuous_pi fun i ↦ continuous_star.comp (continuous_apply i)
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin N_T ↦ ℂ)).comp
      (hcont.comp continuous_snd)).measurable
  have hproj : Measurable (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦
      tzfProj (effectiveSIChannel H_RR (WithLp.toLp 2 p.1)) (WithLp.toLp 2 (star p.2))) :=
    measurable_tzfProj_near.comp (heff.prodMk hstar)
  have hcoeff : Measurable (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦
      ((‖tzfProj (effectiveSIChannel H_RR (WithLp.toLp 2 p.1))
        (WithLp.toLp 2 (star p.2))‖ : ℂ)⁻¹)) :=
    (Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hproj)).inv
  have heq : (fun p : (Fin N_R → ℂ) × (Fin N_T → ℂ) ↦
        tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)) =
      fun p ↦ ((‖tzfProj (effectiveSIChannel H_RR (WithLp.toLp 2 p.1))
          (WithLp.toLp 2 (star p.2))‖ : ℂ)⁻¹) •
        tzfProj (effectiveSIChannel H_RR (WithLp.toLp 2 p.1)) (WithLp.toLp 2 (star p.2)) := by
    funext p
    simp only [tzfBeamformerOfMatrix_def, tzfBeamformer_def]
  rw [heq]
  exact hcoeff.smul hproj

/-- Near-user outage probability under the coupled matrix TZF beamformer
$\mathbf{w}_t^{\mathrm{ZF}}(\mathbf{H}_{RR}, \mathbf{h}_R, \mathbf{f}_2)$: for $N_T > 1$,
nonzero residual self-interference matrix $\mathbf{H}_{RR} \ne 0$, and relay fading channels
$(\mathbf{h}_R, \mathbf{f}_2)$ independent of the near-user location and channels, the exact
near-user outage probability equals `rnrfNearOutageTZF`. -/
theorem rnrfNearOutage_tzf_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_R N_T : ℕ} (hNT : 1 < N_T)
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (hH : H_RR ≠ 0)
    {ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ}
    (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hq : 0 < q_r) (hR₁ : 0 < R₁)
    {x : Ω → EuclideanSpace ℝ (Fin 2)} (hx : HasLaw x (uniformDiscMeasure R₁) P)
    {h₁ : Ω → Fin 1 → ℂ}
    (hh₁ : HasLaw h₁ (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) P)
    {f₁ : Ω → Fin N_T → ℂ}
    (hf₁ : HasLaw f₁
      (properComplexGaussianMeasure 0 ((q_r : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ))) P)
    {h_R : Ω → Fin N_R → ℂ}
    (hh_R : HasLaw h_R (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)) P)
    {f₂ : Ω → Fin N_T → ℂ}
    (hf₂ : HasLaw f₂ (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) P)
    (hind_x_h1 : IndepFun x h₁ P)
    (hind_xh1_f1 : IndepFun (fun ω ↦ (x ω, h₁ ω)) f₁ P)
    (hind_hRf₂ : IndepFun h_R f₂ P)
    (hind_near_relay : IndepFun (fun ω ↦ ((x ω, h₁ ω), f₁ ω)) (fun ω ↦ (h_R ω, f₂ ω)) P) :
    P.real {ω | ¬ (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ ‖x ω‖
          (dist (polarPoint R₁ θ_r) (x ω)) α (‖h₁ ω 0‖ ^ 2)
          (‖f₁ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
            (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2) ∧
        τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ ‖x ω‖
          (dist (polarPoint R₁ θ_r) (x ω)) α (‖h₁ ω 0‖ ^ 2)
          (‖f₁ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
            (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2))} =
      rnrfNearOutageTZF ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r := by
  have hw_m := measurable_tzfBeamformerOfMatrix_near H_RR
  have hw_aem : AEMeasurable
      (fun ω ↦ tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω)) (WithLp.toLp 2 (f₂ ω))) P :=
    hw_m.comp_aemeasurable (hh_R.aemeasurable.prodMk hf₂.aemeasurable)
  have hw_unit : ∀ᵐ ω ∂P,
      ‖tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω)) (WithLp.toLp 2 (f₂ ω))‖ = 1 :=
    ae_norm_tzfBeamformerOfMatrix_eq_one hNT H_RR hH hh_R hf₂ hind_hRf₂
  have hind_w : IndepFun (fun ω ↦ ((x ω, h₁ ω), f₁ ω))
      (fun ω ↦ tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω)) (WithLp.toLp 2 (f₂ ω))) P :=
    hind_near_relay.comp measurable_id hw_m
  exact rnrfNearOutage_randomBeamformer_prob_eq hρs hρr ha₁ ha₂ hτ₁ hτ₂ hq hR₁
    hw_aem hw_unit hx hh₁ hf₁ hind_x_h1 hind_xh1_f1 hind_w

/-! ### Section 3: Proposition 1 Boundary Errata Counterexamples at `τ₂ = a₂ / a₁` -/

/-- Boundary erratum witness 1: at $\tau_2 = a_2 / a_1$, the auxiliary parameter $\zeta$ vanishes,
causing $1 / \zeta$ in $\mu = \max(1/\zeta, \tau_1 / (\rho_s a_1))$ to divide by zero. -/
theorem prop1_boundary_zeta_eq_zero {ρ_s a₁ a₂ : ℝ} (ha₁ : a₁ ≠ 0) :
    zetaParam ρ_s a₁ a₂ (a₂ / a₁) = 0 := by
  unfold zetaParam; field_simp [ha₁]; ring

/-- Boundary erratum witness 2: at $\tau_2 = a_2 / a_1$, the true near-user outage probability is
identically $1$ on any probability space, contradicting Proposition 1's branch condition
$\tau_2 \le a_{2,i} / a_{1,i}$. -/
theorem prop1_boundary_true_outage_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_T : ℕ} {ρ_s ρ_r a₁ a₂ τ₁ R₁ α θ_r : ℝ}
    (hρs : 0 ≤ ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (w_t : EuclideanSpace ℂ (Fin N_T)) (x : Ω → EuclideanSpace ℝ (Fin 2))
    (h₁ : Ω → Fin 1 → ℂ) (f₁ : Ω → Fin N_T → ℂ) :
    P.real {ω | ¬ ((a₂ / a₁) < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ ‖x ω‖
        (dist (polarPoint R₁ θ_r) (x ω)) α (‖h₁ ω 0‖ ^ 2) (‖f₁ ω ⬝ᵥ w_t.ofLp‖ ^ 2) ∧
      τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ ‖x ω‖
        (dist (polarPoint R₁ θ_r) (x ω)) α (‖h₁ ω 0‖ ^ 2) (‖f₁ ω ⬝ᵥ w_t.ofLp‖ ^ 2))} = 1 := by
  have huniv : {ω | ¬ ((a₂ / a₁) < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ ‖x ω‖
        (dist (polarPoint R₁ θ_r) (x ω)) α (‖h₁ ω 0‖ ^ 2) (‖f₁ ω ⬝ᵥ w_t.ofLp‖ ^ 2) ∧
      τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ ‖x ω‖
        (dist (polarPoint R₁ θ_r) (x ω)) α (‖h₁ ω 0‖ ^ 2) (‖f₁ ω ⬝ᵥ w_t.ofLp‖ ^ 2))} =
      Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact nearDecode_impossible_of_ratio_le (τ₁ := τ₁) (τ₂ := a₂ / a₁) (r := ‖x ω‖)
      (d := dist (polarPoint R₁ θ_r) (x ω)) (α := α) (Y₁ := ‖h₁ ω 0‖ ^ 2)
      (Y₀ := ‖f₁ ω ⬝ᵥ w_t.ofLp‖ ^ 2) hρs hρr ha₁ ha₂ (norm_nonneg _) dist_nonneg
      (by positivity) (by positivity) le_rfl
  rw [huniv, probReal_univ]

private lemma integrableOn_nearPointwiseOutage_theta {μ q_r ρ_r R₁ α r θ_r : ℝ}
    (hμ : 0 ≤ μ) (hq : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hr : 0 ≤ r) :
    IntervalIntegrable (nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r) volume (-Real.pi) Real.pi :=
  intervalIntegrable_of_Ioc_bounds 1 (by linarith [Real.pi_pos])
    (by unfold nearPointwiseOutage; fun_prop)
    fun θ_i _ ↦ nearPointwiseOutage_bounds (θ_r := θ_r) (θ_i := θ_i) hμ hq hρr hr

private lemma integrableOn_nearPointwiseOutage_radial {μ q_r ρ_r R₁ α θ_r : ℝ}
    (hμ : 0 ≤ μ) (hq : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁) :
    IntervalIntegrable
      (fun r ↦ (∫ θ_i in (-Real.pi)..Real.pi, nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) * r)
      volume 0 R₁ := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hm_prod : Measurable (fun p : ℝ × ℝ ↦ nearPointwiseOutage μ q_r ρ_r R₁ α p.1 θ_r p.2) := by
    unfold nearPointwiseOutage; fun_prop
  have hm_in : StronglyMeasurable (fun r ↦ ∫ θ_i in (-Real.pi)..Real.pi,
      nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) := by
    simp_rw [intervalIntegral.integral_of_le hpi_le]
    exact StronglyMeasurable.integral_prod_right' hm_prod.stronglyMeasurable
  have hconst1 : (∫ _θ_i in (-Real.pi)..Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [integral_const_pi]; ring
  exact intervalIntegrable_of_Ioc_bounds (2 * Real.pi * R₁) hR₁.le
    (hm_in.mul stronglyMeasurable_id).measurable
    fun r hr ↦ ⟨mul_nonneg
      (intervalIntegral.integral_nonneg hpi_le fun _ _ ↦
        (nearPointwiseOutage_bounds hμ hq hρr hr.1.le).1) hr.1.le,
      mul_le_mul (by
        rw [← hconst1]
        exact intervalIntegral.integral_mono_on hpi_le
          (integrableOn_nearPointwiseOutage_theta hμ hq hρr hr.1.le) intervalIntegrable_const
          fun _ _ ↦ (nearPointwiseOutage_bounds hμ hq hρr hr.1.le).2)
        hr.2 hr.1.le (by positivity)⟩

private lemma nearKernel_antitone_distSq {μ q_r ρ_r r α d₁ d₂ : ℝ}
    (hμ : 0 ≤ μ) (hq : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hr : 0 ≤ r) (hα : 0 < α)
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) :
    1 - Real.exp (-μ * r ^ α) / (1 + q_r * ρ_r * μ * d₂ ^ (-α / 2) * r ^ α) ≤
      1 - Real.exp (-μ * r ^ α) / (1 + q_r * ρ_r * μ * d₁ ^ (-α / 2) * r ^ α) := by
  have hy : 0 < d₂ := lt_of_lt_of_le hd₁ hd₁₂
  have hrpow : d₂ ^ (-α / 2) ≤ d₁ ^ (-α / 2) := by
    rw [show -α / 2 = -(α / 2) by ring, Real.rpow_neg hy.le, Real.rpow_neg hd₁.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hd₁ _)).mpr
      (Real.rpow_le_rpow hd₁.le hd₁₂ (by positivity))
  have := Real.rpow_nonneg hy.le (-α / 2); have := Real.rpow_nonneg hr α
  have hden_le : 1 + q_r * ρ_r * μ * d₂ ^ (-α / 2) * r ^ α ≤
      1 + q_r * ρ_r * μ * d₁ ^ (-α / 2) * r ^ α := by
    have : 0 ≤ q_r * ρ_r * μ * r ^ α := by positivity
    nlinarith
  linarith [div_le_div_of_nonneg_left (Real.exp_nonneg (-μ * r ^ α)) (by positivity) hden_le]

/-- Boundary erratum witness 3: at $\tau_2 = a_2 / a_1$, the paper's unguarded double polar
integral `rnrfNearOutageIntegral` evaluates strictly below $1$, whereas the true outage
probability is $1$. -/
theorem prop1_boundary_naive_formula_lt_one {ρ_s ρ_r a₁ a₂ τ₁ q_r R₁ α θ_r : ℝ}
    (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (hτ₁ : 0 < τ₁)
    (hq : 0 ≤ q_r) (hR₁ : 0 < R₁) (hα : 0 < α) :
    rnrfNearOutageIntegral (muParam ρ_s a₁ a₂ τ₁ (a₂ / a₁)) q_r ρ_r R₁ α θ_r < 1 := by
  set μ : ℝ := muParam ρ_s a₁ a₂ τ₁ (a₂ / a₁)
  have hμ : 0 < μ := muParam_pos hρs ha₁ hτ₁
  let r₁ : ℝ := R₁ / 2
  have hr₁_pos : 0 < r₁ := half_pos hR₁
  have hr₁_lt : r₁ < R₁ := half_lt_self hR₁
  have hr₁_mem : r₁ ∈ Set.uIcc 0 R₁ := Set.uIcc_of_le hR₁.le ▸ ⟨hr₁_pos.le, hr₁_lt.le⟩
  let d_lo_sq : ℝ := r₁ ^ 2
  have hd_lo_pos : 0 < d_lo_sq := sq_pos_of_pos hr₁_pos
  let c : ℝ := Real.exp (-μ * R₁ ^ α) / (1 + q_r * ρ_r * μ * d_lo_sq ^ (-α / 2) * R₁ ^ α)
  have hc_pos : 0 < c := by
    have := Real.rpow_nonneg hd_lo_pos.le (-α / 2); have := Real.rpow_nonneg hR₁.le α
    exact div_pos (Real.exp_pos _) (by positivity)
  let g : ℝ → ℝ := fun r ↦
    (∫ θ_i in (-Real.pi)..Real.pi, nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) * r
  have hg_int : IntervalIntegrable g volume 0 R₁ :=
    integrableOn_nearPointwiseOutage_radial hμ.le hq hρr hR₁
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_int.mono_set (Set.uIcc_subset_uIcc_left hr₁_mem))
    (hg_int.mono_set (Set.uIcc_subset_uIcc_right hr₁_mem))
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hi1 : (∫ r in (0 : ℝ)..r₁, g r) ≤ ∫ r in (0 : ℝ)..r₁, (2 * Real.pi * (1 - c)) * r := by
    refine intervalIntegral.integral_mono_on hr₁_pos.le
      (hg_int.mono_set (Set.uIcc_subset_uIcc_left hr₁_mem))
      ((continuous_const.mul continuous_id').intervalIntegrable 0 r₁) fun r hr ↦ ?_
    dsimp [g]; refine mul_le_mul_of_nonneg_right ?_ hr.1
    rw [← integral_const_pi (1 - c)]
    refine intervalIntegral.integral_mono_on hpi_le
      (integrableOn_nearPointwiseOutage_theta hμ.le hq hρr hr.1) intervalIntegrable_const
      fun θ_i _ ↦ ?_
    have hdist_lo : d_lo_sq ≤ R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i) := by
      have h1 := sub_sq_le_relayUserDistSq hR₁.le hr.1 θ_r θ_i; rw [relayUserDistSq_def] at h1
      have h2 : d_lo_sq ≤ (R₁ - r) ^ 2 := by dsimp [d_lo_sq, r₁] at *; nlinarith [hr.2]
      linarith
    have hk_le := nearKernel_antitone_distSq (r := r) hμ.le hq hρr hr.1 hα hd_lo_pos hdist_lo
    unfold nearPointwiseOutage
    have hr_pow_le : r ^ α ≤ R₁ ^ α := Real.rpow_le_rpow hr.1 (le_trans hr.2 hr₁_lt.le) hα.le
    have hexp_le : Real.exp (-μ * R₁ ^ α) ≤ Real.exp (-μ * r ^ α) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hden_le : 1 + q_r * ρ_r * μ * d_lo_sq ^ (-α / 2) * r ^ α ≤
        1 + q_r * ρ_r * μ * d_lo_sq ^ (-α / 2) * R₁ ^ α := by
      have := Real.rpow_nonneg hd_lo_pos.le (-α / 2)
      have : 0 ≤ q_r * ρ_r * μ * d_lo_sq ^ (-α / 2) := by positivity
      nlinarith
    have := Real.rpow_nonneg hd_lo_pos.le (-α / 2); have := Real.rpow_nonneg hr.1 α
    have hdiv_ge : c ≤ Real.exp (-μ * r ^ α) / (1 + q_r * ρ_r * μ * d_lo_sq ^ (-α / 2) * r ^ α) :=
      div_le_div₀ (Real.exp_nonneg _) hexp_le (by positivity) hden_le
    linarith
  have hi2 : (∫ r in r₁..R₁, g r) ≤ ∫ r in r₁..R₁, (2 * Real.pi) * r := by
    refine intervalIntegral.integral_mono_on hr₁_lt.le
      (hg_int.mono_set (Set.uIcc_subset_uIcc_right hr₁_mem))
      ((continuous_const.mul continuous_id').intervalIntegrable r₁ R₁) fun r hr ↦ ?_
    have hr0 : 0 ≤ r := le_trans hr₁_pos.le hr.1
    dsimp [g]; refine mul_le_mul_of_nonneg_right ?_ hr0
    rw [← show (∫ _θ_i in (-Real.pi)..Real.pi, (1 : ℝ)) = 2 * Real.pi by
      rw [integral_const_pi]; ring]
    exact intervalIntegral.integral_mono_on hpi_le
      (integrableOn_nearPointwiseOutage_theta hμ.le hq hρr hr0) intervalIntegrable_const
      fun _ _ ↦ (nearPointwiseOutage_bounds hμ.le hq hρr hr0).2
  rw [intervalIntegral.integral_const_mul] at hi1 hi2
  rw [rnrfNearOutageIntegral_def, one_div_mul_eq_div, div_lt_one (by positivity)]
  have hsub_pos : 0 < Real.pi * c * r₁ ^ 2 := by positivity
  calc (∫ r in (0 : ℝ)..R₁, g r) = (∫ r in (0 : ℝ)..r₁, g r) + ∫ r in r₁..R₁, g r := hsplit.symm
    _ ≤ 2 * Real.pi * (1 - c) * (∫ x in (0 : ℝ)..r₁, x) + 2 * Real.pi * (∫ x in r₁..R₁, x) :=
      add_le_add hi1 hi2
    _ = Real.pi * R₁ ^ 2 - Real.pi * c * r₁ ^ 2 := by rw [integral_id, integral_id]; ring
    _ < Real.pi * R₁ ^ 2 := by linarith

/-! ### Section 4: Directional Bounds and Gauss-Chebyshev Quadrature (Corollary 1) -/

/-- Directional near-user radial outage kernel obtained by setting
$\cos(\theta_r - \theta_i) = \eta$ ($\eta = 1$ upper bound, $\eta = -1$ lower bound). -/
noncomputable def nearDirectionalOutage (μ q_r ρ_r R₁ α η r : ℝ) : ℝ :=
  1 - Real.exp (-μ * r ^ α) /
    (1 + q_r * ρ_r * μ * (R₁ ^ 2 + r ^ 2 - 2 * η * R₁ * r) ^ (-α / 2) * r ^ α)

theorem nearDirectionalOutage_def (μ q_r ρ_r R₁ α η r : ℝ) :
    nearDirectionalOutage μ q_r ρ_r R₁ α η r = 1 - Real.exp (-μ * r ^ α) /
      (1 + q_r * ρ_r * μ * (R₁ ^ 2 + r ^ 2 - 2 * η * R₁ * r) ^ (-α / 2) * r ^ α) := by rfl

/-- One-dimensional radial integral bound for the RNRF near-user outage probability. -/
noncomputable def rnrfNearOutageBoundIntegral (μ q_r ρ_r R₁ α η : ℝ) : ℝ :=
  (2 / R₁ ^ 2) * ∫ r in (0 : ℝ)..R₁, nearDirectionalOutage μ q_r ρ_r R₁ α η r * r

theorem rnrfNearOutageBoundIntegral_def (μ q_r ρ_r R₁ α η : ℝ) :
    rnrfNearOutageBoundIntegral μ q_r ρ_r R₁ α η =
      (2 / R₁ ^ 2) * ∫ r in (0 : ℝ)..R₁, nearDirectionalOutage μ q_r ρ_r R₁ α η r * r := by rfl

/-- $M$-point Gauss-Chebyshev quadrature approximation of `rnrfNearOutageBoundIntegral`. -/
noncomputable def rnrfNearOutageChebyshev (μ q_r ρ_r R₁ α η : ℝ) (M : ℕ) : ℝ :=
  (Real.pi / (2 * (M : ℝ))) * ∑ m ∈ Finset.Icc 1 M, Real.sqrt (1 - chebyshevNode M m ^ 2) *
    nearDirectionalOutage μ q_r ρ_r R₁ α η (nearChebyshevRadius R₁ M m) * (chebyshevNode M m + 1)

theorem rnrfNearOutageChebyshev_def (μ q_r ρ_r R₁ α η : ℝ) (M : ℕ) :
    rnrfNearOutageChebyshev μ q_r ρ_r R₁ α η M = (Real.pi / (2 * (M : ℝ))) *
      ∑ m ∈ Finset.Icc 1 M, Real.sqrt (1 - chebyshevNode M m ^ 2) *
        nearDirectionalOutage μ q_r ρ_r R₁ α η (nearChebyshevRadius R₁ M m) *
        (chebyshevNode M m + 1) := by rfl

/-- Pointwise angular lower bound ($\eta = -1$ maximizes relay-to-user distance). -/
theorem nearDirectionalOutage_neg_one_le_nearPointwiseOutage {μ q_r ρ_r R₁ α r : ℝ}
    (hμ : 0 ≤ μ) (hq : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hα : 0 < α) (hr : 0 ≤ r) (hlt : r < R₁)
    (θ_r θ_i : ℝ) :
    nearDirectionalOutage μ q_r ρ_r R₁ α (-1) r ≤
      nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i := by
  have hR₁ : 0 ≤ R₁ := le_trans hr hlt.le
  have hdist_lo : (R₁ - r) ^ 2 ≤ R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i) := by
    have h := sub_sq_le_relayUserDistSq hR₁ hr θ_r θ_i; rw [relayUserDistSq_def] at h; linarith
  have hdist_hi : R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i) ≤
      R₁ ^ 2 + r ^ 2 - 2 * (-1) * R₁ * r := by
    nlinarith [Real.neg_one_le_cos (θ_r - θ_i), mul_nonneg hR₁ hr]
  exact nearKernel_antitone_distSq hμ hq hρr hr hα
    (lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hlt)) hdist_lo) hdist_hi

/-- Pointwise angular upper bound ($\eta = 1$ minimizes relay-to-user distance). -/
theorem nearPointwiseOutage_le_nearDirectionalOutage_one {μ q_r ρ_r R₁ α r : ℝ}
    (hμ : 0 ≤ μ) (hq : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hα : 0 < α) (hr : 0 ≤ r) (hlt : r < R₁)
    (θ_r θ_i : ℝ) :
    nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i ≤
      nearDirectionalOutage μ q_r ρ_r R₁ α 1 r := by
  have hR₁ : 0 ≤ R₁ := le_trans hr hlt.le
  have h1_pos : 0 < R₁ ^ 2 + r ^ 2 - 2 * 1 * R₁ * r := by
    rw [show R₁ ^ 2 + r ^ 2 - 2 * 1 * R₁ * r = (R₁ - r) ^ 2 by ring]
    exact sq_pos_of_pos (sub_pos.mpr hlt)
  have hdist_lo : R₁ ^ 2 + r ^ 2 - 2 * 1 * R₁ * r ≤
      R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i) := by
    nlinarith [Real.cos_le_one (θ_r - θ_i), mul_nonneg hR₁ hr]
  exact nearKernel_antitone_distSq hμ hq hρr hr hα h1_pos hdist_lo

/-- Integrating `nearDirectionalOutage` over $\theta_i \in [-\pi, \pi]$ yields
`rnrfNearOutageBoundIntegral`. -/
theorem rnrfNearOutageBoundIntegral_eq_double_integral (μ q_r ρ_r R₁ α η : ℝ) :
    (1 / (Real.pi * R₁ ^ 2)) * (∫ r in (0 : ℝ)..R₁,
      (∫ _θ_i in (-Real.pi)..Real.pi, nearDirectionalOutage μ q_r ρ_r R₁ α η r) * r) =
      rnrfNearOutageBoundIntegral μ q_r ρ_r R₁ α η := by
  unfold rnrfNearOutageBoundIntegral
  have hinner : (∫ r in (0 : ℝ)..R₁,
        (∫ _θ_i in (-Real.pi)..Real.pi, nearDirectionalOutage μ q_r ρ_r R₁ α η r) * r) =
      (2 * Real.pi) * ∫ r in (0 : ℝ)..R₁, nearDirectionalOutage μ q_r ρ_r R₁ α η r * r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [integral_const_pi]; ring
  rw [hinner]; field_simp [Real.pi_ne_zero]

private lemma integrableOn_nearDirectionalOutage_theta_radial {μ q_r ρ_r R₁ α η : ℝ}
    (hμ : 0 ≤ μ) (hq : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁) (hη : η = -1 ∨ η = 1) :
    IntervalIntegrable
      (fun r ↦ (∫ _θ_i in (-Real.pi)..Real.pi, nearDirectionalOutage μ q_r ρ_r R₁ α η r) * r)
      volume 0 R₁ := by
  have hm : Measurable
      (fun r ↦ (∫ _θ_i in (-Real.pi)..Real.pi, nearDirectionalOutage μ q_r ρ_r R₁ α η r) * r) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]; unfold nearDirectionalOutage; fun_prop
  refine intervalIntegrable_of_Ioc_bounds (2 * Real.pi * R₁) hR₁.le hm fun r hr ↦ ?_
  have hsq : 0 ≤ R₁ ^ 2 + r ^ 2 - 2 * η * R₁ * r := by
    rcases hη with rfl | rfl
    · rw [show R₁ ^ 2 + r ^ 2 - 2 * (-1) * R₁ * r = (R₁ + r) ^ 2 by ring]; exact sq_nonneg _
    · rw [show R₁ ^ 2 + r ^ 2 - 2 * 1 * R₁ * r = (R₁ - r) ^ 2 by ring]; exact sq_nonneg _
  have := Real.rpow_nonneg hsq (-α / 2); have := Real.rpow_nonneg hr.1.le α
  have hker : 0 ≤ nearDirectionalOutage μ q_r ρ_r R₁ α η r ∧
      nearDirectionalOutage μ q_r ρ_r R₁ α η r ≤ 1 := by
    unfold nearDirectionalOutage
    exact one_sub_div_one_add_mem_unit (Real.exp_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [hr.1])) (by positivity)
  rw [integral_const_pi]
  refine ⟨mul_nonneg (mul_nonneg (by positivity) hker.1) hr.1.le, ?_⟩
  have hpi_le : 2 * Real.pi * nearDirectionalOutage μ q_r ρ_r R₁ α η r ≤ 2 * Real.pi * 1 :=
    mul_le_mul_of_nonneg_left hker.2 (by positivity)
  calc 2 * Real.pi * nearDirectionalOutage μ q_r ρ_r R₁ α η r * r ≤
        (2 * Real.pi * 1) * r := mul_le_mul_of_nonneg_right hpi_le hr.1.le
    _ = 2 * Real.pi * r := by ring
    _ ≤ 2 * Real.pi * R₁ := mul_le_mul_of_nonneg_left hr.2 (by positivity)

private lemma polar_double_integral_mono {R₁ : ℝ} {K₁ K₂ : ℝ → ℝ → ℝ} (hR₁ : 0 < R₁)
    (hint1 : IntervalIntegrable (fun r ↦ (∫ θ_i in (-Real.pi)..Real.pi, K₁ r θ_i) * r) volume 0 R₁)
    (hint2 : IntervalIntegrable (fun r ↦ (∫ θ_i in (-Real.pi)..Real.pi, K₂ r θ_i) * r) volume 0 R₁)
    (hk1 : ∀ r, 0 ≤ r → IntervalIntegrable (K₁ r) volume (-Real.pi) Real.pi)
    (hk2 : ∀ r, 0 ≤ r → IntervalIntegrable (K₂ r) volume (-Real.pi) Real.pi)
    (hle : ∀ r θ_i, 0 ≤ r → r < R₁ → K₁ r θ_i ≤ K₂ r θ_i) :
    (1 / (Real.pi * R₁ ^ 2)) * ∫ r in (0 : ℝ)..R₁, (∫ θ_i in (-Real.pi)..Real.pi, K₁ r θ_i) * r ≤
      (1 / (Real.pi * R₁ ^ 2)) * ∫ r in (0 : ℝ)..R₁, (∫ θ_i in (-Real.pi)..Real.pi,
        K₂ r θ_i) * r := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [intervalIntegral.integral_of_le hR₁.le, intervalIntegral.integral_of_le hR₁.le]
  refine integral_mono_ae hint1.1 hint2.1 ?_
  change ∀ᵐ r ∂volume.restrict (Set.Ioc 0 R₁), _
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_iff.mpr (by simp : volume {r : ℝ | ¬r ≠ R₁} = 0)] with r hr_ne hr_mem
  exact mul_le_mul_of_nonneg_right
    (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hk1 r hr_mem.1.le)
      (hk2 r hr_mem.1.le) fun θ_i _ ↦ hle r θ_i hr_mem.1.le (lt_of_le_of_ne hr_mem.2 hr_ne))
    hr_mem.1.le

/-- Corollary 1 lower bound (Eqs. (18)–(19), $\eta = -1$): `rnrfNearOutageBoundIntegral (-1)` bounds
`rnrfNearOutageIntegral` from below. -/
theorem rnrfNearOutageBoundIntegral_neg_one_le_integral {μ q_r ρ_r R₁ α θ_r : ℝ}
    (hμ : 0 ≤ μ) (hq : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁) (hα : 0 < α) :
    rnrfNearOutageBoundIntegral μ q_r ρ_r R₁ α (-1) ≤
      rnrfNearOutageIntegral μ q_r ρ_r R₁ α θ_r := by
  rw [← rnrfNearOutageBoundIntegral_eq_double_integral, rnrfNearOutageIntegral_def]
  exact polar_double_integral_mono hR₁
    (integrableOn_nearDirectionalOutage_theta_radial hμ hq hρr hR₁ (Or.inl rfl))
    (integrableOn_nearPointwiseOutage_radial hμ hq hρr hR₁)
    (fun _ _ ↦ intervalIntegrable_const)
      (fun _ hr ↦ integrableOn_nearPointwiseOutage_theta hμ hq hρr hr)
    fun r θ_i hr hlt ↦
      nearDirectionalOutage_neg_one_le_nearPointwiseOutage hμ hq hρr hα hr hlt θ_r θ_i

/-- Corollary 1 upper bound (Eqs. (18)–(19), $\eta = 1$): `rnrfNearOutageIntegral` is bounded
above by `rnrfNearOutageBoundIntegral 1`. -/
theorem rnrfNearOutageIntegral_le_boundIntegral_one {μ q_r ρ_r R₁ α θ_r : ℝ}
    (hμ : 0 ≤ μ) (hq : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁) (hα : 0 < α) :
    rnrfNearOutageIntegral μ q_r ρ_r R₁ α θ_r ≤
      rnrfNearOutageBoundIntegral μ q_r ρ_r R₁ α 1 := by
  rw [← rnrfNearOutageBoundIntegral_eq_double_integral, rnrfNearOutageIntegral_def]
  exact polar_double_integral_mono hR₁
    (integrableOn_nearPointwiseOutage_radial hμ hq hρr hR₁)
    (integrableOn_nearDirectionalOutage_theta_radial hμ hq hρr hR₁ (Or.inr rfl))
    (fun _ hr ↦ integrableOn_nearPointwiseOutage_theta hμ hq hρr hr)
      (fun _ _ ↦ intervalIntegrable_const)
    fun r θ_i hr hlt ↦ nearPointwiseOutage_le_nearDirectionalOutage_one hμ hq hρr hα hr hlt θ_r θ_i

/-- Affine substitution $r = (\phi + 1)\frac{R_1}{2}$ transforming `rnrfNearOutageBoundIntegral`
on $[0, R_1]$ into an integral over $[-1, 1]$. -/
theorem rnrfNearOutageBoundIntegral_eq_chebyshev_interval_integral {μ q_r ρ_r R₁ α η : ℝ}
    (hR₁ : R₁ ≠ 0) :
    rnrfNearOutageBoundIntegral μ q_r ρ_r R₁ α η = (1 / 2) * ∫ φ in (-1 : ℝ)..1,
      nearDirectionalOutage μ q_r ρ_r R₁ α η ((φ + 1) * (R₁ / 2)) * (φ + 1) := by
  unfold rnrfNearOutageBoundIntegral
  let f : ℝ → ℝ := fun r ↦ nearDirectionalOutage μ q_r ρ_r R₁ α η r * r
  have hc : R₁ / 2 ≠ 0 := div_ne_zero hR₁ two_ne_zero
  have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := (1 : ℝ))
    (d := R₁ / 2) f hc
  rw [show R₁ / 2 * (-1 : ℝ) + R₁ / 2 = 0 by ring,
    show R₁ / 2 * (1 : ℝ) + R₁ / 2 = R₁ by ring, smul_eq_mul] at hcomp
  have hint : (∫ r in (0 : ℝ)..R₁, f r) =
      (R₁ / 2) * ∫ φ in (-1 : ℝ)..1, f (R₁ / 2 * φ + R₁ / 2) := by
    have hmul := congrArg (fun x ↦ (R₁ / 2) * x) hcomp
    change (R₁ / 2) * ∫ x in (-1 : ℝ)..1, f (R₁ / 2 * x + R₁ / 2) =
      (R₁ / 2) * ((R₁ / 2)⁻¹ * ∫ x in (0 : ℝ)..R₁, f x) at hmul
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] at hmul; exact hmul.symm
  change (2 / R₁ ^ 2) * (∫ r in (0 : ℝ)..R₁, f r) = _
  rw [hint, ← mul_assoc, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  dsimp [f]; rw [show R₁ / 2 * φ + R₁ / 2 = (φ + 1) * (R₁ / 2) by ring]; field_simp [hR₁]

private lemma exists_continuousOn_chebyshev_ext {μ q_r ρ_r R₁ α η : ℝ}
    (hμ : 0 ≤ μ) (hq : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁) (hα : 0 < α)
    (hη : η = -1 ∨ η = 1) :
    ∃ hExt : ℝ → ℝ, ContinuousOn hExt (Set.Icc (-1) 1) ∧
      ∀ φ ∈ Set.Icc (-1 : ℝ) 1, φ < 1 → hExt φ =
        (1 / 2) * (nearDirectionalOutage μ q_r ρ_r R₁ α η ((φ + 1) * (R₁ / 2)) * (φ + 1)) := by
  let rOf : ℝ → ℝ := fun φ ↦ (φ + 1) * (R₁ / 2)
  have hr_cont : Continuous rOf := by dsimp [rOf]; fun_prop
  have hr_nn : ∀ φ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ rOf φ := fun φ hφ ↦ by dsimp [rOf]; nlinarith [hφ.1]
  have hr_pow : ContinuousOn (fun φ ↦ (rOf φ) ^ α) (Set.Icc (-1) 1) := fun φ _ ↦
    ((Real.continuousAt_rpow_const (rOf φ) α (Or.inr hα.le)).comp
      hr_cont.continuousAt).continuousWithinAt
  have hexp_c : ContinuousOn (fun φ ↦ Real.exp (-μ * (rOf φ) ^ α)) (Set.Icc (-1) 1) := fun φ hφ ↦
    Real.continuous_exp.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.mul (hr_pow φ hφ))
  rcases hη with rfl | rfl
  · refine ⟨fun φ ↦ (1 / 2) * (nearDirectionalOutage μ q_r ρ_r R₁ α (-1) (rOf φ) * (φ + 1)),
      ?_, fun _ _ _ ↦ rfl⟩
    have hbase_pos : ∀ φ ∈ Set.Icc (-1 : ℝ) 1,
        0 < R₁ ^ 2 + (rOf φ) ^ 2 - 2 * (-1) * R₁ * rOf φ := fun φ hφ ↦ by
      rw [show R₁ ^ 2 + (rOf φ) ^ 2 - 2 * (-1) * R₁ * rOf φ = (R₁ + rOf φ) ^ 2 by ring]
      exact sq_pos_of_pos (by linarith [hr_nn φ hφ])
    have hbase_c : Continuous (fun ψ : ℝ ↦
        R₁ ^ 2 + ((ψ + 1) * (R₁ / 2)) ^ 2 - 2 * (-1) * R₁ * ((ψ + 1) * (R₁ / 2))) := by
      fun_prop
    have hbase_pow : ContinuousOn
        (fun φ ↦ (R₁ ^ 2 + (rOf φ) ^ 2 - 2 * (-1) * R₁ * rOf φ) ^ (-α / 2)) (Set.Icc (-1) 1) :=
      fun φ hφ ↦ (hbase_c.continuousAt.rpow_const (Or.inl (hbase_pos φ hφ).ne')).continuousWithinAt
    have hden_c : ContinuousOn (fun φ ↦ 1 + q_r * ρ_r * μ *
        (R₁ ^ 2 + (rOf φ) ^ 2 - 2 * (-1) * R₁ * rOf φ) ^ (-α / 2) * (rOf φ) ^ α)
        (Set.Icc (-1) 1) := by fun_prop (disch := assumption)
    refine continuousOn_const.mul (ContinuousOn.mul ?_ (by fun_prop))
    unfold nearDirectionalOutage
    refine continuousOn_const.sub (hexp_c.div hden_c fun φ hφ ↦ ?_)
    have := Real.rpow_nonneg (hbase_pos φ hφ).le (-α / 2); have := Real.rpow_nonneg (hr_nn φ hφ) α
    positivity
  · by_cases hzero : q_r * ρ_r * μ = 0
    · refine ⟨fun φ ↦ (1 / 2) * ((1 - Real.exp (-μ * (rOf φ) ^ α)) * (φ + 1)),
        continuousOn_const.mul ((continuousOn_const.sub hexp_c).mul (by fun_prop)),
        fun φ _ _ ↦ by unfold nearDirectionalOutage; dsimp only [rOf]; simp [hzero]⟩
    · have hpos_p : 0 < q_r * ρ_r * μ := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
      let w : ℝ → ℝ := fun φ ↦ ((R₁ - rOf φ) ^ 2) ^ (α / 2)
      have hw_c : Continuous w := (Real.continuous_rpow_const (by positivity)).comp
        (by fun_prop : Continuous fun ψ ↦ (R₁ - rOf ψ) ^ 2)
      refine ⟨fun φ ↦ (1 / 2) * ((1 - (w φ * Real.exp (-μ * (rOf φ) ^ α)) /
          (w φ + q_r * ρ_r * μ * (rOf φ) ^ α)) * (φ + 1)), ?_, ?_⟩
      · have hden_c : ContinuousOn
            (fun φ ↦ w φ + q_r * ρ_r * μ * (rOf φ) ^ α) (Set.Icc (-1) 1) :=
          hw_c.continuousOn.add (continuousOn_const.mul hr_pow)
        refine continuousOn_const.mul (ContinuousOn.mul
          (continuousOn_const.sub ((hw_c.continuousOn.mul hexp_c).div hden_c ?_)) (by fun_prop))
        intro φ hφ; by_cases hφ1 : φ = 1
        · subst hφ1; have hr1 : rOf 1 = R₁ := by dsimp [rOf]; ring
          have hw0 : 0 ≤ w 1 := Real.rpow_nonneg (sq_nonneg _) _
          have : 0 < R₁ ^ α := Real.rpow_pos_of_pos hR₁ α
          rw [hr1]; linarith [show 0 < q_r * ρ_r * μ * R₁ ^ α by positivity]
        · have hltR : rOf φ < R₁ := by dsimp [rOf]; nlinarith [lt_of_le_of_ne hφ.2 hφ1]
          have hw_pos : 0 < w φ := Real.rpow_pos_of_pos (sq_pos_of_pos (sub_pos.mpr hltR)) _
          have h2 : 0 ≤ q_r * ρ_r * μ * (rOf φ) ^ α := by
            have := Real.rpow_nonneg (hr_nn φ hφ) α; positivity
          dsimp only [rOf] at h2; linarith
      · intro φ hφ hφ1
        have hltR : rOf φ < R₁ := by dsimp [rOf]; nlinarith
        have hsq_pos : 0 < (R₁ - rOf φ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hltR)
        have hw_pos : 0 < w φ := Real.rpow_pos_of_pos hsq_pos _
        have hw_inv : ((R₁ - rOf φ) ^ 2) ^ (-α / 2) = (w φ)⁻¹ := by
          dsimp [w]; rw [show -α / 2 = -(α / 2) by ring, Real.rpow_neg hsq_pos.le]
        unfold nearDirectionalOutage
        rw [show R₁ ^ 2 + (rOf φ) ^ 2 - 2 * 1 * R₁ * rOf φ = (R₁ - rOf φ) ^ 2 by ring, hw_inv]
        have hden_ne : w φ + q_r * ρ_r * μ * (rOf φ) ^ α ≠ 0 := by
          have := Real.rpow_nonneg (hr_nn φ hφ) α; positivity
        dsimp only [rOf]; field_simp [hw_pos.ne', hden_ne]

/-- Corollary 1 Gauss-Chebyshev convergence (Eqs. (18)–(19)): as $M \to \infty$,
`rnrfNearOutageChebyshev` converges to `rnrfNearOutageBoundIntegral` for $\eta \in \{-1, 1\}$. -/
theorem tendsto_rnrfNearOutageChebyshev_atTop {μ q_r ρ_r R₁ α η : ℝ}
    (hμ : 0 ≤ μ) (hq : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁) (hα : 0 < α)
    (hη : η ∈ ({-1, 1} : Set ℝ)) :
    Tendsto (rnrfNearOutageChebyshev μ q_r ρ_r R₁ α η) atTop
      (𝓝 (rnrfNearOutageBoundIntegral μ q_r ρ_r R₁ α η)) := by
  have hη' : η = -1 ∨ η = 1 := by simpa using hη
  obtain ⟨hExt, hcont, heq_lt⟩ := exists_continuousOn_chebyshev_ext hμ hq hρr hR₁ hα hη'
  have ht := tendsto_gaussChebyshevQuadrature hcont
  have hsum_eq : (fun M : ℕ ↦ (Real.pi / (M : ℝ)) *
        ∑ m ∈ Finset.Icc 1 M, Real.sqrt (1 - chebyshevNode M m ^ 2) * hExt (chebyshevNode M m)) =
      rnrfNearOutageChebyshev μ q_r ρ_r R₁ α η := by
    ext M; rw [rnrfNearOutageChebyshev_def,
      show Real.pi / (2 * (M : ℝ)) = (Real.pi / (M : ℝ)) * (1 / 2) by ring, mul_assoc]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    obtain ⟨hlo, hhi⟩ := chebyshevNode_strict_bounds hm.1 hm.2
    rw [heq_lt _ ⟨hlo.le, hhi.le⟩ hhi, nearChebyshevRadius_def]; ring
  have hint_eq : (∫ φ in (-1 : ℝ)..1, hExt φ) = rnrfNearOutageBoundIntegral μ q_r ρ_r R₁ α η := by
    rw [rnrfNearOutageBoundIntegral_eq_chebyshev_interval_integral hR₁.ne',
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {φ : ℝ | ¬φ ≠ (1 : ℝ)} = 0)] with φ hφ hmem
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hmem
    exact heq_lt φ ⟨hmem.1.le, hmem.2⟩ (lt_of_le_of_ne hmem.2 hφ)
  rwa [hsum_eq, hint_eq] at ht

end Papers.arxiv_1708_03919
