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

public import Papers.arxiv_1708_03919.NearestSelectionNear
public import Papers.arxiv_1708_03919.NearestSelectionFar
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytical Performance Comparison and Joint Non-Vacuity Witness (Section V)

Formalizes Section V of `arXiv:1708.03919v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
* First-order radial stochastic dominance (FOSD) of Nearest-Near Nearest-Far (NNNF) selection over
  Random-Near Random-Far (RNRF) selection (`nnnf_exp_convexity_ratio_gt`,
  `uniformDiscRadialCDF_lt_nearestNearRadialCDF`, `uniformRingRadialCDF_lt_nearestFarRadialCDF`).
* Strict outage probability superiority of NNNF over RNRF at both the near user and the far user
  (`nnnfNearOutageTZF_lt_rnrfNearOutageTZF`,
  `nnnfFarSecondHopIntegral_lt_rnrfFarSecondHopOutageIntegral`,
  `nnnfFarOutageTZF_lt_rnrfFarOutageTZF`).
* Monotonicity of near-user and far-user outage probabilities and nearest-user radial CDFs with
  respect to inter-user interference strength $q_r$, effective threshold $\mu$, target threshold
  $\tau_1$, and PPP user densities $\lambda_n, \lambda_f$ (`nearPointwiseOutage_mono_qr`,
  `rnrfNearOutageTZF_mono_qr`, `nnnfNearOutageTZF_mono_qr`, `nearPointwiseOutage_mono_mu`,
  `rnrfNearOutageIntegral_mono_mu`, `nnnfNearOutageIntegral_mono_mu`, `muParam_mono_tau1`,
  `rnrfNearOutageTZF_mono_tau1`, `nnnfNearOutageTZF_mono_tau1`, `nearestNearRadialCDF_mono_lam`,
  `nnnfNearOutageTZF_strictAnti_lam`, `nnnfFarOutageTZF_strictAnti_lam`).
* Concrete joint non-vacuity witnesses on a canonical product probability space instantiating all
  Section V benchmark parameters and verifying every standing, local, and coupled-TZF hypothesis
  simultaneously (`sectionV_benchmark_joint_nonvacuity`,
  `sectionV_benchmark_coupled_tzf_nonvacuity`).
-/

public section

namespace Papers.arxiv_1708_03919

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Real Topology InnerProductSpace Matrix

/-! ### Section 1: First-Order Radial Stochastic Dominance (FOSD) of NNNF over RNRF -/

/-- Strict concavity ratio inequality for $x \mapsto 1 - e^{-x}$: for $0 < t < T$,
$\frac{t}{T} < \frac{1 - e^{-t}}{1 - e^{-T}}$. -/
theorem nnnf_exp_convexity_ratio_gt {t T : ℝ} (ht : 0 < t) (htT : t < T) :
    t / T < (1 - Real.exp (-t)) / (1 - Real.exp (-T)) := by
  have hT : 0 < T := lt_trans ht htT
  have hdenT : 0 < 1 - Real.exp (-T) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  let φ : ℝ → ℝ := fun x ↦ T * (1 - Real.exp (-x)) - x * (1 - Real.exp (-T))
  let φ' : ℝ → ℝ := fun x ↦ T * Real.exp (-x) - (1 - Real.exp (-T))
  have hderiv : ∀ x : ℝ, HasDerivAt φ (φ' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y)) (Real.exp (-x)) x := by
      have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
      convert (hneg.exp).const_sub 1 using 1; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ y * (1 - Real.exp (-T))) (1 - Real.exp (-T)) x := by
      simpa using (hasDerivAt_id x).mul_const (1 - Real.exp (-T))
    convert (h1.const_mul T).sub h2 using 1
  have hcont : Continuous φ := by dsimp [φ]; fun_prop
  obtain ⟨c₁, hc₁, hslope₁⟩ :=
    exists_hasDerivAt_eq_slope φ φ' ht hcont.continuousOn (fun x _ ↦ hderiv x)
  obtain ⟨c₂, hc₂, hslope₂⟩ :=
    exists_hasDerivAt_eq_slope φ φ' htT hcont.continuousOn (fun x _ ↦ hderiv x)
  have hc_lt : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hφ'_lt : φ' c₂ < φ' c₁ := by
    dsimp [φ']
    have hexp : Real.exp (-c₂) < Real.exp (-c₁) := Real.exp_lt_exp.mpr (by linarith)
    nlinarith
  have hφ0 : φ 0 = 0 := by dsimp [φ]; simp
  have hφT : φ T = 0 := by dsimp [φ]; ring
  rw [hφ0, sub_zero, sub_zero] at hslope₁
  rw [hφT, zero_sub] at hslope₂
  have hlt_quot : -(φ t) / (T - t) < φ t / t := by linarith
  have hφt_pos : 0 < φ t := by
    by_contra hle
    push Not at hle
    have h1 : φ t / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle ht.le
    have h2 : 0 ≤ -(φ t) / (T - t) := div_nonneg (by linarith) (sub_nonneg.mpr htT.le)
    linarith
  rw [div_lt_div_iff₀ hT hdenT]
  dsimp [φ] at hφt_pos
  linarith

/-- Strict first-order radial stochastic dominance in the near-user disc $D_n$: for
$\lambda_n > 0$ and $0 < r < R_1$, $F_{D_n}(r) < F_{n^*}(r)$. -/
theorem uniformDiscRadialCDF_lt_nearestNearRadialCDF {lam_n R₁ r : ℝ}
    (hlam : 0 < lam_n) (hr : 0 < r) (hrR : r < R₁) :
    uniformDiscRadialCDF R₁ r < nearestNearRadialCDF lam_n R₁ r := by
  have hR₁ : 0 < R₁ := lt_trans hr hrR
  have hpi_lam : 0 < Real.pi * lam_n := mul_pos Real.pi_pos hlam
  have ht : 0 < Real.pi * lam_n * r ^ 2 := mul_pos hpi_lam (sq_pos_of_pos hr)
  have htT : Real.pi * lam_n * r ^ 2 < Real.pi * lam_n * R₁ ^ 2 :=
    mul_lt_mul_of_pos_left (sq_lt_sq.mpr (by rw [abs_of_pos hr, abs_of_pos hR₁]; exact hrR)) hpi_lam
  have hratio := nnnf_exp_convexity_ratio_gt ht htT
  rw [uniformDiscRadialCDF_def, nearestNearRadialCDF_def]
  have hquot : r ^ 2 / R₁ ^ 2 = (Real.pi * lam_n * r ^ 2) / (Real.pi * lam_n * R₁ ^ 2) := by
    field_simp [hpi_lam.ne', hR₁.ne']
  rw [hquot, show -Real.pi * lam_n * r ^ 2 = -(Real.pi * lam_n * r ^ 2) by ring,
    show -Real.pi * lam_n * R₁ ^ 2 = -(Real.pi * lam_n * R₁ ^ 2) by ring]
  exact hratio

/-- Strict first-order radial stochastic dominance in the far-user annulus $D_f$: for
$\lambda_f > 0$ and $0 \le R_2 < r < R_3$, $F_{D_f}(r) < F_{f^*}(r)$. -/
theorem uniformRingRadialCDF_lt_nearestFarRadialCDF {lam_f R₂ R₃ r : ℝ}
    (hlam : 0 < lam_f) (hR₂ : 0 ≤ R₂) (hr2 : R₂ < r) (hr3 : r < R₃) :
    uniformRingRadialCDF R₂ R₃ r < nearestFarRadialCDF lam_f R₂ R₃ r := by
  have hr : 0 < r := lt_of_le_of_lt hR₂ hr2
  have hR₃ : 0 < R₃ := lt_trans hr hr3
  have hpi_lam : 0 < Real.pi * lam_f := mul_pos Real.pi_pos hlam
  have hdiff_r : 0 < r ^ 2 - R₂ ^ 2 := by nlinarith
  have hdiff_R : r ^ 2 - R₂ ^ 2 < R₃ ^ 2 - R₂ ^ 2 := by nlinarith
  have ht : 0 < Real.pi * lam_f * (r ^ 2 - R₂ ^ 2) := mul_pos hpi_lam hdiff_r
  have htT : Real.pi * lam_f * (r ^ 2 - R₂ ^ 2) < Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2) :=
    mul_lt_mul_of_pos_left hdiff_R hpi_lam
  have hratio := nnnf_exp_convexity_ratio_gt ht htT
  rw [uniformRingRadialCDF_def, nearestFarRadialCDF_def]
  have hdiff_R_pos : 0 < R₃ ^ 2 - R₂ ^ 2 := lt_trans hdiff_r hdiff_R
  have hquot : (r ^ 2 - R₂ ^ 2) / (R₃ ^ 2 - R₂ ^ 2) =
      (Real.pi * lam_f * (r ^ 2 - R₂ ^ 2)) / (Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2)) := by
    field_simp [hpi_lam.ne', hdiff_R_pos.ne']
  rw [hquot, show -Real.pi * lam_f * (r ^ 2 - R₂ ^ 2) =
    -(Real.pi * lam_f * (r ^ 2 - R₂ ^ 2)) by ring,
    show -Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2) = -(Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2)) by ring]
  exact hratio

/-! ### Section 2: Strict Outage Superiority of NNNF over RNRF -/

/-- Monotone-likelihood-ratio expectation comparison: if two continuous probability densities $f_N$
and $f_U$ on $[a, b]$ ($a < b$) have strictly antitone ratio $h(r)$ on $[a, b]$ with
$f_N(r) = h(r) f_U(r)$ and $f_U(r) > 0$ on $(a, b)$, then for any function $g$ continuous on
$[a, b]$ and strictly monotone on $(a, b)$, $\int_a^b f_N(r) g(r)\, dr < \int_a^b f_U(r) g(r)\, dr$.
-/
private lemma integral_mul_lt_of_likelihoodRatio_strictAnti
    {fN fU h g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfN_cont : ContinuousOn fN (Set.Icc a b))
    (hfU_cont : ContinuousOn fU (Set.Icc a b))
    (hh_cont : ContinuousOn h (Set.Icc a b))
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hf_eq : ∀ r ∈ Set.Icc a b, fN r = h r * fU r)
    (hfU_pos : ∀ r ∈ Set.Ioo a b, 0 < fU r)
    (hh_anti : StrictAntiOn h (Set.Icc a b))
    (hg_mono : StrictMonoOn g (Set.Ioo a b))
    (hint_eq : ∫ r in a..b, fN r = ∫ r in a..b, fU r) :
    ∫ r in a..b, fN r * g r < ∫ r in a..b, fU r * g r := by
  have hdiff_int : ∫ r in a..b, (fU r - fN r) = 0 := by
    rw [intervalIntegral.integral_sub (hfU_cont.intervalIntegrable_of_Icc hab.le)
      (hfN_cont.intervalIntegrable_of_Icc hab.le), hint_eq, sub_self]
  have hfU_nn : ∀ r ∈ Set.Icc a b, 0 ≤ fU r := fun r hr ↦ by
    have : (𝓝[Set.Ioo a b] r).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ hr)
    exact ge_of_tendsto ((hfU_cont.continuousWithinAt hr).mono Set.Ioo_subset_Icc_self)
      (eventually_nhdsWithin_of_forall fun x hx ↦ (hfU_pos x hx).le)
  have h_ha_gt : 1 < h a := by
    by_contra hle; push Not at hle
    have hint_pos := intervalIntegral.integral_pos (f := fun r ↦ fU r - fN r) hab
      (hfU_cont.sub hfN_cont)
      (fun r hr ↦ by
        have hr_cc : r ∈ Set.Icc a b := ⟨hr.1.le, hr.2⟩
        have hh_le : h r ≤ 1 := le_trans (hh_anti.antitoneOn ⟨le_rfl, hab.le⟩ hr_cc hr.1.le) hle
        rw [hf_eq r hr_cc]; nlinarith [hfU_nn r hr_cc])
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by
        have hm : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
        have hh_lt : h ((a + b) / 2) < 1 :=
          lt_of_lt_of_le (hh_anti ⟨le_rfl, hab.le⟩ ⟨hm.1.le, hm.2.le⟩ hm.1) hle
        rw [hf_eq _ ⟨hm.1.le, hm.2.le⟩]; nlinarith [hfU_pos _ hm]⟩
    linarith
  have h_hb_lt : h b < 1 := by
    by_contra hge; push Not at hge
    have hdiff_int' : ∫ r in a..b, (fN r - fU r) = 0 := by
      rw [intervalIntegral.integral_sub (hfN_cont.intervalIntegrable_of_Icc hab.le)
        (hfU_cont.intervalIntegrable_of_Icc hab.le), hint_eq, sub_self]
    have hint_pos := intervalIntegral.integral_pos (f := fun r ↦ fN r - fU r) hab
      (hfN_cont.sub hfU_cont)
      (fun r hr ↦ by
        have hr_cc : r ∈ Set.Icc a b := ⟨hr.1.le, hr.2⟩
        have hh_ge : 1 ≤ h r := le_trans hge (hh_anti.antitoneOn hr_cc ⟨hab.le, le_rfl⟩ hr.2)
        rw [hf_eq r hr_cc]; nlinarith [hfU_nn r hr_cc])
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by
        have hm : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
        have hh_gt : 1 < h ((a + b) / 2) :=
          lt_of_le_of_lt hge (hh_anti ⟨hm.1.le, hm.2.le⟩ ⟨hab.le, le_rfl⟩ hm.2)
        rw [hf_eq _ ⟨hm.1.le, hm.2.le⟩]; nlinarith [hfU_pos _ hm]⟩
    linarith
  obtain ⟨r_star, hr_star_cc, hr_star_eq⟩ :=
    intermediate_value_Icc' hab.le hh_cont ⟨h_hb_lt.le, h_ha_gt.le⟩
  have hr_star_gt : a < r_star := lt_of_le_of_ne hr_star_cc.1 fun h ↦ by linarith [h ▸ hr_star_eq]
  have hr_star_lt : r_star < b := lt_of_le_of_ne hr_star_cc.2 fun h ↦ by linarith [h ▸ hr_star_eq]
  let ψ : ℝ → ℝ := fun r ↦ (fU r - fN r) * (g r - g r_star)
  have hψ_cont : ContinuousOn ψ (Set.Icc a b) :=
    (hfU_cont.sub hfN_cont).mul (hg_cont.sub continuousOn_const)
  have hψ_nonneg : ∀ r ∈ Set.Ioc a b, 0 ≤ ψ r := fun r hr ↦ by
    have hr_ab : r ∈ Set.Icc a b := ⟨hr.1.le, hr.2⟩
    rcases le_or_gt r r_star with hle | hgt
    · have hh_ge : 1 ≤ h r := hr_star_eq ▸ hh_anti.antitoneOn hr_ab hr_star_cc hle
      have hg_le : g r ≤ g r_star := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (hg_mono ⟨hr.1, lt_trans hlt hr_star_lt⟩ ⟨hr_star_gt, hr_star_lt⟩ hlt).le
      dsimp [ψ]; rw [hf_eq r hr_ab]
      exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [hfU_nn r hr_ab]) (sub_nonpos.mpr hg_le)
    · have hh_le : h r ≤ 1 := hr_star_eq ▸ hh_anti.antitoneOn hr_star_cc hr_ab hgt.le
      have hg_ge : g r_star ≤ g r := by
        have : (𝓝[Set.Ioo r_star b] r).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hr_star_lt.ne ▸ ⟨hgt.le, hr.2⟩)
        exact ge_of_tendsto ((hg_cont.continuousWithinAt hr_ab).mono
            (Set.Ioo_subset_Ioo_left hr_star_cc.1 |>.trans Set.Ioo_subset_Icc_self))
          (eventually_nhdsWithin_of_forall fun x hx ↦
            (hg_mono ⟨hr_star_gt, hr_star_lt⟩ ⟨lt_trans hr_star_gt hx.1, hx.2⟩ hx.1).le)
      dsimp [ψ]; rw [hf_eq r hr_ab]
      exact mul_nonneg (by nlinarith [hfU_nn r hr_ab]) (sub_nonneg.mpr hg_ge)
  have hint_ψ_pos : 0 < ∫ r in a..b, ψ r :=
    intervalIntegral.integral_pos hab hψ_cont hψ_nonneg
      ⟨(a + r_star) / 2, ⟨by linarith, by linarith⟩, by
        have hm_ab : (a + r_star) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
        have hh_gt : 1 < h ((a + r_star) / 2) :=
          hr_star_eq ▸ hh_anti hm_ab hr_star_cc (by linarith)
        have hg_lt : g ((a + r_star) / 2) < g r_star :=
          hg_mono ⟨by linarith, by linarith⟩ ⟨hr_star_gt, hr_star_lt⟩ (by linarith)
        have hfU_p : 0 < fU ((a + r_star) / 2) := hfU_pos _ ⟨by linarith, by linarith⟩
        dsimp [ψ]; rw [hf_eq _ hm_ab]
        exact mul_pos_of_neg_of_neg (by nlinarith) (sub_neg.mpr hg_lt)⟩
  have hint_fU_g : IntervalIntegrable (fun r ↦ fU r * g r) volume a b :=
    (hfU_cont.mul hg_cont).intervalIntegrable_of_Icc hab.le
  have hint_fN_g : IntervalIntegrable (fun r ↦ fN r * g r) volume a b :=
    (hfN_cont.mul hg_cont).intervalIntegrable_of_Icc hab.le
  have hint_const_g : IntervalIntegrable (fun r ↦ (fU r - fN r) * g r_star) volume a b :=
    ((hfU_cont.sub hfN_cont).mul continuousOn_const).intervalIntegrable_of_Icc hab.le
  have hψ_expand : (∫ r in a..b, ψ r) =
      (∫ r in a..b, fU r * g r) - (∫ r in a..b, fN r * g r) := by
    rw [intervalIntegral.integral_congr fun r _ ↦
        show ψ r = (fU r * g r - fN r * g r) - (fU r - fN r) * g r_star by dsimp [ψ]; ring,
      intervalIntegral.integral_sub (hint_fU_g.sub hint_fN_g) hint_const_g,
      intervalIntegral.integral_sub hint_fU_g hint_fN_g, intervalIntegral.integral_mul_const,
      hdiff_int, zero_mul, sub_zero]
  linarith

/-- Pointwise radial monotonicity of `nearPointwiseOutage` on $(0, R_1)$. -/
private lemma nearPointwiseOutage_strictMono_r {μ q_r ρ_r R₁ α θ_r θ_i r₁ r₂ : ℝ}
    (hμ : 0 < μ) (hqr : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁) (hα : 0 < α)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < R₁) :
    nearPointwiseOutage μ q_r ρ_r R₁ α r₁ θ_r θ_i <
      nearPointwiseOutage μ q_r ρ_r R₁ α r₂ θ_r θ_i := by
  have hr₂_pos : 0 < r₂ := lt_trans hr₁ hr₁₂
  set c : ℝ := Real.cos (θ_r - θ_i)
  have hc_le : c ≤ 1 := Real.cos_le_one (θ_r - θ_i)
  have hscale_eq : ∀ r : ℝ, 0 < r → r < R₁ →
      (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * c) ^ (-α / 2) * r ^ α =
        ((R₁ / r) ^ 2 - 2 * (R₁ / r) * c + 1) ^ (-α / 2) := fun r hr hrR ↦ by
    let Q : ℝ := (R₁ / r) ^ 2 - 2 * (R₁ / r) * c + 1
    have hD_pos : 0 < R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * c := by
      have h1 := sub_sq_le_relayUserDistSq hR₁.le hr.le θ_r θ_i
      rw [relayUserDistSq_def] at h1; nlinarith [sq_pos_of_pos (sub_pos.mpr hrR)]
    have hD_eq : R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * c = r ^ 2 * Q := by
      dsimp [Q]; field_simp [hr.ne']; ring
    have hQ_pos : 0 < Q := pos_of_mul_pos_right (hD_eq ▸ hD_pos) (sq_nonneg r)
    rw [hD_eq, Real.mul_rpow (sq_nonneg r) hQ_pos.le, ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr.le]
    have hpow_cancel : r ^ (((2 : ℕ) : ℝ) * (-α / 2)) * r ^ α = 1 := by
      rw [← Real.rpow_add hr, show ((2 : ℕ) : ℝ) * (-α / 2) + α = 0 by push_cast; ring,
        Real.rpow_zero]
    calc (r ^ (((2 : ℕ) : ℝ) * (-α / 2)) * Q ^ (-α / 2)) * r ^ α =
          (r ^ (((2 : ℕ) : ℝ) * (-α / 2)) * r ^ α) * Q ^ (-α / 2) := by ring
      _ = Q ^ (-α / 2) := by rw [hpow_cancel, one_mul]
  let Q₁ : ℝ := (R₁ / r₁) ^ 2 - 2 * (R₁ / r₁) * c + 1
  let Q₂ : ℝ := (R₁ / r₂) ^ 2 - 2 * (R₁ / r₂) * c + 1
  have hu₂_gt : 1 < R₁ / r₂ := (one_lt_div hr₂_pos).mpr hr₂
  have hu_lt : R₁ / r₂ < R₁ / r₁ := div_lt_div_of_pos_left hR₁ hr₁ hr₁₂
  have hQ₂_pos : 0 < Q₂ := by
    have hD₂ : 0 < R₁ ^ 2 + r₂ ^ 2 - 2 * r₂ * R₁ * c := by
      have h1 := sub_sq_le_relayUserDistSq hR₁.le hr₂_pos.le θ_r θ_i
      rw [relayUserDistSq_def] at h1; nlinarith [sq_pos_of_pos (sub_pos.mpr hr₂)]
    have hD₂_eq : R₁ ^ 2 + r₂ ^ 2 - 2 * r₂ * R₁ * c = r₂ ^ 2 * Q₂ := by
      dsimp [Q₂]; field_simp [hr₂_pos.ne']; ring
    exact pos_of_mul_pos_right (hD₂_eq ▸ hD₂) (sq_nonneg r₂)
  have hQ_lt : Q₂ < Q₁ := by
    have hdiff : Q₁ - Q₂ = (R₁ / r₁ - R₁ / r₂) * (R₁ / r₁ + R₁ / r₂ - 2 * c) := by
      dsimp [Q₁, Q₂]; ring
    have hpos1 : 0 < R₁ / r₁ - R₁ / r₂ := sub_pos.mpr hu_lt
    have hpos2 : 0 < R₁ / r₁ + R₁ / r₂ - 2 * c := by linarith
    linarith [mul_pos hpos1 hpos2]
  have hQ_pow_le : Q₁ ^ (-α / 2) ≤ Q₂ ^ (-α / 2) := by
    rw [show -α / 2 = -(α / 2) by ring, Real.rpow_neg (lt_trans hQ₂_pos hQ_lt).le,
      Real.rpow_neg hQ₂_pos.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos (lt_trans hQ₂_pos hQ_lt) _)
      (Real.rpow_pos_of_pos hQ₂_pos _)).mpr
      (Real.rpow_le_rpow hQ₂_pos.le hQ_lt.le (half_pos hα).le)
  have hden_eq : ∀ r : ℝ, 0 < r → r < R₁ →
      1 + q_r * ρ_r * μ * (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * c) ^ (-α / 2) * r ^ α =
        1 + (q_r * ρ_r * μ) * ((R₁ / r) ^ 2 - 2 * (R₁ / r) * c + 1) ^ (-α / 2) := fun r hr hrR ↦ by
    rw [← hscale_eq r hr hrR]; ring
  have hden_le :
      1 + q_r * ρ_r * μ * (R₁ ^ 2 + r₁ ^ 2 - 2 * r₁ * R₁ * c) ^ (-α / 2) * r₁ ^ α ≤
        1 + q_r * ρ_r * μ * (R₁ ^ 2 + r₂ ^ 2 - 2 * r₂ * R₁ * c) ^ (-α / 2) * r₂ ^ α := by
    rw [hden_eq r₁ hr₁ (lt_trans hr₁₂ hr₂), hden_eq r₂ hr₂_pos hr₂]; gcongr
  have hden₁_pos :
      0 < 1 + q_r * ρ_r * μ * (R₁ ^ 2 + r₁ ^ 2 - 2 * r₁ * R₁ * c) ^ (-α / 2) * r₁ ^ α := by
    rw [hden_eq r₁ hr₁ (lt_trans hr₁₂ hr₂)]
    have hpow_nn : 0 ≤ Q₁ ^ (-α / 2) := Real.rpow_nonneg (lt_trans hQ₂_pos hQ_lt).le _
    positivity
  have hexp_lt : Real.exp (-μ * r₂ ^ α) < Real.exp (-μ * r₁ ^ α) := by
    rw [Real.exp_lt_exp]
    have hr_pow : r₁ ^ α < r₂ ^ α := Real.rpow_lt_rpow hr₁.le hr₁₂ hα
    nlinarith
  rw [nearPointwiseOutage_def, nearPointwiseOutage_def]
  have hquot_lt :
      Real.exp (-μ * r₂ ^ α) /
          (1 + q_r * ρ_r * μ * (R₁ ^ 2 + r₂ ^ 2 - 2 * r₂ * R₁ * c) ^ (-α / 2) * r₂ ^ α) <
        Real.exp (-μ * r₁ ^ α) /
          (1 + q_r * ρ_r * μ * (R₁ ^ 2 + r₁ ^ 2 - 2 * r₁ * R₁ * c) ^ (-α / 2) * r₁ ^ α) :=
    lt_of_lt_of_le (div_lt_div_of_pos_right hexp_lt (lt_of_lt_of_le hden₁_pos hden_le))
      (div_le_div_of_nonneg_left (Real.exp_nonneg _) hden₁_pos hden_le)
  linarith

/-- Angularly averaged near-user outage kernel on $[0, R_1]$. -/
private noncomputable def nearAngularAvg (μ q_r ρ_r R₁ α θ_r r : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ θ_i in (-Real.pi)..Real.pi, nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i

/-- Continuity on $[0, R_1]$ of the angularly averaged near-user outage kernel. -/
private lemma continuousOn_nearAngularAvg {μ q_r ρ_r R₁ α θ_r : ℝ}
    (hμ : 0 ≤ μ) (hqr : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁) (hα : 0 < α) :
    ContinuousOn (nearAngularAvg μ q_r ρ_r R₁ α θ_r) (Set.Icc 0 R₁) := by
  change ContinuousOn (fun r : ℝ ↦ (1 / (2 * Real.pi)) *
    ∫ θ_i in (-Real.pi)..Real.pi, nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) (Set.Icc 0 R₁)
  by_cases hzero : q_r * ρ_r * μ = 0
  · have hcont : ContinuousOn (fun r : ℝ ↦ 1 - Real.exp (-μ * r ^ α)) (Set.Icc 0 R₁) :=
      (continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul (Real.continuous_rpow_const hα.le)))).continuousOn
    refine hcont.congr fun r _ ↦ ?_
    have hcongr : (∫ θ_i in (-Real.pi)..Real.pi, nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) =
        ∫ _ in (-Real.pi)..Real.pi, (1 - Real.exp (-μ * r ^ α)) :=
      intervalIntegral.integral_congr fun θ_i _ ↦ by
        rw [nearPointwiseOutage_def]
        have hterm : q_r * ρ_r * μ *
            (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i)) ^ (-α / 2) * r ^ α = 0 := by
          rw [hzero, zero_mul, zero_mul]
        rw [hterm, add_zero, div_one]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  · have hpos : 0 < q_r * ρ_r * μ := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
    let w : Set.Icc (0 : ℝ) R₁ × ℝ → ℝ := fun p ↦
      ((R₁ ^ 2 + (p.1 : ℝ) ^ 2 - 2 * (p.1 : ℝ) * R₁ * Real.cos (θ_r - p.2)) ^ (α / 2))
    have hw_cont : Continuous w :=
      (Real.continuous_rpow_const (half_pos hα).le).comp
        (by fun_prop : Continuous fun p : Set.Icc (0 : ℝ) R₁ × ℝ ↦
          R₁ ^ 2 + (p.1 : ℝ) ^ 2 - 2 * (p.1 : ℝ) * R₁ * Real.cos (θ_r - p.2))
    have hr_pow : Continuous (fun p : Set.Icc (0 : ℝ) R₁ × ℝ ↦ (p.1 : ℝ) ^ α) :=
      (Real.continuous_rpow_const hα.le).comp (continuous_subtype_val.comp continuous_fst)
    have hexp : Continuous (fun p : Set.Icc (0 : ℝ) R₁ × ℝ ↦ Real.exp (-μ * (p.1 : ℝ) ^ α)) :=
      Real.continuous_exp.comp (continuous_const.mul hr_pow)
    let F : Set.Icc (0 : ℝ) R₁ → ℝ → ℝ := fun r θ_i ↦
      1 - (w (r, θ_i) * Real.exp (-μ * (r : ℝ) ^ α)) /
        (w (r, θ_i) + q_r * ρ_r * μ * (r : ℝ) ^ α)
    have hF_cont : Continuous (Function.uncurry F) := by
      refine continuous_const.sub ((hw_cont.mul hexp).div
        (hw_cont.add (continuous_const.mul hr_pow)) fun p ↦ ?_)
      have hw_nn : 0 ≤ w p := Real.rpow_nonneg
        (by
          have h := relayUserDistSq_nonneg R₁ (p.1 : ℝ) θ_r p.2
          rw [relayUserDistSq_def] at h; linarith) _
      by_cases hr0 : (p.1 : ℝ) = 0
      · have hw_pos : 0 < w p := by
          dsimp [w]; rw [hr0]
          have : R₁ ^ 2 + 0 ^ 2 - 2 * 0 * R₁ * Real.cos (θ_r - p.2) = R₁ ^ 2 := by ring
          rw [this]; exact Real.rpow_pos_of_pos (sq_pos_of_pos hR₁) _
        have h2 : 0 ≤ q_r * ρ_r * μ * (p.1 : ℝ) ^ α :=
          mul_nonneg hpos.le (Real.rpow_nonneg p.1.2.1 α)
        linarith
      · have hr_pos : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm hr0)
        have h2 : 0 < q_r * ρ_r * μ * (p.1 : ℝ) ^ α :=
          mul_pos hpos (Real.rpow_pos_of_pos hr_pos α)
        linarith
    have hparam_sub : Continuous (fun r : Set.Icc (0 : ℝ) R₁ ↦ (1 / (2 * Real.pi)) *
        ∫ θ_i in (-Real.pi)..Real.pi, F r θ_i) :=
      continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hF_cont (-Real.pi) Real.pi)
    rw [continuousOn_iff_continuous_domRestrict]
    refine hparam_sub.congr fun r ↦ ?_
    change (1 / (2 * Real.pi)) * ∫ θ_i in (-Real.pi)..Real.pi, F r θ_i =
      (1 / (2 * Real.pi)) *
        ∫ θ_i in (-Real.pi)..Real.pi, nearPointwiseOutage μ q_r ρ_r R₁ α (r : ℝ) θ_r θ_i
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    let bad : Set ℝ := Set.range (fun k : ℤ ↦ θ_r - (k : ℝ) * (2 * Real.pi))
    have hbad_null : volume bad = 0 := (Set.countable_range _).measure_zero volume
    have hae : ∀ᵐ θ_i ∂volume, θ_i ∉ bad := by
      rw [ae_iff]; simp only [not_not]; exact hbad_null
    filter_upwards [hae] with θ_i hnot_bad _
    have hcos_lt : Real.cos (θ_r - θ_i) < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one _) fun hcos1 ↦ hnot_bad ?_
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos1
      exact ⟨k, by linarith⟩
    have hD_pos : 0 < R₁ ^ 2 + (r : ℝ) ^ 2 - 2 * (r : ℝ) * R₁ * Real.cos (θ_r - θ_i) := by
      by_cases hrR : (r : ℝ) < R₁
      · have h1 := sub_sq_le_relayUserDistSq hR₁.le r.2.1 θ_r θ_i
        rw [relayUserDistSq_def] at h1; nlinarith [sq_pos_of_pos (sub_pos.mpr hrR)]
      · have hr_eq : (r : ℝ) = R₁ := le_antisymm r.2.2 (not_lt.mp hrR)
        rw [hr_eq]
        have hD_eq : R₁ ^ 2 + R₁ ^ 2 - 2 * R₁ * R₁ * Real.cos (θ_r - θ_i) =
            2 * R₁ ^ 2 * (1 - Real.cos (θ_r - θ_i)) := by ring
        rw [hD_eq]; have : 0 < 1 - Real.cos (θ_r - θ_i) := sub_pos.mpr hcos_lt; positivity
    have hw_pos : 0 < w (r, θ_i) := Real.rpow_pos_of_pos hD_pos _
    have hw_inv : (R₁ ^ 2 + (r : ℝ) ^ 2 - 2 * (r : ℝ) * R₁ * Real.cos (θ_r - θ_i)) ^ (-α / 2) =
        (w (r, θ_i))⁻¹ := by
      dsimp [w]; rw [show -α / 2 = -(α / 2) by ring, Real.rpow_neg hD_pos.le]
    dsimp [F]; rw [nearPointwiseOutage_def, hw_inv]
    congr 1
    have hden_ne : w (r, θ_i) + q_r * ρ_r * μ * (r : ℝ) ^ α ≠ 0 := by
      have : 0 ≤ (r : ℝ) ^ α := Real.rpow_nonneg r.2.1 α; positivity
    have hden2_ne :
        1 + q_r * ρ_r * μ * (w (r, θ_i))⁻¹ * (r : ℝ) ^ α ≠ 0 := by
      have : 0 ≤ (r : ℝ) ^ α := Real.rpow_nonneg r.2.1 α; positivity
    field_simp [hw_pos.ne', hden_ne, hden2_ne]

private lemma continuous_nearPointwiseOutage_theta_of_lt {μ q_r ρ_r R₁ α r θ_r : ℝ}
    (hμ : 0 ≤ μ) (hqr : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁) (hr : 0 ≤ r) (hlt : r < R₁) :
    Continuous (nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r) := by
  change Continuous fun θ_i ↦ nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i
  simp_rw [nearPointwiseOutage_def]
  rw [continuous_iff_continuousAt]
  intro θ_i
  have hD_pos : 0 < R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i) := by
    have h1 := sub_sq_le_relayUserDistSq hR₁.le hr θ_r θ_i
    rw [relayUserDistSq_def] at h1; nlinarith [sq_pos_of_pos (sub_pos.mpr hlt)]
  have hbase : Continuous (fun θ : ℝ ↦ R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ)) := by
    fun_prop
  have hrpow : ContinuousAt
      (fun θ : ℝ ↦ (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ)) ^ (-α / 2)) θ_i :=
    hbase.continuousAt.rpow_const (Or.inl hD_pos.ne')
  have hden : ContinuousAt (fun θ : ℝ ↦
      1 + q_r * ρ_r * μ *
        (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ)) ^ (-α / 2) * r ^ α) θ_i :=
    continuousAt_const.add ((continuousAt_const.mul hrpow).mul continuousAt_const)
  have hden_ne : 1 + q_r * ρ_r * μ *
      (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i)) ^ (-α / 2) * r ^ α ≠ 0 := by
    have h1 := Real.rpow_nonneg hD_pos.le (-α / 2)
    have h2 := Real.rpow_nonneg hr α
    positivity
  exact continuousAt_const.sub (continuousAt_const.div hden hden_ne)

private lemma strictMonoOn_nearAngularAvg {μ q_r ρ_r R₁ α θ_r : ℝ}
    (hμ : 0 < μ) (hqr : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁) (hα : 0 < α) :
    StrictMonoOn (nearAngularAvg μ q_r ρ_r R₁ α θ_r) (Set.Ioo 0 R₁) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
  dsimp [nearAngularAvg]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith [Real.pi_pos])
    (continuous_nearPointwiseOutage_theta_of_lt hμ.le hqr hρr hR₁ hr₁.1.le hr₁.2).continuousOn
    (continuous_nearPointwiseOutage_theta_of_lt hμ.le hqr hρr hR₁ hr₂.1.le hr₂.2).continuousOn
    (fun θ_i _ ↦ (nearPointwiseOutage_strictMono_r hμ hqr hρr hR₁ hα hr₁.1 hr₁₂ hr₂.2).le)
    ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
      nearPointwiseOutage_strictMono_r hμ hqr hρr hR₁ hα hr₁.1 hr₁₂ hr₂.2⟩

private lemma nnnfNearOutageIntegral_eq_radial_avg (lam_n μ q_r ρ_r R₁ α θ_r : ℝ) :
    nnnfNearOutageIntegral lam_n μ q_r ρ_r R₁ α θ_r =
      ∫ r in (0 : ℝ)..R₁,
        nearestNearRadialPDF lam_n R₁ r * nearAngularAvg μ q_r ρ_r R₁ α θ_r r := by
  rw [← nnnfNearOutageFromPDF_eq_nnnfNearOutageIntegral, nnnfNearOutageFromPDF_def]
  dsimp only [nearAngularAvg]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]; ring

private lemma intervalIntegrable_nearPointwiseOutage_theta {μ q_r ρ_r R₁ α r θ_r : ℝ}
    (hμ : 0 ≤ μ) (hqr : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hr : 0 ≤ r) :
    IntervalIntegrable (nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r) volume (-Real.pi) Real.pi := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le]
  have hm : Measurable (nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r) := by
    change Measurable fun θ_i ↦ nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i
    simp_rw [nearPointwiseOutage_def]; fun_prop
  refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    hm.aestronglyMeasurable 1 ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine ae_of_all _ fun θ_i _ ↦ ?_
  obtain ⟨h0, h1⟩ := nearPointwiseOutage_bounds (θ_r := θ_r) (θ_i := θ_i) hμ hqr hρr hr
  rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1

private lemma intervalIntegrable_nearRadialWeighted {μ q_r ρ_r R₁ α θ_r C : ℝ} {w : ℝ → ℝ}
    (hμ : 0 ≤ μ) (hqr : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁)
    (hw_meas : Measurable w) (hw_bnd : ∀ r ∈ Set.Ioc 0 R₁, 0 ≤ w r ∧ w r ≤ C) :
    IntervalIntegrable
      (fun r ↦ (∫ θ_i in (-Real.pi)..Real.pi, nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) * w r)
      volume 0 R₁ := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hm_prod : Measurable (fun p : ℝ × ℝ ↦ nearPointwiseOutage μ q_r ρ_r R₁ α p.1 θ_r p.2) := by
    simp_rw [nearPointwiseOutage_def]; fun_prop
  have hm_in : StronglyMeasurable (fun r : ℝ ↦
      ∫ θ_i in (-Real.pi)..Real.pi, nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) := by
    simp_rw [intervalIntegral.integral_of_le hpi_le]
    exact StronglyMeasurable.integral_prod_right' hm_prod.stronglyMeasurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR₁.le]
  refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    (hm_in.mul hw_meas.stronglyMeasurable).aestronglyMeasurable (2 * Real.pi * C) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine ae_of_all _ fun r hr ↦ ?_
  have hint_nonneg : 0 ≤ ∫ θ_i in (-Real.pi)..Real.pi,
      nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i :=
    intervalIntegral.integral_nonneg hpi_le fun θ_i _ ↦
      (nearPointwiseOutage_bounds hμ hqr hρr hr.1.le).1
  have hint_le : (∫ θ_i in (-Real.pi)..Real.pi,
      nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) ≤ 2 * Real.pi := by
    have h1 : (∫ θ_i in (-Real.pi)..Real.pi, nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) ≤
        ∫ _ in (-Real.pi)..Real.pi, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hpi_le
        (intervalIntegrable_nearPointwiseOutage_theta (R₁ := R₁) (α := α) (θ_r := θ_r)
          hμ hqr hρr hr.1.le)
        intervalIntegrable_const
        fun θ_i _ ↦ (nearPointwiseOutage_bounds (R₁ := R₁) (α := α) (θ_r := θ_r)
          hμ hqr hρr hr.1.le).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hint_nonneg (hw_bnd r hr).1)]
  exact mul_le_mul hint_le (hw_bnd r hr).2 (hw_bnd r hr).1 (by positivity)

/-- Strict outage superiority of NNNF over RNRF at the near user (Section V, Figs. 2–4):
for all feasible NOMA parameters ($\lambda_n > 0$, $\rho_s > 0$, $\rho_r \ge 0$, $a_1 > 0$,
$\tau_1 > 0$, $\tau_2 < a_2 / a_1$, $q_r \ge 0$, $R_1 > 0$, $\alpha > 0$),
$P_{\mathrm{out}, 1}^{\mathrm{TZF}, n^*} < P_{\mathrm{out}, 1}^{\mathrm{TZF}}$. -/
theorem nnnfNearOutageTZF_lt_rnrfNearOutageTZF
    {lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α : ℝ}
    (hlam : 0 < lam_n) (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁)
    (hτ₁ : 0 < τ₁) (hratio : τ₂ < a₂ / a₁) (hqr : 0 ≤ q_r)
    (hR₁ : 0 < R₁) (hα : 0 < α) (θ_r : ℝ) :
    nnnfNearOutageTZF lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r <
      rnrfNearOutageTZF ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r := by
  set μ : ℝ := muParam ρ_s a₁ a₂ τ₁ τ₂
  have hμ : 0 < μ := muParam_pos hρs ha₁ hτ₁
  rw [nnnfNearOutageTZF_of_lt hratio, rnrfNearOutageTZF_of_lt hratio,
    nnnfNearOutageIntegral_eq_radial_avg]
  let h : ℝ → ℝ := fun r ↦ (upsilonNear lam_n R₁ * R₁ ^ 2 / 2) * Real.exp (-Real.pi * lam_n * r ^ 2)
  have hh_anti : StrictAntiOn h (Set.Icc 0 R₁) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
    dsimp [h]
    have hu : 0 < upsilonNear lam_n R₁ * R₁ ^ 2 / 2 := by
      have := upsilonNear_pos hlam hR₁; positivity
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hu
    have hsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith [hr₁.1]
    have hpi_lam : 0 < Real.pi * lam_n := mul_pos Real.pi_pos hlam
    nlinarith
  have hrnrf_eq : rnrfNearOutageIntegral μ q_r ρ_r R₁ α θ_r =
      ∫ r in (0 : ℝ)..R₁, uniformDiscRadialPDF R₁ r * nearAngularAvg μ q_r ρ_r R₁ α θ_r r := by
    rw [rnrfNearOutageIntegral_def]; dsimp only [nearAngularAvg]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [uniformDiscRadialPDF_def]; field_simp [Real.pi_ne_zero, hR₁.ne']
  rw [hrnrf_eq]
  exact integral_mul_lt_of_likelihoodRatio_strictAnti hR₁
    (by rw [funext (nearestNearRadialPDF_def lam_n R₁)]; fun_prop)
    (by rw [funext (uniformDiscRadialPDF_def R₁)]; fun_prop)
    (by dsimp [h]; fun_prop)
    (continuousOn_nearAngularAvg hμ.le hqr hρr hR₁ hα)
    (fun r _ ↦ by
      rw [nearestNearRadialPDF_def, uniformDiscRadialPDF_def]; dsimp [h]
      field_simp [hR₁.ne'])
    (fun r hr ↦ by rw [uniformDiscRadialPDF_def]; have := hr.1; positivity)
    hh_anti (strictMonoOn_nearAngularAvg hμ hqr hρr hR₁ hα)
    ((integral_nearestNearRadialPDF hlam hR₁).trans (integral_uniformDiscRadialPDF hR₁.ne').symm)

/-- Conditional second-hop far-user outage kernel at radius $r$. -/
private noncomputable def farSecondHopKernel (N_T : ℕ) (β α r : ℝ) : ℝ :=
  1 - Real.exp (-β * r ^ α) *
    ∑ k ∈ Finset.range (N_T - 1), (β ^ k / (k.factorial : ℝ)) * r ^ (α * (k : ℝ))

private lemma farSecondHopKernel_eq_one_sub_reg {N_T : ℕ} (hNT : 1 < N_T) {β α r : ℝ}
    (hβ : 0 < β) (hr : 0 ≤ r) :
    farSecondHopKernel N_T β α r =
      1 - Real.regularizedUpperGamma ((N_T - 1 : ℕ) : ℝ) (β * r ^ α) := by
  have hn : 0 < N_T - 1 := Nat.sub_pos_of_lt hNT
  have hn' : (0 : ℝ) < ((N_T - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn
  have hx : 0 ≤ β * r ^ α := mul_nonneg hβ.le (Real.rpow_nonneg hr α)
  have h1 := measureReal_Iio_gammaMeasure_nat_sum hn hx
  have h2 := measureReal_Iio_gammaMeasure_nat hn (β * r ^ α)
  rw [h1] at h2
  rw [Real.regularizedUpperGamma_of_pos_left hn', div_eq_inv_mul, ← one_div]
  dsimp [farSecondHopKernel]
  have hexp : Real.exp (-(β * r ^ α)) = Real.exp (-β * r ^ α) := by congr 1; ring
  have hsum : (∑ k ∈ Finset.range (N_T - 1), (β * r ^ α) ^ k / (k.factorial : ℝ)) =
      ∑ k ∈ Finset.range (N_T - 1), (β ^ k / (k.factorial : ℝ)) * r ^ (α * (k : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← Real.rpow_natCast (r ^ α), ← Real.rpow_mul hr]; ring
  rw [hexp, hsum] at h2; linarith

private lemma continuousOn_farSecondHopKernel {N_T : ℕ} (hNT : 1 < N_T) {β α R₂ R₃ : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hR₂ : 0 < R₂) :
    ContinuousOn (farSecondHopKernel N_T β α) (Set.Icc R₂ R₃) := by
  have hcont_reg : Continuous (fun r : ℝ ↦
      1 - Real.regularizedUpperGamma ((N_T - 1 : ℕ) : ℝ) (β * r ^ α)) :=
    continuous_const.sub ((Real.continuous_regularizedUpperGamma ((N_T - 1 : ℕ) : ℝ)).comp
      (continuous_const.mul (Real.continuous_rpow_const hα.le)))
  exact hcont_reg.continuousOn.congr fun r hr ↦
    farSecondHopKernel_eq_one_sub_reg hNT hβ (le_trans hR₂.le hr.1)

private lemma strictMonoOn_farSecondHopKernel {N_T : ℕ} (hNT : 1 < N_T) {β α R₂ R₃ : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hR₂ : 0 < R₂) :
    StrictMonoOn (farSecondHopKernel N_T β α) (Set.Ioo R₂ R₃) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
  have hn' : (0 : ℝ) < ((N_T - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hNT)
  have hr₁_pos : 0 < r₁ := lt_trans hR₂ hr₁.1
  rw [farSecondHopKernel_eq_one_sub_reg hNT hβ hr₁_pos.le,
    farSecondHopKernel_eq_one_sub_reg hNT hβ (lt_trans hr₁_pos hr₁₂).le]
  have hx₁ : 0 ≤ β * r₁ ^ α := mul_nonneg hβ.le (Real.rpow_nonneg hr₁_pos.le α)
  have hx₂ : 0 ≤ β * r₂ ^ α := mul_nonneg hβ.le (Real.rpow_nonneg (lt_trans hr₁_pos hr₁₂).le α)
  have hx_lt : β * r₁ ^ α < β * r₂ ^ α :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr₁_pos.le hr₁₂ hα) hβ
  linarith [Real.strictAntiOn_regularizedUpperGamma hn' hx₁ hx₂ hx_lt]

private lemma nnnfFarSecondHopIntegral_eq_radial_kernel (N_T : ℕ) (β lam_f α R₂ R₃ : ℝ) :
    nnnfFarSecondHopIntegral N_T β lam_f α R₂ R₃ =
      ∫ r in R₂..R₃, nearestFarRadialPDF lam_f R₂ R₃ r * farSecondHopKernel N_T β α r := by
  rw [nnnfFarSecondHopIntegral_def]; dsimp only [farSecondHopKernel]
  exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

private lemma relayDecodeSuccessProb_pos {N_R : ℕ} (hNR : 0 < N_R) {ρ_s a₁ a₂ τ₂ R₁ α : ℝ}
    (hρs : 0 < ρ_s) (ha₁ : 0 < a₁) (hτ₂ : 0 < τ₂) (hratio : τ₂ < a₂ / a₁) (hR₁ : 0 < R₁) :
    0 < relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ α := by
  have ha_sub : 0 < a₂ - τ₂ * a₁ := by have := (lt_div_iff₀ ha₁).mp hratio; linarith
  rw [relayDecodeSuccessProb_def]
  have hNR_pos : (0 : ℝ) < (N_R : ℝ) := Nat.cast_pos.mpr hNR
  have harg : 0 < τ₂ * R₁ ^ α / (ρ_s * (a₂ - τ₂ * a₁)) := by
    have := Real.rpow_pos_of_pos hR₁ α; positivity
  exact mul_pos (one_div_pos.mpr (Real.Gamma_pos_of_pos hNR_pos))
    (Real.upperIncompleteGamma_pos hNR_pos _)

/-- Strict second-hop outage superiority of NNNF over RNRF at the far user for $N_T > 1$,
$\beta > 0$, $\lambda_f > 0$, $0 < R_2 < R_3$, and $\alpha > 0$. -/
theorem nnnfFarSecondHopIntegral_lt_rnrfFarSecondHopOutageIntegral
    {N_T : ℕ} (hNT : 1 < N_T) {β lam_f α R₂ R₃ : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam_f) (hα : 0 < α) (hR₂ : 0 < R₂) (hR : R₂ < R₃) :
    nnnfFarSecondHopIntegral N_T β lam_f α R₂ R₃ <
      rnrfFarSecondHopOutageIntegral N_T β α R₂ R₃ := by
  let h : ℝ → ℝ := fun r ↦
    (upsilonFar lam_f R₂ R₃ / b₃ R₂ R₃) * Real.exp (-Real.pi * lam_f * (r ^ 2 - R₂ ^ 2))
  have hh_anti : StrictAntiOn h (Set.Icc R₂ R₃) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
    dsimp [h]
    have hu : 0 < upsilonFar lam_f R₂ R₃ / b₃ R₂ R₃ :=
      div_pos (upsilonFar_pos hlam hR₂.le hR) (b₃_pos hR₂.le hR)
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hu
    have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hR₂ hr₁.1
    have hsq : r₁ ^ 2 - R₂ ^ 2 < r₂ ^ 2 - R₂ ^ 2 := by nlinarith
    have hpi_lam : 0 < Real.pi * lam_f := mul_pos Real.pi_pos hlam
    nlinarith
  have hrnrf_eq : rnrfFarSecondHopOutageIntegral N_T β α R₂ R₃ =
      ∫ r in R₂..R₃, uniformRingRadialPDF R₂ R₃ r * farSecondHopKernel N_T β α r := by
    rw [rnrfFarSecondHopOutageIntegral_def]; dsimp only [farSecondHopKernel]
    exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [nnnfFarSecondHopIntegral_eq_radial_kernel, hrnrf_eq]
  exact integral_mul_lt_of_likelihoodRatio_strictAnti hR
    (by rw [funext (nearestFarRadialPDF_def lam_f R₂ R₃)]; fun_prop)
    (by rw [funext (uniformRingRadialPDF_def R₂ R₃)]; fun_prop)
    (by dsimp [h]; fun_prop)
    (continuousOn_farSecondHopKernel hNT hβ hα hR₂)
    (fun r _ ↦ by
      rw [nearestFarRadialPDF_def, uniformRingRadialPDF_eq_b₃_mul]; dsimp [h]
      have hb : b₃ R₂ R₃ ≠ 0 := (b₃_pos hR₂.le hR).ne'
      field_simp [hb])
    (fun r hr ↦ by
      rw [uniformRingRadialPDF_eq_b₃_mul]
      exact mul_pos (b₃_pos hR₂.le hR) (lt_trans hR₂ hr.1))
    hh_anti (strictMonoOn_farSecondHopKernel hNT hβ hα hR₂)
    ((integral_nearestFarRadialPDF hlam hR₂.le hR).trans
      (integral_uniformRingRadialPDF hR₂.le hR).symm)

/-- Strict outage superiority of NNNF over RNRF at the far user (Section V, Figs. 2–4):
for $N_R > 0$, $N_T > 1$, $\lambda_f > 0$, $\rho_s, \rho_r > 0$, $a_1 > 0$,
$0 < \tau_2 < a_2 / a_1$, $0 < R_1$, $0 < R_2 < R_3$, and $\alpha > 0$,
$P_{\mathrm{out}, 2}^{\mathrm{TZF}, f^*} < P_{\mathrm{out}, 2}^{\mathrm{TZF}}$. -/
theorem nnnfFarOutageTZF_lt_rnrfFarOutageTZF
    {N_R N_T : ℕ} (hNR : 0 < N_R) (hNT : 1 < N_T)
    {lam_f ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α : ℝ}
    (hlam : 0 < lam_f) (hρs : 0 < ρ_s) (hρr : 0 < ρ_r) (ha₁ : 0 < a₁)
    (hτ₂ : 0 < τ₂) (hratio : τ₂ < a₂ / a₁) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hR : R₂ < R₃) (hα : 0 < α) :
    nnnfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α <
      rnrfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α := by
  have hβ : 0 < betaParam τ₂ ρ_r := by rw [betaParam_def]; exact div_pos hτ₂ hρr
  have hsucc_pos : 0 < relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ α :=
    relayDecodeSuccessProb_pos hNR hρs ha₁ hτ₂ hratio hR₁
  have hhop2 := nnnfFarSecondHopIntegral_lt_rnrfFarSecondHopOutageIntegral
    hNT hβ hlam hα hR₂ hR
  rw [nnnfFarOutageTZF_of_lt hratio, ← nnnfFarOutageIntegral_eq_twoHop hlam hR₂ hR,
    twoHopOutageFromFailure_def,
    ← rnrfFarOutageTZF_eq_twoHopOutage N_R N_T ρ_s a₁ a₂ R₁ hratio hα hτ₂ hρr hR₂ hR]
  nlinarith

/-! ### Section 3: Parameter Monotonicity (Section V, Figs. 2–4) -/

/-- Pointwise near-user outage kernel is monotone nondecreasing in the residual inter-user
interference strength $q_r \ge 0$. -/
theorem nearPointwiseOutage_mono_qr {μ ρ_r R₁ α r θ_r θ_i q_r q_r' : ℝ}
    (hμ : 0 ≤ μ) (hρr : 0 ≤ ρ_r) (hr : 0 ≤ r) (hq : 0 ≤ q_r) (hqq' : q_r ≤ q_r') :
    nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i ≤
      nearPointwiseOutage μ q_r' ρ_r R₁ α r θ_r θ_i := by
  rw [nearPointwiseOutage_def, nearPointwiseOutage_def]
  have hdist : 0 ≤ R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i) := by
    have h := relayUserDistSq_nonneg R₁ r θ_r θ_i; rw [relayUserDistSq_def] at h; linarith
  have h1 := Real.rpow_nonneg hdist (-α / 2)
  have h2 := Real.rpow_nonneg hr α
  have hcoef : 0 ≤ ρ_r * μ * (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i)) ^ (-α / 2) *
      r ^ α := by positivity
  have hden : 0 < 1 + q_r * ρ_r * μ *
      (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i)) ^ (-α / 2) * r ^ α := by positivity
  have hden_le : 1 + q_r * ρ_r * μ *
        (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i)) ^ (-α / 2) * r ^ α ≤
      1 + q_r' * ρ_r * μ *
        (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i)) ^ (-α / 2) * r ^ α := by
    nlinarith
  linarith [div_le_div_of_nonneg_left (Real.exp_nonneg (-μ * r ^ α)) hden hden_le]

private lemma rnrfNearOutageIntegral_mono_of_pointwise
    {μ μ' q_r q_r' ρ_r R₁ α θ_r : ℝ}
    (hμ : 0 ≤ μ) (hμ' : 0 ≤ μ') (hq : 0 ≤ q_r) (hq' : 0 ≤ q_r') (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁)
    (hle : ∀ r ∈ Set.Icc (0 : ℝ) R₁, ∀ θ_i ∈ Set.Icc (-Real.pi) Real.pi,
      nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i ≤
        nearPointwiseOutage μ' q_r' ρ_r R₁ α r θ_r θ_i) :
    rnrfNearOutageIntegral μ q_r ρ_r R₁ α θ_r ≤
      rnrfNearOutageIntegral μ' q_r' ρ_r R₁ α θ_r := by
  rw [rnrfNearOutageIntegral_def, rnrfNearOutageIntegral_def]
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  refine mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hR₁.le
      (intervalIntegrable_nearRadialWeighted hμ hq hρr hR₁ measurable_id fun _ hr ↦ ⟨hr.1.le, hr.2⟩)
      (intervalIntegrable_nearRadialWeighted hμ' hq' hρr hR₁ measurable_id
        fun _ hr ↦ ⟨hr.1.le, hr.2⟩)
      fun r hr ↦ mul_le_mul_of_nonneg_right
        (intervalIntegral.integral_mono_on hpi_le
          (intervalIntegrable_nearPointwiseOutage_theta hμ hq hρr hr.1)
          (intervalIntegrable_nearPointwiseOutage_theta hμ' hq' hρr hr.1)
          fun θ_i hθ ↦ hle r hr θ_i hθ) hr.1)
    (by positivity)

private lemma nnnfNearOutageIntegral_mono_of_pointwise
    {lam_n μ μ' q_r q_r' ρ_r R₁ α θ_r : ℝ}
    (hlam : 0 < lam_n) (hμ : 0 ≤ μ) (hμ' : 0 ≤ μ') (hq : 0 ≤ q_r) (hq' : 0 ≤ q_r')
    (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁)
    (hle : ∀ r ∈ Set.Icc (0 : ℝ) R₁, ∀ θ_i ∈ Set.Icc (-Real.pi) Real.pi,
      nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i ≤
        nearPointwiseOutage μ' q_r' ρ_r R₁ α r θ_r θ_i) :
    nnnfNearOutageIntegral lam_n μ q_r ρ_r R₁ α θ_r ≤
      nnnfNearOutageIntegral lam_n μ' q_r' ρ_r R₁ α θ_r := by
  rw [nnnfNearOutageIntegral_def, nnnfNearOutageIntegral_def]
  have hu : 0 < upsilonNear lam_n R₁ := upsilonNear_pos hlam hR₁
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let w : ℝ → ℝ := fun r ↦ r * Real.exp (-Real.pi * lam_n * r ^ 2)
  have hw_meas : Measurable w := by dsimp [w]; fun_prop
  have hw_bnd : ∀ r ∈ Set.Ioc 0 R₁, 0 ≤ w r ∧ w r ≤ R₁ := fun r hr ↦ by
    dsimp [w]
    have hr0 : 0 ≤ r := hr.1.le
    have hpi_nn : 0 ≤ Real.pi * lam_n * r ^ 2 := by positivity
    have hexp : Real.exp (-Real.pi * lam_n * r ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    exact ⟨by positivity, by nlinarith [hr.1, hr.2]⟩
  have hrew : ∀ μ₀ q₀ : ℝ,
      (∫ r in (0 : ℝ)..R₁, ∫ θ_i in (-Real.pi)..Real.pi,
        r * Real.exp (-Real.pi * lam_n * r ^ 2) *
          nearPointwiseOutage μ₀ q₀ ρ_r R₁ α r θ_r θ_i) =
      ∫ r in (0 : ℝ)..R₁,
        (∫ θ_i in (-Real.pi)..Real.pi, nearPointwiseOutage μ₀ q₀ ρ_r R₁ α r θ_r θ_i) * w r :=
    fun μ₀ q₀ ↦ intervalIntegral.integral_congr fun r _ ↦ by
      rw [intervalIntegral.integral_const_mul, mul_comm]
  rw [hrew μ q_r, hrew μ' q_r']
  refine mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hR₁.le
      (intervalIntegrable_nearRadialWeighted hμ hq hρr hR₁ hw_meas hw_bnd)
      (intervalIntegrable_nearRadialWeighted hμ' hq' hρr hR₁ hw_meas hw_bnd)
      fun r hr ↦ mul_le_mul_of_nonneg_right
        (intervalIntegral.integral_mono_on hpi_le
          (intervalIntegrable_nearPointwiseOutage_theta hμ hq hρr hr.1)
          (intervalIntegrable_nearPointwiseOutage_theta hμ' hq' hρr hr.1)
          fun θ_i hθ ↦ hle r hr θ_i hθ)
        (by have hr0 : 0 ≤ r := hr.1; dsimp [w]; positivity))
    (by positivity)

/-- RNRF near-user outage probability is monotone nondecreasing in $q_r \ge 0$. -/
theorem rnrfNearOutageTZF_mono_qr {ρ_s ρ_r a₁ a₂ τ₁ τ₂ R₁ α θ_r q_r q_r' : ℝ}
    (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (hτ₁ : 0 < τ₁)
    (hR₁ : 0 < R₁) (hq : 0 ≤ q_r) (hqq' : q_r ≤ q_r') :
    rnrfNearOutageTZF ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r ≤
      rnrfNearOutageTZF ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r' R₁ α θ_r := by
  by_cases hratio : τ₂ < a₂ / a₁
  · rw [rnrfNearOutageTZF_of_lt hratio, rnrfNearOutageTZF_of_lt hratio]
    have hμ : 0 ≤ muParam ρ_s a₁ a₂ τ₁ τ₂ := (muParam_pos hρs ha₁ hτ₁).le
    exact rnrfNearOutageIntegral_mono_of_pointwise hμ hμ hq (le_trans hq hqq') hρr hR₁
      fun _ hr _ _ ↦ nearPointwiseOutage_mono_qr hμ hρr hr.1 hq hqq'
  · rw [rnrfNearOutageTZF_of_ge (not_lt.mp hratio), rnrfNearOutageTZF_of_ge (not_lt.mp hratio)]

/-- NNNF near-user outage probability is monotone nondecreasing in $q_r \ge 0$. -/
theorem nnnfNearOutageTZF_mono_qr {lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ R₁ α θ_r q_r q_r' : ℝ}
    (hlam : 0 < lam_n) (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (hτ₁ : 0 < τ₁)
    (hR₁ : 0 < R₁) (hq : 0 ≤ q_r) (hqq' : q_r ≤ q_r') :
    nnnfNearOutageTZF lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r ≤
      nnnfNearOutageTZF lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r' R₁ α θ_r := by
  by_cases hratio : τ₂ < a₂ / a₁
  · rw [nnnfNearOutageTZF_of_lt hratio, nnnfNearOutageTZF_of_lt hratio]
    have hμ : 0 ≤ muParam ρ_s a₁ a₂ τ₁ τ₂ := (muParam_pos hρs ha₁ hτ₁).le
    exact nnnfNearOutageIntegral_mono_of_pointwise hlam hμ hμ hq (le_trans hq hqq') hρr hR₁
      fun _ hr _ _ ↦ nearPointwiseOutage_mono_qr hμ hρr hr.1 hq hqq'
  · rw [nnnfNearOutageTZF_of_ge (not_lt.mp hratio), nnnfNearOutageTZF_of_ge (not_lt.mp hratio)]

/-- Pointwise near-user outage kernel is monotone nondecreasing in $\mu \ge 0$. -/
theorem nearPointwiseOutage_mono_mu {q_r ρ_r R₁ α r θ_r θ_i μ μ' : ℝ}
    (hq : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hr : 0 ≤ r) (hμ : 0 ≤ μ) (hμμ' : μ ≤ μ') :
    nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i ≤
      nearPointwiseOutage μ' q_r ρ_r R₁ α r θ_r θ_i := by
  rw [nearPointwiseOutage_def, nearPointwiseOutage_def]
  have hdist : 0 ≤ R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i) := by
    have h := relayUserDistSq_nonneg R₁ r θ_r θ_i; rw [relayUserDistSq_def] at h; linarith
  have h1 := Real.rpow_nonneg hdist (-α / 2)
  have h2 := Real.rpow_nonneg hr α
  have hcoef : 0 ≤ q_r * ρ_r * (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i)) ^ (-α / 2) *
      r ^ α := by positivity
  have hexp : Real.exp (-μ' * r ^ α) ≤ Real.exp (-μ * r ^ α) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hden : 0 < 1 + q_r * ρ_r * μ *
      (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i)) ^ (-α / 2) * r ^ α := by positivity
  have hden_le : 1 + q_r * ρ_r * μ *
        (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i)) ^ (-α / 2) * r ^ α ≤
      1 + q_r * ρ_r * μ' *
        (R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i)) ^ (-α / 2) * r ^ α := by
    nlinarith
  linarith [div_le_div₀ (Real.exp_nonneg (-μ * r ^ α)) hexp hden hden_le]

/-- RNRF near-user outage integral is monotone nondecreasing in $\mu \ge 0$. -/
theorem rnrfNearOutageIntegral_mono_mu {q_r ρ_r R₁ α θ_r μ μ' : ℝ}
    (hq : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁) (hμ : 0 ≤ μ) (hμμ' : μ ≤ μ') :
    rnrfNearOutageIntegral μ q_r ρ_r R₁ α θ_r ≤
      rnrfNearOutageIntegral μ' q_r ρ_r R₁ α θ_r :=
  rnrfNearOutageIntegral_mono_of_pointwise hμ (le_trans hμ hμμ') hq hq hρr hR₁
    fun _ hr _ _ ↦ nearPointwiseOutage_mono_mu hq hρr hr.1 hμ hμμ'

/-- NNNF near-user outage integral is monotone nondecreasing in $\mu \ge 0$. -/
theorem nnnfNearOutageIntegral_mono_mu {lam_n q_r ρ_r R₁ α θ_r μ μ' : ℝ}
    (hlam : 0 < lam_n) (hq : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁)
    (hμ : 0 ≤ μ) (hμμ' : μ ≤ μ') :
    nnnfNearOutageIntegral lam_n μ q_r ρ_r R₁ α θ_r ≤
      nnnfNearOutageIntegral lam_n μ' q_r ρ_r R₁ α θ_r :=
  nnnfNearOutageIntegral_mono_of_pointwise hlam hμ (le_trans hμ hμμ') hq hq hρr hR₁
    fun _ hr _ _ ↦ nearPointwiseOutage_mono_mu hq hρr hr.1 hμ hμμ'

/-- Effective near-user threshold $\mu = \max(\zeta^{-1}, \tau_1 / (\rho_s a_1))$ is monotone
nondecreasing in the near-user target threshold $\tau_1$. -/
theorem muParam_mono_tau1 {ρ_s a₁ a₂ τ₂ τ₁ τ₁' : ℝ}
    (hρs : 0 < ρ_s) (ha₁ : 0 < a₁) (hτ : τ₁ ≤ τ₁') :
    muParam ρ_s a₁ a₂ τ₁ τ₂ ≤ muParam ρ_s a₁ a₂ τ₁' τ₂ := by
  rw [muParam_def, muParam_def]
  exact max_le_max_left _ (div_le_div_of_nonneg_right hτ (mul_pos hρs ha₁).le)

/-- RNRF near-user outage probability is monotone nondecreasing in the near-user target threshold
$0 < \tau_1 \le \tau_1'$ (Section V, Fig. 5). -/
theorem rnrfNearOutageTZF_mono_tau1 {ρ_s ρ_r a₁ a₂ τ₂ q_r R₁ α θ_r τ₁ τ₁' : ℝ}
    (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (hq : 0 ≤ q_r)
    (hR₁ : 0 < R₁) (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₁') :
    rnrfNearOutageTZF ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r ≤
      rnrfNearOutageTZF ρ_s ρ_r a₁ a₂ τ₁' τ₂ q_r R₁ α θ_r := by
  by_cases hratio : τ₂ < a₂ / a₁
  · rw [rnrfNearOutageTZF_of_lt hratio, rnrfNearOutageTZF_of_lt hratio]
    exact rnrfNearOutageIntegral_mono_mu hq hρr hR₁ (muParam_pos hρs ha₁ hτ₁).le
      (muParam_mono_tau1 hρs ha₁ hτ)
  · rw [rnrfNearOutageTZF_of_ge (not_lt.mp hratio), rnrfNearOutageTZF_of_ge (not_lt.mp hratio)]

/-- NNNF near-user outage probability is monotone nondecreasing in the near-user target threshold
$0 < \tau_1 \le \tau_1'$ (Section V, Fig. 5). -/
theorem nnnfNearOutageTZF_mono_tau1 {lam_n ρ_s ρ_r a₁ a₂ τ₂ q_r R₁ α θ_r τ₁ τ₁' : ℝ}
    (hlam : 0 < lam_n) (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (hq : 0 ≤ q_r)
    (hR₁ : 0 < R₁) (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₁') :
    nnnfNearOutageTZF lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r ≤
      nnnfNearOutageTZF lam_n ρ_s ρ_r a₁ a₂ τ₁' τ₂ q_r R₁ α θ_r := by
  by_cases hratio : τ₂ < a₂ / a₁
  · rw [nnnfNearOutageTZF_of_lt hratio, nnnfNearOutageTZF_of_lt hratio]
    exact nnnfNearOutageIntegral_mono_mu hlam hq hρr hR₁ (muParam_pos hρs ha₁ hτ₁).le
      (muParam_mono_tau1 hρs ha₁ hτ)
  · rw [nnnfNearOutageTZF_of_ge (not_lt.mp hratio), nnnfNearOutageTZF_of_ge (not_lt.mp hratio)]

/-- Auxiliary strict inequality $c (e^{\lambda C} - 1) - C (e^{\lambda c} - 1) > 0$ for
$\lambda > 0$ and $0 < c < C$. -/
private lemma exp_sub_one_cross_pos {lam c C : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hcC : c < C) :
    0 < c * (Real.exp (lam * C) - 1) - C * (Real.exp (lam * c) - 1) := by
  have hC : 0 < C := lt_trans hc hcC
  let ψ : ℝ → ℝ := fun x ↦ C * (Real.exp (lam * x) - 1) - x * (Real.exp (lam * C) - 1)
  let ψ' : ℝ → ℝ := fun x ↦ C * (lam * Real.exp (lam * x)) - (Real.exp (lam * C) - 1)
  have hderiv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (lam * y) - 1) (lam * Real.exp (lam * x)) x := by
      have hm : HasDerivAt (fun y : ℝ ↦ lam * y) lam x := by
        simpa using (hasDerivAt_id x).const_mul lam
      convert (hm.exp).sub_const 1 using 1; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ y * (Real.exp (lam * C) - 1)) (Real.exp (lam * C) - 1) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.exp (lam * C) - 1)
    convert (h1.const_mul C).sub h2 using 1
  have hcont : Continuous ψ := by dsimp [ψ]; fun_prop
  obtain ⟨x₁, hx₁, hslope₁⟩ :=
    exists_hasDerivAt_eq_slope ψ ψ' hc hcont.continuousOn (fun x _ ↦ hderiv x)
  obtain ⟨x₂, hx₂, hslope₂⟩ :=
    exists_hasDerivAt_eq_slope ψ ψ' hcC hcont.continuousOn (fun x _ ↦ hderiv x)
  have hx_lt : x₁ < x₂ := lt_trans hx₁.2 hx₂.1
  have hψ'_lt : ψ' x₁ < ψ' x₂ := by
    dsimp [ψ']
    have hexp : Real.exp (lam * x₁) < Real.exp (lam * x₂) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx_lt hlam)
    have hCl : 0 < C * lam := mul_pos hC hlam
    nlinarith
  have hψ0 : ψ 0 = 0 := by dsimp [ψ]; simp
  have hψC : ψ C = 0 := by dsimp [ψ]; ring
  rw [hψ0, sub_zero, sub_zero] at hslope₁
  rw [hψC, zero_sub] at hslope₂
  have hlt_quot : ψ c / c < -(ψ c) / (C - c) := by linarith
  have hψc_neg : ψ c < 0 := by
    by_contra hge; push Not at hge
    have h1 : 0 ≤ ψ c / c := div_nonneg hge hc.le
    have h2 : -(ψ c) / (C - c) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hcC.le)
    linarith
  dsimp [ψ] at hψc_neg; linarith

/-- The nearest near-user radial CDF $F_{n^*}(r)$ is strictly increasing in the near-user PPP
density $\lambda_n > 0$ for every interior radius $0 < r < R_1$ (while RNRF is independent of
$\lambda_n$). -/
theorem nearestNearRadialCDF_mono_lam {R₁ r lam_n lam_n' : ℝ}
    (hlam : 0 < lam_n) (hll' : lam_n < lam_n') (hr : 0 < r) (hrR : r < R₁) :
    nearestNearRadialCDF lam_n R₁ r < nearestNearRadialCDF lam_n' R₁ r := by
  have hR₁ : 0 < R₁ := lt_trans hr hrR
  set c : ℝ := Real.pi * r ^ 2
  set C : ℝ := Real.pi * R₁ ^ 2
  have hc : 0 < c := mul_pos Real.pi_pos (sq_pos_of_pos hr)
  have hcC : c < C :=
    mul_lt_mul_of_pos_left (sq_lt_sq.mpr (by rw [abs_of_pos hr, abs_of_pos hR₁]; exact hrR))
      Real.pi_pos
  have hC : 0 < C := lt_trans hc hcC
  let f : ℝ → ℝ := fun lam ↦ (1 - Real.exp (-lam * c)) / (1 - Real.exp (-lam * C))
  let f' : ℝ → ℝ := fun lam ↦
    (c * Real.exp (-lam * c) * (1 - Real.exp (-lam * C)) -
      C * Real.exp (-lam * C) * (1 - Real.exp (-lam * c))) /
      (1 - Real.exp (-lam * C)) ^ 2
  have hderiv : ∀ lam ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' lam) lam := fun lam hlam_pos ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x * c)) (c * Real.exp (-lam * c)) lam := by
      have hm : HasDerivAt (fun x : ℝ ↦ -x * c) (-c) lam := by
        simpa using ((hasDerivAt_id lam).neg).mul_const c
      convert (hm.exp).const_sub 1 using 1; ring
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x * C)) (C * Real.exp (-lam * C)) lam := by
      have hm : HasDerivAt (fun x : ℝ ↦ -x * C) (-C) lam := by
        simpa using ((hasDerivAt_id lam).neg).mul_const C
      convert (hm.exp).const_sub 1 using 1; ring
    have hden_ne : 1 - Real.exp (-lam * C) ≠ 0 := by
      have : Real.exp (-lam * C) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hlam_pos.out])
      linarith
    refine (h1.div h2 hden_ne).congr_deriv ?_
    dsimp [f']; ring
  have hderiv_pos : ∀ lam ∈ interior (Set.Ioi (0 : ℝ)), 0 < f' lam := fun lam hlam_pos ↦ by
    rw [interior_Ioi] at hlam_pos
    dsimp [f']
    have hden_pos : 0 < (1 - Real.exp (-lam * C)) ^ 2 := by
      have : Real.exp (-lam * C) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hlam_pos.out])
      exact sq_pos_of_pos (by linarith)
    refine div_pos ?_ hden_pos
    have hcross := exp_sub_one_cross_pos hlam_pos hc hcC
    have hexp_prod : 0 < Real.exp (-lam * c) * Real.exp (-lam * C) :=
      mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hid :
        c * Real.exp (-lam * c) * (1 - Real.exp (-lam * C)) -
          C * Real.exp (-lam * C) * (1 - Real.exp (-lam * c)) =
        Real.exp (-lam * c) * Real.exp (-lam * C) *
          (c * (Real.exp (lam * C) - 1) - C * (Real.exp (lam * c) - 1)) := by
      have h1 : Real.exp (-lam * C) * Real.exp (lam * C) = 1 := by
        rw [← Real.exp_add]; simp
      have h2 : Real.exp (-lam * c) * Real.exp (lam * c) = 1 := by
        rw [← Real.exp_add]; simp
      calc c * Real.exp (-lam * c) * (1 - Real.exp (-lam * C)) -
            C * Real.exp (-lam * C) * (1 - Real.exp (-lam * c)) =
          c * Real.exp (-lam * c) * (Real.exp (-lam * C) * Real.exp (lam * C) -
            Real.exp (-lam * C)) -
            C * Real.exp (-lam * C) *
              (Real.exp (-lam * c) * Real.exp (lam * c) - Real.exp (-lam * c)) := by
            rw [h1, h2]
        _ = Real.exp (-lam * c) * Real.exp (-lam * C) *
              (c * (Real.exp (lam * C) - 1) - C * (Real.exp (lam * c) - 1)) := by ring
    rw [hid]
    exact mul_pos hexp_prod hcross
  have hmono : StrictMonoOn f (Set.Ioi 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
      (fun lam hlam_pos ↦ (hderiv lam hlam_pos).continuousAt.continuousWithinAt)
      (fun lam hlam_pos ↦ (hderiv lam (interior_subset hlam_pos)).hasDerivWithinAt)
      hderiv_pos
  have hlt := hmono hlam (lt_trans hlam hll') hll'
  rw [nearestNearRadialCDF_def, nearestNearRadialCDF_def]
  have heq : ∀ lam : ℝ,
      (1 - Real.exp (-Real.pi * lam * r ^ 2)) / (1 - Real.exp (-Real.pi * lam * R₁ ^ 2)) =
        f lam := fun lam ↦ by
    dsimp [f, c, C]; congr 3 <;> ring
  rw [heq lam_n, heq lam_n']
  exact hlt

/-- Strict density monotonicity of NNNF near-user outage probability (Section V, Fig. 4):
increasing the near-user PPP density $\lambda_n < \lambda_n'$ strictly decreases
$P_{\mathrm{out}, 1}^{\mathrm{TZF}, n^*}$ (while RNRF is independent of $\lambda_n$). -/
theorem nnnfNearOutageTZF_strictAnti_lam
    {lam_n lam_n' ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α : ℝ}
    (hlam : 0 < lam_n) (hll' : lam_n < lam_n')
    (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁)
    (hτ₁ : 0 < τ₁) (hratio : τ₂ < a₂ / a₁) (hqr : 0 ≤ q_r)
    (hR₁ : 0 < R₁) (hα : 0 < α) (θ_r : ℝ) :
    nnnfNearOutageTZF lam_n' ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r <
      nnnfNearOutageTZF lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r := by
  have hlam' : 0 < lam_n' := lt_trans hlam hll'
  set μ : ℝ := muParam ρ_s a₁ a₂ τ₁ τ₂
  have hμ : 0 < μ := muParam_pos hρs ha₁ hτ₁
  rw [nnnfNearOutageTZF_of_lt hratio, nnnfNearOutageTZF_of_lt hratio,
    nnnfNearOutageIntegral_eq_radial_avg, nnnfNearOutageIntegral_eq_radial_avg]
  let h : ℝ → ℝ := fun r ↦
    (upsilonNear lam_n' R₁ / upsilonNear lam_n R₁) * Real.exp (-Real.pi * (lam_n' - lam_n) * r ^ 2)
  have hu : 0 < upsilonNear lam_n R₁ := upsilonNear_pos hlam hR₁
  have hu' : 0 < upsilonNear lam_n' R₁ := upsilonNear_pos hlam' hR₁
  have hh_anti : StrictAntiOn h (Set.Icc 0 R₁) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
    dsimp [h]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (div_pos hu' hu)
    have hsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith [hr₁.1]
    have hpi_d : 0 < Real.pi * (lam_n' - lam_n) := mul_pos Real.pi_pos (sub_pos.mpr hll')
    nlinarith
  exact integral_mul_lt_of_likelihoodRatio_strictAnti hR₁
    (by rw [funext (nearestNearRadialPDF_def lam_n' R₁)]; fun_prop)
    (by rw [funext (nearestNearRadialPDF_def lam_n R₁)]; fun_prop)
    (by dsimp [h]; fun_prop) (continuousOn_nearAngularAvg hμ.le hqr hρr hR₁ hα)
    (fun r _ ↦ by
      rw [nearestNearRadialPDF_def, nearestNearRadialPDF_def]; dsimp [h]
      calc upsilonNear lam_n' R₁ * r * Real.exp (-Real.pi * lam_n' * r ^ 2) =
            upsilonNear lam_n' R₁ * r *
              (Real.exp (-Real.pi * (lam_n' - lam_n) * r ^ 2) *
                Real.exp (-Real.pi * lam_n * r ^ 2)) := by
              rw [← Real.exp_add]; congr 2; ring
        _ = (upsilonNear lam_n' R₁ / upsilonNear lam_n R₁) *
              Real.exp (-Real.pi * (lam_n' - lam_n) * r ^ 2) *
              (upsilonNear lam_n R₁ * r * Real.exp (-Real.pi * lam_n * r ^ 2)) := by
              field_simp [hu.ne'])
    (fun r hr ↦ by rw [nearestNearRadialPDF_def]; have := hr.1; positivity)
    hh_anti (strictMonoOn_nearAngularAvg hμ hqr hρr hR₁ hα)
    ((integral_nearestNearRadialPDF hlam' hR₁).trans (integral_nearestNearRadialPDF hlam hR₁).symm)

/-- Strict density monotonicity of NNNF far-user outage probability (Section V):
increasing the far-user PPP density $\lambda_f < \lambda_f'$ strictly decreases
$P_{\mathrm{out}, 2}^{\mathrm{TZF}, f^*}$. -/
theorem nnnfFarOutageTZF_strictAnti_lam
    {N_R N_T : ℕ} (hNR : 0 < N_R) (hNT : 1 < N_T)
    {lam_f lam_f' ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α : ℝ}
    (hlam : 0 < lam_f) (hll' : lam_f < lam_f')
    (hρs : 0 < ρ_s) (hρr : 0 < ρ_r) (ha₁ : 0 < a₁)
    (hτ₂ : 0 < τ₂) (hratio : τ₂ < a₂ / a₁) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hR : R₂ < R₃) (hα : 0 < α) :
    nnnfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f' R₁ R₂ R₃ α <
      nnnfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α := by
  have hlam' : 0 < lam_f' := lt_trans hlam hll'
  have hβ : 0 < betaParam τ₂ ρ_r := by rw [betaParam_def]; exact div_pos hτ₂ hρr
  have hsucc_pos : 0 < relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ α :=
    relayDecodeSuccessProb_pos hNR hρs ha₁ hτ₂ hratio hR₁
  have hu : 0 < upsilonFar lam_f R₂ R₃ := upsilonFar_pos hlam hR₂.le hR
  have hu' : 0 < upsilonFar lam_f' R₂ R₃ := upsilonFar_pos hlam' hR₂.le hR
  let h : ℝ → ℝ := fun r ↦
    (upsilonFar lam_f' R₂ R₃ / upsilonFar lam_f R₂ R₃) *
      Real.exp (-Real.pi * (lam_f' - lam_f) * (r ^ 2 - R₂ ^ 2))
  have hh_anti : StrictAntiOn h (Set.Icc R₂ R₃) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
    dsimp [h]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (div_pos hu' hu)
    have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hR₂ hr₁.1
    have hsq : r₁ ^ 2 - R₂ ^ 2 < r₂ ^ 2 - R₂ ^ 2 := by nlinarith
    have hpi_d : 0 < Real.pi * (lam_f' - lam_f) := mul_pos Real.pi_pos (sub_pos.mpr hll')
    nlinarith
  have hhop2 : nnnfFarSecondHopIntegral N_T (betaParam τ₂ ρ_r) lam_f' α R₂ R₃ <
      nnnfFarSecondHopIntegral N_T (betaParam τ₂ ρ_r) lam_f α R₂ R₃ := by
    rw [nnnfFarSecondHopIntegral_eq_radial_kernel, nnnfFarSecondHopIntegral_eq_radial_kernel]
    exact integral_mul_lt_of_likelihoodRatio_strictAnti hR
      (by rw [funext (nearestFarRadialPDF_def lam_f' R₂ R₃)]; fun_prop)
      (by rw [funext (nearestFarRadialPDF_def lam_f R₂ R₃)]; fun_prop)
      (by dsimp [h]; fun_prop) (continuousOn_farSecondHopKernel hNT hβ hα hR₂)
      (fun r _ ↦ by
        rw [nearestFarRadialPDF_def, nearestFarRadialPDF_def]; dsimp [h]
        calc upsilonFar lam_f' R₂ R₃ * r * Real.exp (-Real.pi * lam_f' * (r ^ 2 - R₂ ^ 2)) =
              upsilonFar lam_f' R₂ R₃ * r *
                (Real.exp (-Real.pi * (lam_f' - lam_f) * (r ^ 2 - R₂ ^ 2)) *
                  Real.exp (-Real.pi * lam_f * (r ^ 2 - R₂ ^ 2))) := by
                rw [← Real.exp_add]; congr 2; ring
          _ = (upsilonFar lam_f' R₂ R₃ / upsilonFar lam_f R₂ R₃) *
                Real.exp (-Real.pi * (lam_f' - lam_f) * (r ^ 2 - R₂ ^ 2)) *
                (upsilonFar lam_f R₂ R₃ * r *
                  Real.exp (-Real.pi * lam_f * (r ^ 2 - R₂ ^ 2))) := by
                field_simp [hu.ne'])
      (fun r hr ↦ by rw [nearestFarRadialPDF_def]; have := lt_trans hR₂ hr.1; positivity)
      hh_anti (strictMonoOn_farSecondHopKernel hNT hβ hα hR₂)
      ((integral_nearestFarRadialPDF hlam' hR₂.le hR).trans
        (integral_nearestFarRadialPDF hlam hR₂.le hR).symm)
  rw [nnnfFarOutageTZF_of_lt hratio, nnnfFarOutageTZF_of_lt hratio,
    ← nnnfFarOutageIntegral_eq_twoHop hlam' hR₂ hR, ← nnnfFarOutageIntegral_eq_twoHop hlam hR₂ hR,
    twoHopOutageFromFailure_def, twoHopOutageFromFailure_def]
  nlinarith

/-! ### Section 4: Concrete Product-Probability-Space Section V Joint Non-Vacuity Witness -/

/-- Canonical product sample space carrying independent near-user and far-user spatial locations
and Rayleigh fading channel realizations for Section V. -/
abbrev SectionVBenchSpace : Type :=
  (EuclideanSpace ℝ (Fin 2) × ((ℝ × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ))) ×
    (((Fin 1 → ℂ) × (Fin 3 → ℂ)) × ((Fin 2 → ℂ) × (Fin 3 → ℂ)))

private noncomputable def sectionVBenchSp :=
  (uniformDiscMeasure 2).prod
    (((nearestNearRadialMeasure 1 2).prod uniformAngleMeasure).prod
      ((uniformRingMeasure 8 10).prod (nearestFarRadialMeasure 1 8 10)))

private noncomputable def sectionVBenchCh :=
  ((properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)).prod
    (properComplexGaussianMeasure 0 (((0.1 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)))).prod
    ((properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)).prod
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin 3) (Fin 3) ℂ)))

/-- Canonical product probability measure on `SectionVBenchSpace` with Section V benchmark
parameters ($R_1 = 2$, $R_2 = 8$, $R_3 = 10$, $\lambda_n = \lambda_f = 1$, $q_r = 0.1$,
$N_R = 2$, $N_T = 3$). -/
noncomputable def sectionVBenchMeasure : Measure SectionVBenchSpace :=
  sectionVBenchSp.prod sectionVBenchCh

theorem sectionVBenchMeasure_def :
    sectionVBenchMeasure =
      ((uniformDiscMeasure 2).prod
        (((nearestNearRadialMeasure 1 2).prod uniformAngleMeasure).prod
          ((uniformRingMeasure 8 10).prod (nearestFarRadialMeasure 1 8 10)))).prod
        (((properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)).prod
          (properComplexGaussianMeasure 0
            (((0.1 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)))).prod
          ((properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)).prod
            (properComplexGaussianMeasure 0 (1 : Matrix (Fin 3) (Fin 3) ℂ)))) := by rfl

private lemma hasLaw_fst_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] :
    HasLaw Prod.fst μ (μ.prod ν) := ⟨measurable_fst.aemeasurable, by simp⟩

private lemma hasLaw_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SFinite ν] :
    HasLaw Prod.snd ν (μ.prod ν) := ⟨measurable_snd.aemeasurable, by simp⟩

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun Prod.fst Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  simp

private lemma indepFun_of_hasLaw_prod {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure α} {ν : Measure β} {X : Ω → α} {Y : Ω → β}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod ν) P) : IndepFun X Y P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    hX.map_eq, hY.map_eq]; exact hXY.map_eq

private lemma indepFun_reassoc_left {Ω α β γ δ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] {P : Measure Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ}
    (h : IndepFun (fun ω ↦ (X ω, (Y ω, Z ω))) W P) :
    IndepFun (fun ω ↦ ((X ω, Y ω), Z ω)) W P :=
  h.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)) measurable_id

private lemma indepFun_middle_of_indepFun_prod {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} {ν : Measure β} {κ : Measure γ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hZ : HasLaw Z κ P)
    (hYZ : HasLaw (fun ω ↦ (Y ω, Z ω)) (ν.prod κ) P)
    (hX_YZ : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) :
    IndepFun Y (fun ω ↦ (X ω, Z ω)) P ∧ IndepFun X Z P ∧
      IndepFun (fun ω ↦ (X ω, Y ω)) Z P := by
  have hXZ : IndepFun X Z P := hX_YZ.comp measurable_id measurable_snd
  have hXY : IndepFun X Y P := hX_YZ.comp measurable_id measurable_fst
  have hjoint : P.map (fun ω ↦ (X ω, (Y ω, Z ω))) = μ.prod (ν.prod κ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hYZ.aemeasurable).mp hX_YZ,
      hX.map_eq, hYZ.map_eq]
  have hswap_map : P.map (fun ω ↦ (Y ω, (X ω, Z ω))) = ν.prod (μ.prod κ) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    let E : Set (α × (β × γ)) := {p | p.2.1 ∈ s ∧ (p.1, p.2.2) ∈ t}
    have hE_meas : MeasurableSet E := (measurable_fst.comp measurable_snd hs).inter
      ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) ht)
    rw [Measure.map_apply_of_aemeasurable
        (hY.aemeasurable.prodMk (hX.aemeasurable.prodMk hZ.aemeasurable)) (hs.prod ht),
      show (fun ω ↦ (Y ω, (X ω, Z ω))) ⁻¹' (s ×ˢ t) =
        (fun ω ↦ (X ω, (Y ω, Z ω))) ⁻¹' E from rfl,
      ← Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hYZ.aemeasurable) hE_meas,
      hjoint, Measure.prod_apply (μ := μ) (ν := ν.prod κ) hE_meas]
    simp_rw [show ∀ x : α, (ν.prod κ) (Prod.mk x ⁻¹' E) = ν s * κ (Prod.mk x ⁻¹' t) from
      fun x ↦ by rw [show Prod.mk x ⁻¹' E = s ×ˢ (Prod.mk x ⁻¹' t) from rfl, Measure.prod_prod]]
    rw [lintegral_const_mul' _ _ (measure_ne_top ν s), ← Measure.prod_apply (μ := μ) (ν := κ) ht]
  have hassoc_map : P.map (fun ω ↦ ((X ω, Y ω), Z ω)) = (μ.prod ν).prod κ := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    let E : Set (α × (β × γ)) := {p | (p.1, p.2.1) ∈ s ∧ p.2.2 ∈ t}
    have hE_meas : MeasurableSet E :=
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hs).inter
        ((measurable_snd.comp measurable_snd) ht)
    rw [Measure.map_apply_of_aemeasurable
        ((hX.aemeasurable.prodMk hY.aemeasurable).prodMk hZ.aemeasurable) (hs.prod ht),
      show (fun ω ↦ ((X ω, Y ω), Z ω)) ⁻¹' (s ×ˢ t) =
        (fun ω ↦ (X ω, (Y ω, Z ω))) ⁻¹' E from rfl,
      ← Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hYZ.aemeasurable) hE_meas,
      hjoint, Measure.prod_apply (μ := μ) (ν := ν.prod κ) hE_meas]
    simp_rw [show ∀ x : α, (ν.prod κ) (Prod.mk x ⁻¹' E) = ν (Prod.mk x ⁻¹' s) * κ t from
      fun x ↦ by rw [show Prod.mk x ⁻¹' E = (Prod.mk x ⁻¹' s) ×ˢ t from rfl, Measure.prod_prod]]
    rw [lintegral_mul_const' _ _ (measure_ne_top κ t), ← Measure.prod_apply (μ := μ) (ν := ν) hs]
  have hXZ_map : P.map (fun ω ↦ (X ω, Z ω)) = μ.prod κ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable).mp hXZ,
      hX.map_eq, hZ.map_eq]
  have hXY_map : P.map (fun ω ↦ (X ω, Y ω)) = μ.prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY,
      hX.map_eq, hY.map_eq]
  exact ⟨by rw [indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable
      (hX.aemeasurable.prodMk hZ.aemeasurable), hswap_map, hY.map_eq, hXZ_map],
    hXZ,
    by rw [indepFun_iff_map_prod_eq_prod_map_map (hX.aemeasurable.prodMk hY.aemeasurable)
      hZ.aemeasurable, hassoc_map, hXY_map, hZ.map_eq]⟩

private lemma sectionVBench_sp_ch_prob :
    IsProbabilityMeasure (uniformDiscMeasure 2) ∧
      IsProbabilityMeasure (nearestNearRadialMeasure 1 2) ∧
      IsProbabilityMeasure uniformAngleMeasure ∧
      IsProbabilityMeasure (uniformRingMeasure 8 10) ∧
      IsProbabilityMeasure (nearestFarRadialMeasure 1 8 10) ∧
      IsProbabilityMeasure sectionVBenchSp ∧ IsProbabilityMeasure sectionVBenchCh ∧
      IsProbabilityMeasure sectionVBenchMeasure := by
  have h1 := isProbabilityMeasure_uniformDiscMeasure (R₁ := 2) (by norm_num)
  have h2 := isProbabilityMeasure_nearestNearRadialMeasure (lam_n := 1) (R₁ := 2)
    zero_lt_one (by norm_num)
  have h3 := isProbabilityMeasure_uniformAngleMeasure
  have h4 := isProbabilityMeasure_uniformRingMeasure (R₂ := 8) (R₃ := 10)
    (by norm_num) (by norm_num)
  have h5 := isProbabilityMeasure_nearestFarRadialMeasure (lam_f := 1) (R₂ := 8) (R₃ := 10)
    zero_lt_one (by norm_num) (by norm_num)
  have hsp : IsProbabilityMeasure sectionVBenchSp := by dsimp [sectionVBenchSp]; infer_instance
  have hch : IsProbabilityMeasure sectionVBenchCh := by dsimp [sectionVBenchCh]; infer_instance
  exact ⟨h1, h2, h3, h4, h5, hsp, hch, by dsimp [sectionVBenchMeasure]; infer_instance⟩

/-- Concrete Section V benchmark joint non-vacuity witness: instantiates all standing and local
hypotheses simultaneously on `sectionVBenchMeasure` for $a_1 = 0.2$, $a_2 = 0.8$, $K = 3$,
$R_1 = 2$, $R_2 = 8$, $R_3 = 10$, $N_T = 3$, $N_R = 2$, $\alpha = 3$, $\lambda_n = \lambda_f = 1$,
$q_r = 0.1$, $\mathcal{R}_1 = \mathcal{R}_2 = 0.4$, and $\rho_s = \rho_r = 10$, proving:
1. Power allocation, rate feasibility, circular relay selection ($K = 3$), and non-degenerate SI
   cancellation;
2. `IsProbabilityMeasure sectionVBenchMeasure` and all `HasLaw` and `IndepFun` hypotheses of
   `rnrfNearOutage_prob_eq`, `nnnfNearOutage_prob_eq`, `rnrfFarOutageTZF_prob_eq`, and
   `nnnfFarOutageTZF_prob_eq` simultaneously;
3. Strict outage probability superiority of NNNF over RNRF at both the near user and the far user.
-/
theorem sectionV_benchmark_joint_nonvacuity :
    let a₁ : ℝ := 0.2; let a₂ : ℝ := 0.8; let R₁ : ℝ := 2; let R₂ : ℝ := 8; let R₃ : ℝ := 10
    let α : ℝ := 3; let lam_n : ℝ := 1; let lam_f : ℝ := 1; let q_r : ℝ := 0.1
    let τ₁ : ℝ := rateThreshold 0.4; let τ₂ : ℝ := rateThreshold 0.4
    let ρ_s : ℝ := 10; let ρ_r : ℝ := 10
    let H_RR : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]
    let h_R_det : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let w_t : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let x_rnrf : SectionVBenchSpace → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ω.1.1
    let r_nnnf : SectionVBenchSpace → ℝ := fun ω ↦ ω.1.2.1.1
    let θ_nnnf : SectionVBenchSpace → ℝ := fun ω ↦ ω.1.2.1.2
    let x_far : SectionVBenchSpace → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ω.1.2.2.1
    let r_far : SectionVBenchSpace → ℝ := fun ω ↦ ω.1.2.2.2
    let h₁ : SectionVBenchSpace → Fin 1 → ℂ := fun ω ↦ ω.2.1.1
    let f₁ : SectionVBenchSpace → Fin 3 → ℂ := fun ω ↦ ω.2.1.2
    let h_R : SectionVBenchSpace → Fin 2 → ℂ := fun ω ↦ ω.2.2.1
    let f₂ : SectionVBenchSpace → Fin 3 → ℂ := fun ω ↦ ω.2.2.2
    (a₁ + a₂ = 1 ∧ 0 < a₁ ∧ a₁ < a₂ ∧ 0 < τ₁ ∧ 0 < τ₂ ∧ τ₂ < a₂ / a₁ ∧
      (∃ k : Fin 3, dist (circularRelayPoint R₁ 3 k) (polarPoint 1 0) =
        minRelayDist R₁ (Nat.succ_pos 2) (polarPoint 1 0)) ∧
      effectiveSIChannel H_RR h_R_det ≠ 0 ∧
      ∀ f : EuclideanSpace ℂ (Fin 3),
        inner ℂ (mrcBeamformer h_R_det)
          (WithLp.toLp 2 (H_RR *ᵥ (tzfBeamformerOfMatrix H_RR h_R_det f).ofLp)) = 0) ∧
    (IsProbabilityMeasure sectionVBenchMeasure ∧
      HasLaw x_rnrf (uniformDiscMeasure R₁) sectionVBenchMeasure ∧
      HasLaw r_nnnf (nearestNearRadialMeasure lam_n R₁) sectionVBenchMeasure ∧
      HasLaw θ_nnnf uniformAngleMeasure sectionVBenchMeasure ∧
      HasLaw x_far (uniformRingMeasure R₂ R₃) sectionVBenchMeasure ∧
      HasLaw r_far (nearestFarRadialMeasure lam_f R₂ R₃) sectionVBenchMeasure ∧
      HasLaw h₁ (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))
        sectionVBenchMeasure ∧
      HasLaw f₁ (properComplexGaussianMeasure 0 ((q_r : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)))
        sectionVBenchMeasure ∧
      HasLaw h_R (properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ))
        sectionVBenchMeasure ∧
      HasLaw f₂ (properComplexGaussianMeasure 0 (1 : Matrix (Fin 3) (Fin 3) ℂ))
        sectionVBenchMeasure ∧
      IndepFun x_rnrf (fun ω ↦ (h₁ ω, f₁ ω)) sectionVBenchMeasure ∧
      IndepFun h₁ f₁ sectionVBenchMeasure ∧
      IndepFun r_nnnf θ_nnnf sectionVBenchMeasure ∧
      IndepFun (fun ω ↦ (r_nnnf ω, θ_nnnf ω)) (fun ω ↦ (h₁ ω, f₁ ω)) sectionVBenchMeasure ∧
      IndepFun h_R (fun ω ↦ (x_far ω, f₂ ω)) sectionVBenchMeasure ∧
      IndepFun x_far f₂ sectionVBenchMeasure ∧
      IndepFun h_R (fun ω ↦ (r_far ω, f₂ ω)) sectionVBenchMeasure ∧
      IndepFun r_far f₂ sectionVBenchMeasure ∧
      ‖w_t‖ = 1) ∧
    (nnnfNearOutageTZF lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α 0 <
        rnrfNearOutageTZF ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α 0 ∧
      nnnfFarOutageTZF 2 3 ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α <
        rnrfFarOutageTZF 2 3 ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α) := by
  intro a₁ a₂ R₁ R₂ R₃ α lam_n lam_f q_r τ₁ τ₂ ρ_s ρ_r H_RR h_R_det w_t
    x_rnrf r_nnnf θ_nnnf x_far r_far h₁ f₁ h_R f₂
  have hτ₁_pos : 0 < τ₁ := rateThreshold_pos (by norm_num)
  have hτ₂_lt : τ₂ < a₂ / a₁ := by
    dsimp [τ₂, a₁, a₂]; rw [rateThreshold_def]
    have hpow : (2 : ℝ) ^ (0.4 : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
    norm_num at hpow ⊢; linarith
  have hsi_ne : effectiveSIChannel H_RR h_R_det ≠ 0 := by
    intro h0; have hcomp := congrFun (congrArg WithLp.ofLp h0) 0
    simp [effectiveSIChannel_def, H_RR, h_R_det, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      at hcomp
  have hw_norm : ‖w_t‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [w_t]
  obtain ⟨_, _, _, _, _, _, _, hprob⟩ := sectionVBench_sp_ch_prob
  have hsp : HasLaw Prod.fst sectionVBenchSp sectionVBenchMeasure := hasLaw_fst_prod _ _
  have hch : HasLaw Prod.snd sectionVBenchCh sectionVBenchMeasure := hasLaw_snd_prod _ _
  have hind_sp_ch : IndepFun Prod.fst Prod.snd sectionVBenchMeasure := indepFun_fst_snd_prod _ _
  have hx_rnrf := (hasLaw_fst_prod _ _).comp hsp
  have hnnnf_pair := (hasLaw_fst_prod _ _).comp ((hasLaw_snd_prod _ _).comp hsp)
  have hr_nnnf := (hasLaw_fst_prod _ _).comp hnnnf_pair
  have hθ_nnnf := (hasLaw_snd_prod _ _).comp hnnnf_pair
  have hfar_pair := (hasLaw_snd_prod _ _).comp ((hasLaw_snd_prod _ _).comp hsp)
  have hx_far := (hasLaw_fst_prod _ _).comp hfar_pair
  have hr_far := (hasLaw_snd_prod _ _).comp hfar_pair
  have hh₁f₁_pair := (hasLaw_fst_prod _ _).comp hch
  have hh₁ := (hasLaw_fst_prod _ _).comp hh₁f₁_pair
  have hf₁ := (hasLaw_snd_prod _ _).comp hh₁f₁_pair
  have hhRf₂_pair := (hasLaw_snd_prod _ _).comp hch
  have hh_R := (hasLaw_fst_prod _ _).comp hhRf₂_pair
  have hf₂ := (hasLaw_snd_prod _ _).comp hhRf₂_pair
  obtain ⟨hind_hop_rnrf, hind_xf, _⟩ := indepFun_middle_of_indepFun_prod
    hx_far hh_R hf₂ hhRf₂_pair
    (hind_sp_ch.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)) measurable_snd)
  obtain ⟨hind_hop_nnnf, hind_rf, _⟩ := indepFun_middle_of_indepFun_prod
    hr_far hh_R hf₂ hhRf₂_pair
    (hind_sp_ch.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)) measurable_snd)
  exact ⟨⟨by norm_num, by norm_num, by norm_num, hτ₁_pos, hτ₁_pos, hτ₂_lt,
      exists_relay_eq_minRelayDist R₁ (Nat.succ_pos 2) (polarPoint 1 0),
      hsi_ne, fun f ↦ inner_mrcBeamformer_H_RR_tzfBeamformerOfMatrix H_RR h_R_det f⟩,
    ⟨hprob, hx_rnrf, hr_nnnf, hθ_nnnf, hx_far, hr_far, hh₁, hf₁, hh_R, hf₂,
      hind_sp_ch.comp measurable_fst measurable_fst,
      indepFun_of_hasLaw_prod hh₁ hf₁ hh₁f₁_pair,
      indepFun_of_hasLaw_prod hr_nnnf hθ_nnnf hnnnf_pair,
      hind_sp_ch.comp (measurable_fst.comp measurable_snd) measurable_fst,
      hind_hop_rnrf, hind_xf, hind_hop_nnnf, hind_rf, hw_norm⟩,
    ⟨nnnfNearOutageTZF_lt_rnrfNearOutageTZF (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hτ₁_pos hτ₂_lt (by norm_num) (by norm_num) (by norm_num) 0,
      nnnfFarOutageTZF_lt_rnrfFarOutageTZF (by omega) (by omega) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hτ₁_pos hτ₂_lt (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)⟩⟩

/-- Concrete Section V benchmark non-vacuity witness for the four coupled random-TZF probability
theorems (`rnrfNearOutage_tzf_prob_eq`, `nnnfNearOutage_tzf_prob_eq`, `rnrfFarOutageTZF_prob_eq`,
and `nnnfFarOutageTZF_prob_eq`) simultaneously on `sectionVBenchMeasure`. -/
theorem sectionV_benchmark_coupled_tzf_nonvacuity :
    let a₁ : ℝ := 0.2; let a₂ : ℝ := 0.8; let R₁ : ℝ := 2; let R₂ : ℝ := 8; let R₃ : ℝ := 10
    let α : ℝ := 3; let lam_n : ℝ := 1; let lam_f : ℝ := 1; let q_r : ℝ := 0.1
    let τ₁ : ℝ := rateThreshold 0.4; let τ₂ : ℝ := rateThreshold 0.4
    let ρ_s : ℝ := 10; let ρ_r : ℝ := 10
    let H_RR : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]
    let x_rnrf : SectionVBenchSpace → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ω.1.1
    let r_nnnf : SectionVBenchSpace → ℝ := fun ω ↦ ω.1.2.1.1
    let θ_nnnf : SectionVBenchSpace → ℝ := fun ω ↦ ω.1.2.1.2
    let x_far : SectionVBenchSpace → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ω.1.2.2.1
    let r_far : SectionVBenchSpace → ℝ := fun ω ↦ ω.1.2.2.2
    let h₁ : SectionVBenchSpace → Fin 1 → ℂ := fun ω ↦ ω.2.1.1
    let f₁ : SectionVBenchSpace → Fin 3 → ℂ := fun ω ↦ ω.2.1.2
    let h_R : SectionVBenchSpace → Fin 2 → ℂ := fun ω ↦ ω.2.2.1
    let f₂ : SectionVBenchSpace → Fin 3 → ℂ := fun ω ↦ ω.2.2.2
    (H_RR ≠ 0 ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < τ₁ ∧ 0 < τ₂ ∧ τ₂ < a₂ / a₁ ∧
      0 < q_r ∧ 0 < ρ_s ∧ 0 < ρ_r ∧ 0 < lam_n ∧ 0 < lam_f ∧
      0 < R₁ ∧ 0 < R₂ ∧ R₂ < R₃ ∧ 0 < α) ∧
    (IsProbabilityMeasure sectionVBenchMeasure ∧
      HasLaw x_rnrf (uniformDiscMeasure R₁) sectionVBenchMeasure ∧
      HasLaw r_nnnf (nearestNearRadialMeasure lam_n R₁) sectionVBenchMeasure ∧
      HasLaw θ_nnnf uniformAngleMeasure sectionVBenchMeasure ∧
      HasLaw x_far (uniformRingMeasure R₂ R₃) sectionVBenchMeasure ∧
      HasLaw r_far (nearestFarRadialMeasure lam_f R₂ R₃) sectionVBenchMeasure ∧
      HasLaw h₁ (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))
        sectionVBenchMeasure ∧
      HasLaw f₁ (properComplexGaussianMeasure 0 ((q_r : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)))
        sectionVBenchMeasure ∧
      HasLaw h_R (properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ))
        sectionVBenchMeasure ∧
      HasLaw f₂ (properComplexGaussianMeasure 0 (1 : Matrix (Fin 3) (Fin 3) ℂ))
        sectionVBenchMeasure) ∧
    (IndepFun x_rnrf h₁ sectionVBenchMeasure ∧
      IndepFun (fun ω ↦ (x_rnrf ω, h₁ ω)) f₁ sectionVBenchMeasure ∧
      IndepFun h_R f₂ sectionVBenchMeasure ∧
      IndepFun (fun ω ↦ ((x_rnrf ω, h₁ ω), f₁ ω)) (fun ω ↦ (h_R ω, f₂ ω)) sectionVBenchMeasure ∧
      IndepFun r_nnnf θ_nnnf sectionVBenchMeasure ∧
      IndepFun (fun ω ↦ (r_nnnf ω, θ_nnnf ω)) h₁ sectionVBenchMeasure ∧
      IndepFun (fun ω ↦ ((r_nnnf ω, θ_nnnf ω), h₁ ω)) f₁ sectionVBenchMeasure ∧
      IndepFun (fun ω ↦ (((r_nnnf ω, θ_nnnf ω), h₁ ω), f₁ ω)) (fun ω ↦ (h_R ω, f₂ ω))
        sectionVBenchMeasure ∧
      IndepFun h_R (fun ω ↦ (x_far ω, f₂ ω)) sectionVBenchMeasure ∧
      IndepFun x_far f₂ sectionVBenchMeasure ∧
      IndepFun h_R (fun ω ↦ (r_far ω, f₂ ω)) sectionVBenchMeasure ∧
      IndepFun r_far f₂ sectionVBenchMeasure) := by
  intro a₁ a₂ R₁ R₂ R₃ α lam_n lam_f q_r τ₁ τ₂ ρ_s ρ_r H_RR
    x_rnrf r_nnnf θ_nnnf x_far r_far h₁ f₁ h_R f₂
  obtain ⟨⟨_, ha₁, _, hτ₁, hτ₂, hτ₂_lt, _, _, _⟩,
    ⟨hprob, hx_rnrf, hr_nnnf, hθ_nnnf, hx_far, hr_far, hh₁, hf₁, hh_R, hf₂,
      hind_x_hf, _, hind_rθ, hind_loc_ch, hind_hop_rnrf, hind_xf, hind_hop_nnnf, hind_rf, _⟩, _⟩ :=
    sectionV_benchmark_joint_nonvacuity
  have hH_ne : H_RR ≠ 0 := by
    intro h0; have h00 := congrFun (congrFun h0 0) 0; simp [H_RR] at h00
  obtain ⟨_, _, _, _, _, _, _, _⟩ := sectionVBench_sp_ch_prob
  have hsp : HasLaw Prod.fst sectionVBenchSp sectionVBenchMeasure := hasLaw_fst_prod _ _
  have hch : HasLaw Prod.snd sectionVBenchCh sectionVBenchMeasure := hasLaw_snd_prod _ _
  have hind_sp_ch : IndepFun Prod.fst Prod.snd sectionVBenchMeasure := indepFun_fst_snd_prod _ _
  have hnnnf_pair := (hasLaw_fst_prod _ _).comp ((hasLaw_snd_prod _ _).comp hsp)
  have hh₁f₁_pair := (hasLaw_fst_prod _ _).comp hch
  have hhRf₂_pair := (hasLaw_snd_prod _ _).comp hch
  exact ⟨⟨hH_ne, ha₁, by norm_num, hτ₁, hτ₂, hτ₂_lt, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨hprob, hx_rnrf, hr_nnnf, hθ_nnnf, hx_far, hr_far, hh₁, hf₁, hh_R, hf₂⟩,
    ⟨hind_x_hf.comp measurable_id measurable_fst,
      (indepFun_middle_of_indepFun_prod hx_rnrf hh₁ hf₁ hh₁f₁_pair hind_x_hf).2.2,
      indepFun_of_hasLaw_prod hh_R hf₂ hhRf₂_pair,
      indepFun_reassoc_left (indepFun_middle_of_indepFun_prod hx_rnrf hh₁f₁_pair hhRf₂_pair hch
        (hind_sp_ch.comp measurable_fst measurable_id)).2.2,
      hind_rθ, hind_loc_ch.comp measurable_id measurable_fst,
      (indepFun_middle_of_indepFun_prod hnnnf_pair hh₁ hf₁ hh₁f₁_pair hind_loc_ch).2.2,
      indepFun_reassoc_left (indepFun_middle_of_indepFun_prod hnnnf_pair hh₁f₁_pair hhRf₂_pair hch
        (hind_sp_ch.comp (measurable_fst.comp measurable_snd) measurable_id)).2.2,
      hind_hop_rnrf, hind_xf, hind_hop_nnnf, hind_rf⟩⟩

end Papers.arxiv_1708_03919
