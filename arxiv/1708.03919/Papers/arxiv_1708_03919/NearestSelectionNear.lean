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

public import Papers.arxiv_1708_03919.RandomSelectionNear
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Near-User Outage Probability under NNNF Selection (Section IV-A)

Formalizes Section IV-A of `arXiv:1708.03919v1` (Proposition 3, Corollary 3, Eqs. (26)–(29))
under standard Lean axioms, building on `RandomSelectionNear` without duplicate definitions:
* Proposition 3, Eqs. (26)–(28): `nnnfNearOutageIntegral`, `nnnfNearOutageIntegral_indep_theta_r`,
  `nnnfNearOutageFromPDF`, `nnnfNearOutageFromPDF_eq_nnnfNearOutageIntegral`, `nnnfNearOutageTZF`,
  `nnnfNearOutageTZF_of_lt`, `nnnfNearOutageTZF_of_ge`, `nnnfNearOutage_prob_eq`,
  `nnnfNearOutage_randomBeamformer_prob_eq`, and `nnnfNearOutage_tzf_prob_eq`.
* Corollary 3, Eq. (29): `nnnfNearOutageBoundIntegral`, `nnnfNearOutageChebyshev`,
  `nnnfNearOutageBoundIntegral_neg_one_le_integral`, `nnnfNearOutageIntegral_le_boundIntegral_one`,
  and `tendsto_nnnfNearOutageChebyshev_atTop`.
-/

public section

namespace Papers.arxiv_1708_03919

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Real Topology Interval InnerProductSpace

/-! ### Section 1: NNNF Near-User Outage Probability (Proposition 3, Eqs. (26)–(28)) -/

/-- Exact 2D polar integral for the NNNF near-user outage probability when $\tau_2 < a_2 / a_1$. -/
noncomputable def nnnfNearOutageIntegral (lam_n μ q_r ρ_r R₁ α θ_r : ℝ) : ℝ :=
  (upsilonNear lam_n R₁ / (2 * Real.pi)) * ∫ r in (0 : ℝ)..R₁, ∫ θ_i in (-Real.pi)..Real.pi,
    r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i

theorem nnnfNearOutageIntegral_def (lam_n μ q_r ρ_r R₁ α θ_r : ℝ) :
    nnnfNearOutageIntegral lam_n μ q_r ρ_r R₁ α θ_r =
      (upsilonNear lam_n R₁ / (2 * Real.pi)) * ∫ r in (0 : ℝ)..R₁, ∫ θ_i in (-Real.pi)..Real.pi,
        r * Real.exp (-Real.pi * lam_n * r ^ 2) *
          nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i := by rfl

/-- Rotational invariance of `nnnfNearOutageIntegral`: integrating over $\theta_i \in [-\pi, \pi]$
eliminates dependence on the relay angle $\theta_r$. -/
theorem nnnfNearOutageIntegral_indep_theta_r (lam_n μ q_r ρ_r R₁ α θ_r : ℝ) :
    nnnfNearOutageIntegral lam_n μ q_r ρ_r R₁ α θ_r =
      nnnfNearOutageIntegral lam_n μ q_r ρ_r R₁ α 0 := by
  rw [nnnfNearOutageIntegral_def, nnnfNearOutageIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  let g : ℝ → ℝ := fun t ↦ r * Real.exp (-Real.pi * lam_n * r ^ 2) *
    nearPointwiseOutage μ q_r ρ_r R₁ α r 0 t
  have hper : Function.Periodic g (2 * Real.pi) := fun t ↦ by
    dsimp [g]
    rw [nearPointwiseOutage_def, nearPointwiseOutage_def,
      show (0 : ℝ) - (t + 2 * Real.pi) = (0 - t) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
  have harg : (fun θ_i ↦ r * Real.exp (-Real.pi * lam_n * r ^ 2) *
        nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) =
      fun θ_i ↦ g (θ_i - θ_r) := by
    funext θ_i
    dsimp [g]
    rw [nearPointwiseOutage_def, nearPointwiseOutage_def,
      show (0 : ℝ) - (θ_i - θ_r) = θ_r - θ_i by ring]
  rw [harg, intervalIntegral.integral_comp_sub_right g θ_r,
    show Real.pi - θ_r = (-Real.pi - θ_r) + 2 * Real.pi by ring,
    hper.intervalIntegral_add_eq (-Real.pi - θ_r) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]

/-- NNNF near-user outage probability in terms of the nearest-near radial PDF $f_{n^*}(r)$. -/
noncomputable def nnnfNearOutageFromPDF (lam_n μ q_r ρ_r R₁ α θ_r : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ r in (0 : ℝ)..R₁, ∫ θ_i in (-Real.pi)..Real.pi,
    nearestNearRadialPDF lam_n R₁ r * nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i

theorem nnnfNearOutageFromPDF_def (lam_n μ q_r ρ_r R₁ α θ_r : ℝ) :
    nnnfNearOutageFromPDF lam_n μ q_r ρ_r R₁ α θ_r =
      (1 / (2 * Real.pi)) * ∫ r in (0 : ℝ)..R₁, ∫ θ_i in (-Real.pi)..Real.pi,
        nearestNearRadialPDF lam_n R₁ r * nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i := by rfl

/-- Substituting $f_{n^*}(r) = \upsilon_n r e^{-\pi \lambda_n r^2}$ yields
`nnnfNearOutageIntegral`. -/
theorem nnnfNearOutageFromPDF_eq_nnnfNearOutageIntegral (lam_n μ q_r ρ_r R₁ α θ_r : ℝ) :
    nnnfNearOutageFromPDF lam_n μ q_r ρ_r R₁ α θ_r =
      nnnfNearOutageIntegral lam_n μ q_r ρ_r R₁ α θ_r := by
  dsimp [nnnfNearOutageFromPDF, nnnfNearOutageIntegral]; simp_rw [nearestNearRadialPDF_def]
  have hinner : (fun r : ℝ ↦ ∫ θ_i in (-Real.pi)..Real.pi,
        upsilonNear lam_n R₁ * r * Real.exp (-Real.pi * lam_n * r ^ 2) *
          nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) =
      (fun r : ℝ ↦ upsilonNear lam_n R₁ * ∫ θ_i in (-Real.pi)..Real.pi,
        r * Real.exp (-Real.pi * lam_n * r ^ 2) *
          nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) := by
    ext r; rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ_i; ring
  rw [hinner, intervalIntegral.integral_const_mul]; ring

/-- Full piecewise NNNF near-user outage probability $P_{\mathrm{out}, 1}^{\mathrm{TZF}, n^*}$. -/
noncomputable def nnnfNearOutageTZF (lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ) : ℝ :=
  if τ₂ < a₂ / a₁ then nnnfNearOutageIntegral lam_n (muParam ρ_s a₁ a₂ τ₁ τ₂) q_r ρ_r R₁ α θ_r
  else 1

theorem nnnfNearOutageTZF_def (lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ) :
    nnnfNearOutageTZF lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r =
      if τ₂ < a₂ / a₁ then
        nnnfNearOutageIntegral lam_n (muParam ρ_s a₁ a₂ τ₁ τ₂) q_r ρ_r R₁ α θ_r
      else 1 := by rfl

/-- In $\tau_2 < a_2 / a_1$, `nnnfNearOutageTZF` equals `nnnfNearOutageIntegral`. -/
theorem nnnfNearOutageTZF_of_lt {lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ} (h : τ₂ < a₂ / a₁) :
    nnnfNearOutageTZF lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r =
      nnnfNearOutageIntegral lam_n (muParam ρ_s a₁ a₂ τ₁ τ₂) q_r ρ_r R₁ α θ_r := by
  rw [nnnfNearOutageTZF_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- In $a_2 / a_1 \le \tau_2$, `nnnfNearOutageTZF` equals $1$. -/
theorem nnnfNearOutageTZF_of_ge {lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ} (h : a₂ / a₁ ≤ τ₂) :
    nnnfNearOutageTZF lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r = 1 := by
  rw [nnnfNearOutageTZF_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)]

private lemma exp_prod_near_slice_real {μ q_r ρ_r R₁ α r θ_r θ_i : ℝ}
    (hμ : 0 < μ) (hqr : 0 < q_r) (hρr : 0 ≤ ρ_r) (hr : 0 < r) (hlt : r < R₁) :
    ((expMeasure 1).prod (expMeasure (1 / q_r))).real
        {q : ℝ × ℝ | q.1 ≤ (ρ_r * (relayUserDist R₁ r θ_r θ_i) ^ (-α) * q.2 + 1) * μ * r ^ α} =
      nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure (1 / q_r)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hqr)
  have : IsProbabilityMeasure ((expMeasure (1 : ℝ)).prod (expMeasure (1 / q_r))) :=
    Measure.prod.instIsProbabilityMeasure _ _
  let d : ℝ := relayUserDist R₁ r θ_r θ_i
  have hd_pos : 0 < d := lt_of_lt_of_le (sub_pos_and_le_relayUserDist hr.le hlt θ_r θ_i).1
    (sub_pos_and_le_relayUserDist hr.le hlt θ_r θ_i).2
  have hdist_sq : 0 < R₁ ^ 2 + r ^ 2 - 2 * r * R₁ * Real.cos (θ_r - θ_i) := by
    have h1 := sub_sq_le_relayUserDistSq (le_trans hr.le hlt.le) hr.le θ_r θ_i
    rw [relayUserDistSq_def] at h1; nlinarith [sq_pos_of_pos (sub_pos.mpr hlt)]
  let S : Set (ℝ × ℝ) := {q | q.1 ≤ (ρ_r * d ^ (-α) * q.2 + 1) * μ * r ^ α}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_fst (by fun_prop)
  have hdpow : 0 ≤ d ^ (-α) := Real.rpow_nonneg hd_pos.le (-α)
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
    integral_expMeasure_eq_integral_Ioi (one_div_pos.mpr hqr)]
  have hcongr : (∫ y₀ in Set.Ioi (0 : ℝ), ((1 / q_r) * Real.exp (-((1 / q_r) * y₀))) • g y₀) =
      ∫ y₀ in Set.Ioi (0 : ℝ), (1 / q_r) *
        (1 - Real.exp (-(μ * (ρ_r * d ^ (-α) * y₀ + 1) * r ^ α))) * Real.exp (-y₀ / q_r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y₀ _ ↦ ?_
    simp only [smul_eq_mul, g]
    rw [show -((1 / q_r) * y₀) = -y₀ / q_r by ring,
      show (ρ_r * d ^ (-α) * y₀ + 1) * μ * r ^ α = μ * (ρ_r * d ^ (-α) * y₀ + 1) * r ^ α by ring]
    ring
  rw [hcongr, integral_exp_nearPointwiseOutage hqr hμ.le hρr hr.le hdist_sq]

private lemma nnnfNearOutage_prob_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ}
    (hlam : 0 < lam_n) (hR₁ : 0 < R₁) (hqr : 0 < q_r)
    (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {r_rv θ_rv Y₁ Y₀ : Ω → ℝ}
    (hY₁_nn : ∀ ω, 0 ≤ Y₁ ω) (hY₀_nn : ∀ ω, 0 ≤ Y₀ ω)
    (hjoint : HasLaw (fun ω ↦ ((r_rv ω, θ_rv ω), (Y₁ ω, Y₀ ω)))
      (((nearestNearRadialMeasure lam_n R₁).prod uniformAngleMeasure).prod
        ((expMeasure 1).prod (expMeasure (1 / q_r)))) P) :
    P.real {ω | ¬ (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ (r_rv ω)
          (relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω)) α (Y₁ ω) (Y₀ ω) ∧
        τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ (r_rv ω)
          (relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω)) α (Y₁ ω) (Y₀ ω))} =
      nnnfNearOutageTZF lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r := by
  let Mᵣ := nearestNearRadialMeasure lam_n R₁; let Mθ := uniformAngleMeasure
  have : IsProbabilityMeasure Mᵣ := isProbabilityMeasure_nearestNearRadialMeasure hlam hR₁
  have : IsProbabilityMeasure Mθ := isProbabilityMeasure_uniformAngleMeasure
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure (1 / q_r)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hqr)
  have : IsProbabilityMeasure ((expMeasure (1 : ℝ)).prod (expMeasure (1 / q_r))) :=
    Measure.prod.instIsProbabilityMeasure _ _
  have hr_law : HasLaw r_rv Mᵣ P := by
    have hf1 : HasLaw (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) (Mᵣ.prod Mθ)
        ((Mᵣ.prod Mθ).prod ((expMeasure 1).prod (expMeasure (1 / q_r)))) :=
      ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
    have hf2 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) Mᵣ (Mᵣ.prod Mθ) :=
      ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
    exact hf2.comp (hf1.comp hjoint)
  have hae_r : ∀ᵐ ω ∂P, 0 < r_rv ω ∧ r_rv ω < R₁ :=
    (hr_law.ae_iff (measurableSet_Ioo.mem)).mpr (ae_mem_Ioo_nearestNearRadialMeasure lam_n R₁)
  by_cases hratio : τ₂ < a₂ / a₁
  · rw [nnnfNearOutageTZF_of_lt hratio, ← nnnfNearOutageFromPDF_eq_nnnfNearOutageIntegral]
    let μ : ℝ := muParam ρ_s a₁ a₂ τ₁ τ₂; have hμ : 0 < μ := muParam_pos hρs ha₁ hτ₁
    let E : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      {p | p.2.1 ≤ (ρ_r * relayUserDist R₁ p.1.1 θ_r p.1.2 ^ (-α) * p.2.2 + 1) * μ * p.1.1 ^ α}
    have hE_meas : MeasurableSet E := by
      have hd_m : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
          relayUserDist R₁ p.1.1 θ_r p.1.2) := by simp_rw [relayUserDist_def]; fun_prop
      exact measurableSet_le (measurable_fst.comp measurable_snd) (by fun_prop)
    have hae_set : {ω | ¬ (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ (r_rv ω)
          (relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω)) α (Y₁ ω) (Y₀ ω) ∧
        τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ (r_rv ω)
          (relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω)) α (Y₁ ω) (Y₀ ω))} =ᵐ[P]
        (fun ω ↦ ((r_rv ω, θ_rv ω), (Y₁ ω, Y₀ ω))) ⁻¹' E := by
      filter_upwards [hae_r] with ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, μ]
      have hd_nn : 0 ≤ relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω) :=
        (lt_of_lt_of_le (sub_pos_and_le_relayUserDist hω.1.le hω.2 θ_r (θ_rv ω)).1
          (sub_pos_and_le_relayUserDist hω.1.le hω.2 θ_r (θ_rv ω)).2).le
      exact nearDecode_outage_iff_le_mu
        (d := relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω))
        (α := α) (Y₁ := Y₁ ω) (Y₀ := Y₀ ω)
        hρs hρr ha₁ hτ₁.le hτ₂ hratio hω.1 hd_nn (hY₀_nn ω)
    rw [measureReal_congr hae_set, Measure.real,
      ← Measure.map_apply_of_aemeasurable hjoint.aemeasurable hE_meas, hjoint.map_eq,
      Measure.prod_apply hE_meas, lintegral_prod _
        (measurable_measure_prodMk_left hE_meas).aemeasurable]
    let inner : ℝ → ℝ := fun r ↦ (1 / (2 * Real.pi)) *
      ∫ θ in (-Real.pi)..Real.pi, nearPointwiseOutage μ q_r ρ_r R₁ α (max 0 r) θ_r θ
    have hinner_ae : (fun r ↦ ∫⁻ θ,
          ((expMeasure (1 : ℝ)).prod (expMeasure (1 / q_r))) (Prod.mk (r, θ) ⁻¹' E) ∂Mθ) =ᵐ[Mᵣ]
        fun r ↦ ENNReal.ofReal (inner r) := by
      filter_upwards [ae_mem_Ioo_nearestNearRadialMeasure lam_n R₁] with r hr
      have hint_θ : Integrable (fun θ ↦ nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ) Mθ :=
        Integrable.of_bound
          ((by simp_rw [nearPointwiseOutage_def]; fun_prop : Measurable _).aestronglyMeasurable)
          1 (ae_of_all _ fun θ ↦ by
            rw [Real.norm_eq_abs,
              abs_of_nonneg (nearPointwiseOutage_bounds hμ.le hqr.le hρr hr.1.le).1]
            exact (nearPointwiseOutage_bounds hμ.le hqr.le hρr hr.1.le).2)
      have hcongr_θ : (fun θ ↦ ((expMeasure (1 : ℝ)).prod (expMeasure (1 / q_r)))
            (Prod.mk (r, θ) ⁻¹' E)) =
          fun θ ↦ ENNReal.ofReal (nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ) := funext fun θ ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def]
        exact congrArg ENNReal.ofReal (exp_prod_near_slice_real hμ hqr hρr hr.1 hr.2)
      rw [hcongr_θ, ← ofReal_integral_eq_lintegral_ofReal hint_θ (ae_of_all _ fun θ ↦
        (nearPointwiseOutage_bounds hμ.le hqr.le hρr hr.1.le).1),
        integral_uniformAngleMeasure_eq]; dsimp [inner]; rw [max_eq_right hr.1.le]
    have hinner_bnd : ∀ r : ℝ, 0 ≤ inner r ∧ inner r ≤ 1 := fun r ↦ by
      have hm : Measurable (fun θ : ℝ ↦ nearPointwiseOutage μ q_r ρ_r R₁ α (max 0 r) θ_r θ) := by
        simp_rw [nearPointwiseOutage_def]; fun_prop
      have hint_i : IntervalIntegrable
          (nearPointwiseOutage μ q_r ρ_r R₁ α (max 0 r) θ_r) volume (-Real.pi) Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
        refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
          hm.aestronglyMeasurable 1 (ae_of_all _ fun θ ↦ by
            rw [Real.norm_eq_abs,
              abs_of_nonneg (nearPointwiseOutage_bounds hμ.le hqr.le hρr (le_max_left 0 r)).1]
            exact (nearPointwiseOutage_bounds hμ.le hqr.le hρr (le_max_left 0 r)).2)
      have hhi := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        hint_i intervalIntegrable_const fun θ _ ↦
          (nearPointwiseOutage_bounds hμ.le hqr.le hρr (le_max_left 0 r)).2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hhi
      refine ⟨mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦
          (nearPointwiseOutage_bounds hμ.le hqr.le hρr (le_max_left 0 r)).1), ?_⟩
      calc inner r ≤ (1 / (2 * Real.pi)) * (Real.pi - -Real.pi) :=
            mul_le_mul_of_nonneg_left hhi (by positivity)
        _ = 1 := by field_simp [Real.pi_ne_zero]; ring
    have hinner_int : Integrable inner Mᵣ := by
      have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      have hm_prod : Measurable (fun p : ℝ × ℝ ↦
          nearPointwiseOutage μ q_r ρ_r R₁ α (max 0 p.1) θ_r p.2) := by
        simp_rw [nearPointwiseOutage_def]; fun_prop
      have hm_in : Measurable (fun r : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi,
          nearPointwiseOutage μ q_r ρ_r R₁ α (max 0 r) θ_r θ) := by
        simp_rw [intervalIntegral.integral_of_le hpi_le]
        exact (StronglyMeasurable.integral_prod_right' hm_prod.stronglyMeasurable).measurable
      exact Integrable.of_bound
        ((measurable_const.mul hm_in : Measurable inner).aestronglyMeasurable) 1
        (ae_of_all _ fun r ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hinner_bnd r).1]; exact (hinner_bnd r).2)
    rw [lintegral_congr_ae hinner_ae,
      ← ofReal_integral_eq_lintegral_ofReal hinner_int (ae_of_all _ fun r ↦ (hinner_bnd r).1),
      ENNReal.toReal_ofReal (integral_nonneg fun r ↦ (hinner_bnd r).1),
      integral_nearestNearRadialMeasure_eq hlam hR₁, nnnfNearOutageFromPDF,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hR₁.le] at hr; dsimp only [inner]
    rw [max_eq_right hr.1, ← intervalIntegral.integral_const_mul]
    have hmul_in : (∫ θ_i in (-Real.pi)..Real.pi,
        nearestNearRadialPDF lam_n R₁ r * nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) =
        nearestNearRadialPDF lam_n R₁ r * ∫ θ_i in (-Real.pi)..Real.pi,
          nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i :=
      intervalIntegral.integral_const_mul _ _
    have hmul_pi : (∫ x in (-Real.pi)..Real.pi,
        1 / (2 * Real.pi) * nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r x) =
        (1 / (2 * Real.pi)) * ∫ x in (-Real.pi)..Real.pi,
          nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r x :=
      intervalIntegral.integral_const_mul _ _
    dsimp only [μ] at hmul_in hmul_pi ⊢; rw [hmul_in, hmul_pi]; ring
  · rw [nnnfNearOutageTZF_of_ge (not_lt.mp hratio)]
    have hae_univ : {ω | ¬ (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ (r_rv ω)
          (relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω)) α (Y₁ ω) (Y₀ ω) ∧
        τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ (r_rv ω)
          (relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω)) α (Y₁ ω) (Y₀ ω))} =ᵐ[P] Set.univ := by
      filter_upwards [hae_r] with ω hω
      simp only [Set.mem_univ]
      have hd_nn : 0 ≤ relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω) :=
        (lt_of_lt_of_le (sub_pos_and_le_relayUserDist hω.1.le hω.2 θ_r (θ_rv ω)).1
          (sub_pos_and_le_relayUserDist hω.1.le hω.2 θ_r (θ_rv ω)).2).le
      exact iff_true_intro (nearDecode_impossible_of_ratio_le
        (τ₁ := τ₁) (d := relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω))
        (α := α) (Y₁ := Y₁ ω) (Y₀ := Y₀ ω)
        hρs.le hρr ha₁ ha₂ hω.1.le hd_nn (hY₁_nn ω) (hY₀_nn ω) (not_lt.mp hratio))
    rw [measureReal_congr hae_univ, probReal_univ]

/-- Exact NNNF near-user outage probability on a canonical probability space (Proposition 3). -/
theorem nnnfNearOutage_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_T : ℕ}
    {r_rv θ_rv : Ω → ℝ} {h₁ : Ω → Fin 1 → ℂ} {f₁ : Ω → Fin N_T → ℂ}
    (w_t : EuclideanSpace ℂ (Fin N_T)) (hw : ‖w_t‖ = 1)
    {lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ}
    (hlam : 0 < lam_n) (hR₁ : 0 < R₁) (hqr : 0 < q_r)
    (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hr_law : HasLaw r_rv (nearestNearRadialMeasure lam_n R₁) P)
    (hθ_law : HasLaw θ_rv uniformAngleMeasure P)
    (hh₁_law : HasLaw h₁ (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) P)
    (hf₁_law : HasLaw f₁
      (properComplexGaussianMeasure 0 ((q_r : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ))) P)
    (hrθ : IndepFun r_rv θ_rv P)
    (hind_loc_ch : IndepFun (fun ω ↦ (r_rv ω, θ_rv ω)) (fun ω ↦ (h₁ ω, f₁ ω)) P)
    (hh₁f₁ : IndepFun h₁ f₁ P) :
    P.real {ω | ¬ (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ (r_rv ω)
          (relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω)) α
          (‖h₁ ω 0‖ ^ 2) (‖f₁ ω ⬝ᵥ w_t.ofLp‖ ^ 2) ∧
        τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ (r_rv ω)
          (relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω)) α
          (‖h₁ ω 0‖ ^ 2) (‖f₁ ω ⬝ᵥ w_t.ofLp‖ ^ 2))} =
      nnnfNearOutageTZF lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r := by
  let Mᵣ := nearestNearRadialMeasure lam_n R₁; let Mθ := uniformAngleMeasure
  have : IsProbabilityMeasure Mᵣ := isProbabilityMeasure_nearestNearRadialMeasure hlam hR₁
  have : IsProbabilityMeasure Mθ := isProbabilityMeasure_uniformAngleMeasure
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure (1 / q_r)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hqr)
  let g₁ : (Fin 1 → ℂ) → ℝ := fun z ↦ ‖z 0‖ ^ 2
  let g₀ : (Fin N_T → ℂ) → ℝ := fun z ↦ ‖z ⬝ᵥ w_t.ofLp‖ ^ 2
  have hg₀_meas : Measurable g₀ := by
    simp only [g₀, dotProduct]
    exact (continuous_norm.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).mul measurable_const)).pow_const 2
  have hjoint : HasLaw (fun ω ↦ ((r_rv ω, θ_rv ω), ((g₁ ∘ h₁) ω, (g₀ ∘ f₁) ω)))
      ((Mᵣ.prod Mθ).prod ((expMeasure 1).prod (expMeasure (1 / q_r)))) P :=
    (hind_loc_ch.comp measurable_id ((by fun_prop : Measurable g₁).prodMap hg₀_meas)).hasLaw_prod
      (hrθ.hasLaw_prod hr_law hθ_law)
      ((hh₁f₁.comp (by fun_prop) hg₀_meas).hasLaw_prod
        (hasLaw_norm_sq_properComplexGaussian_one hh₁_law)
        (hasLaw_norm_sq_dotProduct_unit_properComplexGaussian hqr w_t hw hf₁_law))
  exact nnnfNearOutage_prob_eq_of_hasLaw hlam hR₁ hqr hρs hρr ha₁ ha₂ hτ₁ hτ₂
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) hjoint

/-- NNNF near-user outage probability with an almost-surely unit random beamformer jointly
independent of `(((r_rv, θ_rv), h₁), f₁)`: the exact outage probability equals
`nnnfNearOutageTZF`. -/
theorem nnnfNearOutage_randomBeamformer_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_T : ℕ}
    {r_rv θ_rv : Ω → ℝ} {h₁ : Ω → Fin 1 → ℂ} {f₁ : Ω → Fin N_T → ℂ}
    {w_t : Ω → EuclideanSpace ℂ (Fin N_T)} (hw_meas : AEMeasurable w_t P)
    (hw_unit : ∀ᵐ ω ∂P, ‖w_t ω‖ = 1)
    {lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ}
    (hlam : 0 < lam_n) (hR₁ : 0 < R₁) (hqr : 0 < q_r)
    (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hr_law : HasLaw r_rv (nearestNearRadialMeasure lam_n R₁) P)
    (hθ_law : HasLaw θ_rv uniformAngleMeasure P)
    (hh₁_law : HasLaw h₁ (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) P)
    (hf₁_law : HasLaw f₁
      (properComplexGaussianMeasure 0 ((q_r : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ))) P)
    (hind_rθ : IndepFun r_rv θ_rv P)
    (hind_rθ_h1 : IndepFun (fun ω ↦ (r_rv ω, θ_rv ω)) h₁ P)
    (hind_rθh1_f1 : IndepFun (fun ω ↦ ((r_rv ω, θ_rv ω), h₁ ω)) f₁ P)
    (hind_w : IndepFun (fun ω ↦ (((r_rv ω, θ_rv ω), h₁ ω), f₁ ω)) w_t P) :
    P.real {ω | ¬ (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ (r_rv ω)
          (relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω)) α
          (‖h₁ ω 0‖ ^ 2) (‖f₁ ω ⬝ᵥ (w_t ω).ofLp‖ ^ 2) ∧
        τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ (r_rv ω)
          (relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω)) α
          (‖h₁ ω 0‖ ^ 2) (‖f₁ ω ⬝ᵥ (w_t ω).ofLp‖ ^ 2))} =
      nnnfNearOutageTZF lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r := by
  let Mᵣ := nearestNearRadialMeasure lam_n R₁
  let Mθ := uniformAngleMeasure
  let μh : Measure (Fin 1 → ℂ) := properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let μZ : Measure ((ℝ × ℝ) × (Fin 1 → ℂ)) := (Mᵣ.prod Mθ).prod μh
  have : IsProbabilityMeasure Mᵣ := isProbabilityMeasure_nearestNearRadialMeasure hlam hR₁
  have : IsProbabilityMeasure Mθ := isProbabilityMeasure_uniformAngleMeasure
  have : IsProbabilityMeasure (Mᵣ.prod Mθ) := Measure.prod.instIsProbabilityMeasure _ _
  have : IsProbabilityMeasure μh := isProbabilityMeasure_properComplexGaussianMeasure _ _
  have : IsProbabilityMeasure μZ := Measure.prod.instIsProbabilityMeasure _ _
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure (1 / q_r)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hqr)
  have hrθ_law : HasLaw (fun ω ↦ (r_rv ω, θ_rv ω)) (Mᵣ.prod Mθ) P :=
    hind_rθ.hasLaw_prod hr_law hθ_law
  have hZ : HasLaw (fun ω ↦ ((r_rv ω, θ_rv ω), h₁ ω)) μZ P :=
    hind_rθ_h1.hasLaw_prod hrθ_law hh₁_law
  have hZY := hasLaw_prod_dotProduct_random_unit_properComplexGaussian hqr hZ hf₁_law hw_meas
    hw_unit hind_rθh1_f1 hind_w
  let g₁ : (Fin 1 → ℂ) → ℝ := fun z ↦ ‖z 0‖ ^ 2
  have hg₁_m : Measurable g₁ := by dsimp [g₁]; fun_prop
  have hg₁_map : μh.map g₁ = expMeasure 1 :=
    (hasLaw_norm_sq_properComplexGaussian_one ⟨aemeasurable_id, Measure.map_id⟩).map_eq
  let φ₁ : ((ℝ × ℝ) × (Fin 1 → ℂ)) × ℝ → ((ℝ × ℝ) × ℝ) × ℝ := Prod.map (Prod.map id g₁) id
  have hφ₁_m : Measurable φ₁ := (measurable_id.prodMap hg₁_m).prodMap measurable_id
  have hmap₁ : (μZ.prod (expMeasure (1 / q_r))).map φ₁ =
      ((Mᵣ.prod Mθ).prod (expMeasure 1)).prod (expMeasure (1 / q_r)) := by
    dsimp only [φ₁, μZ]
    rw [← Measure.map_prod_map ((Mᵣ.prod Mθ).prod μh) (expMeasure (1 / q_r))
        (measurable_id.prodMap hg₁_m) measurable_id,
      ← Measure.map_prod_map (Mᵣ.prod Mθ) μh measurable_id hg₁_m,
      Measure.map_id, Measure.map_id, hg₁_map]
  have hmap₂ :
      (((Mᵣ.prod Mθ).prod (expMeasure 1)).prod (expMeasure (1 / q_r))).map
          (⇑MeasurableEquiv.prodAssoc) =
        (Mᵣ.prod Mθ).prod ((expMeasure 1).prod (expMeasure (1 / q_r))) :=
    (measurePreserving_prodAssoc (Mᵣ.prod Mθ) (expMeasure 1) (expMeasure (1 / q_r))).map_eq
  have hjoint : HasLaw
      (fun ω ↦ ((r_rv ω, θ_rv ω), (‖h₁ ω 0‖ ^ 2, ‖f₁ ω ⬝ᵥ (w_t ω).ofLp‖ ^ 2)))
      ((Mᵣ.prod Mθ).prod ((expMeasure 1).prod (expMeasure (1 / q_r)))) P := by
    have h1 : HasLaw
        (fun ω ↦ (((r_rv ω, θ_rv ω), ‖h₁ ω 0‖ ^ 2), ‖f₁ ω ⬝ᵥ (w_t ω).ofLp‖ ^ 2))
        (((Mᵣ.prod Mθ).prod (expMeasure 1)).prod (expMeasure (1 / q_r))) P :=
      HasLaw.comp ⟨hφ₁_m.aemeasurable, hmap₁⟩ hZY
    exact HasLaw.comp ⟨MeasurableEquiv.prodAssoc.measurable.aemeasurable, hmap₂⟩ h1
  exact nnnfNearOutage_prob_eq_of_hasLaw hlam hR₁ hqr hρs hρr ha₁ ha₂ hτ₁ hτ₂
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) hjoint

private lemma measurable_tzfProj_nnnf {N_T : ℕ} :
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

private lemma measurable_tzfBeamformerOfMatrix_nnnf {N_R N_T : ℕ}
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
    measurable_tzfProj_nnnf.comp (heff.prodMk hstar)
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

/-- NNNF near-user outage probability under the coupled matrix TZF beamformer
$\mathbf{w}_t^{\mathrm{ZF}}(\mathbf{H}_{RR}, \mathbf{h}_R, \mathbf{f}_2)$: for $N_T > 1$,
nonzero residual self-interference matrix $\mathbf{H}_{RR} \ne 0$, and relay fading channels
$(\mathbf{h}_R, \mathbf{f}_2)$ independent of `(((r_rv, θ_rv), h₁), f₁)`, the exact NNNF
near-user outage probability equals `nnnfNearOutageTZF`. -/
theorem nnnfNearOutage_tzf_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_R N_T : ℕ} (hNT : 1 < N_T)
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (hH : H_RR ≠ 0)
    {r_rv θ_rv : Ω → ℝ} {h₁ : Ω → Fin 1 → ℂ} {f₁ : Ω → Fin N_T → ℂ}
    {h_R : Ω → Fin N_R → ℂ} {f₂ : Ω → Fin N_T → ℂ}
    {lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r : ℝ}
    (hlam : 0 < lam_n) (hR₁ : 0 < R₁) (hqr : 0 < q_r)
    (hρs : 0 < ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hr_law : HasLaw r_rv (nearestNearRadialMeasure lam_n R₁) P)
    (hθ_law : HasLaw θ_rv uniformAngleMeasure P)
    (hh₁_law : HasLaw h₁ (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) P)
    (hf₁_law : HasLaw f₁
      (properComplexGaussianMeasure 0 ((q_r : ℂ) • (1 : Matrix (Fin N_T) (Fin N_T) ℂ))) P)
    (hh_R : HasLaw h_R (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)) P)
    (hf₂ : HasLaw f₂ (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) P)
    (hind_rθ : IndepFun r_rv θ_rv P)
    (hind_rθ_h1 : IndepFun (fun ω ↦ (r_rv ω, θ_rv ω)) h₁ P)
    (hind_rθh1_f1 : IndepFun (fun ω ↦ ((r_rv ω, θ_rv ω), h₁ ω)) f₁ P)
    (hind_hRf₂ : IndepFun h_R f₂ P)
    (hind_near_relay :
      IndepFun (fun ω ↦ (((r_rv ω, θ_rv ω), h₁ ω), f₁ ω)) (fun ω ↦ (h_R ω, f₂ ω)) P) :
    P.real {ω | ¬ (τ₂ < nearDecodeFarSINR ρ_s ρ_r a₁ a₂ (r_rv ω)
          (relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω)) α (‖h₁ ω 0‖ ^ 2)
          (‖f₁ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
            (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2) ∧
        τ₁ < nearDecodeOwnSINR ρ_s ρ_r a₁ (r_rv ω)
          (relayUserDist R₁ (r_rv ω) θ_r (θ_rv ω)) α (‖h₁ ω 0‖ ^ 2)
          (‖f₁ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
            (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2))} =
      nnnfNearOutageTZF lam_n ρ_s ρ_r a₁ a₂ τ₁ τ₂ q_r R₁ α θ_r := by
  have hw_m := measurable_tzfBeamformerOfMatrix_nnnf H_RR
  have hw_aem : AEMeasurable
      (fun ω ↦ tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω)) (WithLp.toLp 2 (f₂ ω))) P :=
    hw_m.comp_aemeasurable (hh_R.aemeasurable.prodMk hf₂.aemeasurable)
  have hw_unit : ∀ᵐ ω ∂P,
      ‖tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω)) (WithLp.toLp 2 (f₂ ω))‖ = 1 :=
    ae_norm_tzfBeamformerOfMatrix_eq_one hNT H_RR hH hh_R hf₂ hind_hRf₂
  have hind_w : IndepFun (fun ω ↦ (((r_rv ω, θ_rv ω), h₁ ω), f₁ ω))
      (fun ω ↦ tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω)) (WithLp.toLp 2 (f₂ ω))) P :=
    hind_near_relay.comp measurable_id hw_m
  exact nnnfNearOutage_randomBeamformer_prob_eq hw_aem hw_unit hlam hR₁ hqr hρs hρr ha₁ ha₂
    hτ₁ hτ₂ hr_law hθ_law hh₁_law hf₁_law hind_rθ hind_rθ_h1 hind_rθh1_f1 hind_w

/-! ### Section 2: Directional Bounds and Gauss-Chebyshev Quadrature (Corollary 3, Eq. (29)) -/

/-- 1D radial integral representation of the NNNF near-user outage bound for
$\eta \in \{1, -1\}$. -/
noncomputable def nnnfNearOutageBoundIntegral (lam_n μ q_r ρ_r R₁ α η : ℝ) : ℝ :=
  upsilonNear lam_n R₁ * ∫ r in (0 : ℝ)..R₁,
    r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearDirectionalOutage μ q_r ρ_r R₁ α η r

/-- $M$-point Gauss-Chebyshev quadrature formula for the NNNF near-user outage bounds. -/
noncomputable def nnnfNearOutageChebyshev (lam_n μ q_r ρ_r R₁ α η : ℝ) (M : ℕ) : ℝ :=
  (Real.pi * upsilonNear lam_n R₁ * R₁ / (2 * (M : ℝ))) * ∑ m ∈ Finset.Icc 1 M,
    Real.sqrt (1 - chebyshevNode M m ^ 2) *
      nearDirectionalOutage μ q_r ρ_r R₁ α η (nearChebyshevRadius R₁ M m) *
      nearChebyshevRadius R₁ M m *
      Real.exp (-Real.pi * lam_n * (nearChebyshevRadius R₁ M m) ^ 2)

private lemma intervalIntegrable_nearDirectional_radial {lam_n μ q_r ρ_r R₁ α η : ℝ}
    (hlam : 0 < lam_n) (hμ : 0 ≤ μ) (hqr : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁)
    (hη : η = -1 ∨ η = 1) :
    IntervalIntegrable (fun r ↦ r * Real.exp (-Real.pi * lam_n * r ^ 2) *
      nearDirectionalOutage μ q_r ρ_r R₁ α η r) volume 0 R₁ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR₁.le]
  refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    ((by simp_rw [nearDirectionalOutage_def]; fun_prop : Measurable _).aestronglyMeasurable)
    R₁ ?_
  rw [ae_restrict_iff' measurableSet_Ioc]; refine ae_of_all _ fun r hr ↦ ?_
  have hbase : 0 ≤ R₁ ^ 2 + r ^ 2 - 2 * η * R₁ * r := by
    rcases hη with rfl | rfl
    · rw [show R₁ ^ 2 + r ^ 2 - 2 * (-1) * R₁ * r = (R₁ + r) ^ 2 by ring]; exact sq_nonneg _
    · rw [show R₁ ^ 2 + r ^ 2 - 2 * 1 * R₁ * r = (R₁ - r) ^ 2 by ring]; exact sq_nonneg _
  have h1 := Real.rpow_nonneg hbase (-α / 2)
  have h2 := Real.rpow_nonneg hr.1.le α
  have hb : 0 ≤ nearDirectionalOutage μ q_r ρ_r R₁ α η r ∧
      nearDirectionalOutage μ q_r ρ_r R₁ α η r ≤ 1 := by
    simp_rw [nearDirectionalOutage_def]
    have hmul : 0 ≤ μ * r ^ α := mul_nonneg hμ h2
    have hexp : Real.exp (-μ * r ^ α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hterm : 0 ≤
        q_r * ρ_r * μ * (R₁ ^ 2 + r ^ 2 - 2 * η * R₁ * r) ^ (-α / 2) * r ^ α := by
      positivity
    have hden_ge : 1 ≤
        1 + q_r * ρ_r * μ * (R₁ ^ 2 + r ^ 2 - 2 * η * R₁ * r) ^ (-α / 2) * r ^ α := by
      linarith
    exact ⟨by linarith [(div_le_one (by linarith : (0 : ℝ) < _)).mpr (le_trans hexp hden_ge)],
      by linarith [div_nonneg (Real.exp_nonneg (-μ * r ^ α)) (le_trans zero_le_one hden_ge)]⟩
  have hexp1 : Real.exp (-Real.pi * lam_n * r ^ 2) ≤ 1 := by
    have hterm : 0 ≤ Real.pi * lam_n * r ^ 2 := by positivity
    rw [Real.exp_le_one_iff]; linarith
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (mul_nonneg hr.1.le (Real.exp_nonneg _)) hb.1)]
  calc r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearDirectionalOutage μ q_r ρ_r R₁ α η r ≤
        R₁ * 1 * 1 :=
      mul_le_mul (mul_le_mul hr.2 hexp1 (Real.exp_nonneg _) hR₁.le) hb.2 hb.1
        (mul_nonneg hR₁.le zero_le_one)
    _ = R₁ := by ring

private lemma intervalIntegrable_nearPointwise_theta (lam_n : ℝ) {μ q_r ρ_r R₁ α r : ℝ}
    (hμ : 0 ≤ μ) (hqr : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hr : 0 ≤ r) (θ_r : ℝ) :
    IntervalIntegrable (fun θ ↦ r * Real.exp (-Real.pi * lam_n * r ^ 2) *
      nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ) volume (-Real.pi) Real.pi := by
  have hm_θ : Measurable (fun θ ↦ r * Real.exp (-Real.pi * lam_n * r ^ 2) *
      nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ) := by
    simp_rw [nearPointwiseOutage_def]; fun_prop
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
  refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    hm_θ.aestronglyMeasurable (r * Real.exp (-Real.pi * lam_n * r ^ 2)) (ae_of_all _ fun θ ↦ ?_)
  have hbnd := nearPointwiseOutage_bounds (R₁ := R₁) (α := α) (θ_r := θ_r) (θ_i := θ)
    hμ hqr hρr hr
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hr (Real.exp_nonneg _)) hbnd.1)]
  exact mul_le_of_le_one_right (mul_nonneg hr (Real.exp_nonneg _)) hbnd.2

private lemma intervalIntegrable_nnnfNearAvg {lam_n μ q_r ρ_r R₁ α : ℝ}
    (hlam : 0 < lam_n) (hμ : 0 ≤ μ) (hqr : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁)
    (θ_r : ℝ) :
    IntervalIntegrable (fun r ↦ (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
      r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ)
      volume 0 R₁ := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hm_prod : Measurable (fun p : ℝ × ℝ ↦
      p.1 * Real.exp (-Real.pi * lam_n * p.1 ^ 2) *
        nearPointwiseOutage μ q_r ρ_r R₁ α p.1 θ_r p.2) := by
    simp_rw [nearPointwiseOutage_def]; fun_prop
  have havg_meas : Measurable (fun r ↦ (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
      r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ) := by
    simp_rw [intervalIntegral.integral_of_le hpi_le]
    exact measurable_const.mul
      (StronglyMeasurable.integral_prod_right' hm_prod.stronglyMeasurable).measurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR₁.le]
  refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    havg_meas.aestronglyMeasurable R₁ ?_
  rw [ae_restrict_iff' measurableSet_Ioc]; refine ae_of_all _ fun r hr ↦ ?_
  have hb0 : 0 ≤ (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
      r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hpi_le fun θ _ ↦
      mul_nonneg (mul_nonneg hr.1.le (Real.exp_nonneg _))
        (nearPointwiseOutage_bounds hμ hqr hρr hr.1.le).1)
  have hhi := intervalIntegral.integral_mono_on hpi_le
    (intervalIntegrable_nearPointwise_theta lam_n hμ hqr hρr hr.1.le θ_r)
    intervalIntegrable_const fun θ _ ↦ by
      have hexp1 : Real.exp (-Real.pi * lam_n * r ^ 2) ≤ 1 := by
        have : 0 ≤ Real.pi * lam_n * r ^ 2 := by positivity
        rw [Real.exp_le_one_iff]; linarith
      have hbnd := nearPointwiseOutage_bounds (R₁ := R₁) (α := α) (θ_r := θ_r) (θ_i := θ)
        hμ hqr hρr hr.1.le
      calc r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ ≤
            R₁ * 1 * 1 :=
          mul_le_mul (mul_le_mul hr.2 hexp1 (Real.exp_nonneg _) hR₁.le)
            hbnd.2 hbnd.1 (mul_nonneg hR₁.le zero_le_one)
        _ = R₁ := by ring
  rw [intervalIntegral.integral_const, smul_eq_mul] at hhi
  rw [Real.norm_eq_abs, abs_of_nonneg hb0]
  calc (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
        r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ ≤
      (1 / (2 * Real.pi)) * ((Real.pi - -Real.pi) * R₁) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
    _ = R₁ := by field_simp [Real.pi_ne_zero]; ring

/-- Full radial-angular lower bound ($\eta = -1$) on `nnnfNearOutageIntegral` (Corollary 3). -/
theorem nnnfNearOutageBoundIntegral_neg_one_le_integral {lam_n μ q_r ρ_r R₁ α : ℝ}
    (hlam : 0 < lam_n) (hμ : 0 ≤ μ) (hqr : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁) (hα : 0 < α)
    (θ_r : ℝ) :
    nnnfNearOutageBoundIntegral lam_n μ q_r ρ_r R₁ α (-1) ≤
      nnnfNearOutageIntegral lam_n μ q_r ρ_r R₁ α θ_r := by
  dsimp [nnnfNearOutageBoundIntegral, nnnfNearOutageIntegral]
  rw [show upsilonNear lam_n R₁ / (2 * Real.pi) *
      ∫ r in (0 : ℝ)..R₁, ∫ θ_i in (-Real.pi)..Real.pi,
        r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i =
      upsilonNear lam_n R₁ * ((1 / (2 * Real.pi)) *
        ∫ r in (0 : ℝ)..R₁, ∫ θ_i in (-Real.pi)..Real.pi,
          r * Real.exp (-Real.pi * lam_n * r ^ 2) *
            nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (upsilonNear_pos hlam hR₁).le
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hR₁.le, intervalIntegral.integral_of_le hR₁.le]
  refine MeasureTheory.integral_mono_ae
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR₁.le).mp
      (intervalIntegrable_nearDirectional_radial hlam hμ hqr hρr hR₁ (Or.inl rfl)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR₁.le).mp
      (intervalIntegrable_nnnfNearAvg hlam hμ hqr hρr hR₁ θ_r)) ?_
  have hae : ∀ᵐ r ∂volume, r ≠ R₁ := ae_iff.mpr (by simp)
  change ∀ᵐ r ∂volume.restrict (Set.Ioc 0 R₁), _ ≤ _
  rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards [hae] with r hr_ne hr
  have hle := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    intervalIntegrable_const (intervalIntegrable_nearPointwise_theta lam_n hμ hqr hρr hr.1.le θ_r)
    fun θ _ ↦ mul_le_mul_of_nonneg_left
      (nearDirectionalOutage_neg_one_le_nearPointwiseOutage hμ hqr hρr hα hr.1.le
        (lt_of_le_of_ne hr.2 hr_ne) θ_r θ) (mul_nonneg hr.1.le (Real.exp_nonneg _))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  calc r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearDirectionalOutage μ q_r ρ_r R₁ α (-1) r =
        (1 / (2 * Real.pi)) * ((Real.pi - -Real.pi) *
          (r * Real.exp (-Real.pi * lam_n * r ^ 2) *
            nearDirectionalOutage μ q_r ρ_r R₁ α (-1) r)) := by
        field_simp [Real.pi_ne_zero]; ring
    _ ≤ (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
          r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ :=
        mul_le_mul_of_nonneg_left hle (by positivity)

/-- Full radial-angular upper bound ($\eta = 1$) on `nnnfNearOutageIntegral` (Corollary 3). -/
theorem nnnfNearOutageIntegral_le_boundIntegral_one {lam_n μ q_r ρ_r R₁ α : ℝ}
    (hlam : 0 < lam_n) (hμ : 0 ≤ μ) (hqr : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁) (hα : 0 < α)
    (θ_r : ℝ) :
    nnnfNearOutageIntegral lam_n μ q_r ρ_r R₁ α θ_r ≤
      nnnfNearOutageBoundIntegral lam_n μ q_r ρ_r R₁ α 1 := by
  dsimp [nnnfNearOutageBoundIntegral, nnnfNearOutageIntegral]
  rw [show upsilonNear lam_n R₁ / (2 * Real.pi) *
      ∫ r in (0 : ℝ)..R₁, ∫ θ_i in (-Real.pi)..Real.pi,
        r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i =
      upsilonNear lam_n R₁ * ((1 / (2 * Real.pi)) *
        ∫ r in (0 : ℝ)..R₁, ∫ θ_i in (-Real.pi)..Real.pi,
          r * Real.exp (-Real.pi * lam_n * r ^ 2) *
            nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ_i) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (upsilonNear_pos hlam hR₁).le
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hR₁.le, intervalIntegral.integral_of_le hR₁.le]
  refine MeasureTheory.integral_mono_ae
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR₁.le).mp
      (intervalIntegrable_nnnfNearAvg hlam hμ hqr hρr hR₁ θ_r))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR₁.le).mp
      (intervalIntegrable_nearDirectional_radial hlam hμ hqr hρr hR₁ (Or.inr rfl))) ?_
  have hae : ∀ᵐ r ∂volume, r ≠ R₁ := ae_iff.mpr (by simp)
  change ∀ᵐ r ∂volume.restrict (Set.Ioc 0 R₁), _ ≤ _
  rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards [hae] with r hr_ne hr
  have hle := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (intervalIntegrable_nearPointwise_theta lam_n hμ hqr hρr hr.1.le θ_r) intervalIntegrable_const
    fun θ _ ↦ mul_le_mul_of_nonneg_left
      (nearPointwiseOutage_le_nearDirectionalOutage_one hμ hqr hρr hα hr.1.le
        (lt_of_le_of_ne hr.2 hr_ne) θ_r θ) (mul_nonneg hr.1.le (Real.exp_nonneg _))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  calc (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
          r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearPointwiseOutage μ q_r ρ_r R₁ α r θ_r θ ≤
        (1 / (2 * Real.pi)) * ((Real.pi - -Real.pi) *
          (r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearDirectionalOutage μ q_r ρ_r R₁ α 1 r)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearDirectionalOutage μ q_r ρ_r R₁ α 1 r := by
        field_simp [Real.pi_ne_zero]; ring

private lemma exists_continuousOn_nnnfChebyshevExt {lam_n μ q_r ρ_r R₁ α η : ℝ}
    (hμ : 0 ≤ μ) (hqr : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁) (hα : 0 < α)
    (hη : η = -1 ∨ η = 1) :
    ∃ hExt : ℝ → ℝ, ContinuousOn hExt (Set.Icc (-1) 1) ∧
      ∀ φ ∈ Set.Icc (-1 : ℝ) 1, φ < 1 → hExt φ =
        nearDirectionalOutage μ q_r ρ_r R₁ α η ((φ + 1) * (R₁ / 2)) *
          ((φ + 1) * (R₁ / 2)) * Real.exp (-Real.pi * lam_n * ((φ + 1) * (R₁ / 2)) ^ 2) := by
  let rOf : ℝ → ℝ := fun φ ↦ (φ + 1) * (R₁ / 2)
  let tail : ℝ → ℝ := fun φ ↦ rOf φ * Real.exp (-Real.pi * lam_n * (rOf φ) ^ 2)
  have htail_cont : Continuous tail := by dsimp [tail, rOf]; fun_prop
  have hr_nonneg : ∀ φ ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ rOf φ :=
    fun φ hφ ↦ by dsimp [rOf]; nlinarith [hφ.1]
  have hr_pow : ContinuousOn (fun φ ↦ (rOf φ) ^ α) (Set.Icc (-1) 1) := fun φ _ ↦
    ((Real.continuousAt_rpow_const _ _ (Or.inr hα.le)).comp
      (by dsimp [rOf]; fun_prop : Continuous rOf).continuousAt).continuousWithinAt
  have hexp : ContinuousOn (fun φ ↦ Real.exp (-μ * (rOf φ) ^ α)) (Set.Icc (-1) 1) := fun φ hφ ↦
    Real.continuous_exp.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.mul (hr_pow φ hφ))
  rcases hη with rfl | rfl
  · refine ⟨fun φ ↦ nearDirectionalOutage μ q_r ρ_r R₁ α (-1) (rOf φ) * tail φ,
      ?_, fun _ _ _ ↦ by dsimp only [rOf, tail]; ring⟩
    have hbase_pos : ∀ φ ∈ Set.Icc (-1 : ℝ) 1,
        0 < R₁ ^ 2 + (rOf φ) ^ 2 - 2 * (-1) * R₁ * rOf φ := fun φ hφ ↦ by
      rw [show R₁ ^ 2 + (rOf φ) ^ 2 - 2 * (-1) * R₁ * rOf φ = (R₁ + rOf φ) ^ 2 by ring]
      exact sq_pos_of_pos (by linarith [hr_nonneg φ hφ])
    have hbase_cont : Continuous (fun ψ : ℝ ↦ R₁ ^ 2 + (rOf ψ) ^ 2 - 2 * (-1) * R₁ * rOf ψ) := by
      dsimp [rOf]; fun_prop
    have hbase_pow : ContinuousOn
        (fun φ ↦ (R₁ ^ 2 + (rOf φ) ^ 2 - 2 * (-1) * R₁ * rOf φ) ^ (-α / 2)) (Set.Icc (-1) 1) := by
      intro φ hφ
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.rpow_const (hbase_cont.continuousAt (x := φ)) (Or.inl (hbase_pos φ hφ).ne'))
    have hden : ContinuousOn (fun φ ↦ 1 + q_r * ρ_r * μ *
        (R₁ ^ 2 + (rOf φ) ^ 2 - 2 * (-1) * R₁ * rOf φ) ^ (-α / 2) * (rOf φ) ^ α)
        (Set.Icc (-1) 1) := by fun_prop (disch := assumption)
    refine ContinuousOn.mul ?_ htail_cont.continuousOn; simp_rw [nearDirectionalOutage_def]
    refine continuousOn_const.sub (hexp.div hden fun φ hφ ↦ ?_)
    have h1 := Real.rpow_nonneg (hbase_pos φ hφ).le (-α / 2)
    have h2 := Real.rpow_nonneg (hr_nonneg φ hφ) α; positivity
  · by_cases hzero : q_r * ρ_r * μ = 0
    · refine ⟨fun φ ↦ (1 - Real.exp (-μ * (rOf φ) ^ α)) * tail φ,
        (continuousOn_const.sub hexp).mul htail_cont.continuousOn,
        fun φ _ _ ↦ by
          simp_rw [nearDirectionalOutage_def]
          have hmul0 : ∀ a b : ℝ, q_r * ρ_r * μ * a * b = 0 := fun a b ↦ by
            rw [hzero, zero_mul, zero_mul]
          simp only [hmul0, add_zero, div_one]; dsimp only [rOf, tail]; ring⟩
    · have hpos : 0 < q_r * ρ_r * μ := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
      let w : ℝ → ℝ := fun φ ↦ ((R₁ - rOf φ) ^ 2) ^ (α / 2)
      have hw_cont : Continuous w :=
        (Real.continuous_rpow_const (by positivity)).comp
          (by fun_prop : Continuous fun ψ ↦ (R₁ - rOf ψ) ^ 2)
      refine ⟨fun φ ↦ (1 - (w φ * Real.exp (-μ * (rOf φ) ^ α)) /
          (w φ + q_r * ρ_r * μ * (rOf φ) ^ α)) * tail φ, ?_, ?_⟩
      · refine ContinuousOn.mul (continuousOn_const.sub
          ((hw_cont.continuousOn.mul hexp).div
            (hw_cont.continuousOn.add (continuousOn_const.mul hr_pow)) fun φ hφ ↦ ?_))
          htail_cont.continuousOn
        by_cases hφ1 : φ = 1
        · subst hφ1; have hr1 : rOf 1 = R₁ := by dsimp [rOf]; ring
          have hw0 : 0 ≤ w 1 := Real.rpow_nonneg (sq_nonneg _) _
          have hc : 0 < q_r * ρ_r * μ * R₁ ^ α := by
            have : 0 < R₁ ^ α := Real.rpow_pos_of_pos hR₁ α; positivity
          rw [hr1]; linarith
        · have hltR : rOf φ < R₁ := by have := lt_of_le_of_ne hφ.2 hφ1; dsimp [rOf]; nlinarith
          have hw_pos : 0 < w φ := Real.rpow_pos_of_pos (sq_pos_of_pos (sub_pos.mpr hltR)) _
          have h2 : 0 ≤ q_r * ρ_r * μ * (rOf φ) ^ α := by
            have := Real.rpow_nonneg (hr_nonneg φ hφ) α; positivity
          dsimp only [rOf] at h2; linarith
      · intro φ hφ hφ1
        have hltR : rOf φ < R₁ := by dsimp [rOf]; nlinarith
        have hsq_pos : 0 < (R₁ - rOf φ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hltR)
        have hw_pos : 0 < w φ := Real.rpow_pos_of_pos hsq_pos _
        have hw_inv : ((R₁ - rOf φ) ^ 2) ^ (-α / 2) = (w φ)⁻¹ := by
          dsimp [w]; rw [show -α / 2 = -(α / 2) by ring, Real.rpow_neg hsq_pos.le]
        rw [mul_assoc (nearDirectionalOutage μ q_r ρ_r R₁ α 1 ((φ + 1) * (R₁ / 2)))]
        simp_rw [nearDirectionalOutage_def]
        rw [show R₁ ^ 2 + (rOf φ) ^ 2 - 2 * 1 * R₁ * rOf φ = (R₁ - rOf φ) ^ 2 by ring, hw_inv]
        congr 1; have hden_ne : w φ + q_r * ρ_r * μ * (rOf φ) ^ α ≠ 0 := by
          have : 0 ≤ (rOf φ) ^ α := Real.rpow_nonneg (hr_nonneg φ hφ) α; positivity
        dsimp only [rOf]; field_simp [hw_pos.ne', hden_ne]

/-- Convergence of `nnnfNearOutageChebyshev` to `nnnfNearOutageBoundIntegral` as $M \to \infty$. -/
theorem tendsto_nnnfNearOutageChebyshev_atTop {lam_n μ q_r ρ_r R₁ α η : ℝ}
    (hμ : 0 ≤ μ) (hqr : 0 ≤ q_r) (hρr : 0 ≤ ρ_r) (hR₁ : 0 < R₁) (hα : 0 < α)
    (hη : η ∈ ({-1, 1} : Set ℝ)) :
    Tendsto (nnnfNearOutageChebyshev lam_n μ q_r ρ_r R₁ α η) atTop
      (𝓝 (nnnfNearOutageBoundIntegral lam_n μ q_r ρ_r R₁ α η)) := by
  have hη' : η = -1 ∨ η = 1 := by simpa using hη
  obtain ⟨hExt, hcont, heq_lt⟩ := exists_continuousOn_nnnfChebyshevExt (lam_n := lam_n)
    hμ hqr hρr hR₁ hα hη'
  have ht := (tendsto_gaussChebyshevQuadrature hcont).const_mul (upsilonNear lam_n R₁ * R₁ / 2)
  have hsum_eq : (fun M : ℕ ↦ (upsilonNear lam_n R₁ * R₁ / 2) * ((Real.pi / (M : ℝ)) *
        ∑ m ∈ Finset.Icc 1 M, Real.sqrt (1 - chebyshevNode M m ^ 2) * hExt (chebyshevNode M m))) =
      nnnfNearOutageChebyshev lam_n μ q_r ρ_r R₁ α η := by
    ext M
    have hcongr : ∑ m ∈ Finset.Icc 1 M,
          Real.sqrt (1 - chebyshevNode M m ^ 2) * hExt (chebyshevNode M m) =
        ∑ m ∈ Finset.Icc 1 M,
          Real.sqrt (1 - chebyshevNode M m ^ 2) *
            nearDirectionalOutage μ q_r ρ_r R₁ α η (nearChebyshevRadius R₁ M m) *
            nearChebyshevRadius R₁ M m *
            Real.exp (-Real.pi * lam_n * (nearChebyshevRadius R₁ M m) ^ 2) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      obtain ⟨hlo, hhi⟩ := chebyshevNode_strict_bounds hm.1 hm.2
      rw [heq_lt _ ⟨hlo.le, hhi.le⟩ hhi, nearChebyshevRadius_def]; ring
    dsimp [nnnfNearOutageChebyshev]; rw [hcongr]; ring
  have hint_eq : (upsilonNear lam_n R₁ * R₁ / 2) * ∫ φ in (-1 : ℝ)..1, hExt φ =
      nnnfNearOutageBoundIntegral lam_n μ q_r ρ_r R₁ α η := by
    unfold nnnfNearOutageBoundIntegral
    have hc : R₁ / 2 ≠ 0 := div_ne_zero hR₁.ne' two_ne_zero
    let g : ℝ → ℝ := fun r ↦
      r * Real.exp (-Real.pi * lam_n * r ^ 2) * nearDirectionalOutage μ q_r ρ_r R₁ α η r
    have hcomp := intervalIntegral.integral_comp_mul_add (a := -1) (b := 1) g hc (R₁ / 2)
    rw [show (R₁ / 2) * (-1 : ℝ) + R₁ / 2 = 0 by ring,
      show (R₁ / 2) * (1 : ℝ) + R₁ / 2 = R₁ by ring, smul_eq_mul] at hcomp
    have hae : ∀ᵐ φ ∂volume, φ ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    have hrew : (∫ φ in (-1 : ℝ)..1, hExt φ) = ∫ φ in (-1 : ℝ)..1, g ((R₁ / 2) * φ + R₁ / 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae] with φ hφ hmem
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hmem
      rw [heq_lt φ ⟨hmem.1.le, hmem.2⟩ (lt_of_le_of_ne hmem.2 hφ)]; dsimp [g]
      rw [show (R₁ / 2) * φ + R₁ / 2 = (φ + 1) * (R₁ / 2) by ring]; ring
    rw [hrew, ← mul_inv_cancel_left₀ hc (∫ r in (0 : ℝ)..R₁, g r), ← hcomp]; ring
  rwa [hsum_eq, hint_eq] at ht

end Papers.arxiv_1708_03919
