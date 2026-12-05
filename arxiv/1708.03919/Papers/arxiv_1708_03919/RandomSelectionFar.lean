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

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_1708_03919.ChannelModel
public import Papers.arxiv_1708_03919.SpatialModel

/-!
# Outage Probability at the Far Users under RNRF Selection (Section III-B)

Formalizes Section III-B of `arXiv:1708.03919v1` under standard Lean axioms, deriving the exact
and high-SNR far-user outage probabilities of full-duplex multi-antenna relay-assisted cooperative
NOMA under random near user and random far user (RNRF) selection with MRC receive combining and
TZF transmit beamforming (Eqs. (20)–(25), Proposition 2, Corollary 2, and boundary errata at
$\tau_2 = a_2 / a_1$).

## Main declarations

* `twoHopOutageFromFailure`, `twoHopOutageFromFailure_one_sub`, `relayDecodeSuccessProb`,
  `relayFirstHop_decode_iff_gt`, `relayFirstHop_channel_decode_iff_gt`,
  `relayFirstHop_decode_prob_eq`: two-hop outage decomposition and first-hop relay decoding
  survival probability on canonical complex Gaussian channels (Eqs. (20), (22)).
* `betaParam`, `epsilonParam`, `integral_rpow_mul_exp_neg_rpow`, `rnrfFarSecondHopOutageIntegral`,
  `rnrfFarSecondHopOutageIntegral_eq_sum`, `rnrfFarSecondHop_prob_eq`,
  `rnrfFarSecondHop_exactDist_sandwich`: second-hop far-user outage probability over the uniform
  far-user annulus $D_f$, far-field exact-distance sandwich bound for $R_2 \gg R_1$, and
  Gradshteyn-Ryzhik Eq. (2.33.10) evaluation (Eqs. (23)–(24)).
* `rnrfFarOutageIntegral`, `rnrfFarOutageTZF`, `rnrfFarOutageTZF_eq_twoHopOutage`,
  `rnrfFarOutageTZF_prob_eq`: repaired closed-form RNRF far-user outage probability for arbitrary
  path-loss exponent $\alpha$ under coupled MRC/TZF beamforming (Proposition 2, Eq. (21)).
* `prop2_boundary_denom_zero`, `prop2_boundary_firstHop_always_fails`,
  `prop2_boundary_outage_eq_one`: boundary analysis at $\tau_2 = a_2/a_1$.
* `farAlphaTwoG`, `rnrfFarOutageAlphaTwoHighSNR`, `upperIncompleteGamma_alpha_two_eq_farAlphaTwoG`,
  `integral_rpow_two_mul_exp_neg_sq_eq_farAlphaTwoG`, `rnrfFarSecondHopOutageIntegral_alpha_two`,
  `rnrfFarOutageIntegral_alpha_two`, `rnrfFarOutageTZF_alpha_two`,
  `tendsto_rnrfFarOutageTZF_alpha_two_atTop`: closed-form $\alpha = 2$ finite-sum reduction and
  high-SNR limit as $\rho_s \to \infty$ (Corollary 2, Eq. (25)).
-/

public section

namespace Papers.arxiv_1708_03919

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Real Topology Interval InnerProductSpace Matrix

/-! ### Section 1: Two-Hop Outage Structure and First-Hop Relay Decoding (Eqs. (20), (22)) -/

/-- Two-hop decode-and-forward outage probability combinator
$P_{\mathrm{out}} = P_{\mathrm{fail},1} + (1 - P_{\mathrm{fail},1}) P_{\mathrm{fail},2}$. -/
def twoHopOutageFromFailure (pRelayFail pSecondHopFail : ℝ) : ℝ :=
  pRelayFail + (1 - pRelayFail) * pSecondHopFail
theorem twoHopOutageFromFailure_def (pRelayFail pSecondHopFail : ℝ) :
    twoHopOutageFromFailure pRelayFail pSecondHopFail =
      pRelayFail + (1 - pRelayFail) * pSecondHopFail := by rfl

/-- Expressing `twoHopOutageFromFailure` via first-hop survival $P_{\mathrm{succ},1}$. -/
theorem twoHopOutageFromFailure_one_sub (pRelaySuccess pSecondHopFail : ℝ) :
    twoHopOutageFromFailure (1 - pRelaySuccess) pSecondHopFail =
      1 - pRelaySuccess + pRelaySuccess * pSecondHopFail ∧
    twoHopOutageFromFailure (1 - pRelaySuccess) pSecondHopFail =
      1 - pRelaySuccess * (1 - pSecondHopFail) := by
  unfold twoHopOutageFromFailure; constructor <;> ring

/-- First-hop relay decoding survival probability under MRC receive combining and TZF
self-interference cancellation when $\|\mathbf{h}_R\|^2 \sim \mathrm{Erlang}(N_R, 1)$. -/
noncomputable def relayDecodeSuccessProb (N_R : ℕ) (ρ_s a₁ a₂ τ₂ R₁ α : ℝ) : ℝ :=
  (1 / Real.Gamma (N_R : ℝ)) *
    Real.upperIncompleteGamma (N_R : ℝ) (τ₂ * R₁ ^ α / (ρ_s * (a₂ - τ₂ * a₁)))
theorem relayDecodeSuccessProb_def (N_R : ℕ) (ρ_s a₁ a₂ τ₂ R₁ α : ℝ) :
    relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ α = (1 / Real.Gamma (N_R : ℝ)) *
      Real.upperIncompleteGamma (N_R : ℝ) (τ₂ * R₁ ^ α / (ρ_s * (a₂ - τ₂ * a₁))) := by rfl

/-- Algebraic equivalence $\frac{a_2 Y_2}{a_1 Y_2 + 1} > \tau_2 \iff Y_2 > \frac{\tau_2}{a_2 -
\tau_2 a_1}$ in the feasible NOMA regime $\tau_2 < a_2 / a_1$. -/
theorem relayFirstHop_decode_iff_gt {a₁ a₂ τ₂ Y₂ : ℝ}
    (ha₁ : 0 < a₁) (hratio : τ₂ < a₂ / a₁) (hY₂ : 0 ≤ Y₂) :
    τ₂ < (a₂ * Y₂) / (a₁ * Y₂ + 1) ↔ τ₂ / (a₂ - τ₂ * a₁) < Y₂ := by
  have hden : 0 < a₁ * Y₂ + 1 := by positivity
  have hsub : 0 < a₂ - τ₂ * a₁ := sub_pos.mpr ((lt_div_iff₀ ha₁).mp hratio)
  rw [lt_div_iff₀ hden, div_lt_iff₀ hsub]; constructor <;> intro h <;> linarith

/-- First-hop relay SINR threshold equivalence in terms of $H_{\mathrm{sq}} = \|\mathbf{h}_R\|^2$
where $Y_2 = \rho_s R_1^{-\alpha} H_{\mathrm{sq}}$. -/
theorem relayFirstHop_channel_decode_iff_gt {ρ_s a₁ a₂ τ₂ R₁ α H_sq : ℝ}
    (hρs : 0 < ρ_s) (ha₁ : 0 < a₁) (hratio : τ₂ < a₂ / a₁) (hR₁ : 0 < R₁) (hH : 0 ≤ H_sq) :
    τ₂ < (a₂ * (ρ_s * R₁ ^ (-α) * H_sq)) / (a₁ * (ρ_s * R₁ ^ (-α) * H_sq) + 1) ↔
      τ₂ * R₁ ^ α / (ρ_s * (a₂ - τ₂ * a₁)) < H_sq := by
  have hR_neg := Real.rpow_pos_of_pos hR₁ (-α); have hR_pos := Real.rpow_pos_of_pos hR₁ α
  have hR_mul : R₁ ^ α * R₁ ^ (-α) = 1 := by
    rw [← Real.rpow_add hR₁, add_neg_cancel, Real.rpow_zero]
  rw [relayFirstHop_decode_iff_gt ha₁ hratio (by positivity : 0 ≤ ρ_s * R₁ ^ (-α) * H_sq)]
  have hsub : 0 < a₂ - τ₂ * a₁ := sub_pos.mpr ((lt_div_iff₀ ha₁).mp hratio)
  rw [div_lt_iff₀ hsub, div_lt_iff₀ (mul_pos hρs hsub)]
  constructor <;> intro h
  · have hmul := mul_lt_mul_of_pos_right h hR_pos
    have hrew : (ρ_s * R₁ ^ (-α) * H_sq) * (a₂ - τ₂ * a₁) * R₁ ^ α =
        H_sq * (ρ_s * (a₂ - τ₂ * a₁)) * (R₁ ^ α * R₁ ^ (-α)) := by ring
    rw [hrew, hR_mul, mul_one] at hmul; exact hmul
  · have hmul := mul_lt_mul_of_pos_right h hR_neg
    have hrew : τ₂ * R₁ ^ α * R₁ ^ (-α) = τ₂ * (R₁ ^ α * R₁ ^ (-α)) := by ring
    rw [hrew, hR_mul, mul_one] at hmul; linarith

/-- Exact first-hop relay decoding probability under MRC receive combining and TZF
self-interference cancellation (`siGain = 0`) when $\mathbf{h}_R \sim \mathcal{CN}(0, I_{N_R})$. -/
theorem relayFirstHop_decode_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_R : ℕ} (hNR : 0 < N_R) {ρ_s ρ_r a₁ a₂ τ₂ R₁ α : ℝ}
    (hρs : 0 < ρ_s) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hR₁ : 0 < R₁)
    {h_R : Ω → Fin N_R → ℂ}
    (hh : HasLaw h_R
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)) P) :
    P.real {ω | τ₂ < relaySINR ρ_s ρ_r a₁ a₂ R₁ α
        (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
          (WithLp.toLp 2 (h_R ω))‖ ^ 2) 0} =
      if τ₂ < a₂ / a₁ then relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ α else 0 := by
  have hlaw := hasLaw_mrc_gain_properComplexGaussian hNR hh
  by_cases hratio : τ₂ < a₂ / a₁
  · rw [ite_eq_left hratio]
    set thr : ℝ := τ₂ * R₁ ^ α / (ρ_s * (a₂ - τ₂ * a₁))
    have hset : {ω | τ₂ < relaySINR ρ_s ρ_r a₁ a₂ R₁ α
          (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
            (WithLp.toLp 2 (h_R ω))‖ ^ 2) 0} =
        (fun ω ↦ ‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
          (WithLp.toLp 2 (h_R ω))‖ ^ 2) ⁻¹' Set.Ioi thr := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
      have hsinr : relaySINR ρ_s ρ_r a₁ a₂ R₁ α
          (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
            (WithLp.toLp 2 (h_R ω))‖ ^ 2) 0 =
          (a₂ * (ρ_s * R₁ ^ (-α) * ‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
            (WithLp.toLp 2 (h_R ω))‖ ^ 2)) /
          (a₁ * (ρ_s * R₁ ^ (-α) * ‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
            (WithLp.toLp 2 (h_R ω))‖ ^ 2) + 1) := by rw [relaySINR_def]; ring
      rw [hsinr]; exact relayFirstHop_channel_decode_iff_gt hρs ha₁ hratio hR₁ (sq_nonneg _)
    rw [hset, Measure.real,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi, hlaw.map_eq,
      ← Measure.real, measureReal_Ioi_gammaMeasure_nat hNR thr, relayDecodeSuccessProb_def]
  · rw [ite_eq_right hratio]
    have hemp : {ω | τ₂ < relaySINR ρ_s ρ_r a₁ a₂ R₁ α
        (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
          (WithLp.toLp 2 (h_R ω))‖ ^ 2) 0} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hsinr0 : relaySINR ρ_s ρ_r a₁ a₂ R₁ α
          (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
            (WithLp.toLp 2 (h_R ω))‖ ^ 2) 0 =
          relaySINR ρ_s 0 a₁ a₂ R₁ α
            (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
              (WithLp.toLp 2 (h_R ω))‖ ^ 2) 0 := by rw [relaySINR_def, relaySINR_def]; ring
      rw [hsinr0]
      exact le_trans
        (relaySINR_lt_ratio hρs.le le_rfl ha₁ ha₂ hR₁.le (sq_nonneg _) le_rfl).le
        (not_lt.mp hratio)
    rw [hemp, measureReal_empty]

/-! ### Section 2: Second-Hop Far-User Outage Integral and Probability Law (Eqs. (23)–(24)) -/

/-- Normalized second-hop threshold-to-SNR ratio $\beta = \tau_2 / \rho_r$. -/
noncomputable def betaParam (τ₂ ρ_r : ℝ) : ℝ := τ₂ / ρ_r
theorem betaParam_def (τ₂ ρ_r : ℝ) : betaParam τ₂ ρ_r = τ₂ / ρ_r := by rfl

/-- Shape parameter $\epsilon_k = k + 2 / \alpha$ in the incomplete Gamma radial evaluation. -/
noncomputable def epsilonParam (α : ℝ) (k : ℕ) : ℝ := (k : ℝ) + 2 / α
theorem epsilonParam_def (α : ℝ) (k : ℕ) : epsilonParam α k = (k : ℝ) + 2 / α := by rfl

/-- Gradshteyn-Ryzhik Eq. (2.33.10) radial integral identity: for $\alpha > 0$, $\beta > 0$, and
$0 < R_2 \le R_3$, $\int_{R_2}^{R_3} r^{\alpha k + 1} e^{-\beta r^\alpha} \, dr =
\frac{\beta^{-\epsilon_k}}{\alpha} (\Gamma(\epsilon_k, \beta R_2^\alpha) -
\Gamma(\epsilon_k, \beta R_3^\alpha))$. -/
theorem integral_rpow_mul_exp_neg_rpow {α β R₂ R₃ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hR₂ : 0 < R₂) (hR : R₂ ≤ R₃) (k : ℕ) :
    (∫ r in R₂..R₃, r ^ (α * (k : ℝ) + 1) * Real.exp (-β * r ^ α)) =
      (β ^ (-epsilonParam α k) / α) *
        (Real.upperIncompleteGamma (epsilonParam α k) (β * R₂ ^ α) -
          Real.upperIncompleteGamma (epsilonParam α k) (β * R₃ ^ α)) := by
  let s : ℝ := epsilonParam α k
  let F : ℝ → ℝ := fun r ↦ -(β ^ (-s) / α) * Real.upperIncompleteGamma s (β * r ^ α)
  have hderiv : ∀ r ∈ uIcc R₂ R₃,
      HasDerivAt F (r ^ (α * (k : ℝ) + 1) * Real.exp (-β * r ^ α)) r := by
    intro r hr_mem; rw [uIcc_of_le hR] at hr_mem
    have hr : 0 < r := lt_of_lt_of_le hR₂ hr_mem.1
    have hr_pow : 0 < r ^ α := Real.rpow_pos_of_pos hr α
    have h_inner : HasDerivAt (fun x : ℝ ↦ β * x ^ α) (β * (α * r ^ (α - 1))) r :=
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul β
    refine (((Real.hasDerivAt_upperIncompleteGamma s (mul_pos hβ hr_pow)).comp r h_inner).const_mul
      (-(β ^ (-s) / α))).congr_deriv ?_
    have hpow_mul : (β * r ^ α) ^ (s - 1) = β ^ (s - 1) * r ^ (α * (s - 1)) := by
      rw [Real.mul_rpow hβ.le hr_pow.le, ← Real.rpow_mul hr.le]
    have hβ_cancel : β ^ (-s) * β ^ (s - 1) * β = 1 := by
      calc β ^ (-s) * β ^ (s - 1) * β = β ^ (-s + (s - 1)) * β := by rw [← Real.rpow_add hβ]
        _ = β ^ (-1 : ℝ) * β := by congr 2; ring
        _ = 1 := by rw [Real.rpow_neg_one, inv_mul_cancel₀ hβ.ne']
    have hr_combine : r ^ (α * (s - 1)) * r ^ (α - 1) = r ^ (α * (k : ℝ) + 1) := by
      rw [← Real.rpow_add hr]; congr 1; dsimp [s, epsilonParam]; field_simp [hα.ne']; ring
    have hexp_neg : Real.exp (-(β * r ^ α)) = Real.exp (-β * r ^ α) := by congr 1; ring
    rw [hpow_mul, hexp_neg]
    calc -(β ^ (-s) / α) * (-(β ^ (s - 1) * r ^ (α * (s - 1)) * Real.exp (-β * r ^ α)) *
          (β * (α * r ^ (α - 1)))) = (β ^ (-s) * β ^ (s - 1) * β) * (α / α) *
          (r ^ (α * (s - 1)) * r ^ (α - 1)) * Real.exp (-β * r ^ α) := by ring
      _ = r ^ (α * (k : ℝ) + 1) * Real.exp (-β * r ^ α) := by
        rw [hβ_cancel, div_self hα.ne', hr_combine, one_mul, one_mul]
  have hcont : ContinuousOn
      (fun r : ℝ ↦ r ^ (α * (k : ℝ) + 1) * Real.exp (-β * r ^ α)) (uIcc R₂ R₃) := by
    intro r hr_mem; rw [uIcc_of_le hR] at hr_mem
    have hr : 0 < r := lt_of_lt_of_le hR₂ hr_mem.1
    exact ((Real.continuousAt_rpow_const r _ (Or.inl hr.ne')).mul
      ((Real.continuousAt_rpow_const r α (Or.inl hr.ne')).const_mul (-β)).rexp).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  dsimp [F, s]; ring

/-- Second-hop far-user outage integral over $[R_2, R_3]$ when
$Y_3 \sim \mathrm{Erlang}(N_T - 1, 1)$ and $\ell(\mathbb{R}_c, U_{2,i}) \approx \ell(U_{2,i}) =
  r$. -/
noncomputable def rnrfFarSecondHopOutageIntegral (N_T : ℕ) (β α R₂ R₃ : ℝ) : ℝ :=
  ∫ r in R₂..R₃, (1 - Real.exp (-β * r ^ α) *
    ∑ k ∈ Finset.range (N_T - 1), β ^ k / (k.factorial : ℝ) * r ^ (α * (k : ℝ))) *
    uniformRingRadialPDF R₂ R₃ r
theorem rnrfFarSecondHopOutageIntegral_def (N_T : ℕ) (β α R₂ R₃ : ℝ) :
    rnrfFarSecondHopOutageIntegral N_T β α R₂ R₃ = ∫ r in R₂..R₃,
      (1 - Real.exp (-β * r ^ α) *
        ∑ k ∈ Finset.range (N_T - 1), β ^ k / (k.factorial : ℝ) * r ^ (α * (k : ℝ))) *
      uniformRingRadialPDF R₂ R₃ r := by rfl

/-- Term-by-term expansion of `rnrfFarSecondHopOutageIntegral` using
$\int_{R_2}^{R_3} f_R(r)\, dr = 1$ and $f_R(r) = b_3 r$ (Eq. (24)). -/
theorem rnrfFarSecondHopOutageIntegral_eq_sum (N_T : ℕ) (β α : ℝ) {R₂ R₃ : ℝ}
    (hR₂ : 0 < R₂) (hR : R₂ < R₃) :
    rnrfFarSecondHopOutageIntegral N_T β α R₂ R₃ = 1 - b₃ R₂ R₃ *
      ∑ k ∈ Finset.range (N_T - 1), (1 / (k.factorial : ℝ)) * β ^ k *
        ∫ r in R₂..R₃, r ^ (α * (k : ℝ) + 1) * Real.exp (-β * r ^ α) := by
  unfold rnrfFarSecondHopOutageIntegral
  have hpdf_int : IntervalIntegrable (uniformRingRadialPDF R₂ R₃) volume R₂ R₃ :=
    (by rw [funext (uniformRingRadialPDF_def R₂ R₃)]; fun_prop :
      Continuous (uniformRingRadialPDF R₂ R₃)).intervalIntegrable R₂ R₃
  let g : ℕ → ℝ → ℝ := fun k r ↦ b₃ R₂ R₃ * ((1 / (k.factorial : ℝ)) * β ^ k *
    (r ^ (α * (k : ℝ) + 1) * Real.exp (-β * r ^ α)))
  have hterm_int : ∀ k ∈ Finset.range (N_T - 1), IntervalIntegrable (g k) volume R₂ R₃ := by
    intro k _; refine ContinuousOn.intervalIntegrable fun r hr_mem ↦ ?_
    rw [uIcc_of_le hR.le] at hr_mem; have hr : 0 < r := lt_of_lt_of_le hR₂ hr_mem.1
    exact (continuousAt_const.mul (continuousAt_const.mul
      ((Real.continuousAt_rpow_const r _ (Or.inl hr.ne')).mul
        ((Real.continuousAt_rpow_const r α (Or.inl hr.ne')).const_mul
          (-β)).rexp))).continuousWithinAt
  have hcongr : (∫ r in R₂..R₃, (1 - Real.exp (-β * r ^ α) *
        ∑ k ∈ Finset.range (N_T - 1), β ^ k / (k.factorial : ℝ) * r ^ (α * (k : ℝ))) *
        uniformRingRadialPDF R₂ R₃ r) =
      ∫ r in R₂..R₃, (uniformRingRadialPDF R₂ R₃ r - ∑ k ∈ Finset.range (N_T - 1), g k r) := by
    refine intervalIntegral.integral_congr fun r hr_mem ↦ ?_
    rw [uIcc_of_le hR.le] at hr_mem; have hr : 0 < r := lt_of_lt_of_le hR₂ hr_mem.1
    rw [sub_mul, one_mul]; congr 1
    rw [uniformRingRadialPDF_eq_b₃_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [g]; rw [Real.rpow_add_one hr.ne' (α * (k : ℝ))]; ring
  have hsum_pair : ∀ s : Finset ℕ, (∀ k ∈ s, IntervalIntegrable (g k) volume R₂ R₃) →
      IntervalIntegrable (fun r ↦ ∑ k ∈ s, g k r) volume R₂ R₃ ∧
      (∫ r in R₂..R₃, ∑ k ∈ s, g k r) = ∑ k ∈ s, ∫ r in R₂..R₃, g k r := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => intro _; exact ⟨by simp, by simp⟩
    | @insert j s hj ih =>
      intro hs; obtain ⟨hint_s, heq_s⟩ := ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
      have hj_int := hs j (Finset.mem_insert_self j s)
      have hfun : (fun r ↦ ∑ k ∈ insert j s, g k r) = fun r ↦ g j r + ∑ k ∈ s, g k r := by
        ext r; rw [Finset.sum_insert hj]
      exact ⟨by rw [hfun]; exact hj_int.add hint_s,
        by rw [hfun, intervalIntegral.integral_add hj_int hint_s, heq_s, Finset.sum_insert hj]⟩
  obtain ⟨hsum_int, hsum_eq⟩ := hsum_pair (Finset.range (N_T - 1)) hterm_int
  rw [hcongr, intervalIntegral.integral_sub hpdf_int hsum_int,
    integral_uniformRingRadialPDF hR₂.le hR, hsum_eq, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [g]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma measurable_tzfFarGain {N_R N_T : ℕ}
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R)) :
    Measurable (fun z : Fin N_T → ℂ ↦
      ‖z ⬝ᵥ (tzfBeamformerOfMatrix H_RR h_R (WithLp.toLp 2 z)).ofLp‖ ^ 2) := by
  have hstar : Measurable (fun z : Fin N_T → ℂ ↦
      WithLp.toLp 2 (star z) : (Fin N_T → ℂ) → EuclideanSpace ℂ (Fin N_T)) := by fun_prop
  have hproj : Measurable (fun z : Fin N_T → ℂ ↦
      tzfProj (effectiveSIChannel H_RR h_R) (WithLp.toLp 2 (star z))) := by
    simp_rw [tzfProj_def]
    have hinner : Measurable (fun z : Fin N_T → ℂ ↦
        inner ℂ (effectiveSIChannel H_RR h_R) (WithLp.toLp 2 (star z))) :=
      (continuous_const.inner continuous_id).measurable.comp hstar
    exact hstar.sub ((hinner.div measurable_const).smul measurable_const)
  have hbf : Measurable (fun z : Fin N_T → ℂ ↦
      (tzfBeamformerOfMatrix H_RR h_R (WithLp.toLp 2 z)).ofLp) := by
    have hnorm : Measurable (fun z : Fin N_T → ℂ ↦
        ((‖tzfProj (effectiveSIChannel H_RR h_R) (WithLp.toLp 2 (star z))‖ : ℂ)⁻¹)) :=
      (Complex.measurable_ofReal.comp (continuous_norm.measurable.comp hproj)).inv
    have hsmul : Measurable (fun z : Fin N_T → ℂ ↦
        tzfBeamformerOfMatrix H_RR h_R (WithLp.toLp 2 z)) := by
      simp_rw [tzfBeamformerOfMatrix_def, tzfBeamformer_def]; exact hnorm.smul hproj
    exact (Measurable.of_eval fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin N_T ↦ ℂ) i).measurable).comp hsmul
  have hdot : Measurable (fun z : Fin N_T → ℂ ↦
      z ⬝ᵥ (tzfBeamformerOfMatrix H_RR h_R (WithLp.toLp 2 z)).ofLp) := by
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hbf)
  exact (continuous_norm.measurable.comp hdot).pow_const 2

private lemma farUserSNR_lt_iff {ρ_r r α y τ₂ : ℝ} (hρr : 0 < ρ_r) (hr : 0 < r) :
    farUserSNR ρ_r r α y < τ₂ ↔ y < betaParam τ₂ ρ_r * r ^ α := by
  rw [farUserSNR_def, betaParam_def]
  have hr_neg := Real.rpow_pos_of_pos hr (-α); have hr_pos := Real.rpow_pos_of_pos hr α
  have hmul_inv : (ρ_r * r ^ (-α)) * (ρ_r⁻¹ * r ^ α) = 1 := by
    calc (ρ_r * r ^ (-α)) * (ρ_r⁻¹ * r ^ α) = (ρ_r * ρ_r⁻¹) * (r ^ (-α) * r ^ α) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hρr.ne', ← Real.rpow_add hr, neg_add_cancel,
          Real.rpow_zero, mul_one]
  constructor <;> intro h
  · have h1 := mul_lt_mul_of_pos_right h (mul_pos (inv_pos.mpr hρr) hr_pos)
    have h2 : (ρ_r * r ^ (-α) * y) * (ρ_r⁻¹ * r ^ α) =
        y * ((ρ_r * r ^ (-α)) * (ρ_r⁻¹ * r ^ α)) := by ring
    have h3 : τ₂ * (ρ_r⁻¹ * r ^ α) = τ₂ / ρ_r * r ^ α := by ring
    rw [h2, hmul_inv, mul_one, h3] at h1; exact h1
  · have h1 := mul_lt_mul_of_pos_right h (mul_pos hρr hr_neg)
    have h2 : (τ₂ / ρ_r * r ^ α) * (ρ_r * r ^ (-α)) =
        τ₂ * ((ρ_r * r ^ (-α)) * (ρ_r⁻¹ * r ^ α)) := by ring
    have h3 : y * (ρ_r * r ^ (-α)) = ρ_r * r ^ (-α) * y := by ring
    rw [h2, hmul_inv, mul_one, h3] at h1; exact h1

private lemma continuousAt_finset_sum_rpow_shift (β α c : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (hu : 0 < ‖u‖ + c) (s : Finset ℕ) :
    ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
      ∑ k ∈ s, β ^ k / (k.factorial : ℝ) * (‖w‖ + c) ^ (α * (k : ℝ))) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert a s ha ih =>
    have hshift : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ + c) u :=
      continuous_norm.continuousAt.add continuousAt_const
    have hterm : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
        β ^ a / (a.factorial : ℝ) * (‖w‖ + c) ^ (α * (a : ℝ))) u :=
      continuousAt_const.mul (hshift.rpow_const (Or.inl hu.ne'))
    have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦
        ∑ k ∈ insert a s, β ^ k / (k.factorial : ℝ) * (‖w‖ + c) ^ (α * (k : ℝ))) =
        fun w ↦ β ^ a / (a.factorial : ℝ) * (‖w‖ + c) ^ (α * (a : ℝ)) +
          ∑ k ∈ s, β ^ k / (k.factorial : ℝ) * (‖w‖ + c) ^ (α * (k : ℝ)) := by
      ext w; rw [Finset.sum_insert ha]
    rw [heq]; exact hterm.add ih

private lemma prod_uniformRing_gamma_farUserSNR_shift {N_T : ℕ} (hNT : 1 < N_T)
    {ρ_r τ₂ R₂ R₃ : ℝ} (α c : ℝ) (hρr : 0 < ρ_r) (hτ₂ : 0 < τ₂)
    (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃) (hc : 0 < R₂ + c) :
    ((uniformRingMeasure R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1)).real
        {p : EuclideanSpace ℝ (Fin 2) × ℝ | farUserSNR ρ_r (‖p.1‖ + c) α p.2 < τ₂} =
      ∫ r in R₂..R₃, (1 - Real.exp (-(betaParam τ₂ ρ_r) * (r + c) ^ α) *
          ∑ k ∈ Finset.range (N_T - 1),
            (betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ) * (r + c) ^ (α * (k : ℝ))) *
        uniformRingRadialPDF R₂ R₃ r := by
  let E : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {p | farUserSNR ρ_r (‖p.1‖ + c) α p.2 < τ₂}
  have hE_meas : MeasurableSet E := by
    have hmeas_snr : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        farUserSNR ρ_r (‖p.1‖ + c) α p.2) := by
      simp_rw [farUserSNR_def]
      exact (measurable_const.mul
        (((continuous_norm.measurable.comp measurable_fst).add
          measurable_const).pow_const (-α))).mul measurable_snd
    exact measurableSet_lt hmeas_snr measurable_const
  have hprob_ring := isProbabilityMeasure_uniformRingMeasure hR₂ hR
  have hprob_gam :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hNT)) zero_lt_one
  rw [Measure.real, Measure.prod_apply hE_meas,
    ← integral_toReal (measurable_measure_prodMk_left hE_meas).aemeasurable
      (ae_of_all _ fun u ↦
        measure_lt_top (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1) (Prod.mk u ⁻¹' E))]
  let ker : ℝ → ℝ := fun r ↦ 1 - Real.exp (-(betaParam τ₂ ρ_r) * (r + c) ^ α) *
    ∑ k ∈ Finset.range (N_T - 1),
      (betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ) * (r + c) ^ (α * (k : ℝ))
  have hae : (fun u : EuclideanSpace ℝ (Fin 2) ↦
        ((gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1) (Prod.mk u ⁻¹' E)).toReal) =ᵐ[
        uniformRingMeasure R₂ R₃]
      fun u ↦ ker ‖u‖ := by
    filter_upwards [ae_mem_farUserRing_uniformRingMeasure R₂ R₃] with u hu
    have hu_pos : 0 < ‖u‖ + c := by linarith [hu.1]
    have hslice : Prod.mk u ⁻¹' E = Set.Iio (betaParam τ₂ ρ_r * (‖u‖ + c) ^ α) := by
      ext y; exact farUserSNR_lt_iff hρr hu_pos
    have hthr_nonneg : 0 ≤ betaParam τ₂ ρ_r * (‖u‖ + c) ^ α :=
      mul_nonneg (div_pos hτ₂ hρr).le (Real.rpow_nonneg hu_pos.le α)
    change (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1).real (Prod.mk u ⁻¹' E) = ker ‖u‖
    rw [hslice, measureReal_Iio_gammaMeasure_nat_sum (Nat.sub_pos_of_lt hNT) hthr_nonneg]
    dsimp [ker]
    have hexp_eq : Real.exp (-(betaParam τ₂ ρ_r * (‖u‖ + c) ^ α)) =
        Real.exp (-(betaParam τ₂ ρ_r) * (‖u‖ + c) ^ α) := by congr 1; ring
    rw [hexp_eq]
    refine congrArg (fun S : ℝ ↦ 1 - Real.exp (-(betaParam τ₂ ρ_r) * (‖u‖ + c) ^ α) * S) ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← Real.rpow_natCast ((‖u‖ + c) ^ α), ← Real.rpow_mul hu_pos.le]; ring
  have hint_ker : IntegrableOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ ker ‖u‖)
      (farUserRing R₂ R₃) volume := by
    have hcont : ContinuousOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ ker ‖u‖)
        (farUserRing R₂ R₃) := by
      intro u hu; rw [mem_farUserRing_iff] at hu
      have hu_pos : 0 < ‖u‖ + c := by linarith [hu.1]
      have hshift : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ + c) u :=
        continuous_norm.continuousAt.add continuousAt_const
      exact (continuousAt_const.sub (((hshift.rpow_const (Or.inl hu_pos.ne')).const_mul
        (-(betaParam τ₂ ρ_r))).rexp.mul
        (continuousAt_finset_sum_rpow_shift (betaParam τ₂ ρ_r) α c u hu_pos _))).continuousWithinAt
    have hcompact : IsCompact (farUserRing R₂ R₃) := by
      have heq : farUserRing R₂ R₃ =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₃ \ Metric.ball 0 R₂ := by
        ext w; simp [mem_farUserRing_iff, not_lt, and_comm]
      rw [heq]; exact (isCompact_closedBall 0 R₃).diff Metric.isOpen_ball
    exact hcont.integrableOn_compact hcompact
  rw [integral_congr_ae hae, integral_uniformRingMeasure_radial hR₂ hR hint_ker]

private lemma hasLaw_coupled_x_tzfGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_R N_T : ℕ} (hNT : 1 < N_T)
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (hH : H_RR ≠ 0) {R₂ R₃ : ℝ}
    (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃)
    {h_R : Ω → Fin N_R → ℂ} {x : Ω → EuclideanSpace ℝ (Fin 2)} {f₂ : Ω → Fin N_T → ℂ}
    (hh : HasLaw h_R
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)) P)
    (hx : HasLaw x (uniformRingMeasure R₂ R₃) P)
    (hf₂ : HasLaw f₂
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) P)
    (hind_hxf : IndepFun h_R (fun ω ↦ (x ω, f₂ ω)) P) (hind_xf : IndepFun x f₂ P) :
    HasLaw
      (fun ω ↦ (x ω, ‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
        (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2))
      ((uniformRingMeasure R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1)) P := by
  have hprob_ring := isProbabilityMeasure_uniformRingMeasure hR₂ hR
  have hprob_gam :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hNT)) zero_lt_one
  have hprob_h := isProbabilityMeasure_properComplexGaussianMeasure
    (0 : Fin N_R → ℂ) (1 : Matrix (Fin N_R) (Fin N_R) ℂ)
  have htriple := hasLaw_coupled_tzf_far_gain hNT H_RR hH hx hh hf₂ hind_hxf hind_xf
  have hsnd : HasLaw
      (Prod.snd : (Fin N_R → ℂ) × (EuclideanSpace ℝ (Fin 2) × ℝ) →
        EuclideanSpace ℝ (Fin 2) × ℝ)
      ((uniformRingMeasure R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1))
      ((properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)).prod
        ((uniformRingMeasure R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1))) := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  exact hsnd.comp htriple

private lemma farUserSNR_antitone_dist {ρ_r d₁ d₂ α y : ℝ} (hρr : 0 ≤ ρ_r) (hα : 0 ≤ α)
    (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) (hy : 0 ≤ y) :
    farUserSNR ρ_r d₂ α y ≤ farUserSNR ρ_r d₁ α y := by
  rw [farUserSNR_def, farUserSNR_def]
  have hrpow : d₂ ^ (-α) ≤ d₁ ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hd₁ hd (neg_nonpos.mpr hα)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hρr) hy

/-- Second-hop far-user outage probability on a canonical probability space: when $x$ is
uniformly distributed on $D_f = \{x : R_2 \le \|x\| \le R_3\}$ independently of
$\mathbf{f}_{2,i} \sim \mathcal{CN}(0, I_{N_T})$ ($N_T > 1$) under TZF beamforming and
$\ell(R, U_{2,i}) \approx \|x\|$, the second-hop outage probability equals
`rnrfFarSecondHopOutageIntegral` (Eq. (23)). -/
theorem rnrfFarSecondHop_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_R N_T : ℕ} (hNT : 1 < N_T)
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R))
    (hv : effectiveSIChannel H_RR h_R ≠ 0) {ρ_r τ₂ R₂ R₃ α : ℝ}
    (hρr : 0 < ρ_r) (hτ₂ : 0 < τ₂) (hR₂ : 0 < R₂) (hR : R₂ < R₃)
    {x : Ω → EuclideanSpace ℝ (Fin 2)} {f₂ : Ω → Fin N_T → ℂ}
    (hx : HasLaw x (uniformRingMeasure R₂ R₃) P)
    (hf₂ : HasLaw f₂
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) P)
    (hindep : IndepFun x f₂ P) :
    P.real {ω | farUserSNR ρ_r ‖x ω‖ α
        (‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR h_R (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2) <
        τ₂} =
      rnrfFarSecondHopOutageIntegral N_T (betaParam τ₂ ρ_r) α R₂ R₃ := by
  let g : (Fin N_T → ℂ) → ℝ := fun z ↦
    ‖z ⬝ᵥ (tzfBeamformerOfMatrix H_RR h_R (WithLp.toLp 2 z)).ofLp‖ ^ 2
  have hY₃ : HasLaw (g ∘ f₂) (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1) P :=
    hasLaw_tzf_far_gain_properComplexGaussian hNT H_RR h_R hv hf₂
  have hjoint : P.map (fun ω ↦ (x ω, (g ∘ f₂) ω)) =
      (uniformRingMeasure R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hY₃.aemeasurable).mp
      (hindep.comp measurable_id (measurable_tzfFarGain H_RR h_R)), hx.map_eq, hY₃.map_eq]
  let E : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {p | farUserSNR ρ_r (‖p.1‖ + 0) α p.2 < τ₂}
  have hE_meas : MeasurableSet E := by
    have hmeas_snr : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        farUserSNR ρ_r (‖p.1‖ + 0) α p.2) := by
      simp_rw [farUserSNR_def, add_zero]
      exact (measurable_const.mul
        ((continuous_norm.measurable.comp measurable_fst).pow_const (-α))).mul measurable_snd
    exact measurableSet_lt hmeas_snr measurable_const
  have hprod_eq : P.real {ω | farUserSNR ρ_r ‖x ω‖ α (g (f₂ ω)) < τ₂} =
      ((uniformRingMeasure R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1)).real E := by
    rw [show {ω | farUserSNR ρ_r ‖x ω‖ α (g (f₂ ω)) < τ₂} =
        (fun ω ↦ (x ω, (g ∘ f₂) ω)) ⁻¹' E by ext ω; simp [E, g],
      Measure.real, Measure.real,
      ← Measure.map_apply_of_aemeasurable (hx.aemeasurable.prodMk hY₃.aemeasurable) hE_meas,
      hjoint]
  rw [hprod_eq]
  have hshift := prod_uniformRing_gamma_farUserSNR_shift hNT α 0 hρr hτ₂ hR₂.le hR
    (by linarith : 0 < R₂ + 0)
  rw [show E = {p : EuclideanSpace ℝ (Fin 2) × ℝ | farUserSNR ρ_r (‖p.1‖ + 0) α p.2 < τ₂} from rfl,
    hshift]
  simp only [add_zero, rnrfFarSecondHopOutageIntegral_def]

/-- Quantitative far-field sandwich bound justifying the approximation
$\ell(\mathbb{R}, U_{2,i}) \approx \ell(U_{2,i})$ when $R_2 \gg R_1$: for any relay position
$r_{\mathrm{pt}}$ on the circle of radius $R_1$ with $0 \le R_1 < R_2 < R_3$ and coupled matrix
TZF beamforming driven by $\mathbf{h}_R \sim \mathcal{CN}(0, I_{N_R})$ and
$\mathbf{f}_2 \sim \mathcal{CN}(0, I_{N_T})$, the exact-distance second-hop outage probability is
sandwiched between the radial integrals evaluated at shifted distances $r - R_1$ and $r + R_1$. -/
theorem rnrfFarSecondHop_exactDist_sandwich {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_R N_T : ℕ} (hNT : 1 < N_T)
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (hH : H_RR ≠ 0)
    {ρ_r τ₂ R₁ R₂ R₃ α : ℝ}
    (r_pt : EuclideanSpace ℝ (Fin 2)) (hr_pt : ‖r_pt‖ = R₁)
    (hρr : 0 < ρ_r) (hτ₂ : 0 < τ₂) (hα : 0 < α) (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ < R₂) (hR : R₂ < R₃)
    {h_R : Ω → Fin N_R → ℂ} {x : Ω → EuclideanSpace ℝ (Fin 2)} {f₂ : Ω → Fin N_T → ℂ}
    (hh : HasLaw h_R (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)) P)
    (hx : HasLaw x (uniformRingMeasure R₂ R₃) P)
    (hf₂ : HasLaw f₂ (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) P)
    (hind_hxf : IndepFun h_R (fun ω ↦ (x ω, f₂ ω)) P) (hind_xf : IndepFun x f₂ P) :
    ∫ r in R₂..R₃, (1 - Real.exp (-(betaParam τ₂ ρ_r) * (r - R₁) ^ α) *
          ∑ k ∈ Finset.range (N_T - 1),
            (betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ) * (r - R₁) ^ (α * (k : ℝ))) *
        uniformRingRadialPDF R₂ R₃ r ≤
      P.real {ω | farUserSNR ρ_r (dist r_pt (x ω)) α
          (‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
            (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2) < τ₂} ∧
    P.real {ω | farUserSNR ρ_r (dist r_pt (x ω)) α
          (‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
            (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2) < τ₂} ≤
      ∫ r in R₂..R₃, (1 - Real.exp (-(betaParam τ₂ ρ_r) * (r + R₁) ^ α) *
          ∑ k ∈ Finset.range (N_T - 1),
            (betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ) * (r + R₁) ^ (α * (k : ℝ))) *
        uniformRingRadialPDF R₂ R₃ r := by
  have hR₂ : 0 ≤ R₂ := by linarith
  let gain : Ω → ℝ := fun ω ↦
    ‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
      (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2
  have hlaw_xg := hasLaw_coupled_x_tzfGain hNT H_RR hH hR₂ hR hh hx hf₂ hind_hxf hind_xf
  have hring_meas : MeasurableSet {u : EuclideanSpace ℝ (Fin 2) | R₂ ≤ ‖u‖ ∧ ‖u‖ ≤ R₃} :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hae_x : ∀ᵐ ω ∂P, R₂ ≤ ‖x ω‖ ∧ ‖x ω‖ ≤ R₃ := by
    have hmap_ae : ∀ᵐ u ∂(P.map x), R₂ ≤ ‖u‖ ∧ ‖u‖ ≤ R₃ := by
      rw [hx.map_eq]; exact ae_mem_farUserRing_uniformRingMeasure R₂ R₃
    exact (ae_map_iff hx.aemeasurable hring_meas).mp hmap_ae
  let E_lo : Set Ω := {ω | farUserSNR ρ_r (‖x ω‖ + (-R₁)) α (gain ω) < τ₂}
  let E_mid : Set Ω := {ω | farUserSNR ρ_r (dist r_pt (x ω)) α (gain ω) < τ₂}
  let E_hi : Set Ω := {ω | farUserSNR ρ_r (‖x ω‖ + R₁) α (gain ω) < τ₂}
  have hlo_sub : E_lo ≤ᵐ[P] E_mid := by
    filter_upwards [hae_x] with ω hxω hlt
    have hsub_pos : 0 < ‖x ω‖ + (-R₁) := by linarith [hxω.1]
    have hdist_ge : ‖x ω‖ + (-R₁) ≤ dist r_pt (x ω) := by
      rw [dist_eq_norm, norm_sub_rev, ← sub_eq_add_neg, ← hr_pt]
      exact norm_sub_norm_le (x ω) r_pt
    exact lt_of_le_of_lt
      (farUserSNR_antitone_dist hρr.le hα.le hsub_pos hdist_ge (sq_nonneg _)) hlt
  have hhi_sub : E_mid ≤ᵐ[P] E_hi := by
    filter_upwards [hae_x] with ω hxω hlt
    have hsub_pos : 0 < ‖x ω‖ - R₁ := by linarith [hxω.1]
    have hdist_ge : ‖x ω‖ - R₁ ≤ dist r_pt (x ω) := by
      rw [dist_eq_norm, norm_sub_rev, ← hr_pt]; exact norm_sub_norm_le (x ω) r_pt
    have hdist_pos : 0 < dist r_pt (x ω) := lt_of_lt_of_le hsub_pos hdist_ge
    have hdist_le : dist r_pt (x ω) ≤ ‖x ω‖ + R₁ := by
      rw [dist_eq_norm, norm_sub_rev, ← hr_pt]; exact norm_sub_le (x ω) r_pt
    exact lt_of_le_of_lt
      (farUserSNR_antitone_dist hρr.le hα.le hdist_pos hdist_le (sq_nonneg _)) hlt
  have hmeas_shift : ∀ c : ℝ, MeasurableSet
      {p : EuclideanSpace ℝ (Fin 2) × ℝ | farUserSNR ρ_r (‖p.1‖ + c) α p.2 < τ₂} := fun c ↦ by
    have hmeas_snr : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        farUserSNR ρ_r (‖p.1‖ + c) α p.2) := by
      simp_rw [farUserSNR_def]
      exact (measurable_const.mul
        (((continuous_norm.measurable.comp measurable_fst).add
          measurable_const).pow_const (-α))).mul measurable_snd
    exact measurableSet_lt hmeas_snr measurable_const
  have hlo_eq : P.real E_lo =
      ∫ r in R₂..R₃, (1 - Real.exp (-(betaParam τ₂ ρ_r) * (r - R₁) ^ α) *
          ∑ k ∈ Finset.range (N_T - 1),
            (betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ) * (r - R₁) ^ (α * (k : ℝ))) *
        uniformRingRadialPDF R₂ R₃ r := by
    have hmap : P.real E_lo =
        ((uniformRingMeasure R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1)).real
          {p : EuclideanSpace ℝ (Fin 2) × ℝ | farUserSNR ρ_r (‖p.1‖ + (-R₁)) α p.2 < τ₂} := by
      rw [show E_lo = (fun ω ↦ (x ω, gain ω)) ⁻¹'
          {p : EuclideanSpace ℝ (Fin 2) × ℝ | farUserSNR ρ_r (‖p.1‖ + (-R₁)) α p.2 < τ₂} from rfl,
        Measure.real, Measure.real,
        ← Measure.map_apply_of_aemeasurable hlaw_xg.aemeasurable (hmeas_shift (-R₁)),
        hlaw_xg.map_eq]
    rw [hmap, prod_uniformRing_gamma_farUserSNR_shift hNT α (-R₁) hρr hτ₂ hR₂ hR (by linarith)]
    simp_rw [← sub_eq_add_neg]
  have hhi_eq : P.real E_hi =
      ∫ r in R₂..R₃, (1 - Real.exp (-(betaParam τ₂ ρ_r) * (r + R₁) ^ α) *
          ∑ k ∈ Finset.range (N_T - 1),
            (betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ) * (r + R₁) ^ (α * (k : ℝ))) *
        uniformRingRadialPDF R₂ R₃ r := by
    have hmap : P.real E_hi =
        ((uniformRingMeasure R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1)).real
          {p : EuclideanSpace ℝ (Fin 2) × ℝ | farUserSNR ρ_r (‖p.1‖ + R₁) α p.2 < τ₂} := by
      rw [show E_hi = (fun ω ↦ (x ω, gain ω)) ⁻¹'
          {p : EuclideanSpace ℝ (Fin 2) × ℝ | farUserSNR ρ_r (‖p.1‖ + R₁) α p.2 < τ₂} from rfl,
        Measure.real, Measure.real,
        ← Measure.map_apply_of_aemeasurable hlaw_xg.aemeasurable (hmeas_shift R₁),
        hlaw_xg.map_eq]
    rw [hmap, prod_uniformRing_gamma_farUserSNR_shift hNT α R₁ hρr hτ₂ hR₂ hR (by linarith)]
  refine ⟨?_, ?_⟩
  · rw [← hlo_eq]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hlo_sub)
  · rw [← hhi_eq]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hhi_sub)

/-! ### Section 3: Closed-Form RNRF Far-User Outage Probability (Proposition 2) and Errata -/

/-- Closed-form integral branch for the RNRF far-user outage probability in the feasible NOMA
regime $\tau_2 < a_2 / a_1$ (Proposition 2, Eq. (21)). -/
noncomputable def rnrfFarOutageIntegral (N_R N_T : ℕ) (ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α : ℝ) : ℝ :=
  1 - (b₃ R₂ R₃ / Real.Gamma (N_R : ℝ)) *
    Real.upperIncompleteGamma (N_R : ℝ) (τ₂ * R₁ ^ α / (ρ_s * (a₂ - τ₂ * a₁))) *
    ∑ k ∈ Finset.range (N_T - 1),
      ((betaParam τ₂ ρ_r) ^ ((k : ℝ) - epsilonParam α k) / ((k.factorial : ℝ) * α)) *
        (Real.upperIncompleteGamma (epsilonParam α k) (betaParam τ₂ ρ_r * R₂ ^ α) -
          Real.upperIncompleteGamma (epsilonParam α k) (betaParam τ₂ ρ_r * R₃ ^ α))
theorem rnrfFarOutageIntegral_def (N_R N_T : ℕ) (ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α : ℝ) :
    rnrfFarOutageIntegral N_R N_T ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α =
      1 - (b₃ R₂ R₃ / Real.Gamma (N_R : ℝ)) *
        Real.upperIncompleteGamma (N_R : ℝ) (τ₂ * R₁ ^ α / (ρ_s * (a₂ - τ₂ * a₁))) *
        ∑ k ∈ Finset.range (N_T - 1),
          ((betaParam τ₂ ρ_r) ^ ((k : ℝ) - epsilonParam α k) / ((k.factorial : ℝ) * α)) *
            (Real.upperIncompleteGamma (epsilonParam α k) (betaParam τ₂ ρ_r * R₂ ^ α) -
              Real.upperIncompleteGamma (epsilonParam α k) (betaParam τ₂ ρ_r * R₃ ^ α)) := by rfl

/-- Repaired closed-form RNRF far-user outage probability under TZF beamforming: evaluates to
`rnrfFarOutageIntegral` when $\tau_2 < a_2 / a_1$, and equals $1$ when $\tau_2 \ge a_2 / a_1$. -/
noncomputable def rnrfFarOutageTZF (N_R N_T : ℕ) (ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α : ℝ) : ℝ :=
  if τ₂ < a₂ / a₁ then rnrfFarOutageIntegral N_R N_T ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α else 1
theorem rnrfFarOutageTZF_def (N_R N_T : ℕ) (ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α : ℝ) :
    rnrfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α =
      if τ₂ < a₂ / a₁ then rnrfFarOutageIntegral N_R N_T ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α else 1 := by
  rfl

/-- In the strict feasible regime $\tau_2 < a_2 / a_1$, `rnrfFarOutageTZF` equals
`rnrfFarOutageIntegral`. -/
theorem rnrfFarOutageTZF_of_lt {N_R N_T : ℕ} {ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α : ℝ}
    (h : τ₂ < a₂ / a₁) :
    rnrfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α =
      rnrfFarOutageIntegral N_R N_T ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α := by
  rw [rnrfFarOutageTZF_def, ite_eq_left h]

/-- In the infeasible regime $a_2 / a_1 \le \tau_2$, `rnrfFarOutageTZF` equals $1$. -/
theorem rnrfFarOutageTZF_of_ge {N_R N_T : ℕ} {ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α : ℝ}
    (h : a₂ / a₁ ≤ τ₂) :
    rnrfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α = 1 := by
  rw [rnrfFarOutageTZF_def, ite_eq_right (not_lt.mpr h)]

/-- The two-hop RNRF far-user outage probability combining `relayDecodeSuccessProb` and
`rnrfFarSecondHopOutageIntegral` evaluates to `rnrfFarOutageTZF` when $\tau_2 < a_2 / a_1$. -/
theorem rnrfFarOutageTZF_eq_twoHopOutage (N_R N_T : ℕ) (ρ_s a₁ a₂ R₁ : ℝ)
    {ρ_r τ₂ R₂ R₃ α : ℝ} (hratio : τ₂ < a₂ / a₁) (hα : 0 < α) (hτ₂ : 0 < τ₂) (hρr : 0 < ρ_r)
    (hR₂ : 0 < R₂) (hR : R₂ < R₃) :
    1 - relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ α +
      relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ α *
        rnrfFarSecondHopOutageIntegral N_T (betaParam τ₂ ρ_r) α R₂ R₃ =
      rnrfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α := by
  have hβ : 0 < betaParam τ₂ ρ_r := div_pos hτ₂ hρr
  rw [rnrfFarSecondHopOutageIntegral_eq_sum N_T (betaParam τ₂ ρ_r) α hR₂ hR,
    rnrfFarOutageTZF_of_lt hratio]
  unfold relayDecodeSuccessProb rnrfFarOutageIntegral
  have hsum : (∑ k ∈ Finset.range (N_T - 1), (1 / (k.factorial : ℝ)) * (betaParam τ₂ ρ_r) ^ k *
        ∫ r in R₂..R₃, r ^ (α * (k : ℝ) + 1) * Real.exp (-(betaParam τ₂ ρ_r) * r ^ α)) =
      ∑ k ∈ Finset.range (N_T - 1),
        ((betaParam τ₂ ρ_r) ^ ((k : ℝ) - epsilonParam α k) / ((k.factorial : ℝ) * α)) *
          (Real.upperIncompleteGamma (epsilonParam α k) (betaParam τ₂ ρ_r * R₂ ^ α) -
            Real.upperIncompleteGamma (epsilonParam α k) (betaParam τ₂ ρ_r * R₃ ^ α)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_rpow_mul_exp_neg_rpow hα hβ hR₂ hR.le k]
    have hpow : (betaParam τ₂ ρ_r) ^ k * (betaParam τ₂ ρ_r) ^ (-epsilonParam α k) =
        (betaParam τ₂ ρ_r) ^ ((k : ℝ) - epsilonParam α k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hβ, sub_eq_add_neg]
    rw [← hpow]; ring
  rw [hsum]; ring

/-- End-to-end two-hop far-user outage probability theorem on a canonical probability space
under coupled MRC receive combining and matrix TZF transmit beamforming with genuine residual
self-interference cancellation (Proposition 2, Eqs. (20)–(21)). -/
theorem rnrfFarOutageTZF_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_R N_T : ℕ} (hNR : 0 < N_R) (hNT : 1 < N_T)
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (hH : H_RR ≠ 0)
    {ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α : ℝ}
    (hρs : 0 < ρ_s) (hρr : 0 < ρ_r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hτ₂ : 0 < τ₂) (hα : 0 < α) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR : R₂ < R₃)
    {h_R : Ω → Fin N_R → ℂ} {x : Ω → EuclideanSpace ℝ (Fin 2)} {f₂ : Ω → Fin N_T → ℂ}
    (hh : HasLaw h_R
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)) P)
    (hx : HasLaw x (uniformRingMeasure R₂ R₃) P)
    (hf₂ : HasLaw f₂
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) P)
    (hindep_hop : IndepFun h_R (fun ω ↦ (x ω, f₂ ω)) P)
    (hindep_xf : IndepFun x f₂ P) :
    P.real {ω |
        ¬ (τ₂ < relaySINR ρ_s ρ_r a₁ a₂ R₁ α
            (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
              (WithLp.toLp 2 (h_R ω))‖ ^ 2)
            (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
              (WithLp.toLp 2 (H_RR *ᵥ (tzfBeamformerOfMatrix H_RR
                (WithLp.toLp 2 (h_R ω)) (WithLp.toLp 2 (f₂ ω))).ofLp))‖ ^ 2)) ∨
          (τ₂ < relaySINR ρ_s ρ_r a₁ a₂ R₁ α
              (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
                (WithLp.toLp 2 (h_R ω))‖ ^ 2)
              (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
                (WithLp.toLp 2 (H_RR *ᵥ (tzfBeamformerOfMatrix H_RR
                  (WithLp.toLp 2 (h_R ω)) (WithLp.toLp 2 (f₂ ω))).ofLp))‖ ^ 2) ∧
            farUserSNR ρ_r ‖x ω‖ α
              (‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
                (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2) < τ₂)} =
      rnrfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α := by
  have hsinr_eq : ∀ ω,
      relaySINR ρ_s ρ_r a₁ a₂ R₁ α
        (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω))) (WithLp.toLp 2 (h_R ω))‖ ^ 2)
        (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
          (WithLp.toLp 2 (H_RR *ᵥ (tzfBeamformerOfMatrix H_RR
            (WithLp.toLp 2 (h_R ω)) (WithLp.toLp 2 (f₂ ω))).ofLp))‖ ^ 2) =
      relaySINR ρ_s ρ_r a₁ a₂ R₁ α
        (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω))) (WithLp.toLp 2 (h_R ω))‖ ^ 2) 0 := by
    intro ω
    rw [relaySINR_mrc_tzf_matrix, relaySINR_def, norm_inner_mrcBeamformer_sq]; ring
  have hprob_ring := isProbabilityMeasure_uniformRingMeasure hR₂.le hR
  have hprob_gam :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hNT)) zero_lt_one
  have hprob_h := isProbabilityMeasure_properComplexGaussianMeasure
    (0 : Fin N_R → ℂ) (1 : Matrix (Fin N_R) (Fin N_R) ℂ)
  let μh : Measure (Fin N_R → ℂ) :=
    properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)
  let μ₂ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (uniformRingMeasure R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1)
  let T : Ω → (Fin N_R → ℂ) × (EuclideanSpace ℝ (Fin 2) × ℝ) := fun ω ↦
    (h_R ω, (x ω, ‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
      (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2))
  have hT : HasLaw T (μh.prod μ₂) P :=
    hasLaw_coupled_tzf_far_gain hNT H_RR hH hx hh hf₂ hindep_hop hindep_xf
  let g₁ : (Fin N_R → ℂ) → ℝ := fun z ↦
    relaySINR ρ_s ρ_r a₁ a₂ R₁ α
      (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 z)) (WithLp.toLp 2 z)‖ ^ 2) 0
  let g₂ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ farUserSNR ρ_r ‖p.1‖ α p.2
  have hg₁_meas : Measurable g₁ := by
    have hnorm_sq : Measurable (fun z : Fin N_R → ℂ ↦
        ‖inner ℂ (mrcBeamformer (WithLp.toLp 2 z)) (WithLp.toLp 2 z)‖ ^ 2) := by
      rw [show (fun z : Fin N_R → ℂ ↦
          ‖inner ℂ (mrcBeamformer (WithLp.toLp 2 z)) (WithLp.toLp 2 z)‖ ^ 2) =
          fun z ↦ ‖WithLp.toLp 2 z‖ ^ 2 from funext fun z ↦ norm_inner_mrcBeamformer_sq _]
      exact (continuous_norm.measurable.comp (by fun_prop)).pow_const 2
    dsimp only [g₁]; simp_rw [relaySINR_def]
    exact (measurable_const.mul hnorm_sq).div
      (((measurable_const.mul hnorm_sq).add measurable_const).add measurable_const)
  have hg₂_meas : Measurable g₂ := by
    dsimp only [g₂]; simp_rw [farUserSNR_def]
    exact (measurable_const.mul
      ((continuous_norm.measurable.comp measurable_fst).pow_const (-α))).mul measurable_snd
  let S₁ : Set (Fin N_R → ℂ) := g₁ ⁻¹' Set.Ioi τ₂
  let S₂ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := g₂ ⁻¹' Set.Iio τ₂
  have hS₁_meas : MeasurableSet S₁ := hg₁_meas measurableSet_Ioi
  have hS₂_meas : MeasurableSet S₂ := hg₂_meas measurableSet_Iio
  let A : Set Ω := T ⁻¹' (S₁ ×ˢ Set.univ)
  let B : Set Ω := T ⁻¹' (Set.univ ×ˢ S₂)
  have hA_null : NullMeasurableSet A P :=
    hT.aemeasurable.nullMeasurableSet_preimage (hS₁_meas.prod MeasurableSet.univ)
  have hAB_set : A ∩ B = T ⁻¹' (S₁ ×ˢ S₂) := by ext ω; simp [A, B]
  have hAB_null : NullMeasurableSet (A ∩ B) P := by
    rw [hAB_set]
    exact hT.aemeasurable.nullMeasurableSet_preimage (hS₁_meas.prod hS₂_meas)
  have hA_eq : P.real A = μh.real S₁ := by
    rw [Measure.real,
      ← Measure.map_apply_of_aemeasurable hT.aemeasurable (hS₁_meas.prod MeasurableSet.univ),
      hT.map_eq, Measure.prod_prod, measure_univ, mul_one, Measure.real]
  have hAB_prob : P.real (A ∩ B) = P.real A * μ₂.real S₂ := by
    rw [hA_eq, hAB_set, Measure.real,
      ← Measure.map_apply_of_aemeasurable hT.aemeasurable (hS₁_meas.prod hS₂_meas),
      hT.map_eq, Measure.prod_prod, ENNReal.toReal_mul, Measure.real, Measure.real]
  have hevent : P.real {ω |
      ¬ (τ₂ < relaySINR ρ_s ρ_r a₁ a₂ R₁ α
          (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
            (WithLp.toLp 2 (h_R ω))‖ ^ 2)
          (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
            (WithLp.toLp 2 (H_RR *ᵥ (tzfBeamformerOfMatrix H_RR
              (WithLp.toLp 2 (h_R ω)) (WithLp.toLp 2 (f₂ ω))).ofLp))‖ ^ 2)) ∨
        (τ₂ < relaySINR ρ_s ρ_r a₁ a₂ R₁ α
            (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
              (WithLp.toLp 2 (h_R ω))‖ ^ 2)
            (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
              (WithLp.toLp 2 (H_RR *ᵥ (tzfBeamformerOfMatrix H_RR
                (WithLp.toLp 2 (h_R ω)) (WithLp.toLp 2 (f₂ ω))).ofLp))‖ ^ 2) ∧
          farUserSNR ρ_r ‖x ω‖ α
            (‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
              (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2) < τ₂)} = P.real (Aᶜ ∪ (A ∩ B)) := by
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, hsinr_eq ω, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff,
      A, B, T, S₁, S₂, g₁, g₂, Set.mem_preimage, Set.mem_prod, Set.mem_univ, Set.mem_Ioi,
      Set.mem_Iio, and_true, true_and]
  have hdisj : AEDisjoint P Aᶜ (A ∩ B) :=
    (Set.disjoint_compl_left_iff_subset.mpr Set.inter_subset_left).aedisjoint
  have hPA : P.real A =
      if τ₂ < a₂ / a₁ then relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ α else 0 := by
    have hA_set : A = {ω | τ₂ < relaySINR ρ_s ρ_r a₁ a₂ R₁ α
        (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 (h_R ω)))
          (WithLp.toLp 2 (h_R ω))‖ ^ 2) 0} := by ext ω; simp [A, T, S₁, g₁]
    rw [hA_set]
    exact relayFirstHop_decode_prob_eq hNR hρs ha₁ ha₂ hR₁ hh
  have hS₂_eq : μ₂.real S₂ = rnrfFarSecondHopOutageIntegral N_T (betaParam τ₂ ρ_r) α R₂ R₃ := by
    have hshift := prod_uniformRing_gamma_farUserSNR_shift hNT α 0 hρr hτ₂ hR₂.le hR
      (by linarith : 0 < R₂ + 0)
    have hset : S₂ = {p : EuclideanSpace ℝ (Fin 2) × ℝ | farUserSNR ρ_r (‖p.1‖ + 0) α p.2 < τ₂} :=
      by ext p; simp [S₂, g₂]
    rw [hset]
    simpa only [add_zero, rnrfFarSecondHopOutageIntegral_def] using hshift
  rw [hevent, measureReal_union₀ hAB_null hdisj,
    probReal_compl_eq_one_sub₀ hA_null, hAB_prob, hPA, hS₂_eq]
  by_cases hratio : τ₂ < a₂ / a₁
  · rw [ite_eq_left hratio]
    exact rnrfFarOutageTZF_eq_twoHopOutage N_R N_T ρ_s a₁ a₂ R₁ hratio hα hτ₂ hρr hR₂ hR
  · rw [ite_eq_right hratio, rnrfFarOutageTZF_of_ge (not_lt.mp hratio)]; ring

/-- Source erratum at the boundary $\tau_2 = a_2 / a_1$ (`FD_NOMA_Cell_arxive.tex` line 600):
for $a_1 > 0$, $a_2 - \tau_2 a_1 = 0$, so Proposition 2's argument
$\frac{\tau_2 R_1^\alpha}{\rho_s (a_{2,i} - \tau_2 a_{1,i})}$ divides by zero. -/
theorem prop2_boundary_denom_zero {a₁ a₂ τ₂ : ℝ} (ha₁ : 0 < a₁) (htau : τ₂ = a₂ / a₁) :
    a₂ - τ₂ * a₁ = 0 := by rw [htau, div_mul_cancel₀ _ ha₁.ne', sub_self]

/-- Source erratum at the boundary $\tau_2 = a_2 / a_1$: the first-hop relay SINR satisfies
$\gamma_R \le a_2 / a_1 = \tau_2$ deterministically, so first-hop decoding always fails. -/
theorem prop2_boundary_firstHop_always_fails {ρ_s ρ_r a₁ a₂ τ₂ R₁ α sig si : ℝ}
    (hρs : 0 ≤ ρ_s) (hρr : 0 ≤ ρ_r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hR₁ : 0 ≤ R₁) (hsig : 0 ≤ sig) (hsi : 0 ≤ si) (htau : τ₂ = a₂ / a₁) :
    relaySINR ρ_s ρ_r a₁ a₂ R₁ α sig si ≤ a₂ / a₁ ∧
      ¬ (τ₂ < relaySINR ρ_s ρ_r a₁ a₂ R₁ α sig si) := by
  have hlt := relaySINR_lt_ratio (α := α) hρs hρr ha₁ ha₂ hR₁ hsig hsi
  exact ⟨hlt.le, not_lt.mpr (htau ▸ hlt.le)⟩

/-- At the boundary $\tau_2 = a_2 / a_1$, the repaired RNRF far-user outage probability
`rnrfFarOutageTZF` equals $1$. -/
theorem prop2_boundary_outage_eq_one (N_R N_T : ℕ) (ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α : ℝ)
    (htau : τ₂ = a₂ / a₁) :
    rnrfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ α = 1 :=
  rnrfFarOutageTZF_of_ge (le_of_eq htau.symm)

/-! ### Section 4: Path-Loss Exponent $\alpha = 2$ and High-SNR Reduction (Corollary 2) -/

/-- Auxiliary finite sum $G_k(x) = e^{-\beta x^2} \sum_{j=0}^{k}
\frac{x^{2 j}}{j! \, \beta^{k + 1 - j}}$ for the path-loss exponent $\alpha = 2$. -/
noncomputable def farAlphaTwoG (β : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-β * x ^ 2) *
    ∑ j ∈ Finset.range (k + 1), x ^ (2 * j) / ((j.factorial : ℝ) * β ^ (k + 1 - j))
theorem farAlphaTwoG_def (β : ℝ) (k : ℕ) (x : ℝ) :
    farAlphaTwoG β k x = Real.exp (-β * x ^ 2) *
      ∑ j ∈ Finset.range (k + 1), x ^ (2 * j) / ((j.factorial : ℝ) * β ^ (k + 1 - j)) := by rfl

/-- Simplified high-SNR RNRF far-user outage expression for $\alpha = 2$ (Corollary 2, Eq. (25)). -/
noncomputable def rnrfFarOutageAlphaTwoHighSNR (N_T : ℕ) (β R₂ R₃ : ℝ) : ℝ :=
  1 - (b₃ R₂ R₃ / 2) *
    ∑ k ∈ Finset.range (N_T - 1), β ^ k * (farAlphaTwoG β k R₂ - farAlphaTwoG β k R₃)
theorem rnrfFarOutageAlphaTwoHighSNR_def (N_T : ℕ) (β R₂ R₃ : ℝ) :
    rnrfFarOutageAlphaTwoHighSNR N_T β R₂ R₃ = 1 - (b₃ R₂ R₃ / 2) *
      ∑ k ∈ Finset.range (N_T - 1), β ^ k * (farAlphaTwoG β k R₂ - farAlphaTwoG β k R₃) := by rfl

/-- At $\alpha = 2$, $\epsilon_k = k + 1$ and the upper incomplete Gamma term reduces to
$\frac{1}{2} \beta^k G_k(x)$ via the Erlang tail series. -/
theorem upperIncompleteGamma_alpha_two_eq_farAlphaTwoG {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x)
    (k : ℕ) :
    ((β ^ ((k : ℝ) - epsilonParam 2 k)) / ((k.factorial : ℝ) * 2)) *
      Real.upperIncompleteGamma (epsilonParam 2 k) (β * x ^ (2 : ℝ)) =
      (1 / 2) * β ^ k * farAlphaTwoG β k x := by
  have heps : epsilonParam 2 k = ((k + 1 : ℕ) : ℝ) := by unfold epsilonParam; push_cast; ring
  have hexp_sub : (k : ℝ) - epsilonParam 2 k = -1 := by unfold epsilonParam; ring
  rw [hexp_sub, Real.rpow_neg_one, heps, Real.rpow_two x,
    Real.upperIncompleteGamma_nat_add_one k (mul_nonneg hβ.le (pow_nonneg hx 2))]
  unfold farAlphaTwoG
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hexp_neg : Real.exp (-(β * x ^ 2)) = Real.exp (-β * x ^ 2) := by congr 1; ring
  rw [hexp_neg]
  have hsum : β⁻¹ * ∑ j ∈ Finset.range (k + 1), (β * x ^ 2) ^ j / (j.factorial : ℝ) =
      β ^ k * ∑ j ∈ Finset.range (k + 1),
        x ^ (2 * j) / ((j.factorial : ℝ) * β ^ (k + 1 - j)) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
    have hpow_x : (β * x ^ 2) ^ j = β ^ j * x ^ (2 * j) := by rw [mul_pow, ← pow_mul]
    have hpow_β : β ^ j * β ^ (k + 1 - j) = β ^ k * β := by
      rw [← pow_add, Nat.add_sub_of_le hj_le, pow_succ]
    have hβ_ne : β ≠ 0 := hβ.ne'; have hβ_pow_ne : β ^ (k + 1 - j) ≠ 0 := pow_ne_zero _ hβ_ne
    have hj_fac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [hpow_x]; field_simp [hβ_ne, hβ_pow_ne, hj_fac]; linear_combination x ^ (2 * j) * hpow_β
  calc β⁻¹ / ((k.factorial : ℝ) * 2) * ((k.factorial : ℝ) * Real.exp (-β * x ^ 2) *
          ∑ j ∈ Finset.range (k + 1), (β * x ^ 2) ^ j / (j.factorial : ℝ)) =
      (1 / 2) * ((k.factorial : ℝ) / (k.factorial : ℝ)) * Real.exp (-β * x ^ 2) *
        (β⁻¹ * ∑ j ∈ Finset.range (k + 1), (β * x ^ 2) ^ j / (j.factorial : ℝ)) := by ring
    _ = (1 / 2) * β ^ k * (Real.exp (-β * x ^ 2) *
          ∑ j ∈ Finset.range (k + 1), x ^ (2 * j) / ((j.factorial : ℝ) * β ^ (k + 1 - j))) := by
      rw [div_self hfac, hsum]; ring

/-- Gradshteyn-Ryzhik Eq. (2.33.11) integral identity for $\alpha = 2$. -/
theorem integral_rpow_two_mul_exp_neg_sq_eq_farAlphaTwoG {β R₂ R₃ : ℝ}
    (hβ : 0 < β) (hR₂ : 0 < R₂) (hR : R₂ ≤ R₃) (k : ℕ) :
    (1 / (k.factorial : ℝ)) * (∫ r in R₂..R₃, r ^ (2 * k + 1) * Real.exp (-β * r ^ 2)) =
      (1 / 2) * (farAlphaTwoG β k R₂ - farAlphaTwoG β k R₃) := by
  have hcongr : (∫ r in R₂..R₃, r ^ (2 * k + 1) * Real.exp (-β * r ^ 2)) =
      ∫ r in R₂..R₃, r ^ ((2 : ℝ) * (k : ℝ) + 1) * Real.exp (-β * r ^ (2 : ℝ)) := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hcast : ((2 : ℝ) * (k : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Real.rpow_natCast, Real.rpow_two]
  rw [hcongr, integral_rpow_mul_exp_neg_rpow zero_lt_two hβ hR₂ hR k]
  have h1 := upperIncompleteGamma_alpha_two_eq_farAlphaTwoG hβ hR₂.le k
  have h2 := upperIncompleteGamma_alpha_two_eq_farAlphaTwoG hβ (le_trans hR₂.le hR) k
  have hexp_sub : (k : ℝ) - epsilonParam 2 k = -epsilonParam 2 k + (k : ℝ) := by ring
  rw [hexp_sub, Real.rpow_add hβ, Real.rpow_natCast] at h1 h2
  field_simp [pow_ne_zero k hβ.ne'] at h1 h2 ⊢; linarith

private lemma sum_upperIncompleteGamma_alpha_two (N_T : ℕ) {β R₂ R₃ : ℝ}
    (hβ : 0 < β) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃) :
    (∑ k ∈ Finset.range (N_T - 1),
        ((β ^ ((k : ℝ) - epsilonParam 2 k)) / ((k.factorial : ℝ) * 2)) *
          (Real.upperIncompleteGamma (epsilonParam 2 k) (β * R₂ ^ (2 : ℝ)) -
            Real.upperIncompleteGamma (epsilonParam 2 k) (β * R₃ ^ (2 : ℝ)))) =
      (1 / 2) * ∑ k ∈ Finset.range (N_T - 1), β ^ k *
        (farAlphaTwoG β k R₂ - farAlphaTwoG β k R₃) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_sub, upperIncompleteGamma_alpha_two_eq_farAlphaTwoG hβ hR₂ k,
    upperIncompleteGamma_alpha_two_eq_farAlphaTwoG hβ hR₃ k]; ring

/-- At $\alpha = 2$, `rnrfFarSecondHopOutageIntegral` evaluates to
`rnrfFarOutageAlphaTwoHighSNR`. -/
theorem rnrfFarSecondHopOutageIntegral_alpha_two (N_T : ℕ) {τ₂ ρ_r R₂ R₃ : ℝ}
    (hτ₂ : 0 < τ₂) (hρr : 0 < ρ_r) (hR₂ : 0 < R₂) (hR : R₂ < R₃) :
    rnrfFarSecondHopOutageIntegral N_T (betaParam τ₂ ρ_r) 2 R₂ R₃ =
      rnrfFarOutageAlphaTwoHighSNR N_T (betaParam τ₂ ρ_r) R₂ R₃ := by
  have hβ : 0 < betaParam τ₂ ρ_r := div_pos hτ₂ hρr
  have hdiv : b₃ R₂ R₃ / 2 = b₃ R₂ R₃ * (1 / 2) := by ring
  rw [rnrfFarSecondHopOutageIntegral_eq_sum N_T (betaParam τ₂ ρ_r) 2 hR₂ hR,
    rnrfFarOutageAlphaTwoHighSNR_def, hdiv, mul_assoc,
    ← sum_upperIncompleteGamma_alpha_two N_T hβ hR₂.le (le_trans hR₂.le hR.le)]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_rpow_mul_exp_neg_rpow zero_lt_two hβ hR₂ hR.le k]
  have hpow : (betaParam τ₂ ρ_r) ^ k * (betaParam τ₂ ρ_r) ^ (-epsilonParam 2 k) =
      (betaParam τ₂ ρ_r) ^ ((k : ℝ) - epsilonParam 2 k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hβ, sub_eq_add_neg]
  rw [← hpow]; ring

/-- Exact decomposition of `rnrfFarOutageIntegral` at $\alpha = 2$. -/
theorem rnrfFarOutageIntegral_alpha_two (N_R N_T : ℕ) (ρ_s a₁ a₂ R₁ : ℝ)
    {ρ_r τ₂ R₂ R₃ : ℝ} (hτ₂ : 0 < τ₂) (hρr : 0 < ρ_r) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃) :
    rnrfFarOutageIntegral N_R N_T ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ 2 =
      1 - relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ 2 *
        (1 - rnrfFarOutageAlphaTwoHighSNR N_T (betaParam τ₂ ρ_r) R₂ R₃) := by
  have hβ : 0 < betaParam τ₂ ρ_r := div_pos hτ₂ hρr
  unfold rnrfFarOutageIntegral relayDecodeSuccessProb rnrfFarOutageAlphaTwoHighSNR
  rw [sum_upperIncompleteGamma_alpha_two N_T hβ hR₂ hR₃]; ring

/-- Exact decomposition of `rnrfFarOutageTZF` at $\alpha = 2$ in the feasible NOMA regime
$a_2 - \tau_2 a_1 > 0$. -/
theorem rnrfFarOutageTZF_alpha_two (N_R N_T : ℕ) (ρ_s a₁ a₂ R₁ : ℝ)
    {ρ_r τ₂ R₂ R₃ : ℝ} (ha₁ : 0 < a₁) (hτ₂ : 0 < τ₂) (hρr : 0 < ρ_r)
    (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃) (hsub : 0 < a₂ - τ₂ * a₁) :
    rnrfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ 2 =
      1 - relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ 2 *
        (1 - rnrfFarOutageAlphaTwoHighSNR N_T (betaParam τ₂ ρ_r) R₂ R₃) := by
  rw [rnrfFarOutageTZF_of_lt ((lt_div_iff₀ ha₁).mpr (by linarith [sub_pos.mp hsub]))]
  exact rnrfFarOutageIntegral_alpha_two N_R N_T ρ_s a₁ a₂ R₁ hτ₂ hρr hR₂ hR₃

private lemma tendsto_relayDecodeSuccessProb_atTop {N_R : ℕ} (hNR : 0 < N_R)
    {a₁ a₂ τ₂ R₁ α : ℝ} (hτ₂ : 0 < τ₂) (hR₁ : 0 < R₁) (hsub : 0 < a₂ - τ₂ * a₁) :
    Tendsto (fun ρ_s : ℝ ↦ relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ α) atTop (𝓝 1) := by
  unfold relayDecodeSuccessProb
  have hNR_pos : (0 : ℝ) < (N_R : ℝ) := Nat.cast_pos.mpr hNR
  have harg : Tendsto (fun ρ_s : ℝ ↦ τ₂ * R₁ ^ α / (ρ_s * (a₂ - τ₂ * a₁)))
      atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have hrew : (fun ρ_s : ℝ ↦ τ₂ * R₁ ^ α / (ρ_s * (a₂ - τ₂ * a₁))) =
          fun ρ_s : ℝ ↦ (τ₂ * R₁ ^ α / (a₂ - τ₂ * a₁)) * ρ_s⁻¹ := by
        ext ρ_s; rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
      rw [hrew]; simpa using tendsto_inv_atTop_zero.const_mul (τ₂ * R₁ ^ α / (a₂ - τ₂ * a₁))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ_s hρs
      exact div_pos (mul_pos hτ₂ (Real.rpow_pos_of_pos hR₁ α)) (mul_pos hρs hsub)
  have hgamma : Tendsto
      (fun ρ_s : ℝ ↦ Real.upperIncompleteGamma (N_R : ℝ) (τ₂ * R₁ ^ α / (ρ_s * (a₂ - τ₂ * a₁))))
      atTop (𝓝 (Real.Gamma (N_R : ℝ))) := by
    rw [← Real.upperIncompleteGamma_zero_right hNR_pos]
    exact ((Real.continuous_upperIncompleteGamma hNR_pos).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).comp harg
  have hmul := hgamma.const_mul (1 / Real.Gamma (N_R : ℝ))
  rwa [one_div_mul_cancel (Real.Gamma_pos_of_pos hNR_pos).ne'] at hmul

/-- High-SNR asymptotic limit at $\alpha = 2$ (Corollary 2, Eq. (25)): under physical system
parameters ($N_R > 0$, $a_1 > 0$, $\tau_2 > 0$, $\rho_r > 0$, $R_1 > 0$, $0 < R_2 < R_3$, and
$a_2 - \tau_2 a_1 > 0$), as $\rho_s \to \infty$, `rnrfFarOutageTZF` converges to
`rnrfFarOutageAlphaTwoHighSNR`. -/
theorem tendsto_rnrfFarOutageTZF_alpha_two_atTop {N_R : ℕ} (hNR : 0 < N_R) (N_T : ℕ)
    {a₁ a₂ R₁ ρ_r τ₂ R₂ R₃ : ℝ} (ha₁ : 0 < a₁) (hτ₂ : 0 < τ₂) (hρr : 0 < ρ_r)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR : R₂ < R₃) (hsub : 0 < a₂ - τ₂ * a₁) :
    Tendsto (fun ρ_s : ℝ ↦ rnrfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ 2)
      atTop (𝓝 (rnrfFarOutageAlphaTwoHighSNR N_T (betaParam τ₂ ρ_r) R₂ R₃)) := by
  have hrew : (fun ρ_s : ℝ ↦ rnrfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ R₁ R₂ R₃ 2) =
      fun ρ_s : ℝ ↦ 1 - relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ 2 *
        (1 - rnrfFarOutageAlphaTwoHighSNR N_T (betaParam τ₂ ρ_r) R₂ R₃) := by
    ext ρ_s
    exact rnrfFarOutageTZF_alpha_two N_R N_T ρ_s a₁ a₂ R₁ ha₁ hτ₂ hρr hR₂.le
      (le_trans hR₂.le hR.le) hsub
  rw [hrew]
  have h1 := (tendsto_relayDecodeSuccessProb_atTop (α := 2) hNR hτ₂ hR₁ hsub).mul_const
    (1 - rnrfFarOutageAlphaTwoHighSNR N_T (betaParam τ₂ ρ_r) R₂ R₃)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

end Papers.arxiv_1708_03919
