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

public import Papers.arxiv_1708_03919.RandomSelectionFar
public import Papers.arxiv_1708_03919.PPPAndQuadrature
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cooperative NOMA with NNNF Selection: Far-User Outage (Section IV-B)

Formalizes Section IV-B of `arXiv:1708.03919v1` (Proposition 4, Corollary 4, Eqs. (31)–(38))
under standard Lean axioms, building on `RandomSelectionFar` and `PPPAndQuadrature`.

## Main declarations

* `nnnfB4`, `nnnfB5`, `nnnfB4_eq_nnnfB5_mul`, `nnnfPsiIntegral`, `nnnfPsiChebyshev`,
  `nnnfFarSecondHopIntegral`, `nnnfFarSecondHopIntegral_eq_sum`: NNNF far-user scaling constants,
  radial moment integrals $\Psi_k$, Gauss-Chebyshev approximations, and second-hop outage integral
  (Eqs. (34)–(37)).
* `nnnfFarOutageIntegral`, `nnnfFarOutageTZF`, `nnnfFarOutageChebyshev`,
  `nnnfFarOutageIntegral_eq_twoHop`, `nnnfFarOutageChebyshev_eq_subst_psi`: exact two-hop NNNF
  far-user outage probability and Gauss-Chebyshev quadrature formula (Proposition 4, Eqs.
  (31)–(37)).
* `nnnfFarSecondHop_prob_eq`, `nnnfFarSecondHop_exactDist_sandwich`, `nnnfFarOutageTZF_prob_eq`:
  canonical probability-space derivations under coupled MRC receive combining and matrix TZF
  transmit beamforming, including the quantitative far-field exact-distance sandwich bound.
* `tendsto_nnnfPsiChebyshev_atTop`, `tendsto_nnnfFarOutageChebyshev_atTop`,
  `tendsto_nnnfFarOutageChebyshev_atTop_tzf`: convergence of Gauss-Chebyshev quadrature as
  $M \to \infty$.
* `nnnfDelta`, `nnnfFarAuxH`, `nnnfFarOutageAlphaTwoHighSNR`, `nnnfPsiIntegral_alpha_two_eq_auxH`,
  `nnnfFarSecondHopIntegral_alpha_two_eq`, `nnnfFarOutageIntegral_alpha_two_eq`,
  `nnnfFarOutageTZF_alpha_two`, `tendsto_nnnfFarOutageIntegral_alpha_two_atTop`,
  `tendsto_nnnfFarOutageTZF_alpha_two_atTop`: closed-form $\alpha = 2$ finite-sum evaluation and
  high-SNR asymptotic convergence as $\rho_s \to \infty$ (Corollary 4, Eq. (38)).
-/

public section

namespace Papers.arxiv_1708_03919

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Real Topology Interval InnerProductSpace Matrix

/-! ### Section 1: NNNF Far-User Outage Probability (Proposition 4, Eqs. (31)–(37)) -/

/-- Scaling constant $b_4 = \frac{\upsilon_f \pi (R_3 - R_2) e^{\pi \lambda_f R_2^2}}{2 M}$. -/
noncomputable def nnnfB4 (lam_f R₂ R₃ : ℝ) (M : ℕ) : ℝ :=
  upsilonFar lam_f R₂ R₃ * Real.pi * (R₃ - R₂) * Real.exp (Real.pi * lam_f * R₂ ^ 2) / (2 * (M : ℝ))

theorem nnnfB4_def (lam_f R₂ R₃ : ℝ) (M : ℕ) :
    nnnfB4 lam_f R₂ R₃ M =
      upsilonFar lam_f R₂ R₃ * Real.pi * (R₃ - R₂) *
        Real.exp (Real.pi * lam_f * R₂ ^ 2) / (2 * (M : ℝ)) := by rfl

/-- Scaling constant $b_5 = \upsilon_f e^{\pi \lambda_f R_2^2}$. -/
noncomputable def nnnfB5 (lam_f R₂ R₃ : ℝ) : ℝ :=
  upsilonFar lam_f R₂ R₃ * Real.exp (Real.pi * lam_f * R₂ ^ 2)

theorem nnnfB5_def (lam_f R₂ R₃ : ℝ) :
    nnnfB5 lam_f R₂ R₃ = upsilonFar lam_f R₂ R₃ * Real.exp (Real.pi * lam_f * R₂ ^ 2) := by rfl

/-- Exact algebraic factorization linking `nnnfB4` and `nnnfB5`. -/
theorem nnnfB4_eq_nnnfB5_mul (lam_f R₂ R₃ : ℝ) (M : ℕ) :
    nnnfB4 lam_f R₂ R₃ M = nnnfB5 lam_f R₂ R₃ * (Real.pi * (R₃ - R₂) / (2 * (M : ℝ))) := by
  unfold nnnfB4 nnnfB5; ring

/-- Radial moment integral $\Psi_k = \int_{R_2}^{R_3} r^{\alpha k + 1} e^{-(\beta r^\alpha +
\pi \lambda_f r^2)}\, dr$ (Eq. (36)). -/
noncomputable def nnnfPsiIntegral (β lam_f α R₂ R₃ : ℝ) (k : ℕ) : ℝ :=
  ∫ r in R₂..R₃, r ^ (α * (k : ℝ) + 1) * Real.exp (-(β * r ^ α + Real.pi * lam_f * r ^ 2))

theorem nnnfPsiIntegral_def (β lam_f α R₂ R₃ : ℝ) (k : ℕ) :
    nnnfPsiIntegral β lam_f α R₂ R₃ k =
      ∫ r in R₂..R₃, r ^ (α * (k : ℝ) + 1) *
        Real.exp (-(β * r ^ α + Real.pi * lam_f * r ^ 2)) := by rfl

/-- $M$-point Gauss-Chebyshev quadrature formula for $\Psi_k$ (Eq. (37)). -/
noncomputable def nnnfPsiChebyshev (β lam_f α R₂ R₃ : ℝ) (k M : ℕ) : ℝ :=
  (Real.pi * (R₃ - R₂) / (2 * (M : ℝ))) * ∑ m ∈ Finset.Icc 1 M,
    Real.sqrt (1 - chebyshevNode M m ^ 2) * (farChebyshevRadius R₂ R₃ M m) ^ (α * (k : ℝ) + 1) *
      Real.exp (-(β * (farChebyshevRadius R₂ R₃ M m) ^ α +
        Real.pi * lam_f * (farChebyshevRadius R₂ R₃ M m) ^ 2))

theorem nnnfPsiChebyshev_def (β lam_f α R₂ R₃ : ℝ) (k M : ℕ) :
    nnnfPsiChebyshev β lam_f α R₂ R₃ k M =
      (Real.pi * (R₃ - R₂) / (2 * (M : ℝ))) * ∑ m ∈ Finset.Icc 1 M,
        Real.sqrt (1 - chebyshevNode M m ^ 2) *
          (farChebyshevRadius R₂ R₃ M m) ^ (α * (k : ℝ) + 1) *
          Real.exp (-(β * (farChebyshevRadius R₂ R₃ M m) ^ α +
            Real.pi * lam_f * (farChebyshevRadius R₂ R₃ M m) ^ 2)) := by rfl

/-- Second-hop outage integral for the nearest far user $U_{2,f^*}$ (Eq. (34)). -/
noncomputable def nnnfFarSecondHopIntegral (N_T : ℕ) (β lam_f α R₂ R₃ : ℝ) : ℝ :=
  ∫ r in R₂..R₃, (1 - Real.exp (-β * r ^ α) *
    ∑ k ∈ Finset.range (N_T - 1), (β ^ k / (k.factorial : ℝ)) * r ^ (α * (k : ℝ))) *
    nearestFarRadialPDF lam_f R₂ R₃ r

theorem nnnfFarSecondHopIntegral_def (N_T : ℕ) (β lam_f α R₂ R₃ : ℝ) :
    nnnfFarSecondHopIntegral N_T β lam_f α R₂ R₃ =
      ∫ r in R₂..R₃, (1 - Real.exp (-β * r ^ α) *
        ∑ k ∈ Finset.range (N_T - 1), (β ^ k / (k.factorial : ℝ)) * r ^ (α * (k : ℝ))) *
        nearestFarRadialPDF lam_f R₂ R₃ r := by rfl

private lemma continuousOn_nnnfPsiIntegrand {R₂ R₃ : ℝ} (hR₂ : 0 < R₂) (hR : R₂ ≤ R₃)
    (β lam_f α : ℝ) (k : ℕ) : ContinuousOn
      (fun r : ℝ ↦ r ^ (α * (k : ℝ) + 1) * Real.exp (-(β * r ^ α + Real.pi * lam_f * r ^ 2)))
      (uIcc R₂ R₃) := by
  rw [uIcc_of_le hR]; intro r hr; have hr_ne : r ≠ 0 := ne_of_gt (lt_of_lt_of_le hR₂ hr.1)
  exact ((ContinuousAt.rpow_const (f := id) (p :=
    α * (k : ℝ) + 1) continuousAt_id (Or.inl hr_ne)).mul
    (Real.continuous_exp.continuousAt.comp
      (((ContinuousAt.rpow_const (f := id) (p := α) continuousAt_id (Or.inl hr_ne)).const_mul β).add
        ((continuous_pow 2).continuousAt.const_mul (Real.pi * lam_f))).neg)).continuousWithinAt

/-- Expanding `nnnfFarSecondHopIntegral` in terms of `nnnfPsiIntegral` (Eq. (36)). -/
theorem nnnfFarSecondHopIntegral_eq_sum {N_T : ℕ} {β lam_f α R₂ R₃ : ℝ}
    (hlam : 0 < lam_f) (hR₂ : 0 < R₂) (hR : R₂ < R₃) :
    nnnfFarSecondHopIntegral N_T β lam_f α R₂ R₃ =
      1 - upsilonFar lam_f R₂ R₃ * Real.exp (Real.pi * lam_f * R₂ ^ 2) *
        ∑ k ∈ Finset.range (N_T - 1),
          (β ^ k / (k.factorial : ℝ)) * nnnfPsiIntegral β lam_f α R₂ R₃ k := by
  unfold nnnfFarSecondHopIntegral
  let psiFun : ℕ → ℝ → ℝ := fun k r ↦ (β ^ k / (k.factorial : ℝ)) *
      (r ^ (α * (k : ℝ) + 1) * Real.exp (-(β * r ^ α + Real.pi * lam_f * r ^ 2)))
  have hcongr : (∫ r in R₂..R₃, (1 - Real.exp (-β * r ^ α) *
          ∑ k ∈ Finset.range (N_T - 1), (β ^ k / (k.factorial : ℝ)) * r ^ (α * (k : ℝ))) *
        nearestFarRadialPDF lam_f R₂ R₃ r) = (∫ r in R₂..R₃,
        nearestFarRadialPDF lam_f R₂ R₃ r -
          upsilonFar lam_f R₂ R₃ * Real.exp (Real.pi * lam_f * R₂ ^ 2) *
            ∑ k ∈ Finset.range (N_T - 1), psiFun k r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (le_of_lt hR)] at hr; have hr_pos : 0 < r := lt_of_lt_of_le hR₂ hr.1
    rw [nearestFarRadialPDF_def, sub_mul, one_mul]; congr 1
    have hexp : Real.exp (-β * r ^ α) * Real.exp (-Real.pi * lam_f * (r ^ 2 - R₂ ^ 2)) =
        Real.exp (Real.pi * lam_f * R₂ ^ 2) *
          Real.exp (-(β * r ^ α + Real.pi * lam_f * r ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc
      (Real.exp (-β * r ^ α) *
          ∑ k ∈ Finset.range (N_T - 1), (β ^ k / (k.factorial : ℝ)) * r ^ (α * (k : ℝ))) *
          (upsilonFar lam_f R₂ R₃ * r * Real.exp (-Real.pi * lam_f * (r ^ 2 - R₂ ^ 2))) =
        (Real.exp (-β * r ^ α) * Real.exp (-Real.pi * lam_f * (r ^ 2 - R₂ ^ 2))) *
          (upsilonFar lam_f R₂ R₃ * (r * ∑ k ∈ Finset.range (N_T - 1),
              (β ^ k / (k.factorial : ℝ)) * r ^ (α * (k : ℝ)))) := by ring
      _ = upsilonFar lam_f R₂ R₃ * Real.exp (Real.pi * lam_f * R₂ ^ 2) *
            (Real.exp (-(β * r ^ α + Real.pi * lam_f * r ^ 2)) * (r * ∑ k ∈ Finset.range (N_T - 1),
                (β ^ k / (k.factorial : ℝ)) * r ^ (α * (k : ℝ)))) := by rw [hexp]; ring
      _ = upsilonFar lam_f R₂ R₃ * Real.exp (Real.pi * lam_f * R₂ ^ 2) *
            ∑ k ∈ Finset.range (N_T - 1), psiFun k r := by
        congr 1; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [psiFun]; rw [Real.rpow_add hr_pos, Real.rpow_one]; ring
  have hint_pdf : IntervalIntegrable (nearestFarRadialPDF lam_f R₂ R₃) volume R₂ R₃ :=
    (by rw [funext (nearestFarRadialPDF_def lam_f R₂ R₃)]; fun_prop :
      Continuous (nearestFarRadialPDF lam_f R₂ R₃)).intervalIntegrable R₂ R₃
  have hint_psi : ∀ k ∈ Finset.range (N_T - 1), IntervalIntegrable (psiFun k) volume R₂ R₃ :=
    fun k _ ↦ ((continuousOn_nnnfPsiIntegrand hR₂ (le_of_lt hR) β lam_f α k).const_mul
      _).intervalIntegrable
  have hsum_pair : ∀ s : Finset ℕ, (∀ k ∈ s, IntervalIntegrable (psiFun k) volume R₂ R₃) →
      IntervalIntegrable (fun r ↦ ∑ k ∈ s, psiFun k r) volume R₂ R₃ ∧
      (∫ r in R₂..R₃, ∑ k ∈ s, psiFun k r) = ∑ k ∈ s, ∫ r in R₂..R₃, psiFun k r := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => intro _; exact ⟨by simp, by simp⟩
    | @insert j s hj ih =>
      intro hs; obtain ⟨hint_s, heq_s⟩ := ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
      have hj_int := hs j (Finset.mem_insert_self j s)
      have hfun : (fun r ↦ ∑ k ∈ insert j s, psiFun k r) =
          fun r ↦ psiFun j r + ∑ k ∈ s, psiFun k r := by
        ext r; rw [Finset.sum_insert hj]
      exact ⟨by rw [hfun]; exact hj_int.add hint_s,
        by rw [hfun, intervalIntegral.integral_add hj_int hint_s, heq_s, Finset.sum_insert hj]⟩
  obtain ⟨hsum_int, hsum_eq⟩ := hsum_pair (Finset.range (N_T - 1)) hint_psi
  rw [hcongr, intervalIntegral.integral_sub hint_pdf (hsum_int.const_mul _),
    integral_nearestFarRadialPDF hlam (le_of_lt hR₂) hR, intervalIntegral.integral_const_mul,
    hsum_eq]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

/-- Exact NNNF far-user outage integral in the feasible regime $\tau_2 < a_2 / a_1$ (Eq. (36)). -/
noncomputable def nnnfFarOutageIntegral
    (N_R N_T : ℕ) (ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α : ℝ) : ℝ :=
  1 - (nnnfB5 lam_f R₂ R₃ / Real.Gamma (N_R : ℝ)) *
    Real.upperIncompleteGamma (N_R : ℝ) (τ₂ * R₁ ^ α / (ρ_s * (a₂ - τ₂ * a₁))) *
    ∑ k ∈ Finset.range (N_T - 1),
      ((betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ)) *
        nnnfPsiIntegral (betaParam τ₂ ρ_r) lam_f α R₂ R₃ k

theorem nnnfFarOutageIntegral_def (N_R N_T : ℕ) (ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α : ℝ) :
    nnnfFarOutageIntegral N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α =
      1 - (nnnfB5 lam_f R₂ R₃ / Real.Gamma (N_R : ℝ)) *
        Real.upperIncompleteGamma (N_R : ℝ) (τ₂ * R₁ ^ α / (ρ_s * (a₂ - τ₂ * a₁))) *
        ∑ k ∈ Finset.range (N_T - 1),
          ((betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ)) *
            nnnfPsiIntegral (betaParam τ₂ ρ_r) lam_f α R₂ R₃ k := by rfl

/-- Full piecewise NNNF far-user outage probability $P_{\mathrm{out}, 2}^{\mathrm{TZF}, f^*}$. -/
noncomputable def nnnfFarOutageTZF
    (N_R N_T : ℕ) (ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α : ℝ) : ℝ :=
  if τ₂ < a₂ / a₁ then nnnfFarOutageIntegral N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α
  else 1

theorem nnnfFarOutageTZF_def (N_R N_T : ℕ) (ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α : ℝ) :
    nnnfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α =
      if τ₂ < a₂ / a₁ then nnnfFarOutageIntegral N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α
      else 1 := by rfl

/-- In $\tau_2 < a_2 / a_1$, `nnnfFarOutageTZF` equals `nnnfFarOutageIntegral`. -/
theorem nnnfFarOutageTZF_of_lt {N_R N_T : ℕ} {ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α : ℝ}
    (h : τ₂ < a₂ / a₁) :
    nnnfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α =
      nnnfFarOutageIntegral N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α := by
  rw [nnnfFarOutageTZF_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- In $a_2 / a_1 \le \tau_2$, `nnnfFarOutageTZF` equals $1$. -/
theorem nnnfFarOutageTZF_of_ge {N_R N_T : ℕ} {ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α : ℝ}
    (h : a₂ / a₁ ≤ τ₂) :
    nnnfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α = 1 := by
  rw [nnnfFarOutageTZF_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)]

/-- $M$-point Gauss-Chebyshev quadrature formula for the NNNF far-user outage probability. -/
noncomputable def nnnfFarOutageChebyshev
    (N_R N_T : ℕ) (ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α : ℝ) (M : ℕ) : ℝ :=
  1 - (nnnfB4 lam_f R₂ R₃ M / Real.Gamma (N_R : ℝ)) *
    Real.upperIncompleteGamma (N_R : ℝ) (τ₂ * R₁ ^ α / (ρ_s * (a₂ - τ₂ * a₁))) *
    ∑ k ∈ Finset.range (N_T - 1), ((betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ)) *
      ∑ m ∈ Finset.Icc 1 M, Real.sqrt (1 - chebyshevNode M m ^ 2) *
        (farChebyshevRadius R₂ R₃ M m) ^ (α * (k : ℝ) + 1) *
        Real.exp (-((betaParam τ₂ ρ_r) * (farChebyshevRadius R₂ R₃ M m) ^ α +
          Real.pi * lam_f * (farChebyshevRadius R₂ R₃ M m) ^ 2))

theorem nnnfFarOutageChebyshev_def (N_R N_T : ℕ) (ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α : ℝ) (M : ℕ) :
    nnnfFarOutageChebyshev N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α M =
      1 - (nnnfB4 lam_f R₂ R₃ M / Real.Gamma (N_R : ℝ)) *
        Real.upperIncompleteGamma (N_R : ℝ) (τ₂ * R₁ ^ α / (ρ_s * (a₂ - τ₂ * a₁))) *
        ∑ k ∈ Finset.range (N_T - 1), ((betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ)) *
          ∑ m ∈ Finset.Icc 1 M, Real.sqrt (1 - chebyshevNode M m ^ 2) *
            (farChebyshevRadius R₂ R₃ M m) ^ (α * (k : ℝ) + 1) *
            Real.exp (-((betaParam τ₂ ρ_r) * (farChebyshevRadius R₂ R₃ M m) ^ α +
              Real.pi * lam_f * (farChebyshevRadius R₂ R₃ M m) ^ 2)) := by rfl

/-- Two-hop decode-and-forward decomposition of `nnnfFarOutageIntegral` (Eqs. (32)–(36)). -/
theorem nnnfFarOutageIntegral_eq_twoHop {N_R N_T : ℕ} {ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α : ℝ}
    (hlam : 0 < lam_f) (hR₂ : 0 < R₂) (hR : R₂ < R₃) :
    twoHopOutageFromFailure (1 - relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ α)
        (nnnfFarSecondHopIntegral N_T (betaParam τ₂ ρ_r) lam_f α R₂ R₃) =
      nnnfFarOutageIntegral N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α := by
  rw [twoHopOutageFromFailure_def, nnnfFarSecondHopIntegral_eq_sum hlam hR₂ hR]
  unfold nnnfFarOutageIntegral nnnfB5; rw [relayDecodeSuccessProb_def]; ring

/-- Substituting `nnnfPsiChebyshev` into the two-hop outage yields `nnnfFarOutageChebyshev`. -/
theorem nnnfFarOutageChebyshev_eq_subst_psi
    (N_R N_T : ℕ) (ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α : ℝ) (M : ℕ) :
    twoHopOutageFromFailure (1 - relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ α)
        (1 - nnnfB5 lam_f R₂ R₃ * ∑ k ∈ Finset.range (N_T - 1),
          ((betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ)) *
            nnnfPsiChebyshev (betaParam τ₂ ρ_r) lam_f α R₂ R₃ k M) =
      nnnfFarOutageChebyshev N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α M := by
  unfold nnnfFarOutageChebyshev nnnfPsiChebyshev nnnfB4 nnnfB5
  rw [twoHopOutageFromFailure_def, relayDecodeSuccessProb_def]
  simp_rw [← mul_left_comm (Real.pi * (R₃ - R₂) / (2 * (M : ℝ))), ← Finset.mul_sum]; ring

/-! ### Section 2: Canonical Probability-Space Laws and Far-Field Sandwich Bound -/

private lemma measurable_tzfFarGain_nnnf {N_R N_T : ℕ}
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

private lemma farUserSNR_lt_iff_nnnf {ρ_r r α y τ₂ : ℝ} (hρr : 0 < ρ_r) (hr : 0 < r) :
    farUserSNR ρ_r r α y < τ₂ ↔ y < betaParam τ₂ ρ_r * r ^ α := by
  rw [farUserSNR_def, betaParam_def]
  have hr_neg : 0 < r ^ (-α) := Real.rpow_pos_of_pos hr (-α)
  have hr_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hmul_inv : (ρ_r * r ^ (-α)) * (ρ_r⁻¹ * r ^ α) = 1 := by
    calc (ρ_r * r ^ (-α)) * (ρ_r⁻¹ * r ^ α) = (ρ_r * ρ_r⁻¹) * (r ^ (-α) * r ^ α) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hρr.ne', ← Real.rpow_add hr, neg_add_cancel,
          Real.rpow_zero, mul_one]
  constructor <;> intro h
  · have h1 := mul_lt_mul_of_pos_right h (mul_pos (inv_pos.mpr hρr) hr_pos)
    rw [show (ρ_r * r ^ (-α) * y) * (ρ_r⁻¹ * r ^ α) =
        y * ((ρ_r * r ^ (-α)) * (ρ_r⁻¹ * r ^ α)) by ring, hmul_inv, mul_one,
      show τ₂ * (ρ_r⁻¹ * r ^ α) = τ₂ / ρ_r * r ^ α by ring] at h1; exact h1
  · have h1 := mul_lt_mul_of_pos_right h (mul_pos hρr hr_neg)
    rw [show (τ₂ / ρ_r * r ^ α) * (ρ_r * r ^ (-α)) =
        τ₂ * ((ρ_r * r ^ (-α)) * (ρ_r⁻¹ * r ^ α)) by ring, hmul_inv, mul_one,
      show y * (ρ_r * r ^ (-α)) = ρ_r * r ^ (-α) * y by ring] at h1; exact h1

private lemma farUserSNR_antitone_dist_nnnf {ρ_r d₁ d₂ α y : ℝ} (hρr : 0 ≤ ρ_r) (hα : 0 ≤ α)
    (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) (hy : 0 ≤ y) :
    farUserSNR ρ_r d₂ α y ≤ farUserSNR ρ_r d₁ α y := by
  rw [farUserSNR_def, farUserSNR_def]
  have hrpow : d₂ ^ (-α) ≤ d₁ ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hd₁ hd (neg_nonpos.mpr hα)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hρr) hy

private lemma prod_nearestFarRadial_gamma_farUserSNR_shift {N_T : ℕ} (hNT : 1 < N_T)
    {lam_f ρ_r τ₂ R₂ R₃ : ℝ} (α c : ℝ) (hlam : 0 < lam_f) (hρr : 0 < ρ_r) (hτ₂ : 0 < τ₂)
    (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃) (hc : 0 < R₂ + c) :
    ((nearestFarRadialMeasure lam_f R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1)).real
        {p : ℝ × ℝ | farUserSNR ρ_r (p.1 + c) α p.2 < τ₂} =
      ∫ r in R₂..R₃, (1 - Real.exp (-(betaParam τ₂ ρ_r) * (r + c) ^ α) *
          ∑ k ∈ Finset.range (N_T - 1),
            (betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ) * (r + c) ^ (α * (k : ℝ))) *
        nearestFarRadialPDF lam_f R₂ R₃ r := by
  let E : Set (ℝ × ℝ) := {p | farUserSNR ρ_r (p.1 + c) α p.2 < τ₂}
  have hE_meas : MeasurableSet E := by
    have hmeas_snr : Measurable (fun p : ℝ × ℝ ↦ farUserSNR ρ_r (p.1 + c) α p.2) := by
      simp_rw [farUserSNR_def]
      exact (measurable_const.mul
        ((measurable_fst.add measurable_const).pow_const (-α))).mul measurable_snd
    exact measurableSet_lt hmeas_snr measurable_const
  have hprob_rad : IsProbabilityMeasure (nearestFarRadialMeasure lam_f R₂ R₃) :=
    isProbabilityMeasure_nearestFarRadialMeasure hlam hR₂ hR
  have hprob_gam : IsProbabilityMeasure (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hNT)) zero_lt_one
  rw [Measure.real, Measure.prod_apply hE_meas,
    ← integral_toReal (measurable_measure_prodMk_left hE_meas).aemeasurable
      (ae_of_all _ fun _ ↦
        measure_lt_top (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1) (Prod.mk _ ⁻¹' E))]
  let ker : ℝ → ℝ := fun r ↦ 1 - Real.exp (-(betaParam τ₂ ρ_r) * (r + c) ^ α) *
    ∑ k ∈ Finset.range (N_T - 1),
      (betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ) * (r + c) ^ (α * (k : ℝ))
  have hae : (fun r : ℝ ↦
        ((gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1) (Prod.mk r ⁻¹' E)).toReal) =ᵐ[
          nearestFarRadialMeasure lam_f R₂ R₃] ker := by
    filter_upwards [ae_mem_Ioo_nearestFarRadialMeasure lam_f R₂ R₃] with r hr_mem
    have hr_pos : 0 < r + c := by linarith [hr_mem.1]
    change (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1).real (Prod.mk r ⁻¹' E) = ker r
    rw [show Prod.mk r ⁻¹' E = Set.Iio (betaParam τ₂ ρ_r * (r + c) ^ α) from
        Set.ext fun _ ↦ farUserSNR_lt_iff_nnnf hρr hr_pos,
      betaParam_def, measureReal_Iio_gammaMeasure_nat_sum (Nat.sub_pos_of_lt hNT)
        (mul_nonneg (div_pos hτ₂ hρr).le (Real.rpow_nonneg hr_pos.le α))]
    dsimp [ker]; rw [betaParam_def]; congr 1
    rw [show Real.exp (-(τ₂ / ρ_r * (r + c) ^ α)) = Real.exp (-(τ₂ / ρ_r) * (r + c) ^ α) by
      congr 1; ring]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← Real.rpow_natCast ((r + c) ^ α), ← Real.rpow_mul hr_pos.le]; ring
  rw [integral_congr_ae hae, integral_nearestFarRadialMeasure_eq hlam hR₂ hR]
  exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [ker]; ring

/-- Second-hop NNNF far-user outage probability on a canonical probability space
(Eqs. (34)–(36)). -/
theorem nnnfFarSecondHop_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_R N_T : ℕ} (hNT : 1 < N_T)
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (h_R : EuclideanSpace ℂ (Fin N_R))
    (hv : effectiveSIChannel H_RR h_R ≠ 0) {lam_f ρ_r τ₂ R₂ R₃ α : ℝ}
    (hlam : 0 < lam_f) (hρr : 0 < ρ_r) (hτ₂ : 0 < τ₂) (hR₂ : 0 < R₂) (hR : R₂ < R₃)
    {r_rv : Ω → ℝ} {f₂ : Ω → Fin N_T → ℂ}
    (hr : HasLaw r_rv (nearestFarRadialMeasure lam_f R₂ R₃) P)
    (hf₂ : HasLaw f₂
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) P)
    (hindep : IndepFun r_rv f₂ P) :
    P.real {ω | farUserSNR ρ_r (r_rv ω) α
        (‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR h_R (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2) <
        τ₂} =
      nnnfFarSecondHopIntegral N_T (betaParam τ₂ ρ_r) lam_f α R₂ R₃ := by
  let g : (Fin N_T → ℂ) → ℝ := fun z ↦
    ‖z ⬝ᵥ (tzfBeamformerOfMatrix H_RR h_R (WithLp.toLp 2 z)).ofLp‖ ^ 2
  have hg_meas : Measurable g := measurable_tzfFarGain_nnnf H_RR h_R
  have hY₃ : HasLaw (g ∘ f₂) (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1) P :=
    hasLaw_tzf_far_gain_properComplexGaussian hNT H_RR h_R hv hf₂
  have hjoint : P.map (fun ω ↦ (r_rv ω, (g ∘ f₂) ω)) =
      (nearestFarRadialMeasure lam_f R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hr.aemeasurable hY₃.aemeasurable).mp
      (hindep.comp measurable_id hg_meas), hr.map_eq, hY₃.map_eq]
  let E : Set (ℝ × ℝ) := {p | farUserSNR ρ_r (p.1 + 0) α p.2 < τ₂}
  have hE_meas : MeasurableSet E := by
    have hmeas_snr : Measurable (fun p : ℝ × ℝ ↦ farUserSNR ρ_r (p.1 + 0) α p.2) := by
      simp_rw [farUserSNR_def, add_zero]
      exact (measurable_const.mul (measurable_fst.pow_const (-α))).mul measurable_snd
    exact measurableSet_lt hmeas_snr measurable_const
  rw [show {ω | farUserSNR ρ_r (r_rv ω) α (g (f₂ ω)) < τ₂} =
      (fun ω ↦ (r_rv ω, (g ∘ f₂) ω)) ⁻¹' E by ext ω; simp [E, g],
    Measure.real,
    ← Measure.map_apply_of_aemeasurable (hr.aemeasurable.prodMk hY₃.aemeasurable) hE_meas,
    hjoint, ← Measure.real]
  have hshift := prod_nearestFarRadial_gamma_farUserSNR_shift hNT α 0 hlam hρr hτ₂ hR₂.le hR
    (by linarith : 0 < R₂ + 0)
  rw [show E = {p : ℝ × ℝ | farUserSNR ρ_r (p.1 + 0) α p.2 < τ₂} from rfl, hshift,
    nnnfFarSecondHopIntegral_def]
  simp only [add_zero]

/-- Quantitative far-field sandwich bound for the nearest far user justifying the approximation
$\ell(\mathbb{R}, U_{2,f^*}) \approx r_{f^*}$ when $R_2 \gg R_1$: for any relay position
$r_{\mathrm{pt}}$ on the circle of radius $R_1$ with $0 \le R_1 < R_2 < R_3$ and coupled matrix
TZF beamforming driven by $\mathbf{h}_R \sim \mathcal{CN}(0, I_{N_R})$ and
$\mathbf{f}_2 \sim \mathcal{CN}(0, I_{N_T})$, the exact-distance second-hop outage probability is
sandwiched between the radial integrals evaluated at shifted distances $r - R_1$ and $r + R_1$. -/
theorem nnnfFarSecondHop_exactDist_sandwich {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_R N_T : ℕ} (hNT : 1 < N_T)
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (hH : H_RR ≠ 0)
    {lam_f ρ_r τ₂ R₁ R₂ R₃ α : ℝ}
    (r_pt : EuclideanSpace ℝ (Fin 2)) (hr_pt : ‖r_pt‖ = R₁)
    (hlam : 0 < lam_f) (hρr : 0 < ρ_r) (hτ₂ : 0 < τ₂) (hα : 0 < α)
    (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ < R₂) (hR : R₂ < R₃)
    {h_R : Ω → Fin N_R → ℂ} {r_rv θ_rv : Ω → ℝ} {f₂ : Ω → Fin N_T → ℂ}
    (hh : HasLaw h_R
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)) P)
    (hr : HasLaw r_rv (nearestFarRadialMeasure lam_f R₂ R₃) P)
    (hθ_meas : AEMeasurable θ_rv P)
    (hf₂ : HasLaw f₂
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) P)
    (hind_h : IndepFun h_R (fun ω ↦ ((r_rv ω, θ_rv ω), f₂ ω)) P)
    (hind_f : IndepFun (fun ω ↦ (r_rv ω, θ_rv ω)) f₂ P) :
    ∫ r in R₂..R₃, (1 - Real.exp (-(betaParam τ₂ ρ_r) * (r - R₁) ^ α) *
          ∑ k ∈ Finset.range (N_T - 1),
            (betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ) * (r - R₁) ^ (α * (k : ℝ))) *
        nearestFarRadialPDF lam_f R₂ R₃ r ≤
      P.real {ω | farUserSNR ρ_r (dist r_pt (polarPoint (r_rv ω) (θ_rv ω))) α
          (‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
            (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2) < τ₂} ∧
    P.real {ω | farUserSNR ρ_r (dist r_pt (polarPoint (r_rv ω) (θ_rv ω))) α
          (‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
            (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2) < τ₂} ≤
      ∫ r in R₂..R₃, (1 - Real.exp (-(betaParam τ₂ ρ_r) * (r + R₁) ^ α) *
          ∑ k ∈ Finset.range (N_T - 1),
            (betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ) * (r + R₁) ^ (α * (k : ℝ))) *
        nearestFarRadialPDF lam_f R₂ R₃ r := by
  have hR₂ : 0 ≤ R₂ := by linarith
  let gain : Ω → ℝ := fun ω ↦
    ‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
      (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2
  let X : Ω → ℝ × ℝ := fun ω ↦ (r_rv ω, θ_rv ω)
  have hX_aem : AEMeasurable X P := hr.aemeasurable.prodMk hθ_meas
  let μX : Measure (ℝ × ℝ) := P.map X
  have hprob_X : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX_aem MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hprob_h := isProbabilityMeasure_properComplexGaussianMeasure
    (0 : Fin N_R → ℂ) (1 : Matrix (Fin N_R) (Fin N_R) ℂ)
  have hprob_gam :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hNT)) zero_lt_one
  have hX : HasLaw X μX P := ⟨hX_aem, rfl⟩
  have htriple := hasLaw_coupled_tzf_far_gain hNT H_RR hH hX hh hf₂ hind_h hind_f
  have hproj_law : HasLaw (fun ω ↦ (r_rv ω, gain ω))
      ((nearestFarRadialMeasure lam_f R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1)) P := by
    have hmap_fst : μX.map Prod.fst = nearestFarRadialMeasure lam_f R₂ R₃ := by
      dsimp [μX]
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hX_aem]
      exact hr.map_eq
    let proj : (Fin N_R → ℂ) × ((ℝ × ℝ) × ℝ) → ℝ × ℝ := fun q ↦ (q.2.1.1, q.2.2)
    have hproj_meas : Measurable proj :=
      (measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)
    have hproj_map : HasLaw proj
        ((nearestFarRadialMeasure lam_f R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1))
        ((properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)).prod
          (μX.prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1))) := by
      refine ⟨hproj_meas.aemeasurable, ?_⟩
      have hcomp : proj = Prod.map Prod.fst id ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map (measurable_fst.prodMap measurable_id) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul,
        ← Measure.map_prod_map μX (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1) measurable_fst
          measurable_id,
        hmap_fst, Measure.map_id]
    exact hproj_map.comp htriple
  have hae_r : ∀ᵐ ω ∂P, R₂ < r_rv ω ∧ r_rv ω < R₃ := by
    have hmap_ae : ∀ᵐ r ∂(P.map r_rv), R₂ < r ∧ r < R₃ := by
      rw [hr.map_eq]; exact ae_mem_Ioo_nearestFarRadialMeasure lam_f R₂ R₃
    exact (ae_map_iff hr.aemeasurable measurableSet_Ioo).mp hmap_ae
  let E_lo : Set Ω := {ω | farUserSNR ρ_r (r_rv ω + (-R₁)) α (gain ω) < τ₂}
  let E_mid : Set Ω := {ω | farUserSNR ρ_r (dist r_pt (polarPoint (r_rv ω) (θ_rv ω))) α
    (gain ω) < τ₂}
  let E_hi : Set Ω := {ω | farUserSNR ρ_r (r_rv ω + R₁) α (gain ω) < τ₂}
  have hlo_sub : E_lo ≤ᵐ[P] E_mid := by
    filter_upwards [hae_r] with ω hrω hlt
    have hr_nonneg : 0 ≤ r_rv ω := by linarith [hrω.1]
    have hsub_pos : 0 < r_rv ω + (-R₁) := by linarith [hrω.1]
    have hdist_ge : r_rv ω + (-R₁) ≤ dist r_pt (polarPoint (r_rv ω) (θ_rv ω)) := by
      have h := norm_sub_norm_le (polarPoint (r_rv ω) (θ_rv ω)) r_pt
      rw [norm_polarPoint hr_nonneg (θ_rv ω), hr_pt, norm_sub_rev, ← dist_eq_norm] at h
      linarith
    exact lt_of_le_of_lt
      (farUserSNR_antitone_dist_nnnf hρr.le hα.le hsub_pos hdist_ge (sq_nonneg _)) hlt
  have hhi_sub : E_mid ≤ᵐ[P] E_hi := by
    filter_upwards [hae_r] with ω hrω hlt
    have hr_nonneg : 0 ≤ r_rv ω := by linarith [hrω.1]
    have hsub_pos : 0 < r_rv ω - R₁ := by linarith [hrω.1]
    have hdist_ge : r_rv ω - R₁ ≤ dist r_pt (polarPoint (r_rv ω) (θ_rv ω)) := by
      have h := norm_sub_norm_le (polarPoint (r_rv ω) (θ_rv ω)) r_pt
      rw [norm_polarPoint hr_nonneg (θ_rv ω), hr_pt, norm_sub_rev, ← dist_eq_norm] at h
      exact h
    have hdist_pos : 0 < dist r_pt (polarPoint (r_rv ω) (θ_rv ω)) :=
      lt_of_lt_of_le hsub_pos hdist_ge
    have hdist_le : dist r_pt (polarPoint (r_rv ω) (θ_rv ω)) ≤ r_rv ω + R₁ := by
      have h := norm_sub_le (polarPoint (r_rv ω) (θ_rv ω)) r_pt
      rw [norm_polarPoint hr_nonneg (θ_rv ω), hr_pt, norm_sub_rev, ← dist_eq_norm] at h
      exact h
    exact lt_of_le_of_lt
      (farUserSNR_antitone_dist_nnnf hρr.le hα.le hdist_pos hdist_le (sq_nonneg _)) hlt
  have hmeas_shift : ∀ c : ℝ, MeasurableSet
      {p : ℝ × ℝ | farUserSNR ρ_r (p.1 + c) α p.2 < τ₂} := fun c ↦ by
    have hmeas_snr : Measurable (fun p : ℝ × ℝ ↦ farUserSNR ρ_r (p.1 + c) α p.2) := by
      simp_rw [farUserSNR_def]
      exact (measurable_const.mul
        ((measurable_fst.add measurable_const).pow_const (-α))).mul measurable_snd
    exact measurableSet_lt hmeas_snr measurable_const
  have hlo_eq : P.real E_lo =
      ∫ r in R₂..R₃, (1 - Real.exp (-(betaParam τ₂ ρ_r) * (r - R₁) ^ α) *
          ∑ k ∈ Finset.range (N_T - 1),
            (betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ) * (r - R₁) ^ (α * (k : ℝ))) *
        nearestFarRadialPDF lam_f R₂ R₃ r := by
    have hmap : P.real E_lo =
        ((nearestFarRadialMeasure lam_f R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1)).real
          {p : ℝ × ℝ | farUserSNR ρ_r (p.1 + (-R₁)) α p.2 < τ₂} := by
      rw [show E_lo = (fun ω ↦ (r_rv ω, gain ω)) ⁻¹'
          {p : ℝ × ℝ | farUserSNR ρ_r (p.1 + (-R₁)) α p.2 < τ₂} from rfl,
        Measure.real, Measure.real,
        ← Measure.map_apply_of_aemeasurable hproj_law.aemeasurable (hmeas_shift (-R₁)),
        hproj_law.map_eq]
    rw [hmap, prod_nearestFarRadial_gamma_farUserSNR_shift hNT α (-R₁) hlam hρr hτ₂ hR₂ hR
      (by linarith)]
    simp_rw [← sub_eq_add_neg]
  have hhi_eq : P.real E_hi =
      ∫ r in R₂..R₃, (1 - Real.exp (-(betaParam τ₂ ρ_r) * (r + R₁) ^ α) *
          ∑ k ∈ Finset.range (N_T - 1),
            (betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ) * (r + R₁) ^ (α * (k : ℝ))) *
        nearestFarRadialPDF lam_f R₂ R₃ r := by
    have hmap : P.real E_hi =
        ((nearestFarRadialMeasure lam_f R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1)).real
          {p : ℝ × ℝ | farUserSNR ρ_r (p.1 + R₁) α p.2 < τ₂} := by
      rw [show E_hi = (fun ω ↦ (r_rv ω, gain ω)) ⁻¹'
          {p : ℝ × ℝ | farUserSNR ρ_r (p.1 + R₁) α p.2 < τ₂} from rfl,
        Measure.real, Measure.real,
        ← Measure.map_apply_of_aemeasurable hproj_law.aemeasurable (hmeas_shift R₁),
        hproj_law.map_eq]
    rw [hmap, prod_nearestFarRadial_gamma_farUserSNR_shift hNT α R₁ hlam hρr hτ₂ hR₂ hR
      (by linarith)]
  refine ⟨?_, ?_⟩
  · rw [← hlo_eq]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hlo_sub)
  · rw [← hhi_eq]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hhi_sub)

/-- End-to-end two-hop NNNF far-user outage probability theorem on a canonical probability space
under coupled MRC receive combining and matrix TZF transmit beamforming with genuine residual
self-interference cancellation (Proposition 4, Eqs. (31)–(36)). -/
theorem nnnfFarOutageTZF_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_R N_T : ℕ} (hNR : 0 < N_R) (hNT : 1 < N_T)
    (H_RR : Matrix (Fin N_R) (Fin N_T) ℂ) (hH : H_RR ≠ 0)
    {ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α : ℝ}
    (hρs : 0 < ρ_s) (hρr : 0 < ρ_r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hτ₂ : 0 < τ₂) (hlam : 0 < lam_f) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR : R₂ < R₃)
    {h_R : Ω → Fin N_R → ℂ} {r_rv : Ω → ℝ} {f₂ : Ω → Fin N_T → ℂ}
    (hh : HasLaw h_R
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)) P)
    (hr : HasLaw r_rv (nearestFarRadialMeasure lam_f R₂ R₃) P)
    (hf₂ : HasLaw f₂
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N_T) (Fin N_T) ℂ)) P)
    (hindep_hop : IndepFun h_R (fun ω ↦ (r_rv ω, f₂ ω)) P)
    (hindep_rf : IndepFun r_rv f₂ P) :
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
            farUserSNR ρ_r (r_rv ω) α
              (‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
                (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2) < τ₂)} =
      nnnfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α := by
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
  have hprob_rad := isProbabilityMeasure_nearestFarRadialMeasure hlam hR₂.le hR
  have hprob_gam :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hNT)) zero_lt_one
  have hprob_h := isProbabilityMeasure_properComplexGaussianMeasure
    (0 : Fin N_R → ℂ) (1 : Matrix (Fin N_R) (Fin N_R) ℂ)
  let μh : Measure (Fin N_R → ℂ) :=
    properComplexGaussianMeasure 0 (1 : Matrix (Fin N_R) (Fin N_R) ℂ)
  let μ₂ : Measure (ℝ × ℝ) :=
    (nearestFarRadialMeasure lam_f R₂ R₃).prod (gammaMeasure ((N_T - 1 : ℕ) : ℝ) 1)
  let T : Ω → (Fin N_R → ℂ) × (ℝ × ℝ) := fun ω ↦
    (h_R ω, (r_rv ω, ‖f₂ ω ⬝ᵥ (tzfBeamformerOfMatrix H_RR (WithLp.toLp 2 (h_R ω))
      (WithLp.toLp 2 (f₂ ω))).ofLp‖ ^ 2))
  have hT : HasLaw T (μh.prod μ₂) P :=
    hasLaw_coupled_tzf_far_gain hNT H_RR hH hr hh hf₂ hindep_hop hindep_rf
  let g₁ : (Fin N_R → ℂ) → ℝ := fun z ↦
    relaySINR ρ_s ρ_r a₁ a₂ R₁ α
      (‖inner ℂ (mrcBeamformer (WithLp.toLp 2 z)) (WithLp.toLp 2 z)‖ ^ 2) 0
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ farUserSNR ρ_r p.1 α p.2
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
    exact (measurable_const.mul (measurable_fst.pow_const (-α))).mul measurable_snd
  let S₁ : Set (Fin N_R → ℂ) := g₁ ⁻¹' Set.Ioi τ₂
  let S₂ : Set (ℝ × ℝ) := g₂ ⁻¹' Set.Iio τ₂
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
          farUserSNR ρ_r (r_rv ω) α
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
  have hS₂_eq : μ₂.real S₂ = nnnfFarSecondHopIntegral N_T (betaParam τ₂ ρ_r) lam_f α R₂ R₃ := by
    have hshift := prod_nearestFarRadial_gamma_farUserSNR_shift hNT α 0 hlam hρr hτ₂ hR₂.le hR
      (by linarith : 0 < R₂ + 0)
    have hset : S₂ = {p : ℝ × ℝ | farUserSNR ρ_r (p.1 + 0) α p.2 < τ₂} := by
      ext p; simp [S₂, g₂]
    rw [hset]
    simpa only [add_zero, nnnfFarSecondHopIntegral_def] using hshift
  rw [hevent, measureReal_union₀ hAB_null hdisj,
    probReal_compl_eq_one_sub₀ hA_null, hAB_prob, hPA, hS₂_eq]
  by_cases hratio : τ₂ < a₂ / a₁
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hratio h, nnnfFarOutageTZF_of_lt hratio]
    have h2h := nnnfFarOutageIntegral_eq_twoHop (N_R := N_R) (N_T := N_T) (ρ_s := ρ_s) (ρ_r := ρ_r)
      (a₁ := a₁) (a₂ := a₂) (τ₂ := τ₂) (R₁ := R₁) (α := α) hlam hR₂ hR
    rw [twoHopOutageFromFailure_def] at h2h; rw [← h2h]; ring
  · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hratio,
      nnnfFarOutageTZF_of_ge (not_lt.mp hratio)]; ring

/-! ### Section 3: Gauss-Chebyshev Quadrature Convergence (Eq. (37)) -/

/-- Convergence of `nnnfPsiChebyshev` to `nnnfPsiIntegral` as $M \to \infty$ (Eq. (37)). -/
theorem tendsto_nnnfPsiChebyshev_atTop {β lam_f α R₂ R₃ : ℝ} (hR₂ : 0 < R₂) (hR : R₂ ≤ R₃)
    (k : ℕ) :
    Tendsto (nnnfPsiChebyshev β lam_f α R₂ R₃ k) atTop
      (𝓝 (nnnfPsiIntegral β lam_f α R₂ R₃ k)) := by
  let h : ℝ → ℝ := fun φ ↦
    (((R₃ - R₂) / 2) * (φ + 1) + R₂) ^ (α * (k : ℝ) + 1) *
      Real.exp (-(β * (((R₃ - R₂) / 2) * (φ + 1) + R₂) ^ α +
        Real.pi * lam_f * (((R₃ - R₂) / 2) * (φ + 1) + R₂) ^ 2))
  have hh_cont : ContinuousOn h (Set.Icc (-1) 1) := by
    intro φ hφ
    have hrad_pos : 0 < ((R₃ - R₂) / 2) * (φ + 1) + R₂ := by nlinarith [hφ.1, hφ.2]
    have hrad_cont : Continuous (fun x : ℝ ↦ ((R₃ - R₂) / 2) * (x + 1) + R₂) := by fun_prop
    exact ((hrad_cont.continuousAt.rpow_const (Or.inl hrad_pos.ne')).mul
      (Real.continuous_exp.continuousAt.comp
        (((hrad_cont.continuousAt.rpow_const (Or.inl hrad_pos.ne')).const_mul β).add
          ((hrad_cont.pow 2).continuousAt.const_mul (Real.pi * lam_f))).neg)).continuousWithinAt
  have hgc := (tendsto_gaussChebyshevQuadrature hh_cont).const_mul ((R₃ - R₂) / 2)
  have hint_eq : ((R₃ - R₂) / 2) * ∫ φ in (-1 : ℝ)..1, h φ =
      nnnfPsiIntegral β lam_f α R₂ R₃ k := by
    unfold nnnfPsiIntegral; rcases eq_or_ne R₃ R₂ with rfl | hR'; · simp
    have hc : (R₃ - R₂) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hR') two_ne_zero
    let g : ℝ → ℝ := fun r ↦
      r ^ (α * (k : ℝ) + 1) * Real.exp (-(β * r ^ α + Real.pi * lam_f * r ^ 2))
    have hcomp := intervalIntegral.integral_comp_mul_add (a := -1) (b := 1) g hc ((R₃ + R₂) / 2)
    rw [show ((R₃ - R₂) / 2) * (-1 : ℝ) + (R₃ + R₂) / 2 = R₂ by ring,
      show ((R₃ - R₂) / 2) * (1 : ℝ) + (R₃ + R₂) / 2 = R₃ by ring, smul_eq_mul] at hcomp
    have hrew : (∫ φ in (-1 : ℝ)..1, h φ) = ∫ φ in (-1 : ℝ)..1,
        g (((R₃ - R₂) / 2) * φ + (R₃ + R₂) / 2) :=
      intervalIntegral.integral_congr fun φ _ ↦ by
        dsimp [h, g]; rw [show ((R₃ - R₂) / 2) * φ + (R₃ + R₂) / 2 =
          ((R₃ - R₂) / 2) * (φ + 1) + R₂ by ring]
    rw [hrew, ← mul_inv_cancel_left₀ hc (∫ r in R₂..R₃, g r), ← hcomp]
  rw [hint_eq] at hgc
  refine hgc.congr fun M ↦ ?_
  unfold nnnfPsiChebyshev; simp_rw [farChebyshevRadius_def]
  rw [← mul_assoc,
    show ((R₃ - R₂) / 2) * (Real.pi / (M : ℝ)) =
      Real.pi * (R₃ - R₂) / (2 * (M : ℝ)) by ring]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp [h]; ring

/-- Convergence of `nnnfFarOutageChebyshev` to `nnnfFarOutageIntegral` as $M \to \infty$. -/
theorem tendsto_nnnfFarOutageChebyshev_atTop {N_R N_T : ℕ} {ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α : ℝ}
    (hR₂ : 0 < R₂) (hR : R₂ ≤ R₃) :
    Tendsto (nnnfFarOutageChebyshev N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α) atTop
      (𝓝 (nnnfFarOutageIntegral N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α)) := by
  have hsum : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (N_T - 1),
        ((betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ)) *
          nnnfPsiChebyshev (betaParam τ₂ ρ_r) lam_f α R₂ R₃ k M) atTop
      (𝓝 (∑ k ∈ Finset.range (N_T - 1),
        ((betaParam τ₂ ρ_r) ^ k / (k.factorial : ℝ)) *
          nnnfPsiIntegral (betaParam τ₂ ρ_r) lam_f α R₂ R₃ k)) := by
    induction Finset.range (N_T - 1) using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact ((tendsto_nnnfPsiChebyshev_atTop hR₂ hR j).const_mul _).add ih
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (hsum.const_mul ((nnnfB5 lam_f R₂ R₃ / Real.Gamma (N_R : ℝ)) *
      Real.upperIncompleteGamma (N_R : ℝ)
        (τ₂ * R₁ ^ α / (ρ_s * (a₂ - τ₂ * a₁)))))).congr fun M ↦ ?_
  rw [← nnnfFarOutageChebyshev_eq_subst_psi, twoHopOutageFromFailure_def,
    relayDecodeSuccessProb_def]; ring

/-- Convergence of `nnnfFarOutageChebyshev` to `nnnfFarOutageTZF` as $M \to \infty$ in the
feasible regime $\tau_2 < a_2 / a_1$. -/
theorem tendsto_nnnfFarOutageChebyshev_atTop_tzf {N_R N_T : ℕ}
    {ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α : ℝ}
    (hratio : τ₂ < a₂ / a₁) (hR₂ : 0 < R₂) (hR : R₂ ≤ R₃) :
    Tendsto (nnnfFarOutageChebyshev N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α) atTop
      (𝓝 (nnnfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ α)) := by
  rw [nnnfFarOutageTZF_of_lt hratio]
  exact tendsto_nnnfFarOutageChebyshev_atTop hR₂ hR

/-! ### Section 4: Closed-Form NNNF Far-User Outage for $\alpha = 2$ and High-SNR Regime -/

/-- Combined quadratic exponent coefficient $\delta = \beta + \pi \lambda_f$ (Corollary 4). -/
noncomputable def nnnfDelta (β lam_f : ℝ) : ℝ := β + Real.pi * lam_f

theorem nnnfDelta_def (β lam_f : ℝ) : nnnfDelta β lam_f = β + Real.pi * lam_f := by rfl

/-- Auxiliary Erlang-polynomial function $H_k(\delta, x)$ (Corollary 4, Eq. (38)). -/
noncomputable def nnnfFarAuxH (δ : ℝ) (k : ℕ) (x : ℝ) : ℝ := Real.exp (-δ * x ^ 2) *
    ∑ j ∈ Finset.range (k + 1), x ^ (2 * j) / ((j.factorial : ℝ) * δ ^ (k + 1 - j))

theorem nnnfFarAuxH_def (δ : ℝ) (k : ℕ) (x : ℝ) :
    nnnfFarAuxH δ k x = Real.exp (-δ * x ^ 2) *
      ∑ j ∈ Finset.range (k + 1), x ^ (2 * j) / ((j.factorial : ℝ) * δ ^ (k + 1 - j)) := by rfl

/-- High-SNR closed-form NNNF far-user outage probability for $\alpha = 2$
(Corollary 4, Eq. (38)). -/
noncomputable def nnnfFarOutageAlphaTwoHighSNR (N_T : ℕ) (β lam_f R₂ R₃ : ℝ) : ℝ :=
  1 - (nnnfB5 lam_f R₂ R₃ / 2) * ∑ k ∈ Finset.range (N_T - 1),
    β ^ k * (nnnfFarAuxH (nnnfDelta β lam_f) k R₂ - nnnfFarAuxH (nnnfDelta β lam_f) k R₃)

theorem nnnfFarOutageAlphaTwoHighSNR_def (N_T : ℕ) (β lam_f R₂ R₃ : ℝ) :
    nnnfFarOutageAlphaTwoHighSNR N_T β lam_f R₂ R₃ =
      1 - (nnnfB5 lam_f R₂ R₃ / 2) * ∑ k ∈ Finset.range (N_T - 1),
        β ^ k * (nnnfFarAuxH (nnnfDelta β lam_f) k R₂ -
          nnnfFarAuxH (nnnfDelta β lam_f) k R₃) := by rfl

private lemma nnnfFarAuxH_eq_upperIncompleteGamma {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (x : ℝ) :
    nnnfFarAuxH δ k x = Real.upperIncompleteGamma (k + 1 : ℕ) (δ * x ^ 2) /
      ((k.factorial : ℝ) * δ ^ (k + 1)) := by
  rw [Real.upperIncompleteGamma_nat_add_one k (mul_nonneg hδ.le (sq_nonneg x))]; unfold nnnfFarAuxH
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff (mul_ne_zero hfac (pow_ne_zero (k + 1) hδ.ne'))]
  have hsum : (∑ j ∈ Finset.range (k + 1), x ^ (2 * j) / ((j.factorial : ℝ) * δ ^ (k + 1 - j))) *
        ((k.factorial : ℝ) * δ ^ (k + 1)) = (k.factorial : ℝ) *
        ∑ j ∈ Finset.range (k + 1), (δ * x ^ 2) ^ j / (j.factorial : ℝ) := by
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hpow_split : δ ^ (k + 1) = δ ^ (k + 1 - j) * δ ^ j := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt (Finset.mem_range.mp hj))]
    have hδ_sub : δ ^ (k + 1 - j) ≠ 0 := pow_ne_zero (k + 1 - j) hδ.ne'
    have hj_fac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [hpow_split, mul_pow, ← pow_mul]; field_simp [hδ_sub, hj_fac]
  rw [show Real.exp (-δ * x ^ 2) = Real.exp (-(δ * x ^ 2)) by congr 1; ring, mul_assoc, hsum]; ring

/-- Closed-form evaluation of $\frac{1}{k!} \Psi_k$ at $\alpha = 2$ in terms of `nnnfFarAuxH`. -/
theorem nnnfPsiIntegral_alpha_two_eq_auxH {β lam_f R₂ R₃ : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam_f) (hR₂ : 0 < R₂) (hR : R₂ ≤ R₃) (k : ℕ) :
    (1 / (k.factorial : ℝ)) * nnnfPsiIntegral β lam_f 2 R₂ R₃ k = (1 / 2) *
      (nnnfFarAuxH (nnnfDelta β lam_f) k R₂ - nnnfFarAuxH (nnnfDelta β lam_f) k R₃) := by
  unfold nnnfPsiIntegral; let δ : ℝ := nnnfDelta β lam_f
  have hδ : 0 < δ := by unfold δ nnnfDelta; have := Real.pi_pos; positivity
  rw [← intervalIntegral.integral_const_mul]
  have hcongr : (∫ r in R₂..R₃, (1 / (k.factorial : ℝ)) * (r ^ ((2 : ℝ) * (k : ℝ) + 1) *
        Real.exp (-(β * r ^ (2 : ℝ) + Real.pi * lam_f * r ^ 2)))) =
      (∫ r in R₂..R₃, (1 / (k.factorial : ℝ)) *
        (r ^ ((2 : ℝ) * (k : ℝ) + 1) * Real.exp (-(δ * r ^ 2)))) :=
    intervalIntegral.integral_congr fun r _ ↦ by
      rw [show β * r ^ (2 : ℝ) + Real.pi * lam_f * r ^ 2 = δ * r ^ 2 by
        rw [Real.rpow_two r]; dsimp [δ, nnnfDelta]; ring]
  have hint : IntervalIntegrable (fun r : ℝ ↦ (1 / (k.factorial : ℝ)) *
      (r ^ ((2 : ℝ) * (k : ℝ) + 1) * Real.exp (-(δ * r ^ 2)))) volume R₂ R₃ := by
    refine (((continuousOn_nnnfPsiIntegrand hR₂ hR β lam_f 2 k).const_mul
      (1 / (k.factorial : ℝ))).congr fun r _ ↦ ?_).intervalIntegrable
    dsimp [δ, nnnfDelta]; rw [Real.rpow_two r]; ring_nf
  have hderiv : ∀ r ∈ uIcc R₂ R₃, HasDerivAt (fun u : ℝ ↦ -(1 / 2) * nnnfFarAuxH δ k u)
      ((1 / (k.factorial : ℝ)) * (r ^ ((2 : ℝ) * (k : ℝ) + 1) * Real.exp (-(δ * r ^ 2)))) r := by
    intro r hr; rw [uIcc_of_le hR] at hr; have hx : 0 < r := lt_of_lt_of_le hR₂ hr.1
    have hfun : (fun u : ℝ ↦ -(1 / 2) * nnnfFarAuxH δ k u) =
        (fun u : ℝ ↦ -(1 / (2 * (k.factorial : ℝ) * δ ^ (k + 1))) *
          Real.upperIncompleteGamma (k + 1 : ℕ) (δ * u ^ 2)) := by
      ext u; rw [nnnfFarAuxH_eq_upperIncompleteGamma hδ k u]; ring
    rw [hfun]
    have hsq : HasDerivAt (fun u : ℝ ↦ δ * u ^ 2) (2 * δ * r) r := by
      convert (hasDerivAt_pow 2 r).const_mul δ using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    have hgamma := (Real.hasDerivAt_upperIncompleteGamma ((k + 1 : ℕ) : ℝ)
      (mul_pos hδ (sq_pos_of_pos hx))).comp r hsq
    refine (hgamma.const_mul (-(1 / (2 * (k.factorial : ℝ) * δ ^ (k + 1))))).congr_deriv ?_
    rw [show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring, Real.rpow_natCast,
      show (2 : ℝ) * (k : ℝ) + 1 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_succ r (2 * k), pow_mul r 2 k, mul_pow δ (r ^ 2) k, pow_succ δ k]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfac, hδ.ne', pow_ne_zero k hδ.ne']
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; dsimp [δ]; ring

/-- Closed-form evaluation of `nnnfFarSecondHopIntegral` at $\alpha = 2$. -/
theorem nnnfFarSecondHopIntegral_alpha_two_eq {N_T : ℕ} {β lam_f R₂ R₃ : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam_f) (hR₂ : 0 < R₂) (hR : R₂ < R₃) :
    nnnfFarSecondHopIntegral N_T β lam_f 2 R₂ R₃ =
      nnnfFarOutageAlphaTwoHighSNR N_T β lam_f R₂ R₃ := by
  rw [nnnfFarSecondHopIntegral_eq_sum hlam hR₂ hR]; unfold nnnfFarOutageAlphaTwoHighSNR nnnfB5
  have hsum : (∑ k ∈ Finset.range (N_T - 1),
        (β ^ k / (k.factorial : ℝ)) * nnnfPsiIntegral β lam_f 2 R₂ R₃ k) =
      (1 / 2) * ∑ k ∈ Finset.range (N_T - 1),
        β ^ k * (nnnfFarAuxH (nnnfDelta β lam_f) k R₂ - nnnfFarAuxH (nnnfDelta β lam_f) k R₃) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpsi := nnnfPsiIntegral_alpha_two_eq_auxH hβ hlam hR₂ (le_of_lt hR) k
    calc (β ^ k / (k.factorial : ℝ)) * nnnfPsiIntegral β lam_f 2 R₂ R₃ k =
        β ^ k * ((1 / (k.factorial : ℝ)) * nnnfPsiIntegral β lam_f 2 R₂ R₃ k) := by ring
      _ = (1 / 2) * (β ^ k * (nnnfFarAuxH (nnnfDelta β lam_f) k R₂ -
            nnnfFarAuxH (nnnfDelta β lam_f) k R₃)) := by rw [hpsi]; ring
  rw [hsum]; ring

/-- Exact closed-form evaluation of `nnnfFarOutageIntegral` at $\alpha = 2$ (Corollary 4). -/
theorem nnnfFarOutageIntegral_alpha_two_eq {N_R N_T : ℕ} {ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ : ℝ}
    (hτ₂ : 0 < τ₂) (hρr : 0 < ρ_r) (hlam : 0 < lam_f) (hR₂ : 0 < R₂) (hR : R₂ < R₃) :
    nnnfFarOutageIntegral N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ 2 =
      1 - relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ 2 *
        (1 - nnnfFarOutageAlphaTwoHighSNR N_T (betaParam τ₂ ρ_r) lam_f R₂ R₃) := by
  have hbeta : 0 < betaParam τ₂ ρ_r := by rw [betaParam_def]; exact div_pos hτ₂ hρr
  rw [← nnnfFarOutageIntegral_eq_twoHop hlam hR₂ hR, twoHopOutageFromFailure_def,
    nnnfFarSecondHopIntegral_alpha_two_eq hbeta hlam hR₂ hR]; ring

/-- Exact decomposition of `nnnfFarOutageTZF` at $\alpha = 2$ in the feasible NOMA regime
$a_2 - \tau_2 a_1 > 0$ (Corollary 4). -/
theorem nnnfFarOutageTZF_alpha_two {N_R N_T : ℕ} {ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ : ℝ}
    (ha₁ : 0 < a₁) (hτ₂ : 0 < τ₂) (hρr : 0 < ρ_r) (hlam : 0 < lam_f)
    (hR₂ : 0 < R₂) (hR : R₂ < R₃) (hsub : 0 < a₂ - τ₂ * a₁) :
    nnnfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ 2 =
      1 - relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ 2 *
        (1 - nnnfFarOutageAlphaTwoHighSNR N_T (betaParam τ₂ ρ_r) lam_f R₂ R₃) := by
  rw [nnnfFarOutageTZF_of_lt ((lt_div_iff₀ ha₁).mpr (by linarith [sub_pos.mp hsub]))]
  exact nnnfFarOutageIntegral_alpha_two_eq hτ₂ hρr hlam hR₂ hR

/-- High-SNR asymptotic convergence of `nnnfFarOutageIntegral` at $\alpha = 2$
as $\rho_s \to \infty$. -/
theorem tendsto_nnnfFarOutageIntegral_alpha_two_atTop {N_R N_T : ℕ}
    (hNR : 1 ≤ N_R) {ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ : ℝ}
    (hτ₂ : 0 < τ₂) (hρr : 0 < ρ_r) (hlam : 0 < lam_f)
    (hR₂ : 0 < R₂) (hR : R₂ < R₃) (ha : 0 < a₂ - τ₂ * a₁) :
    Tendsto (fun ρ_s : ℝ ↦ nnnfFarOutageIntegral N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ 2)
      atTop (𝓝 (nnnfFarOutageAlphaTwoHighSNR N_T (betaParam τ₂ ρ_r) lam_f R₂ R₃)) := by
  have hNR_pos : (0 : ℝ) < (N_R : ℝ) := Nat.cast_pos.mpr hNR
  have hG_ne : Real.Gamma (N_R : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hNR_pos)
  rw [funext fun ρ_s ↦ nnnfFarOutageIntegral_alpha_two_eq hτ₂ hρr hlam hR₂ hR]
  have harg : Tendsto (fun ρ_s : ℝ ↦ τ₂ * R₁ ^ (2 : ℝ) / (ρ_s * (a₂ - τ₂ * a₁))) atTop (𝓝 0) := by
    have h2 := tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const ha tendsto_id)
    simpa [div_eq_mul_inv] using h2.const_mul (τ₂ * R₁ ^ (2 : ℝ))
  have hgamma : Tendsto (fun ρ_s : ℝ ↦
        Real.upperIncompleteGamma (N_R : ℝ) (τ₂ * R₁ ^ (2 : ℝ) / (ρ_s * (a₂ - τ₂ * a₁))))
      atTop (𝓝 (Real.Gamma (N_R : ℝ))) := by
    rw [← Real.upperIncompleteGamma_zero_right hNR_pos]
    exact (Real.continuous_upperIncompleteGamma hNR_pos).continuousAt.tendsto.comp harg
  have hratio : Tendsto (fun ρ_s : ℝ ↦ relayDecodeSuccessProb N_R ρ_s a₁ a₂ τ₂ R₁ 2)
      atTop (𝓝 1) := by
    simp_rw [relayDecodeSuccessProb_def]
    have h := hgamma.const_mul (1 / Real.Gamma (N_R : ℝ))
    rw [one_div_mul_cancel hG_ne] at h; exact h
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (hratio.mul_const (1 - nnnfFarOutageAlphaTwoHighSNR N_T (betaParam τ₂ ρ_r) lam_f R₂ R₃))

/-- High-SNR asymptotic convergence of `nnnfFarOutageTZF` at $\alpha = 2$ as $\rho_s \to \infty$
(Corollary 4, Eq. (38)). -/
theorem tendsto_nnnfFarOutageTZF_alpha_two_atTop {N_R N_T : ℕ} (hNR : 1 ≤ N_R)
    {ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ : ℝ}
    (ha₁ : 0 < a₁) (hτ₂ : 0 < τ₂) (hρr : 0 < ρ_r) (hlam : 0 < lam_f)
    (hR₂ : 0 < R₂) (hR : R₂ < R₃) (hsub : 0 < a₂ - τ₂ * a₁) :
    Tendsto (fun ρ_s : ℝ ↦ nnnfFarOutageTZF N_R N_T ρ_s ρ_r a₁ a₂ τ₂ lam_f R₁ R₂ R₃ 2)
      atTop (𝓝 (nnnfFarOutageAlphaTwoHighSNR N_T (betaParam τ₂ ρ_r) lam_f R₂ R₃)) := by
  have hratio : τ₂ < a₂ / a₁ := (lt_div_iff₀ ha₁).mpr (by linarith [sub_pos.mp hsub])
  simp_rw [nnnfFarOutageTZF_of_lt hratio]
  exact tendsto_nnnfFarOutageIntegral_alpha_two_atTop hNR hτ₂ hρr hlam hR₂ hR hsub

end Papers.arxiv_1708_03919
