module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Berriochoa, A. Cachafeiro, J. M. García
   Amor, "About Nodal systems for Lagrange interpolation on the circle", arXiv:1705.06802 (v1),
   https://arxiv.org/abs/1705.06802. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1705_06802.SzegoBounds
public import Papers.arxiv_1705_06802.IntervalInterpolation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Szegő Transformation and Orthogonal Polynomial Identities on `[-1, 1]`

Formalization of the Szegő transformation connecting Borel measures `dμ(x) = w(x) dx` on `[-1, 1]`
(with `g(x) = w(x) √(1 - x^2)` positive and analytic in an open neighborhood of `[-1, 1]`) to the
Szegő-class measure `dν(θ) = (1/2) g(cos θ) dθ` on `Circle`, together with the four polynomial
identities of Szegő (1975) and García Amor (2003) relating monic orthogonal
polynomials for `dμ₁(x) = w(x) dx`, `dμ₂(x) = (1 - x^2) dμ₁(x)`, `dμ₃(x) = (1 - x) dμ₁(x)`,
and `dμ₄(x) = (1 + x) dμ₁(x)` to para-orthogonal polynomials `ω_m(z, ±1)` on `Circle`.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Polynomial
open scoped Real NNReal ENNReal Topology

namespace Papers.arxiv_1705_06802

/-! ### Analytic Positive Szegő Weights and the Szegő-Transformed Circle Measure -/

/-- A real weight function `g : ℝ → ℝ` (representing `g(x) = w(x) √(1 - x^2)` on `[-1, 1]`) is an
analytic positive Szegő weight on `[-1, 1]` if `0 < g x` on `[-1, 1]` and `g` extends to a complex
analytic function `ψ` on an open neighborhood `U` of `[-1, 1]`. -/
def IsAnalyticPositiveSzegoWeight (g : ℝ → ℝ) : Prop :=
  ∃ (U : Set ℂ) (ψ : ℂ → ℂ), IsOpen U ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, (x : ℂ) ∈ U) ∧
    DifferentiableOn ℂ ψ U ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ψ (x : ℂ) = (g x : ℂ) ∧ 0 < g x)

/-- The Szegő-transformed Borel measure `dν(θ) = (1/2) w(cos θ) |sin θ| dθ = (1/2) g(cos θ) dθ` on
`Circle`. -/
def szegoCircleMeasure (g : ℝ → ℝ) : Measure Circle :=
  TauCeti.circleDensityMeasure (fun z : ℂ ↦ (1 / 2 : ℝ) * g z.re)

/-- Definitional unfolding of `szegoCircleMeasure`. -/
theorem szegoCircleMeasure_def (g : ℝ → ℝ) :
    szegoCircleMeasure g = TauCeti.circleDensityMeasure (fun z : ℂ ↦ (1 / 2 : ℝ) * g z.re) :=
  rfl

/-- Weighted inner product `∫_0^π P(cos θ) Q(cos θ) ρ(cos θ) g(cos θ) dθ` on `[-1, 1]` under the
Szegő substitution `x = cos θ` (equal to `∫_{-1}^1 P(x) Q(x) ρ(x) w(x) dx` where
`w(x) = g(x) / √(1 - x^2)`). -/
def intervalWeightInner (g ρ : ℝ → ℝ) (P Q : ℝ[X]) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi,
    P.eval (Real.cos θ) * Q.eval (Real.cos θ) * ρ (Real.cos θ) * g (Real.cos θ)

/-- Definitional unfolding of `intervalWeightInner`. -/
theorem intervalWeightInner_def (g ρ : ℝ → ℝ) (P Q : ℝ[X]) :
    intervalWeightInner g ρ P Q =
      ∫ θ in (0 : ℝ)..Real.pi,
        P.eval (Real.cos θ) * Q.eval (Real.cos θ) * ρ (Real.cos θ) * g (Real.cos θ) :=
  rfl

/-- Predicate stating that `P : ℕ → ℝ[X]` is the monic orthogonal polynomial sequence (`MOPS`)
with respect to the interval weight `ρ(x) g(x) / √(1 - x^2) dx` on `[-1, 1]`. -/
def IsIntervalMOPS (g ρ : ℝ → ℝ) (P : ℕ → ℝ[X]) : Prop :=
  (∀ n : ℕ, (P n).Monic ∧ (P n).natDegree = n) ∧
  (∀ n k : ℕ, k < n → intervalWeightInner g ρ (X ^ k) (P n) = 0)

/-! ### Szegő Function Construction on an Annulus Around `Circle` -/

private lemma joukowski_sphere_eq_re {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    (z + z⁻¹) / 2 = (z.re : ℂ) := by
  have hz_norm : ‖z‖ = 1 := by simpa using hz
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hinv : z⁻¹ = starRingEnd ℂ z := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz_norm]; simp
  rw [hinv, Complex.add_conj]
  push_cast
  ring

private lemma sphere_re_mem_Icc {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    z.re ∈ Set.Icc (-1 : ℝ) 1 := by
  have hz_norm : ‖z‖ = 1 := by simpa using hz
  have h1 := Complex.abs_re_le_norm z
  rw [hz_norm, abs_le] at h1
  exact h1

private lemma continuousOn_Icc_of_isAnalyticPositiveSzegoWeight {g : ℝ → ℝ}
    (hsz : IsAnalyticPositiveSzegoWeight g) : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := by
  obtain ⟨U, ψ, _, hIcc_U, hψ_diff, hψ_pos⟩ := hsz
  have h1 : ContinuousOn (fun x : ℝ ↦ (ψ (x : ℂ)).re) (Set.Icc (-1 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      (hψ_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn hIcc_U)
  exact h1.congr fun x hx ↦ by dsimp only; rw [(hψ_pos x hx).1, Complex.ofReal_re]

/-- **Szegő theorem on analytic weights (Szegő 1975; Nevai–Totik 1989)**: if
`g(x) = w(x) √(1 - x^2)` is positive on `[-1, 1]` and extends analytically to an open neighborhood
of `[-1, 1]`, then the Szegő-transformed measure `szegoCircleMeasure g` belongs to
`IsSzegoAnalyticNonvanishing`. -/
theorem isSzegoAnalyticNonvanishing_szegoCircleMeasure {g : ℝ → ℝ}
    (hsz : IsAnalyticPositiveSzegoWeight g) :
    IsSzegoAnalyticNonvanishing (szegoCircleMeasure g) := by
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_Icc_of_isAnalyticPositiveSzegoWeight hsz
  obtain ⟨U, ψ, hU_open, hIcc_U, hψ_diff, hψ_pos⟩ := hsz
  let J : ℂ → ℂ := fun z ↦ (z + z⁻¹) / 2
  have hJ_diff : DifferentiableOn ℂ J {z : ℂ | z ≠ 0} :=
    ((differentiableOn_id.add (differentiableOn_id.inv fun _ hz ↦ hz)).div_const 2)
  let V : Set ℂ := {z : ℂ | z ≠ 0 ∧ J z ∈ U ∧ 0 < (ψ (J z)).re}
  have hV_open : IsOpen V := by
    have hV1 : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
    have hcomp_cont : ContinuousOn (fun z : ℂ ↦ ψ (J z)) ({z : ℂ | z ≠ 0} ∩ J ⁻¹' U) :=
      hψ_diff.continuousOn.comp (hJ_diff.continuousOn.mono Set.inter_subset_left)
        fun _ h ↦ h.2
    have hU2 : IsOpen ({z : ℂ | z ≠ 0} ∩ J ⁻¹' U) :=
      hJ_diff.continuousOn.isOpen_inter_preimage hV1 hU_open
    have hre_cont : ContinuousOn (fun z : ℂ ↦ (ψ (J z)).re) ({z : ℂ | z ≠ 0} ∩ J ⁻¹' U) :=
      Complex.continuous_re.comp_continuousOn hcomp_cont
    have hU3 : IsOpen (({z : ℂ | z ≠ 0} ∩ J ⁻¹' U) ∩ (fun z ↦ (ψ (J z)).re) ⁻¹' Set.Ioi 0) :=
      hre_cont.isOpen_inter_preimage hU2 isOpen_Ioi
    convert hU3 using 1
    ext z
    simp only [V, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, and_assoc]
  have hS_sub : Metric.sphere (0 : ℂ) 1 ⊆ V := by
    intro z hz
    have hz_norm : ‖z‖ = 1 := by simpa using hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hJz : J z = (z.re : ℂ) := joukowski_sphere_eq_re hz
    have hre := sphere_re_mem_Icc hz
    refine ⟨hz_ne, ?_, ?_⟩
    · rw [hJz]; exact hIcc_U z.re hre
    · rw [hJz, (hψ_pos z.re hre).1, Complex.ofReal_re]; exact (hψ_pos z.re hre).2
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hV_open hS_sub
  let η : ℝ := min (δ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (by norm_num)
  have hη_lt_δ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  let r₁ : ℝ := 1 - η
  let r₂ : ℝ := 1 + η
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt1 : r₁ < 1 := by dsimp [r₁]; linarith
  have hr₂_gt1 : 1 < r₂ := by dsimp [r₂]; linarith
  have hann_sub : Metric.eball (0 : ℂ) (ENNReal.ofReal r₂) \ Metric.closedBall 0 r₁ ⊆ V := by
    intro z hz
    refine hthick (Metric.mem_thickening_iff.mpr ?_)
    have hz_lt_r₂ : ‖z‖ < r₂ := by
      have h1 := hz.1
      rw [Metric.mem_eball, edist_dist, dist_zero_right,
        ENNReal.ofReal_lt_ofReal_iff (hr₁_pos.trans (hr₁_lt1.trans hr₂_gt1))] at h1
      exact h1
    have hz_gt_r₁ : r₁ < ‖z‖ := by
      have h1 := hz.2
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at h1
      exact h1
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hr₁_pos.trans hz_gt_r₁).ne'
    refine ⟨(‖z‖⁻¹ : ℝ) • z, ?_, ?_⟩
    · simp [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
    · rw [dist_eq_norm, show z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹) • z by
          rw [sub_smul, one_smul], norm_smul]
      rcases le_or_gt ‖z‖ 1 with hle1 | hgt1
      · have h1_le_inv : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hz_ne)).mpr hle1
        have hnonpos : 1 - ‖z‖⁻¹ ≤ 0 := sub_nonpos.mpr h1_le_inv
        rw [Real.norm_of_nonpos hnonpos]
        have heq : -(1 - ‖z‖⁻¹) * ‖z‖ = 1 - ‖z‖ := by
          rw [neg_sub, sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne), one_mul]
        dsimp [r₁] at hz_gt_r₁
        linarith
      · have hinv_lt1 : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hinv_lt1.le)]
        have heq : (1 - ‖z‖⁻¹) * ‖z‖ = ‖z‖ - 1 := by
          rw [sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne), one_mul]
        dsimp [r₂] at hz_lt_r₂
        linarith
  let L : ℂ → ℂ := fun z ↦ Complex.log ((1 / 2 : ℂ) * ψ (J z))
  have hL_diff : DifferentiableOn ℂ L V := by
    intro z hz
    have hJ_at : DifferentiableAt ℂ J z := hJ_diff.differentiableAt (isOpen_ne.mem_nhds hz.1)
    have hψ_at : DifferentiableAt ℂ ψ (J z) := hψ_diff.differentiableAt (hU_open.mem_nhds hz.2.1)
    have hcomp_at : DifferentiableAt ℂ (fun w ↦ (1 / 2 : ℂ) * ψ (J w)) z :=
      (hψ_at.comp z hJ_at).const_mul (1 / 2 : ℂ)
    have hslit : (1 / 2 : ℂ) * ψ (J z) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have hre : ((1 / 2 : ℂ) * ψ (J z)).re = (1 / 2 : ℝ) * (ψ (J z)).re := by
        norm_num
      rw [hre]
      exact mul_pos (by norm_num) hz.2.2
    exact (hcomp_at.clog hslit).differentiableWithinAt
  have hL_ann : DifferentiableOn ℂ L
      (Metric.eball (0 : ℂ) (ENNReal.ofReal r₂) \ Metric.closedBall 0 r₁) :=
    hL_diff.mono hann_sub
  let a : ℤ → ℂ := TauCeti.circleLaurentCoeff L 0 1
  have ha_laurent : TauCeti.HasLaurentSeriesOnAnnulus L a 0 r₁ (ENNReal.ofReal r₂) :=
    hL_ann.hasLaurentSeriesOnAnnulus hr₁_pos.le hr₁_lt1
      (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr₂_gt1) |>.mpr hr₂_gt1)
  have hL_circle_real : ∀ θ : ℝ,
      L (circleMap 0 1 θ) = (Real.log ((1 / 2 : ℝ) * g (Real.cos θ)) : ℂ) := by
    intro θ
    have hmem : circleMap 0 1 θ ∈ Metric.sphere (0 : ℂ) 1 := by simp
    have hJz : J (circleMap 0 1 θ) = (Real.cos θ : ℂ) := by
      dsimp [J]
      rw [joukowski_sphere_eq_re hmem]
      simp [circleMap, Complex.exp_mul_I, Complex.cos_ofReal_re]
    have hcos_mem : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    dsimp [L]
    rw [hJz, (hψ_pos (Real.cos θ) hcos_mem).1]
    have hpos : 0 < (1 / 2 : ℝ) * g (Real.cos θ) :=
      mul_pos (by norm_num) (hψ_pos (Real.cos θ) hcos_mem).2
    have heq : (1 / 2 : ℂ) * (g (Real.cos θ) : ℂ) = (((1 / 2 : ℝ) * g (Real.cos θ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, ← Complex.ofReal_log hpos.le]
  have ha_conj_symm : ∀ n : ℤ, a (-n) = starRingEnd ℂ (a n) := by
    intro n
    dsimp [a]
    rw [TauCeti.circleLaurentCoeff_def, TauCeti.circleLaurentCoeff_def, smul_eq_mul, smul_eq_mul,
      map_mul, map_inv₀]
    have hpref : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I) =
        -(2 * (Real.pi : ℂ) * Complex.I) := by
      rw [map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hpref, inv_neg, neg_mul]
    simp only [circleIntegral, circleMap, deriv_circleMap, zero_add, sub_zero, Complex.ofReal_one,
      one_mul, smul_eq_mul]
    have hL_cont : Continuous (fun θ : ℝ ↦ L (Complex.exp (↑θ * Complex.I))) := by
      have h1 : Continuous (fun θ : ℝ ↦ L (circleMap 0 1 θ)) := by
        rw [funext hL_circle_real]
        have hg_cos : Continuous (fun θ : ℝ ↦ (1 / 2 : ℝ) * g (Real.cos θ)) :=
          continuous_const.mul (hg_cont.comp_continuous Real.continuous_cos fun θ ↦
            ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
        have hlog : Continuous (fun θ : ℝ ↦ Real.log ((1 / 2 : ℝ) * g (Real.cos θ))) :=
          continuous_iff_continuousAt.mpr fun θ ↦ by
            have hne : (1 / 2 : ℝ) * g (Real.cos θ) ≠ 0 :=
              (mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
                (hψ_pos (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).2).ne'
            exact hg_cos.continuousAt.log hne
        exact Complex.continuous_ofReal.comp hlog
      simpa [circleMap] using h1
    have hint_fn : Continuous (fun θ : ℝ ↦
        Complex.exp (↑θ * Complex.I) * Complex.I *
          ((Complex.exp (↑θ * Complex.I)) ^ (-n - 1) * L (Complex.exp (↑θ * Complex.I)))) :=
      ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const).mul
        (((Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)).zpow₀
          (-n - 1) fun _ ↦ Or.inl (Complex.exp_ne_zero _)).mul hL_cont)
    have hstar_int : starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (↑θ * Complex.I) * Complex.I *
          ((Complex.exp (↑θ * Complex.I)) ^ (-n - 1) * L (Complex.exp (↑θ * Complex.I)))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          starRingEnd ℂ (Complex.exp (↑θ * Complex.I) * Complex.I *
            ((Complex.exp (↑θ * Complex.I)) ^ (-n - 1) * L (Complex.exp (↑θ * Complex.I)))) :=
      (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (μ := volume) (Continuous.intervalIntegrable hint_fn 0 (2 * Real.pi))).symm
    rw [← mul_neg]
    congr 1
    rw [hstar_int, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hL_real :
        starRingEnd ℂ (L (Complex.exp (↑θ * Complex.I))) = L (Complex.exp (↑θ * Complex.I)) := by
      have h2 := hL_circle_real θ
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul] at h2
      rw [h2, Complex.conj_ofReal]
    have hexp_conj : starRingEnd ℂ (Complex.exp (↑θ * Complex.I)) =
        (Complex.exp (↑θ * Complex.I))⁻¹ := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, Complex.exp_neg]
    simp only [map_mul, map_zpow₀, hexp_conj, Complex.conj_I, hL_real]
    have hne : Complex.exp (↑θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hpow_lhs : Complex.exp (↑θ * Complex.I) *
        (Complex.exp (↑θ * Complex.I)) ^ (- -n - 1) = (Complex.exp (↑θ * Complex.I)) ^ n := by
      conv_lhs => arg 1; rw [← zpow_one (Complex.exp (↑θ * Complex.I))]
      rw [← zpow_add₀ hne]
      congr 1; ring
    have hpow_rhs : (Complex.exp (↑θ * Complex.I))⁻¹ *
        ((Complex.exp (↑θ * Complex.I))⁻¹) ^ (-n - 1) = (Complex.exp (↑θ * Complex.I)) ^ n := by
      rw [inv_zpow, ← zpow_neg, ← zpow_neg_one, ← zpow_add₀ hne]
      congr 1; ring
    calc Complex.exp (↑θ * Complex.I) * Complex.I *
          ((Complex.exp (↑θ * Complex.I)) ^ (- -n - 1) * L (Complex.exp (↑θ * Complex.I)))
        = Complex.I *
            (Complex.exp (↑θ * Complex.I) * (Complex.exp (↑θ * Complex.I)) ^ (- -n - 1)) *
            L (Complex.exp (↑θ * Complex.I)) := by ring
      _ = Complex.I *
            ((Complex.exp (↑θ * Complex.I))⁻¹ *
              ((Complex.exp (↑θ * Complex.I))⁻¹) ^ (-n - 1)) *
            L (Complex.exp (↑θ * Complex.I)) := by rw [hpow_lhs, hpow_rhs]
      _ = -((Complex.exp (↑θ * Complex.I))⁻¹ * -Complex.I *
            (((Complex.exp (↑θ * Complex.I))⁻¹) ^ (-n - 1) *
              L (Complex.exp (↑θ * Complex.I)))) := by ring
  let D : ℂ → ℂ := fun z ↦ Complex.exp (TauCeti.laurentPosPart a 0 z - a 0 / 2)
  refine ⟨r₂, D, hr₂_gt1, ?_, fun z _ ↦ Complex.exp_ne_zero _, ?_⟩
  · have hpos_fps := ha_laurent.hasFPowerSeriesOnBall_laurentPosPart
    have hpos_diff : DifferentiableOn ℂ (TauCeti.laurentPosPart a 0) (Metric.ball 0 r₂) := by
      refine hpos_fps.differentiableOn.mono fun z hz ↦ ?_
      rw [Metric.mem_ball] at hz
      rw [Metric.mem_eball, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr₂_gt1)).mpr hz
    intro z hz
    exact ((hpos_diff.differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)).sub_const _).cexp.differentiableWithinAt
  · rw [szegoCircleMeasure_def]
    refine MeasureTheory.Measure.ext fun s hs ↦ ?_
    have hD_normSq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖D z‖ ^ 2 = (1 / 2 : ℝ) * g z.re := by
      intro z hz
      have hz_ann : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r₂) \ Metric.closedBall 0 r₁ := by
        have hz1 : ‖z‖ = 1 := by simpa using hz
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_eball, edist_dist, dist_zero_right, hz1,
            ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr₂_gt1)]
          exact hr₂_gt1
        · rw [Metric.mem_closedBall, dist_zero_right, hz1, not_le]
          exact hr₁_lt1
      have hsplit := ha_laurent.eq_laurentPosPart_add_laurentNegPart hz_ann
      have hneg_conj : TauCeti.laurentNegPart a 0 z =
          starRingEnd ℂ (TauCeti.laurentPosPart a 0 z - a 0) := by
        rw [TauCeti.laurentNegPart_def]
        have hsum := ha_laurent.hasSum_laurentPosPart hz_ann.1
        have hsum_shift : HasSum (fun n : ℕ ↦ (z - 0) ^ (n + 1) • a ((n : ℤ) + 1))
            (TauCeti.laurentPosPart a 0 z - a 0) := by
          have h1 := (hasSum_nat_add_iff' 1).mpr hsum
          simpa [Finset.sum_range_one] using h1
        have hsum_conj : HasSum (fun n : ℕ ↦ starRingEnd ℂ ((z - 0) ^ (n + 1) • a ((n : ℤ) + 1)))
            (starRingEnd ℂ (TauCeti.laurentPosPart a 0 z - a 0)) :=
          hsum_shift.map (starRingEnd ℂ) Complex.continuous_conj
        rw [← hsum_conj.tsum_eq]
        congr 1; ext n
        have hz1 : ‖z‖ = 1 := by simpa using hz
        have hconj_z : starRingEnd ℂ z = z⁻¹ := by
          rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz1]; simp
        simp only [sub_zero, smul_eq_mul, map_mul, map_pow, hconj_z, ← ha_conj_symm]
        rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
      have hsum_exp : (TauCeti.laurentPosPart a 0 z - a 0 / 2) +
          starRingEnd ℂ (TauCeti.laurentPosPart a 0 z - a 0 / 2) = L z := by
        have ha0_real : starRingEnd ℂ (a 0) = a 0 := by simpa using (ha_conj_symm 0).symm
        calc (TauCeti.laurentPosPart a 0 z - a 0 / 2) +
              starRingEnd ℂ (TauCeti.laurentPosPart a 0 z - a 0 / 2)
            = TauCeti.laurentPosPart a 0 z +
                starRingEnd ℂ (TauCeti.laurentPosPart a 0 z - a 0) := by
              simp only [map_sub, map_div₀, map_ofNat, ha0_real]
              ring
          _ = TauCeti.laurentPosPart a 0 z + TauCeti.laurentNegPart a 0 z := by rw [← hneg_conj]
          _ = L z := hsplit.symm
      obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, circleMap 0 1 θ = z := by
        refine ⟨Complex.arg z, ?_⟩
        have hz1 : ‖z‖ = 1 := by simpa using hz
        have h1 := Complex.norm_mul_exp_arg_mul_I z
        rw [hz1, Complex.ofReal_one, one_mul] at h1
        simpa [circleMap] using h1
      have hcos_mem : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      have hpos : 0 < (1 / 2 : ℝ) * g (Real.cos θ) :=
        mul_pos (by norm_num) (hψ_pos (Real.cos θ) hcos_mem).2
      have hexp_L : Complex.exp (L z) = (((1 / 2 : ℝ) * g (Real.cos θ) : ℝ) : ℂ) := by
        rw [← hθ, hL_circle_real θ, ← Complex.ofReal_exp, Real.exp_log hpos]
      have hnorm_c : ((‖D z‖ ^ 2 : ℝ) : ℂ) = (((1 / 2 : ℝ) * g (Real.cos θ) : ℝ) : ℂ) := by
        dsimp [D]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
          ← Complex.exp_conj, ← Complex.exp_add, add_comm, hsum_exp, hexp_L]
      have hnorm_eq : ‖D z‖ ^ 2 = (1 / 2 : ℝ) * g (Real.cos θ) :=
        Complex.ofReal_injective hnorm_c
      rw [hnorm_eq, ← hθ]
      simp [circleMap, Complex.exp_mul_I, Complex.cos_ofReal_re]
    have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := by
      have h1 : ContinuousOn (fun x : ℝ ↦ (ψ (x : ℂ)).re) (Set.Icc (-1 : ℝ) 1) :=
        Complex.continuous_re.comp_continuousOn
          (hψ_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn hIcc_U)
      exact h1.congr fun x hx ↦ by dsimp only; rw [(hψ_pos x hx).1, Complex.ofReal_re]
    have hw_cont : Continuous (fun θ : ℝ ↦ (1 / 2 : ℝ) * g (circleMap 0 1 θ).re) :=
      continuous_const.mul (hg_cont.comp_continuous
        (Complex.continuous_re.comp (continuous_circleMap 0 1)) fun θ ↦ by
          simpa using sphere_re_mem_Icc (by simp : circleMap 0 1 θ ∈ Metric.sphere (0 : ℂ) 1))
    let g_ind : ℂ → ℝ := (((↑) : Circle → ℂ) '' s).indicator (fun _ ↦ (1 : ℝ))
    have h1 := TauCeti.integral_circleDensityMeasure (E := ℝ) (φ := fun z : ℂ ↦ ‖D z‖ ^ 2)
      (hw_cont.congr fun θ ↦ (hD_normSq (circleMap 0 1 θ) (by simp)).symm).aestronglyMeasurable
      (fun _ _ ↦ sq_nonneg _) g_ind
    have h2 := TauCeti.integral_circleDensityMeasure (E := ℝ)
      (φ := fun z : ℂ ↦ (1 / 2 : ℝ) * g z.re)
      hw_cont.aestronglyMeasurable (fun z hz ↦ mul_nonneg (by norm_num)
        (hψ_pos z.re (sphere_re_mem_Icc hz)).2.le) g_ind
    have havg_eq : Real.circleAverage (fun ζ : ℂ ↦ ‖D ζ‖ ^ 2 • g_ind ζ) 0 1 =
        Real.circleAverage (fun ζ : ℂ ↦ ((1 / 2 : ℝ) * g ζ.re) • g_ind ζ) 0 1 := by
      refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
      rw [abs_one] at hζ
      rw [hD_normSq ζ hζ]
    rw [havg_eq, ← h2] at h1
    have hg_eq : ∀ z : Circle, g_ind (z : ℂ) = s.indicator (fun _ ↦ (1 : ℝ)) z := by
      intro z
      by_cases hz : z ∈ s
      · have hz_im : (z : ℂ) ∈ ((↑) : Circle → ℂ) '' s := ⟨z, hz, rfl⟩
        simp [g_ind, hz, hz_im]
      · have hz_im : (z : ℂ) ∉ ((↑) : Circle → ℂ) '' s := by
          rintro ⟨w, hw, hwz⟩
          exact hz (Subtype.ext hwz ▸ hw)
        simp [g_ind, hz, hz_im]
    simp_rw [hg_eq] at h1
    simp only [integral_indicator hs, integral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply_univ] at h1
    have hfin1 : IsFiniteMeasure (TauCeti.circleDensityMeasure (fun z : ℂ ↦ ‖D z‖ ^ 2)) :=
      TauCeti.isFiniteMeasure_circleDensityMeasure
        ((hw_cont.congr fun θ ↦ (hD_normSq (circleMap 0 1 θ) (by simp)).symm).intervalIntegrable
          0 (2 * Real.pi))
    have hfin2 :
        IsFiniteMeasure (TauCeti.circleDensityMeasure (fun z : ℂ ↦ (1 / 2 : ℝ) * g z.re)) :=
      TauCeti.isFiniteMeasure_circleDensityMeasure (hw_cont.intervalIntegrable 0 (2 * Real.pi))
    exact (ENNReal.toReal_eq_toReal_iff'
      (@measure_ne_top Circle _ _ hfin2 s) (@measure_ne_top Circle _ _ hfin1 s)).mp h1.symm

/-! ### Szegő Substitution Integral Identity and Reality of OPUC Coefficients -/

/-- Under the Szegő transformation `dν(θ) = (1/2) g(cos θ) dθ`, integrating a continuous symmetric
function `Φ(z.re)` against `szegoCircleMeasure g` equals `(1 / (2π)) ∫_0^π Φ(cos θ) g(cos θ) dθ`. -/
theorem integral_szegoCircleMeasure_re {g Φ : ℝ → ℝ}
    (hsz : IsAnalyticPositiveSzegoWeight g) (hΦ : ContinuousOn Φ (Set.Icc (-1 : ℝ) 1)) :
    (∫ z : Circle, Φ (z : ℂ).re ∂szegoCircleMeasure g) =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi, Φ (Real.cos θ) * g (Real.cos θ) := by
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_Icc_of_isAnalyticPositiveSzegoWeight hsz
  obtain ⟨U, ψ, _, hIcc_U, hψ_diff, hψ_pos⟩ := hsz
  have hw_cont : Continuous (fun θ : ℝ ↦ (1 / 2 : ℝ) * g (circleMap 0 1 θ).re) :=
    continuous_const.mul (hg_cont.comp_continuous
      (Complex.continuous_re.comp (continuous_circleMap 0 1)) fun θ ↦ by
        simpa using sphere_re_mem_Icc (by simp : circleMap 0 1 θ ∈ Metric.sphere (0 : ℂ) 1))
  have hΦ_cont : Continuous (fun θ : ℝ ↦ Φ (circleMap 0 1 θ).re) :=
    hΦ.comp_continuous (Complex.continuous_re.comp (continuous_circleMap 0 1)) fun θ ↦ by
      simpa using sphere_re_mem_Icc (by simp : circleMap 0 1 θ ∈ Metric.sphere (0 : ℂ) 1)
  rw [szegoCircleMeasure_def]
  have havg := TauCeti.integral_circleDensityMeasure (E := ℝ)
    (φ := fun z : ℂ ↦ (1 / 2 : ℝ) * g z.re)
    hw_cont.aestronglyMeasurable (fun z hz ↦ mul_nonneg (by norm_num)
      (hψ_pos z.re (sphere_re_mem_Icc hz)).2.le) (fun z : ℂ ↦ Φ z.re)
  rw [havg, Real.circleAverage_def, smul_eq_mul, one_div (2 * Real.pi)]
  simp only [smul_eq_mul]
  congr 1
  have hcos_eq : ∀ θ : ℝ, (circleMap 0 1 θ).re = Real.cos θ := fun θ ↦ by simp [circleMap]
  conv_lhs => simp only [hcos_eq]
  have hint_prod : Continuous (fun θ : ℝ ↦ Φ (Real.cos θ) * g (Real.cos θ)) :=
    (hΦ.comp_continuous Real.continuous_cos
      fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).mul
      (hg_cont.comp_continuous Real.continuous_cos
        fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  have hint_half : Continuous (fun θ : ℝ ↦ (1 / 2 : ℝ) * (Φ (Real.cos θ) * g (Real.cos θ))) :=
    continuous_const.mul hint_prod
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (Continuous.intervalIntegrable (μ := volume) hint_half 0 Real.pi)
    (Continuous.intervalIntegrable (μ := volume) hint_half Real.pi (2 * Real.pi))
  have hsymm : (∫ θ in Real.pi..(2 * Real.pi), (1 / 2 : ℝ) * (Φ (Real.cos θ) * g (Real.cos θ))) =
      ∫ θ in (0 : ℝ)..Real.pi, (1 / 2 : ℝ) * (Φ (Real.cos θ) * g (Real.cos θ)) := by
    have h1 := @intervalIntegral.integral_comp_sub_left ℝ _ _ 0 Real.pi
      (fun θ : ℝ ↦ (1 / 2 : ℝ) * (Φ (Real.cos θ) * g (Real.cos θ))) (2 * Real.pi)
    simp only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring, Real.cos_two_pi_sub] at h1
    exact h1.symm
  have hrew : (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ) * g (Real.cos θ) * Φ (Real.cos θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ) * (Φ (Real.cos θ) * g (Real.cos θ)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hrew, ← hsplit, hsymm, intervalIntegral.integral_const_mul]
  ring

lemma integrable_of_continuous_circle {E : Type*} [NormedAddCommGroup E]
    (ν : Measure Circle) [IsFiniteMeasure ν] {f : Circle → E} (hf : Continuous f) :
    Integrable f ν := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z ↦ hC z (Set.mem_univ z))

private lemma szegoCircleMeasure_finite_and_infinite_support {g : ℝ → ℝ}
    (hsz : IsAnalyticPositiveSzegoWeight g) :
    IsFiniteMeasure (szegoCircleMeasure g) ∧ (szegoCircleMeasure g).support.Infinite := by
  have hsz_nu := isSzegoAnalyticNonvanishing_szegoCircleMeasure hsz
  exact ⟨isFiniteMeasure_of_isSzegoAnalyticNonvanishing hsz_nu,
    infinite_support_of_isSzegoAnalyticNonvanishing hsz_nu⟩

/-- For `ν = szegoCircleMeasure g` (`IsAnalyticPositiveSzegoWeight g`), every coefficient of the
monic OPUC `opucPhi ν m` is real (`((opucPhi ν m).coeff k).im = 0`). -/
theorem opucPhi_szego_coeff_im_eq_zero {g : ℝ → ℝ}
    (hsz : IsAnalyticPositiveSzegoWeight g) (m k : ℕ) :
    ((opucPhi (szegoCircleMeasure g) m).coeff k).im = 0 := by
  obtain ⟨hfin, hsupp⟩ := szegoCircleMeasure_finite_and_infinite_support hsz
  let φ : ℂ[X] := opucPhi (szegoCircleMeasure g) m
  let φ_conj : ℂ[X] := φ.map (starRingEnd ℂ)
  have hconj_monic : φ_conj.Monic := (opucPhi_monic (szegoCircleMeasure g) m).map _
  have hconj_deg : φ_conj.degree = (m : WithBot ℕ) := by
    rw [Polynomial.degree_map_eq_of_injective (starRingEnd ℂ).injective]
    exact degree_opucPhi (szegoCircleMeasure g) m
  have hconj_eq : φ_conj = φ := by
    refine opucPhi_unique hsupp hconj_monic hconj_deg fun j hj ↦ ?_
    have horth := opucPhi_orthog_X_pow hsupp m hj
    have hinner_conj : circlePolyInner (szegoCircleMeasure g) φ_conj (X ^ j) =
        starRingEnd ℂ (circlePolyInner (szegoCircleMeasure g) φ (X ^ j)) := by
      simp only [circlePolyInner_def, φ_conj, Polynomial.eval_map, Polynomial.eval₂_eq_sum,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hsub_int : (∫ z : Circle,
          (φ.sum fun k a ↦ starRingEnd ℂ a * (z : ℂ) ^ k) * starRingEnd ℂ ((z : ℂ) ^ j)
            ∂szegoCircleMeasure g) =
          ∫ z : Circle,
            starRingEnd ℂ ((φ.sum fun k a ↦ a * (z : ℂ) ^ k) * starRingEnd ℂ ((z : ℂ) ^ j))
              ∂szegoCircleMeasure g := by
        have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
          continuousOn_Icc_of_isAnalyticPositiveSzegoWeight hsz
        obtain ⟨U, ψ, _, hIcc_U, hψ_diff, hψ_pos⟩ := hsz
        have hw_cont : Continuous (fun θ : ℝ ↦ (1 / 2 : ℝ) * g (circleMap 0 1 θ).re) :=
          continuous_const.mul (hg_cont.comp_continuous
            (Complex.continuous_re.comp (continuous_circleMap 0 1)) fun θ ↦ by
              simpa using sphere_re_mem_Icc (by simp : circleMap 0 1 θ ∈ Metric.sphere (0 : ℂ) 1))
        let F₁ : ℂ → ℂ := fun z ↦
          (φ.sum fun k a ↦ starRingEnd ℂ a * z ^ k) * starRingEnd ℂ (z ^ j)
        let F₂ : ℂ → ℂ := fun z ↦
          starRingEnd ℂ ((φ.sum fun k a ↦ a * z ^ k) * starRingEnd ℂ (z ^ j))
        have hi1 := TauCeti.integral_circleDensityMeasure (E := ℂ)
          (φ := fun z : ℂ ↦ (1 / 2 : ℝ) * g z.re) hw_cont.aestronglyMeasurable
          (fun z hz ↦ mul_nonneg (by norm_num) (hψ_pos z.re (sphere_re_mem_Icc hz)).2.le) F₁
        have hi2 := TauCeti.integral_circleDensityMeasure (E := ℂ)
          (φ := fun z : ℂ ↦ (1 / 2 : ℝ) * g z.re) hw_cont.aestronglyMeasurable
          (fun z hz ↦ mul_nonneg (by norm_num) (hψ_pos z.re (sphere_re_mem_Icc hz)).2.le) F₂
        rw [szegoCircleMeasure_def, hi1, hi2, Real.circleAverage_def, Real.circleAverage_def]
        congr 1
        have hsub_comp :
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((1 / 2 : ℝ) * g (circleMap 0 1 (2 * Real.pi - θ)).re) •
                F₁ (circleMap 0 1 (2 * Real.pi - θ))) =
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((1 / 2 : ℝ) * g (circleMap 0 1 θ).re) • F₁ (circleMap 0 1 θ) := by
          have h := @intervalIntegral.integral_comp_sub_left ℂ _ _ 0 (2 * Real.pi)
            (fun θ : ℝ ↦ ((1 / 2 : ℝ) * g (circleMap 0 1 θ).re) • F₁ (circleMap 0 1 θ))
            (2 * Real.pi)
          simp only [sub_self, sub_zero] at h
          exact h
        rw [← hsub_comp]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hcm_sub : circleMap 0 1 (2 * Real.pi - θ) = starRingEnd ℂ (circleMap 0 1 θ) := by
          simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_sub,
            Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul, Complex.exp_sub,
            Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
            Complex.conj_I, mul_neg, Complex.exp_neg]
        rw [hcm_sub]
        have hre_conj : (starRingEnd ℂ (circleMap 0 1 θ)).re = (circleMap 0 1 θ).re :=
          Complex.conj_re _
        rw [hre_conj]
        congr 1
        dsimp [F₁, F₂, Polynomial.sum]
        simp only [map_mul, map_sum, map_pow, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
      rw [hsub_int]
      have hconj_int : (∫ z : Circle,
          starRingEnd ℂ ((φ.sum fun k a ↦ a * (z : ℂ) ^ k) * starRingEnd ℂ ((z : ℂ) ^ j))
            ∂szegoCircleMeasure g) =
          starRingEnd ℂ (∫ z : Circle,
            (φ.sum fun k a ↦ a * (z : ℂ) ^ k) * starRingEnd ℂ ((z : ℂ) ^ j)
              ∂szegoCircleMeasure g) := by
        have hcont : Continuous (fun z : Circle ↦
            (φ.sum fun k a ↦ a * (z : ℂ) ^ k) * starRingEnd ℂ ((z : ℂ) ^ j)) := by
          dsimp [Polynomial.sum]
          fun_prop
        exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
          (integrable_of_continuous_circle (szegoCircleMeasure g) hcont)
      have heval_eq : (∫ z : Circle,
          (φ.sum fun k a ↦ a * (z : ℂ) ^ k) * starRingEnd ℂ ((z : ℂ) ^ j)
            ∂szegoCircleMeasure g) =
          ∫ z : Circle, φ.eval (z : ℂ) * starRingEnd ℂ ((z : ℂ) ^ j) ∂szegoCircleMeasure g := by
        have hsum_eval : ∀ w : ℂ, (φ.sum fun k a ↦ a * w ^ k) = φ.eval w :=
          fun w ↦ (Polynomial.eval_eq_sum).symm
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only
        exact congrArg (· * starRingEnd ℂ ((z : ℂ) ^ j)) (hsum_eval (z : ℂ))
      have horth' : (∫ z : Circle, φ.eval (z : ℂ) * starRingEnd ℂ ((z : ℂ) ^ j)
          ∂szegoCircleMeasure g) = 0 := by
        have h1 := horth
        simp only [circlePolyInner_def, eval_pow, eval_X] at h1
        exact h1
      rw [hconj_int, heval_eq, horth', map_zero]
    rw [hinner_conj, horth, map_zero]
  have hcoeff := congrArg (fun P : ℂ[X] ↦ P.coeff k) hconj_eq
  rw [Polynomial.coeff_map, Complex.conj_eq_iff_im] at hcoeff
  exact hcoeff

/-- Positivity of `1 + (opucPhi ν m).eval 0` and `1 - (opucPhi ν m).eval 0` for
`ν = szegoCircleMeasure g`. -/
theorem opucPhi_szego_eval_zero_bounds {g : ℝ → ℝ}
    (hsz : IsAnalyticPositiveSzegoWeight g) (m : ℕ) :
    0 < 1 + ((opucPhi (szegoCircleMeasure g) m).eval 0).re ∧
    (1 ≤ m → 0 < 1 - ((opucPhi (szegoCircleMeasure g) m).eval 0).re) := by
  obtain ⟨hfin, hsupp⟩ := szegoCircleMeasure_finite_and_infinite_support hsz
  have him : ((opucPhi (szegoCircleMeasure g) m).eval 0).im = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact opucPhi_szego_coeff_im_eq_zero hsz m 0
  cases m with
  | zero =>
    simp [opucPhi_zero]
  | succ k =>
    have hnorm : ‖(opucPhi (szegoCircleMeasure g) (k + 1)).eval 0‖ < 1 := by
      rw [eval_zero_opucPhi]
      exact norm_verblunskyAlpha_lt_one hsupp k
    have h0_eq : (opucPhi (szegoCircleMeasure g) (k + 1)).eval 0 =
        (((opucPhi (szegoCircleMeasure g) (k + 1)).eval 0).re : ℂ) :=
      Complex.ext rfl him
    have habs : |((opucPhi (szegoCircleMeasure g) (k + 1)).eval 0).re| < 1 := by
      rw [h0_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm
      exact hnorm
    rw [abs_lt] at habs
    exact ⟨by linarith, fun _ ↦ by linarith⟩

/-! ### Chebyshev Conversion for Symmetric Laurent Polynomials -/

/-- Convert a real coefficient sequence `c : ℕ → ℝ` (`c 0 + ∑_{k=1}^n c k (z^k + z^{-k})`) into the
real polynomial `C (c 0) + ∑_{k=1}^n C (2 * c k) * Chebyshev.T ℝ k`. -/
def chebyshevRealPoly (n : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  C (c 0) + ∑ k ∈ Finset.Icc 1 n, C (2 * c k) * Chebyshev.T ℝ k

theorem eval_chebyshevRealPoly_cos (n : ℕ) (c : ℕ → ℝ) (θ : ℝ) :
    (chebyshevRealPoly n c).eval (Real.cos θ) =
      c 0 + ∑ k ∈ Finset.Icc 1 n, 2 * c k * Real.cos ((k : ℝ) * θ) := by
  rw [chebyshevRealPoly, eval_add, eval_C, eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]

private lemma degree_chebyshev_T_le (m : ℕ) :
    (Chebyshev.T ℝ (m : ℤ)).degree ≤ (m : WithBot ℕ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [Polynomial.Chebyshev.T_zero]
    · simp [Polynomial.Chebyshev.T_one]
    · have hrec : Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
          2 * X * Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Chebyshev.T ℝ (k : ℤ) := by
        simp only [Nat.cast_add]
        exact Chebyshev.T_add_two (R := ℝ) (k : ℤ)
      rw [hrec]
      refine (degree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (degree_mul_le _ _).trans ?_
        have h1 : (2 * X : ℝ[X]).degree ≤ 1 := by
          rw [← C_ofNat]
          exact (degree_C_mul_X_le 2).trans (by norm_num)
        calc (2 * X : ℝ[X]).degree + (Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).degree
            ≤ (1 : WithBot ℕ) + ((k + 1 : ℕ) : WithBot ℕ) :=
              add_le_add h1 (ih (k + 1) (by omega))
          _ = ((k + 2 : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega : 1 + (k + 1) = k + 2)
      · exact (ih k (by omega)).trans (Nat.cast_le.mpr (by omega))

private lemma coeff_chebyshev_T_self (m : ℕ) :
    (Chebyshev.T ℝ (m : ℤ)).coeff m = if m = 0 then 1 else 2 ^ (m - 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [Polynomial.Chebyshev.T_zero]
    · simp [Polynomial.Chebyshev.T_one]
    · have hrec : Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
          2 * X * Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Chebyshev.T ℝ (k : ℤ) := by
        simp only [Nat.cast_add]
        exact Chebyshev.T_add_two (R := ℝ) (k : ℤ)
      rw [hrec, coeff_sub]
      have hdeg_k : (Chebyshev.T ℝ (k : ℤ)).coeff (k + 2) = 0 :=
        coeff_eq_zero_of_degree_lt
          ((degree_chebyshev_T_le k).trans_lt (Nat.cast_lt.mpr (by omega)))
      have hmul_x : (2 * X * Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).coeff (k + 2) =
          2 * (Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).coeff (k + 1) := by
        rw [mul_assoc, ← C_ofNat, coeff_C_mul, coeff_X_mul]
      rw [hmul_x, hdeg_k, sub_zero, ih (k + 1) (by omega)]
      simp [pow_succ']

theorem natDegree_chebyshevRealPoly_le (n : ℕ) (c : ℕ → ℝ) :
    (chebyshevRealPoly n c).degree ≤ (n : WithBot ℕ) := by
  refine (degree_add_le _ _).trans
    (max_le (degree_C_le.trans (Nat.cast_le.mpr (Nat.zero_le n))) ?_)
  refine (degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  refine (degree_mul_le _ _).trans ?_
  calc (C (2 * c k)).degree + (Chebyshev.T ℝ (k : ℤ)).degree
      ≤ 0 + (k : WithBot ℕ) := add_le_add degree_C_le (degree_chebyshev_T_le k)
    _ ≤ (n : WithBot ℕ) := by rw [zero_add]; exact Nat.cast_le.mpr hk_le

theorem coeff_chebyshevRealPoly_self (n : ℕ) (c : ℕ → ℝ) :
    (chebyshevRealPoly n c).coeff n = if n = 0 then c 0 else 2 ^ n * c n := by
  rw [chebyshevRealPoly, coeff_add, finsetSum_coeff]
  cases n with
  | zero =>
    simp
  | succ m =>
    rw [coeff_C_of_ne_zero (by omega), zero_add, Finset.sum_eq_single (m + 1)]
    · rw [coeff_C_mul, coeff_chebyshev_T_self (m + 1)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      ring
    · intro k hk hkne
      have hk_lt : k < m + 1 := Nat.lt_of_le_of_ne (Finset.mem_Icc.mp hk).2 hkne
      rw [coeff_C_mul, coeff_eq_zero_of_degree_lt
        ((degree_chebyshev_T_le k).trans_lt (Nat.cast_lt.mpr hk_lt)), mul_zero]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)

theorem monic_chebyshevRealPoly_of_coeff {n : ℕ} {c : ℕ → ℝ}
    (hc0 : n = 0 → c 0 = 1) (hcn : 1 ≤ n → c n = 1 / 2 ^ n) :
    (chebyshevRealPoly n c).Monic ∧ (chebyshevRealPoly n c).natDegree = n := by
  have hcoeff_one : (chebyshevRealPoly n c).coeff n = 1 := by
    rw [coeff_chebyshevRealPoly_self]
    cases n with
    | zero => simp [hc0 rfl]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [hcn (by omega)]
      field_simp
  have hne : chebyshevRealPoly n c ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hcoeff_one; exact zero_ne_one hcoeff_one
  have hdeg_le : (chebyshevRealPoly n c).natDegree ≤ n :=
    natDegree_le_of_degree_le (natDegree_chebyshevRealPoly_le n c)
  have hdeg_ge : n ≤ (chebyshevRealPoly n c).natDegree :=
    le_natDegree_of_ne_zero (by rw [hcoeff_one]; exact one_ne_zero)
  have hdeg_eq : (chebyshevRealPoly n c).natDegree = n := le_antisymm hdeg_le hdeg_ge
  refine ⟨?_, hdeg_eq⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_one]

/-! ### Uniqueness of Interval MOPS -/

private lemma intervalWeightInner_orthog_of_degree_lt {g ρ : ℝ → ℝ}
    (hρ_cont : ContinuousOn ρ (Set.Icc (-1 : ℝ) 1))
    (hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    {P : ℕ → ℝ[X]}
    (hP : IsIntervalMOPS g ρ P) {n : ℕ} {Q : ℝ[X]} (hdeg : Q.degree < (n : WithBot ℕ)) :
    intervalWeightInner g ρ Q (P n) = 0 := by
  by_cases hQ0 : Q = 0
  · subst hQ0; simp [intervalWeightInner]
  · rw [degree_eq_natDegree hQ0, Nat.cast_lt] at hdeg
    rw [Q.as_sum_range' n hdeg]
    dsimp [intervalWeightInner]
    simp only [eval_finsetSum, eval_monomial, Finset.sum_mul]
    have hint_sum : ∀ s : Finset ℕ,
        (∫ θ in (0 : ℝ)..Real.pi, ∑ k ∈ s,
          Q.coeff k * Real.cos θ ^ k * (P n).eval (Real.cos θ) * ρ (Real.cos θ) * g (Real.cos θ)) =
        ∑ k ∈ s, ∫ θ in (0 : ℝ)..Real.pi,
          Q.coeff k * Real.cos θ ^ k *
            (P n).eval (Real.cos θ) * ρ (Real.cos θ) * g (Real.cos θ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hcont_a : Continuous (fun θ : ℝ ↦
            Q.coeff a * Real.cos θ ^ a *
              (P n).eval (Real.cos θ) * ρ (Real.cos θ) * g (Real.cos θ)) :=
          ((by fun_prop : Continuous fun θ : ℝ ↦
            Q.coeff a * Real.cos θ ^ a * (P n).eval (Real.cos θ)).mul
            (hρ_cont.comp_continuous Real.continuous_cos fun θ ↦
              ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)).mul
            (hg_cont.comp_continuous Real.continuous_cos fun θ ↦
              ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
        have hcont_s : Continuous (fun θ : ℝ ↦ ∑ k ∈ s,
            Q.coeff k * Real.cos θ ^ k *
              (P n).eval (Real.cos θ) * ρ (Real.cos θ) * g (Real.cos θ)) := by
          have hterm : ∀ k : ℕ, Continuous (fun θ : ℝ ↦
              Q.coeff k * Real.cos θ ^ k *
                (P n).eval (Real.cos θ) * ρ (Real.cos θ) * g (Real.cos θ)) :=
            fun k ↦ ((by fun_prop : Continuous fun θ : ℝ ↦
              Q.coeff k * Real.cos θ ^ k * (P n).eval (Real.cos θ)).mul
              (hρ_cont.comp_continuous Real.continuous_cos fun θ ↦
                ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)).mul
              (hg_cont.comp_continuous Real.continuous_cos fun θ ↦
                ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
          clear ha ih
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert b s' hb ih' =>
            simp only [Finset.sum_insert hb]
            exact (hterm b).add ih'
        rw [intervalIntegral.integral_add (hcont_a.intervalIntegrable 0 Real.pi)
          (hcont_s.intervalIntegrable 0 Real.pi), ih]
    rw [hint_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hpull : (∫ θ in (0 : ℝ)..Real.pi,
        Q.coeff k * Real.cos θ ^ k * (P n).eval (Real.cos θ) * ρ (Real.cos θ) * g (Real.cos θ)) =
        Q.coeff k * intervalWeightInner g ρ (X ^ k) (P n) := by
      dsimp [intervalWeightInner]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [mul_assoc, mul_left_comm, mul_comm]
    rw [hpull, hP.2 n k hk_lt, mul_zero]

/-- Uniqueness of the monic orthogonal polynomial sequence on `[-1, 1]` when `g > 0` on `[-1, 1]`
and `ρ > 0` on `(-1, 1)`. -/
theorem isIntervalMOPS_unique {g ρ : ℝ → ℝ}
    (hsz : IsAnalyticPositiveSzegoWeight g)
    (hρ_cont : ContinuousOn ρ (Set.Icc (-1 : ℝ) 1))
    (hρ_pos : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < ρ x)
    {P Q : ℕ → ℝ[X]} (hP : IsIntervalMOPS g ρ P) (hQ : IsIntervalMOPS g ρ Q) :
    P = Q := by
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_Icc_of_isAnalyticPositiveSzegoWeight hsz
  obtain ⟨U, ψ, _, hIcc_U, hψ_diff, hψ_pos⟩ := hsz
  ext n : 1
  let D : ℝ[X] := P n - Q n
  have hD_deg : D.degree < (n : WithBot ℕ) := by
    have hdeg_eq : (P n).degree = (Q n).degree := by
      rw [degree_eq_natDegree (hP.1 n).1.ne_zero, degree_eq_natDegree (hQ.1 n).1.ne_zero,
        (hP.1 n).2, (hQ.1 n).2]
    have h1 := Polynomial.degree_sub_lt_left hdeg_eq (hP.1 n).1.ne_zero
      (by rw [(hP.1 n).1.leadingCoeff, (hQ.1 n).1.leadingCoeff])
    rwa [degree_eq_natDegree (hP.1 n).1.ne_zero, (hP.1 n).2] at h1
  have horth_P := intervalWeightInner_orthog_of_degree_lt hρ_cont hg_cont hP hD_deg
  have horth_Q := intervalWeightInner_orthog_of_degree_lt hρ_cont hg_cont hQ hD_deg
  have hzero : intervalWeightInner g ρ D D = 0 := by
    dsimp [intervalWeightInner] at horth_P horth_Q ⊢
    have hsub : (∫ θ in (0 : ℝ)..Real.pi,
        D.eval (Real.cos θ) * D.eval (Real.cos θ) * ρ (Real.cos θ) * g (Real.cos θ)) =
        (∫ θ in (0 : ℝ)..Real.pi,
          D.eval (Real.cos θ) * (P n).eval (Real.cos θ) * ρ (Real.cos θ) * g (Real.cos θ)) -
        (∫ θ in (0 : ℝ)..Real.pi,
          D.eval (Real.cos θ) * (Q n).eval (Real.cos θ) * ρ (Real.cos θ) * g (Real.cos θ)) := by
      rw [← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        dsimp [D]; simp only [eval_sub]; ring
      · refine Continuous.intervalIntegrable ?_ 0 Real.pi
        exact ((by fun_prop : Continuous fun θ : ℝ ↦
          D.eval (Real.cos θ) * (P n).eval (Real.cos θ)).mul
          (hρ_cont.comp_continuous Real.continuous_cos fun θ ↦
            ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩) |>.mul
          (hg_cont.comp_continuous Real.continuous_cos fun θ ↦
            ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩))
      · refine Continuous.intervalIntegrable ?_ 0 Real.pi
        exact ((by fun_prop : Continuous fun θ : ℝ ↦
          D.eval (Real.cos θ) * (Q n).eval (Real.cos θ)).mul
          (hρ_cont.comp_continuous Real.continuous_cos fun θ ↦
            ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩) |>.mul
          (hg_cont.comp_continuous Real.continuous_cos fun θ ↦
            ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩))
    rw [hsub, horth_P, horth_Q, sub_zero]
  have hcont_int : Continuous (fun θ : ℝ ↦
      D.eval (Real.cos θ) * D.eval (Real.cos θ) * ρ (Real.cos θ) * g (Real.cos θ)) :=
    ((by fun_prop : Continuous fun θ : ℝ ↦
      D.eval (Real.cos θ) * D.eval (Real.cos θ)).mul
      (hρ_cont.comp_continuous Real.continuous_cos fun θ ↦
        ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩) |>.mul
      (hg_cont.comp_continuous Real.continuous_cos fun θ ↦
        ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩))
  have hnonneg : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      0 ≤ D.eval (Real.cos θ) * D.eval (Real.cos θ) * ρ (Real.cos θ) * g (Real.cos θ) := by
    intro θ hθ
    have hcos_mem : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hρ0 : 0 ≤ ρ (Real.cos θ) := by
      rcases eq_or_lt_of_le hθ.1 with rfl | h0
      · simp only [Real.cos_zero]
        have hlim : Tendsto ρ (nhdsWithin 1 (Set.Ioo (-1 : ℝ) 1)) (nhds (ρ 1)) :=
          (hρ_cont 1 ⟨by norm_num, by norm_num⟩).mono_left
            (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
        have hnebot : (nhdsWithin (1 : ℝ) (Set.Ioo (-1 : ℝ) 1)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact ⟨by norm_num, le_rfl⟩)
        by_contra hlt
        push Not at hlt
        obtain ⟨x, hx1, hx2⟩ := hnebot.nonempty_of_mem
          (Filter.Eventually.and (hlim (Iio_mem_nhds hlt)) eventually_mem_nhdsWithin)
        rw [Set.mem_Iio] at hx1
        linarith [hρ_pos x hx2]
      · rcases eq_or_lt_of_le hθ.2 with rfl | hpi
        · simp only [Real.cos_pi]
          have hlim : Tendsto ρ (nhdsWithin (-1) (Set.Ioo (-1 : ℝ) 1)) (nhds (ρ (-1))) :=
            (hρ_cont (-1) ⟨by norm_num, by norm_num⟩).mono_left
              (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
          have hnebot : (nhdsWithin (-1 : ℝ) (Set.Ioo (-1 : ℝ) 1)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp
              (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact ⟨le_rfl, by norm_num⟩)
          by_contra hlt
          push Not at hlt
          obtain ⟨x, hx1, hx2⟩ := hnebot.nonempty_of_mem
            (Filter.Eventually.and (hlim (Iio_mem_nhds hlt)) eventually_mem_nhdsWithin)
          rw [Set.mem_Iio] at hx1
          linarith [hρ_pos x hx2]
        · have hgt : -1 < Real.cos θ := by
            have h := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hpi
            rwa [Real.cos_pi] at h
          have hlt : Real.cos θ < 1 := by
            have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2 h0
            rwa [Real.cos_zero] at h
          exact (hρ_pos (Real.cos θ) ⟨hgt, hlt⟩).le
    exact mul_nonneg (mul_nonneg (mul_self_nonneg _) hρ0) (hψ_pos (Real.cos θ) hcos_mem).2.le
  dsimp [intervalWeightInner] at hzero
  rw [intervalIntegral.integral_of_le Real.pi_pos.le] at hzero
  have hae_zero := (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ hnonneg θ ⟨hθ.1.le, hθ.2⟩)
    (hcont_int.intervalIntegrable 0 Real.pi).1).mp hzero
  have hall_zero : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      D.eval (Real.cos θ) * D.eval (Real.cos θ) * ρ (Real.cos θ) * g (Real.cos θ) = 0 := by
    intro θ₀ hθ₀
    by_contra hne0
    have hpos0 : 0 <
        D.eval (Real.cos θ₀) * D.eval (Real.cos θ₀) * ρ (Real.cos θ₀) * g (Real.cos θ₀) :=
      lt_of_le_of_ne (hnonneg θ₀ ⟨hθ₀.1.le, hθ₀.2.le⟩) (Ne.symm hne0)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.mp hcont_int.continuousAt
      ((D.eval (Real.cos θ₀) * D.eval (Real.cos θ₀) * ρ (Real.cos θ₀) * g (Real.cos θ₀)) / 2)
      (half_pos hpos0)
    let a := max 0 (θ₀ - δ / 2)
    let b := min Real.pi (θ₀ + δ / 2)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      exact ⟨⟨Real.pi_pos, by linarith [hθ₀.2]⟩, ⟨by linarith [hθ₀.1], by linarith⟩⟩
    have hsub_ioc : Set.Ioo a b ⊆ Set.Ioc (0 : ℝ) Real.pi := fun x hx ↦
      ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, le_trans hx.2.le (min_le_left _ _)⟩
    have hpos_on : ∀ x ∈ Set.Ioo a b,
        D.eval (Real.cos x) * D.eval (Real.cos x) * ρ (Real.cos x) * g (Real.cos x) ≠ 0 := by
      intro x hx
      have hdist : dist x θ₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : θ₀ - δ / 2 ≤ a := le_max_right _ _
        have h2 : b ≤ θ₀ + δ / 2 := min_le_right _ _
        constructor <;> linarith [hx.1, hx.2]
      have hval := hball hdist
      rw [Real.dist_eq, abs_lt] at hval
      linarith [hval.1]
    have hvol0 : volume (Set.Ioo a b) = 0 := by
      have hae' : ∀ᵐ x ∂volume, x ∈ Set.Ioc (0 : ℝ) Real.pi →
          D.eval (Real.cos x) * D.eval (Real.cos x) * ρ (Real.cos x) * g (Real.cos x) = 0 :=
        (ae_restrict_iff' measurableSet_Ioc).mp hae_zero
      have hsub_ae : Set.Ioo a b ⊆
          {x | ¬ (x ∈ Set.Ioc (0 : ℝ) Real.pi →
            D.eval (Real.cos x) * D.eval (Real.cos x) * ρ (Real.cos x) * g (Real.cos x) = 0)} :=
        fun x hx h_imp ↦ hpos_on x hx (h_imp (hsub_ioc hx))
      exact measure_mono_null hsub_ae hae'
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
    linarith
  have hD_zero : D = 0 := by
    by_contra hD_ne
    have hfin_roots : (D.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    have hinf_cos : ((fun θ : ℝ ↦ Real.cos θ) '' Set.Ioo (0 : ℝ) Real.pi).Infinite :=
      (Set.Ioo_infinite Real.pi_pos).image (Real.injOn_cos.mono Set.Ioo_subset_Icc_self)
    obtain ⟨x, ⟨⟨θ, hθ_oo, rfl⟩, hx_not_root⟩⟩ := (hinf_cos.sdiff hfin_roots).nonempty
    have hval0 := hall_zero θ hθ_oo
    have hcos_oo : Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
      have hgt : -1 < Real.cos θ := by
        have h := Real.cos_lt_cos_of_nonneg_of_le_pi hθ_oo.1.le le_rfl hθ_oo.2
        rwa [Real.cos_pi] at h
      have hlt : Real.cos θ < 1 := by
        have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ_oo.2.le hθ_oo.1
        rwa [Real.cos_zero] at h
      exact ⟨hgt, hlt⟩
    have hg0 : 0 < g (Real.cos θ) := (hψ_pos (Real.cos θ) ⟨hcos_oo.1.le, hcos_oo.2.le⟩).2
    have hρ0 : 0 < ρ (Real.cos θ) := hρ_pos (Real.cos θ) hcos_oo
    have hsq0 : D.eval (Real.cos θ) * D.eval (Real.cos θ) = 0 := by
      rcases mul_eq_zero.mp hval0 with h1 | hg_eq
      · rcases mul_eq_zero.mp h1 with h2 | hρ_eq
        · exact h2
        · linarith
      · linarith
    have heval0 : D.eval (Real.cos θ) = 0 := mul_self_eq_zero.mp hsq0
    exact hx_not_root (Multiset.mem_toFinset.mpr ((mem_roots hD_ne).mpr heval0))
  exact sub_eq_zero.mp hD_zero

/-! ### Helper: Circle Orthogonality of Para-Orthogonal Polynomials -/

lemma circlePolyInner_paraOrthog_X_pow {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (τ : Circle) {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m) :
    circlePolyInner μ (paraOrthogPoly μ m τ) (X ^ j) = 0 := by
  have hjm_le : j ≤ m := hjm.le
  rw [paraOrthogPoly_def, circlePolyInner_add_left, circlePolyInner_C_mul_left,
    opucPhi_orthog_X_pow hsupp m hjm]
  have hstar_orth : circlePolyInner μ (opucPhiStar μ m) (X ^ j) = 0 := by
    rw [opucPhiStar_def, circlePolyInner_def]
    have hcongr : (∫ z : Circle, (circleStar m (opucPhi μ m)).eval (z : ℂ) *
        starRingEnd ℂ ((z : ℂ) ^ j) ∂μ) =
        starRingEnd ℂ (∫ z : Circle, (opucPhi μ m).eval (z : ℂ) *
          starRingEnd ℂ ((z : ℂ) ^ (m - j)) ∂μ) := by
      have hsub : (∫ z : Circle, (circleStar m (opucPhi μ m)).eval (z : ℂ) *
          starRingEnd ℂ ((z : ℂ) ^ j) ∂μ) =
          ∫ z : Circle, starRingEnd ℂ ((opucPhi μ m).eval (z : ℂ) *
            starRingEnd ℂ ((z : ℂ) ^ (m - j))) ∂μ := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [eval_circleStar_circle m (degree_opucPhi μ m).le z]
        have hz_conj : starRingEnd ℂ (z : ℂ) = (z : ℂ)⁻¹ := by
          rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
        have hz_ne : (z : ℂ) ≠ 0 := z.coe_ne_zero
        simp only [map_mul, starRingEnd_self_apply]
        rw [map_pow, hz_conj, inv_pow]
        have hpow : (z : ℂ) ^ m * ((z : ℂ) ^ j)⁻¹ = (z : ℂ) ^ (m - j) := by
          have hexp : (m : ℤ) - (j : ℤ) = ((m - j : ℕ) : ℤ) := by omega
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz_ne, ← sub_eq_add_neg,
            hexp, zpow_natCast]
        calc (z : ℂ) ^ m * starRingEnd ℂ ((opucPhi μ m).eval (z : ℂ)) * ((z : ℂ) ^ j)⁻¹
            = ((z : ℂ) ^ m * ((z : ℂ) ^ j)⁻¹) * starRingEnd ℂ ((opucPhi μ m).eval (z : ℂ)) := by
              ring
          _ = (z : ℂ) ^ (m - j) * starRingEnd ℂ ((opucPhi μ m).eval (z : ℂ)) := by rw [hpow]
          _ = starRingEnd ℂ ((opucPhi μ m).eval (z : ℂ)) * (z : ℂ) ^ (m - j) := by ring
      rw [hsub, integral_conj]
    simp only [eval_pow, eval_X]
    rw [hcongr]
    have hinner := opucPhi_orthog_X_pow hsupp m (show m - j < m by omega)
    rw [circlePolyInner_def] at hinner
    simp only [eval_pow, eval_X] at hinner
    rw [hinner, map_zero]
  rw [hstar_orth, mul_zero, add_zero]

/-! ### The Four Szegő–García Amor Polynomial Identities (Szegő 1975; García Amor 2003) -/

lemma circle_exp_pow_add_inv (k : ℕ) (θ : ℝ) :
    (Circle.exp θ : ℂ) ^ k + ((Circle.exp θ : ℂ) ^ k)⁻¹ = (2 * Real.cos ((k : ℝ) * θ) : ℂ) := by
  have h1 : (Circle.exp θ : ℂ) ^ k = Complex.exp ((k : ℂ) * θ * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    congr 1; ring
  have h2 : ((Circle.exp θ : ℂ) ^ k)⁻¹ = Complex.exp (-((k : ℂ) * θ * Complex.I)) := by
    rw [h1, ← Complex.exp_neg]
  rw [h2, h1]
  have hcos : Complex.cos ((k : ℂ) * θ) =
      (Complex.exp ((k : ℂ) * θ * Complex.I) + Complex.exp (-((k : ℂ) * θ * Complex.I))) / 2 := by
    rw [Complex.cos, neg_mul]
  have hcos_real : Complex.cos ((k : ℂ) * θ) = (Real.cos ((k : ℝ) * θ) : ℂ) := by
    rw [show (k : ℂ) * θ = (((k : ℝ) * θ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_cos]
  rw [hcos_real] at hcos
  linear_combination -2 * hcos

lemma circle_exp_pow_sub_inv (k : ℕ) (θ : ℝ) :
    (Circle.exp θ : ℂ) ^ k - ((Circle.exp θ : ℂ) ^ k)⁻¹ =
      (2 * Complex.I * Real.sin ((k : ℝ) * θ) : ℂ) := by
  have h1 : (Circle.exp θ : ℂ) ^ k = Complex.exp ((k : ℂ) * θ * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    congr 1; ring
  have h2 : ((Circle.exp θ : ℂ) ^ k)⁻¹ = Complex.exp (-((k : ℂ) * θ * Complex.I)) := by
    rw [h1, ← Complex.exp_neg]
  rw [h2, h1]
  have hsin : Complex.sin ((k : ℂ) * θ) =
      (Complex.exp (-((k : ℂ) * θ * Complex.I)) - Complex.exp ((k : ℂ) * θ * Complex.I)) *
        Complex.I / 2 := by
    rw [Complex.sin, neg_mul]
  have hsin_real : Complex.sin ((k : ℂ) * θ) = (Real.sin ((k : ℝ) * θ) : ℂ) := by
    rw [show (k : ℂ) * θ = (((k : ℝ) * θ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_sin]
  rw [hsin_real] at hsin
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc Complex.exp ((k : ℂ) * θ * Complex.I) - Complex.exp (-((k : ℂ) * θ * Complex.I))
      = (Complex.exp (-((k : ℂ) * θ * Complex.I)) - Complex.exp ((k : ℂ) * θ * Complex.I)) *
          (Complex.I * Complex.I) := by rw [hI2]; ring
    _ = 2 * Complex.I *
          ((Complex.exp (-((k : ℂ) * θ * Complex.I)) - Complex.exp ((k : ℂ) * θ * Complex.I)) *
            Complex.I / 2) := by ring
    _ = 2 * Complex.I * (Real.sin ((k : ℝ) * θ) : ℂ) := by rw [← hsin]

lemma sum_range_two_mul_add_one {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range (2 * m + 1), f j =
      f m + ∑ k ∈ Finset.Icc 1 m, (f (m + k) + f (m - k)) := by
  induction m generalizing f with
  | zero => simp
  | succ r ih =>
    have h1 : ∑ j ∈ Finset.range (2 * (r + 1) + 1), f j =
        f 0 + (∑ j ∈ Finset.range (2 * r + 1), f (j + 1)) + f (2 * r + 2) := by
      rw [show 2 * (r + 1) + 1 = (2 * r + 2) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ']
      abel
    have h2 : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, ih (fun j ↦ f (j + 1)), h2, Finset.sum_insert (by simp)]
    have hsum_congr : ∑ k ∈ Finset.Icc 1 r, (f (r + k + 1) + f (r - k + 1)) =
        ∑ k ∈ Finset.Icc 1 r, (f (r + 1 + k) + f (r + 1 - k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := (Finset.mem_Icc.mp hk).2
      rw [show r + k + 1 = r + 1 + k by omega, show r - k + 1 = r + 1 - k by omega]
    rw [hsum_congr]
    simp only [show r + 1 + (r + 1) = 2 * r + 2 by omega, show r + 1 - (r + 1) = 0 by omega]
    abel

lemma sum_range_two_mul_add_two {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range (2 * m + 2), f j =
      ∑ k ∈ Finset.range (m + 1), (f (m + 1 + k) + f (m - k)) := by
  induction m generalizing f with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one]
    abel
  | succ r ih =>
    have h1 : ∑ j ∈ Finset.range (2 * (r + 1) + 2), f j =
        f 0 + (∑ j ∈ Finset.range (2 * r + 2), f (j + 1)) + f (2 * r + 3) := by
      rw [show 2 * (r + 1) + 2 = (2 * r + 3) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ']
      abel
    rw [h1, ih (fun j ↦ f (j + 1))]
    have hsum_congr : ∑ k ∈ Finset.range (r + 1), (f (r + 1 + k + 1) + f (r - k + 1)) =
        ∑ k ∈ Finset.range (r + 1), (f (r + 1 + 1 + k) + f (r + 1 - k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show r + 1 + k + 1 = r + 1 + 1 + k by omega, show r - k + 1 = r + 1 - k by omega]
    rw [hsum_congr, Finset.sum_range_succ (n := r + 1),
      show r + 1 + 1 + (r + 1) = 2 * r + 3 by omega, Nat.sub_self]
    abel

private lemma circle_exp_pow_add_sub_symm (m k : ℕ) (hkm : k ≤ m) (θ : ℝ) :
    (Circle.exp θ : ℂ) ^ (m + k) + (Circle.exp θ : ℂ) ^ (m - k) =
      (Circle.exp θ : ℂ) ^ m * (2 * Real.cos ((k : ℝ) * θ) : ℂ) := by
  have hz_ne : (Circle.exp θ : ℂ) ≠ 0 := (Circle.exp θ).coe_ne_zero
  have h1 : (Circle.exp θ : ℂ) ^ (m + k) = (Circle.exp θ : ℂ) ^ m * (Circle.exp θ : ℂ) ^ k :=
    pow_add _ m k
  have h2 : (Circle.exp θ : ℂ) ^ (m - k) = (Circle.exp θ : ℂ) ^ m * ((Circle.exp θ : ℂ) ^ k)⁻¹ := by
    have hexp : (m : ℤ) - (k : ℤ) = ((m - k : ℕ) : ℤ) := by omega
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz_ne,
      ← sub_eq_add_neg, hexp, zpow_natCast]
  rw [h1, h2, ← mul_add, circle_exp_pow_add_inv]

private lemma circle_exp_pow_sub_sub_symm (m k : ℕ) (hkm : k ≤ m) (θ : ℝ) :
    (Circle.exp θ : ℂ) ^ (m + k) - (Circle.exp θ : ℂ) ^ (m - k) =
      (Circle.exp θ : ℂ) ^ m * (2 * Complex.I * Real.sin ((k : ℝ) * θ) : ℂ) := by
  have hz_ne : (Circle.exp θ : ℂ) ≠ 0 := (Circle.exp θ).coe_ne_zero
  have h1 : (Circle.exp θ : ℂ) ^ (m + k) = (Circle.exp θ : ℂ) ^ m * (Circle.exp θ : ℂ) ^ k :=
    pow_add _ m k
  have h2 : (Circle.exp θ : ℂ) ^ (m - k) = (Circle.exp θ : ℂ) ^ m * ((Circle.exp θ : ℂ) ^ k)⁻¹ := by
    have hexp : (m : ℤ) - (k : ℤ) = ((m - k : ℕ) : ℤ) := by omega
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz_ne,
      ← sub_eq_add_neg, hexp, zpow_natCast]
  rw [h1, h2, ← mul_sub, circle_exp_pow_sub_inv]

/-- **Szegő identity (Szegő 1975, main.tex:239, 253)**: for `P₁` the MOPS of `dμ₁(x) = w(x) dx`
on `[-1, 1]` and `φ_m` the MOPS of `dν(θ) = (1/2) w(cos θ) |sin θ| dθ` on `Circle`,
`P₁(n, z.re) = ω_{2n}(z, 1) / (2^n (1 + φ_{2n}(0)) z^n)` for all `z : Circle`. -/
theorem szego_identity_mu1 {g : ℝ → ℝ} (hsz : IsAnalyticPositiveSzegoWeight g)
    {P₁ : ℕ → ℝ[X]} (hP₁ : IsIntervalMOPS g (fun _ ↦ 1) P₁) (n : ℕ) (z : Circle) :
    ((Polynomial.eval (z : ℂ).re (P₁ n) : ℝ) : ℂ) =
      1 / ((2 : ℂ) ^ n * (1 + (opucPhi (szegoCircleMeasure g) (2 * n)).eval 0) * (z : ℂ) ^ n) *
        (paraOrthogPoly (szegoCircleMeasure g) (2 * n) 1).eval (z : ℂ) := by
  obtain ⟨hfin, hsupp⟩ := szegoCircleMeasure_finite_and_infinite_support hsz
  let ν := szegoCircleMeasure g
  let Q : ℕ → ℝ[X] := fun m ↦
    let φm := opucPhi ν (2 * m)
    let am : ℕ → ℝ := fun j ↦ (φm.coeff j).re
    chebyshevRealPoly m fun k ↦
      if k = 0 then (2 * am m) / (2 ^ m * (1 + am 0))
      else (am (m + k) + am (m - k)) / (2 ^ m * (1 + am 0))
  have hQ_eval : ∀ (m : ℕ) (θ : ℝ),
      ((Polynomial.eval (Real.cos θ) (Q m) : ℝ) : ℂ) =
        1 / ((2 : ℂ) ^ m * (1 + (opucPhi ν (2 * m)).eval 0) * (Circle.exp θ : ℂ) ^ m) *
          (paraOrthogPoly ν (2 * m) 1).eval (Circle.exp θ : ℂ) := by
    intro m θ
    let φm := opucPhi ν (2 * m)
    let am : ℕ → ℝ := fun j ↦ (φm.coeff j).re
    have ham_eq : ∀ j : ℕ, φm.coeff j = (am j : ℂ) := fun j ↦
      Complex.ext rfl (by dsimp [am]; exact opucPhi_szego_coeff_im_eq_zero hsz (2 * m) j)
    have hdenm_pos : 0 < 1 + am 0 := by
      have h := (opucPhi_szego_eval_zero_bounds hsz (2 * m)).1
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h
      exact h
    have hdenm_ne : (1 + (φm.eval 0 : ℂ)) ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, ham_eq 0]
      exact_mod_cast hdenm_pos.ne'
    have hzm_ne : (Circle.exp θ : ℂ) ^ m ≠ 0 := pow_ne_zero m (Circle.exp θ).coe_ne_zero
    rw [one_div_mul_eq_div,
      eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num : (2 : ℂ) ≠ 0))
        hdenm_ne) hzm_ne)]
    have hdeg_m : φm.degree ≤ ((2 * m : ℕ) : WithBot ℕ) := (degree_opucPhi ν (2 * m)).le
    rw [paraOrthogPoly_def, eval_add, eval_mul, eval_C, Circle.coe_one, one_mul,
      opucPhiStar_def, eval_circleStar_circle (2 * m) hdeg_m (Circle.exp θ)]
    have hphi_sum : φm.eval (Circle.exp θ : ℂ) =
        ∑ j ∈ Finset.range (2 * m + 1), (am j : ℂ) * (Circle.exp θ : ℂ) ^ j := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_of_degree_le hdeg_m))]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [ham_eq j]
    have hstar_sum : (Circle.exp θ : ℂ) ^ (2 * m) * starRingEnd ℂ (φm.eval (Circle.exp θ : ℂ)) =
        ∑ j ∈ Finset.range (2 * m + 1), (am j : ℂ) * (Circle.exp θ : ℂ) ^ (2 * m - j) := by
      rw [hphi_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hconj_z : starRingEnd ℂ (Circle.exp θ : ℂ) = (Circle.exp θ : ℂ)⁻¹ := by
        rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
      simp only [map_mul, map_pow, Complex.conj_ofReal, hconj_z, inv_pow]
      have hz_ne : (Circle.exp θ : ℂ) ≠ 0 := (Circle.exp θ).coe_ne_zero
      have hpow : (Circle.exp θ : ℂ) ^ (2 * m) * ((Circle.exp θ : ℂ) ^ j)⁻¹ =
          (Circle.exp θ : ℂ) ^ (2 * m - j) := by
        have hexp : ((2 * m : ℕ) : ℤ) - (j : ℤ) = ((2 * m - j : ℕ) : ℤ) := by omega
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz_ne,
          ← sub_eq_add_neg, hexp, zpow_natCast]
      calc (Circle.exp θ : ℂ) ^ (2 * m) * ((am j : ℂ) * ((Circle.exp θ : ℂ) ^ j)⁻¹)
          = (am j : ℂ) * ((Circle.exp θ : ℂ) ^ (2 * m) * ((Circle.exp θ : ℂ) ^ j)⁻¹) := by ring
        _ = (am j : ℂ) * (Circle.exp θ : ℂ) ^ (2 * m - j) := by rw [hpow]
    rw [hstar_sum, hphi_sum, ← Finset.sum_add_distrib, sum_range_two_mul_add_one m]
    have hQ_eval_cos : (Q m).eval (Real.cos θ) =
        (2 * am m) / (2 ^ m * (1 + am 0)) +
          ∑ k ∈ Finset.Icc 1 m,
            2 * ((am (m + k) + am (m - k)) / (2 ^ m * (1 + am 0))) * Real.cos ((k : ℝ) * θ) := by
      have h1 := eval_chebyshevRealPoly_cos m (fun k ↦
        if k = 0 then (2 * am m) / (2 ^ m * (1 + am 0))
        else (am (m + k) + am (m - k)) / (2 ^ m * (1 + am 0))) θ
      simp only [↓reduceIte] at h1
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp [show k ≠ 0 by omega]
    rw [hQ_eval_cos, ← Polynomial.coeff_zero_eq_eval_zero, ham_eq 0]
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    have h1a : 1 + (am 0 : ℂ) ≠ 0 := by exact_mod_cast hdenm_pos.ne'
    have hden_c : (2 : ℂ) ^ m * (1 + (am 0 : ℂ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero m (by norm_num : (2 : ℂ) ≠ 0)) h1a
    have hsum_terms : (∑ k ∈ Finset.Icc 1 m,
        ((am (m + k) : ℂ) * (Circle.exp θ : ℂ) ^ (m + k) +
          (am (m + k) : ℂ) * (Circle.exp θ : ℂ) ^ (2 * m - (m + k)) +
          ((am (m - k) : ℂ) * (Circle.exp θ : ℂ) ^ (m - k) +
            (am (m - k) : ℂ) * (Circle.exp θ : ℂ) ^ (2 * m - (m - k))))) =
        (Circle.exp θ : ℂ) ^ m * ∑ k ∈ Finset.Icc 1 m,
          2 * (((am (m + k) : ℂ) + (am (m - k) : ℂ)) * (Real.cos ((k : ℝ) * θ) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      rw [show 2 * m - (m + k) = m - k by omega, show 2 * m - (m - k) = m + k by omega]
      have hid := circle_exp_pow_add_sub_symm m k hkm θ
      calc (am (m + k) : ℂ) * (Circle.exp θ : ℂ) ^ (m + k) +
            (am (m + k) : ℂ) * (Circle.exp θ : ℂ) ^ (m - k) +
            ((am (m - k) : ℂ) * (Circle.exp θ : ℂ) ^ (m - k) +
              (am (m - k) : ℂ) * (Circle.exp θ : ℂ) ^ (m + k))
          = ((am (m + k) : ℂ) + (am (m - k) : ℂ)) *
              ((Circle.exp θ : ℂ) ^ (m + k) + (Circle.exp θ : ℂ) ^ (m - k)) := by ring
        _ = (Circle.exp θ : ℂ) ^ m *
              (2 * (((am (m + k) : ℂ) + (am (m - k) : ℂ)) * (Real.cos ((k : ℝ) * θ) : ℂ))) := by
            rw [hid]; ring
    rw [hsum_terms]
    have hsum_clear : (2 : ℂ) ^ m * (1 + (am 0 : ℂ)) *
        ∑ k ∈ Finset.Icc 1 m,
          2 * (((am (m + k) : ℂ) + (am (m - k) : ℂ)) / ((2 : ℂ) ^ m * (1 + (am 0 : ℂ)))) *
            (Real.cos ((k : ℝ) * θ) : ℂ) =
        ∑ k ∈ Finset.Icc 1 m,
          2 * (((am (m + k) : ℂ) + (am (m - k) : ℂ)) * (Real.cos ((k : ℝ) * θ) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [hden_c, h1a]
    have h0_clear : (2 : ℂ) ^ m * (1 + (am 0 : ℂ)) *
        ((2 * (am m : ℂ)) / ((2 : ℂ) ^ m * (1 + (am 0 : ℂ)))) = 2 * (am m : ℂ) :=
      mul_div_cancel₀ _ hden_c
    calc (((2 * (am m : ℂ)) / ((2 : ℂ) ^ m * (1 + (am 0 : ℂ))) +
            ∑ k ∈ Finset.Icc 1 m,
              2 * (((am (m + k) : ℂ) + (am (m - k) : ℂ)) / ((2 : ℂ) ^ m * (1 + (am 0 : ℂ)))) *
                (Real.cos ((k : ℝ) * θ) : ℂ)) *
          ((2 : ℂ) ^ m * (1 + (am 0 : ℂ)) * (Circle.exp θ : ℂ) ^ m))
        = (Circle.exp θ : ℂ) ^ m *
            ((2 : ℂ) ^ m * (1 + (am 0 : ℂ)) *
                ((2 * (am m : ℂ)) / ((2 : ℂ) ^ m * (1 + (am 0 : ℂ)))) +
              (2 : ℂ) ^ m * (1 + (am 0 : ℂ)) * ∑ k ∈ Finset.Icc 1 m,
                2 * (((am (m + k) : ℂ) + (am (m - k) : ℂ)) / ((2 : ℂ) ^ m * (1 + (am 0 : ℂ)))) *
                  (Real.cos ((k : ℝ) * θ) : ℂ)) := by ring
      _ = (Circle.exp θ : ℂ) ^ m * (2 * (am m : ℂ) + ∑ k ∈ Finset.Icc 1 m,
            2 * (((am (m + k) : ℂ) + (am (m - k) : ℂ)) * (Real.cos ((k : ℝ) * θ) : ℂ))) := by
          rw [h0_clear, hsum_clear]
      _ = (am m : ℂ) * (Circle.exp θ : ℂ) ^ m + (am m : ℂ) * (Circle.exp θ : ℂ) ^ (2 * m - m) +
            (Circle.exp θ : ℂ) ^ m * ∑ k ∈ Finset.Icc 1 m,
              2 * (((am (m + k) : ℂ) + (am (m - k) : ℂ)) * (Real.cos ((k : ℝ) * θ) : ℂ)) := by
          rw [show 2 * m - m = m by omega]; ring
  have hQ_mops : IsIntervalMOPS g (fun _ ↦ 1) Q := by
    refine ⟨fun m ↦ ?_, fun m k hkm ↦ ?_⟩
    · refine monic_chebyshevRealPoly_of_coeff ?_ ?_
      · intro hm0; subst hm0; simp [opucPhi_zero]; norm_num
      · intro hm1
        simp only [show m ≠ 0 by omega, ↓reduceIte, show m + m = 2 * m by omega,
          show m - m = 0 by omega]
        have hlc : ((opucPhi ν (2 * m)).coeff (2 * m)).re = 1 := by
          have h := opucPhi_monic ν (2 * m)
          have hdeg := natDegree_eq_of_degree_eq_some (degree_opucPhi ν (2 * m))
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] at h
          rw [h, Complex.one_re]
        rw [hlc]
        have hden : 1 + ((opucPhi ν (2 * m)).coeff 0).re ≠ 0 := by
          have h := (opucPhi_szego_eval_zero_bounds hsz (2 * m)).1
          rw [← Polynomial.coeff_zero_eq_eval_zero] at h
          exact h.ne'
        field_simp [hden]
    · have hkm_le : k ≤ m := hkm.le
      have hre_inner : ((intervalWeightInner g (fun _ ↦ 1) (X ^ k) (Q m) : ℝ) : ℂ) = 0 := by
        have hsub := integral_szegoCircleMeasure_re hsz
          (Φ := fun x : ℝ ↦ x ^ k * (Q m).eval x)
          (by fun_prop : Continuous fun x : ℝ ↦ x ^ k * (Q m).eval x).continuousOn
        have h2pi : (intervalWeightInner g (fun _ ↦ 1) (X ^ k) (Q m) : ℝ) =
            (2 * Real.pi) * ∫ z : Circle, (z : ℂ).re ^ k * (Q m).eval (z : ℂ).re ∂ν := by
          dsimp [intervalWeightInner, ν]
          rw [hsub]
          simp only [eval_pow, eval_X, mul_one]
          have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi_ne]
        have h_ofReal_int :
            ((∫ z : Circle, (z : ℂ).re ^ k * (Q m).eval (z : ℂ).re ∂ν : ℝ) : ℂ) =
              ∫ z : Circle, (((z : ℂ).re ^ k * (Q m).eval (z : ℂ).re : ℝ) : ℂ) ∂ν := by
          have hcont : Continuous (fun z : Circle ↦ (z : ℂ).re ^ k * (Q m).eval (z : ℂ).re) := by
            fun_prop
          exact (Complex.ofRealCLM.integral_comp_comm
            (integrable_of_continuous_circle ν hcont)).symm
        rw [h2pi, Complex.ofReal_mul, h_ofReal_int]
        have hzero_int :
            (∫ z : Circle, (((z : ℂ).re ^ k * (Q m).eval (z : ℂ).re : ℝ) : ℂ) ∂ν) = 0 := by
          have hrew_fn :
              (fun z : Circle ↦ (((z : ℂ).re ^ k * (Q m).eval (z : ℂ).re : ℝ) : ℂ)) =
              fun z : Circle ↦
                1 / ((2 : ℂ) ^ (m + k) * (1 + (opucPhi ν (2 * m)).eval 0)) *
                  ((paraOrthogPoly ν (2 * m) 1).eval (z : ℂ) *
                    starRingEnd ℂ (((z : ℂ) + 1) ^ 0 *
                      ∑ j ∈ Finset.range (k + 1),
                        ((Nat.choose k j : ℂ) * (z : ℂ) ^ (m + k - 2 * j)))) := by
            ext z
            obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Circle.exp θ = z := by
              refine ⟨Complex.arg (z : ℂ), Subtype.ext ?_⟩
              have h1 := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
              rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
              rw [Circle.coe_exp, h1]
            subst hθ
            have hcos_eq : ((Circle.exp θ : ℂ).re : ℂ) =
                1 / 2 * ((Circle.exp θ : ℂ) + (Circle.exp θ : ℂ)⁻¹) := by
              rw [← circle_add_inv_div_two]; ring
            have hQ_z := hQ_eval m θ
            have hcos_θ : (Circle.exp θ : ℂ).re = Real.cos θ := by simp [Circle.coe_exp]
            rw [Complex.ofReal_mul, Complex.ofReal_pow, hcos_θ, hQ_z, ← hcos_θ, hcos_eq]
            have hbinom : ((Circle.exp θ : ℂ) + (Circle.exp θ : ℂ)⁻¹) ^ k =
                ((Circle.exp θ : ℂ) ^ k)⁻¹ *
                  ∑ j ∈ Finset.range (k + 1),
                    (Nat.choose k j : ℂ) * (Circle.exp θ : ℂ) ^ (2 * j) := by
              have hz_ne : (Circle.exp θ : ℂ) ≠ 0 := (Circle.exp θ).coe_ne_zero
              have h1 : (Circle.exp θ : ℂ) + (Circle.exp θ : ℂ)⁻¹ =
                  (Circle.exp θ : ℂ)⁻¹ * ((Circle.exp θ : ℂ) ^ 2 + 1) := by
                rw [mul_add, mul_one, sq, ← mul_assoc, inv_mul_cancel₀ hz_ne, one_mul]
              rw [h1, mul_pow, inv_pow, add_pow]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [one_pow, mul_one, ← pow_mul, mul_comm]
            rw [mul_pow, hbinom]
            have hconj_sum : starRingEnd ℂ (((Circle.exp θ : ℂ) + 1) ^ 0 *
                ∑ j ∈ Finset.range (k + 1),
                  (Nat.choose k j : ℂ) * (Circle.exp θ : ℂ) ^ (m + k - 2 * j)) =
                ∑ j ∈ Finset.range (k + 1),
                  (Nat.choose k j : ℂ) * ((Circle.exp θ : ℂ) ^ (m + k - 2 * j))⁻¹ := by
              simp only [pow_zero, one_mul, map_sum, map_mul, map_natCast, map_pow]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hconj_z : starRingEnd ℂ (Circle.exp θ : ℂ) = (Circle.exp θ : ℂ)⁻¹ := by
                rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
              rw [hconj_z, inv_pow]
            rw [hconj_sum]
            have hz_ne : (Circle.exp θ : ℂ) ≠ 0 := (Circle.exp θ).coe_ne_zero
            have hpow_cancel : ∀ j ∈ Finset.range (k + 1),
                ((Circle.exp θ : ℂ) ^ k)⁻¹ * (Circle.exp θ : ℂ) ^ (2 * j) *
                  ((Circle.exp θ : ℂ) ^ m)⁻¹ =
                ((Circle.exp θ : ℂ) ^ (m + k - 2 * j))⁻¹ := by
              intro j hj
              have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hexp : -(k : ℤ) + ((2 * j : ℕ) : ℤ) + -(m : ℤ) =
                  -((m + k - 2 * j : ℕ) : ℤ) := by omega
              rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
                ← zpow_neg, ← zpow_neg, ← zpow_neg, ← zpow_add₀ hz_ne, ← zpow_add₀ hz_ne,
                hexp, zpow_neg, zpow_natCast]
            rw [pow_add]
            have h2k_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
            have h2m_ne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
            have h10_ne : (1 + (opucPhi ν (2 * m)).eval 0 : ℂ) ≠ 0 := by
              have h := (opucPhi_szego_eval_zero_bounds hsz (2 * m)).1
              rw [← Polynomial.coeff_zero_eq_eval_zero] at h ⊢
              have him := opucPhi_szego_coeff_im_eq_zero hsz (2 * m) 0
              have hc : (opucPhi ν (2 * m)).coeff 0 = (((opucPhi ν (2 * m)).coeff 0).re : ℂ) :=
                Complex.ext rfl him
              rw [hc]
              exact_mod_cast h.ne'
            have hzm_ne2 : (Circle.exp θ : ℂ) ^ m ≠ 0 := pow_ne_zero m hz_ne
            have h_alg : ∀ j ∈ Finset.range (k + 1),
                (1 / 2 : ℂ) ^ k *
                  (((Circle.exp θ : ℂ) ^ k)⁻¹ *
                    ((Nat.choose k j : ℂ) * (Circle.exp θ : ℂ) ^ (2 * j))) *
                  (1 / ((2 : ℂ) ^ m * (1 + (opucPhi ν (2 * m)).eval 0) * (Circle.exp θ : ℂ) ^ m) *
                    (paraOrthogPoly ν (2 * m) 1).eval (Circle.exp θ : ℂ)) =
                1 / ((2 : ℂ) ^ m * (2 : ℂ) ^ k * (1 + (opucPhi ν (2 * m)).eval 0)) *
                  ((paraOrthogPoly ν (2 * m) 1).eval (Circle.exp θ : ℂ) *
                    ((Nat.choose k j : ℂ) * ((Circle.exp θ : ℂ) ^ (m + k - 2 * j))⁻¹)) := by
              intro j hj
              rw [one_div_pow]
              calc (1 / (2 : ℂ) ^ k) *
                    (((Circle.exp θ : ℂ) ^ k)⁻¹ *
                      ((Nat.choose k j : ℂ) * (Circle.exp θ : ℂ) ^ (2 * j))) *
                    (1 / ((2 : ℂ) ^ m * (1 + (opucPhi ν (2 * m)).eval 0) *
                      (Circle.exp θ : ℂ) ^ m) *
                      (paraOrthogPoly ν (2 * m) 1).eval (Circle.exp θ : ℂ))
                  = 1 / ((2 : ℂ) ^ m * (2 : ℂ) ^ k * (1 + (opucPhi ν (2 * m)).eval 0)) *
                      ((paraOrthogPoly ν (2 * m) 1).eval (Circle.exp θ : ℂ) *
                        ((Nat.choose k j : ℂ) *
                          (((Circle.exp θ : ℂ) ^ k)⁻¹ * (Circle.exp θ : ℂ) ^ (2 * j) *
                            ((Circle.exp θ : ℂ) ^ m)⁻¹))) := by
                    field_simp [h2k_ne, h2m_ne, h10_ne, hzm_ne2]
                _ = 1 / ((2 : ℂ) ^ m * (2 : ℂ) ^ k * (1 + (opucPhi ν (2 * m)).eval 0)) *
                      ((paraOrthogPoly ν (2 * m) 1).eval (Circle.exp θ : ℂ) *
                        ((Nat.choose k j : ℂ) * ((Circle.exp θ : ℂ) ^ (m + k - 2 * j))⁻¹)) := by
                    rw [hpow_cancel j hj]
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j hj ↦ h_alg j hj
          rw [hrew_fn, MeasureTheory.integral_const_mul, mul_eq_zero]
          right
          simp only [pow_zero, one_mul, Finset.mul_sum, map_sum, map_mul, map_natCast]
          have hint_sum : ∀ (s : Finset ℕ),
              (∫ z : Circle, ∑ j ∈ s,
                (paraOrthogPoly ν (2 * m) 1).eval (z : ℂ) *
                  ((Nat.choose k j : ℂ) * starRingEnd ℂ ((z : ℂ) ^ (m + k - 2 * j))) ∂ν) =
              ∑ j ∈ s, ∫ z : Circle,
                (paraOrthogPoly ν (2 * m) 1).eval (z : ℂ) *
                  ((Nat.choose k j : ℂ) * starRingEnd ℂ ((z : ℂ) ^ (m + k - 2 * j))) ∂ν := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              rw [MeasureTheory.integral_add
                (integrable_of_continuous_circle ν (by fun_prop))
                (integrable_of_continuous_circle ν (by fun_prop)), ih]
          rw [hint_sum]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have horth := circlePolyInner_paraOrthog_X_pow hsupp 1
            (show 1 ≤ m + k - 2 * j by omega) (show m + k - 2 * j < 2 * m by omega)
          rw [MeasureTheory.circlePolyInner_def] at horth
          simp only [eval_pow, eval_X] at horth
          have hpull : (∫ z : Circle,
              (paraOrthogPoly ν (2 * m) 1).eval (z : ℂ) *
                ((Nat.choose k j : ℂ) * starRingEnd ℂ ((z : ℂ) ^ (m + k - 2 * j))) ∂ν) =
              (Nat.choose k j : ℂ) * ∫ z : Circle,
                (paraOrthogPoly ν (2 * m) 1).eval (z : ℂ) *
                  starRingEnd ℂ ((z : ℂ) ^ (m + k - 2 * j)) ∂ν := by
            rw [← MeasureTheory.integral_const_mul]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
          rw [hpull, horth, mul_zero]
        rw [hzero_int, mul_zero]
      exact Complex.ofReal_eq_zero.mp hre_inner
  have hP₁_eq : P₁ = Q :=
    isIntervalMOPS_unique hsz continuousOn_const (fun _ _ ↦ zero_lt_one) hP₁ hQ_mops
  rw [hP₁_eq]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Circle.exp θ = z := by
    refine ⟨Complex.arg (z : ℂ), Subtype.ext ?_⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
    rw [Circle.coe_exp, h1]
  subst hθ
  have hcos_θ : (Circle.exp θ : ℂ).re = Real.cos θ := by simp [Circle.coe_exp]
  rw [hcos_θ]
  exact hQ_eval n θ

end Papers.arxiv_1705_06802


