module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohong Lan, Yimin Xiao, "Strong Local
   Nondeterminism of Spherical Fractional Brownian Motion", arXiv:1707.05021v2,
   https://arxiv.org/abs/1707.05021v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.ZonalSobolev
public import PaperLib.Probability.Distributions.GaussianConditional
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Papers.arxiv_1707_05021.PowerSpectrumBounds

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Strong Local Nondeterminism and Existence of Spherical Fractional Brownian Motion

Formalizes Section 3 of Lan and Xiao (`arXiv:1707.05021v2`):

1. **Lemma 3.1 (Eq. (17))**: Transfers `SphericalHarmonic.zonal_rkhs_lower_bound` on
   `[0, π]`-colatitude coordinates to the intrinsic spherical harmonic RKHS lower bound on
   $\mathbb{S}^2$ for any sequence `dSpec : ℕ → ℝ` satisfying the sharp $\ell^{-(2H+2)}$
   spectral bounds.
2. **Harmonic series expansion of the variogram and Eq. (20)**: Expands
   $d_{\mathbb{S}^2}(u, v)^{2H}$ in Legendre polynomials via
   `SphericalHarmonic.tsum_legendreCoeff_mul_legendre_eq`, applies the Spherical Harmonic Addition
   Theorem, and proves for every SFBM of index $0 < H < 1/2$ that
   $\mathbb{E}[(B(x) - \sum_{j=1}^n \gamma_j B(x_j))^2] =
   \pi \sum_{\ell=0}^\infty d_\ell^{\mathrm{spec}} \sum_{m=-\ell}^\ell
   \|Y_{\ell m}(x) - \sum_{j=0}^n \gamma_j Y_{\ell m}(x_j)\|^2$ with $x_0 = N$ and
   $\gamma_0 = 1 - \sum_{j=1}^n \gamma_j$.
3. **Covariance kernel positive semidefiniteness and SFBM existence (`0 < H ≤ 1/2`)**: Proves
   `isCovarianceKernel_sfbmCov` for all $0 < H \le 1/2$ (via the harmonic expansion for
   $0 < H < 1/2$ and a pointwise limit as $H \uparrow 1/2$) and constructs a canonical SFBM
   `(Ω, mΩ, P, B)` via `ProbabilityTheory.gaussianProcessLaw`, proving non-vacuity of
   `IsSphericalFractionalBrownianMotion`.
4. **Theorem 3.2 (Eq. (18))**: Proves strong local nondeterminism (both almost surely and
   in expectation) for every SFBM with $0 < H < 1/2$:
   $\mathrm{Var}(B(x) \mid B(x_1), \dots, B(x_n)) \ge K_2 \min_{0 \le k \le n}
   d_{\mathbb{S}^2}(x, x_k)^{2H}$ a.s., where $x_0 = N$.

## Main declarations

* `Papers.arxiv_1707_05021.sphericalHarmonic_rkhs_series_summable`,
  `Papers.arxiv_1707_05021.sphericalHarmonic_rkhs_lower_bound_of_sep`,
  `Papers.arxiv_1707_05021.sphericalHarmonic_rkhs_lower_bound_of_spectrum_bounds`:
  Lemma 3.1 (Eq. (17)).
* `Papers.arxiv_1707_05021.geodesicDistS2_rpow_eq_tsum_legendre`,
  `Papers.arxiv_1707_05021.tsum_angularPowerSpectrum_zero_sum_eq`,
  `Papers.arxiv_1707_05021.integral_linear_comb_sq_eq_tsum_s2Harmonic`:
  harmonic quadratic-form expansion and Eq. (20).
* `Papers.arxiv_1707_05021.isCovarianceKernel_sfbmCov`,
  `Papers.arxiv_1707_05021.exists_sfbm`: positive semidefiniteness and SFBM existence on
  $(0, 1/2]$.
* `Papers.arxiv_1707_05021.slnd_of_lt_half`,
  `Papers.arxiv_1707_05021.integral_slnd_of_lt_half`: Theorem 3.2 (Eq. (18)) on
  $0 < H < 1/2$.

## Source correspondence

* Source: Xiaohong Lan and Yimin Xiao, *Strong Local Nondeterminism of Spherical Fractional
  Brownian Motion*, `arXiv:1707.05021v2` (revised 2017-11-16; v1 2017-07-17; CC0 1.0 Public
  Domain Dedication), `main.tex`:
  - Lemma 3.1 (Eq. (17)):
    `sphericalHarmonic_rkhs_lower_bound_of_spectrum_bounds`.
  - Eq. (20): `integral_linear_comb_sq_eq_tsum_s2Harmonic`.
  - Theorem 3.2 (Eq. (18)): `slnd_of_lt_half` (sharp repair for $0 < H < 1/2$).

## Formalization notes

* Theorem 3.2 (Eq. (18)) is stated in `main.tex` for $H \in (0, 1/2]$, relying on Theorem 2.2
  (Eq. (9)) over the same interval. At the Brownian endpoint $H = 1/2$, $B(x) + B(-x) = B(-N)$
  a.s., so Theorem 3.2 fails at $H = 1/2$ (formally refuted in
  `Papers.arxiv_1707_05021.ErrataWitnesses`). The sharp theorem holds for all $0 < H < 1/2$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter SphericalHarmonic
open scoped Real Topology RealInnerProductSpace

namespace Papers.arxiv_1707_05021

-- ## Lemma 3.1: Spherical harmonic RKHS lower bound

/-- Summability of the weighted spherical harmonic RKHS series on $\mathbb{S}^2$ for any
nonnegative spectral sequence `dSpec : ℕ → ℝ` bounded above by $K_1 \ell^{-(2H+2)}$ for
$\ell \ge 1$. -/
theorem sphericalHarmonic_rkhs_series_summable {H K₁ : ℝ} (hH0 : 0 < H) (hK₁ : 0 < K₁)
    {dSpec : ℕ → ℝ} (hd_nn : ∀ ℓ : ℕ, 0 ≤ dSpec ℓ) (hd0 : dSpec 0 ≤ K₁)
    (hd_hi : ∀ ℓ : ℕ, 1 ≤ ℓ → dSpec ℓ ≤ K₁ * (ℓ : ℝ) ^ (-(2 * H + 2)))
    (n : ℕ) (x : S2) (xs : Fin n → S2) (γ : Fin n → ℝ) :
    Summable (fun ℓ : ℕ ↦ dSpec ℓ *
      ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
        ‖s2Harmonic ℓ m x - ∑ j : Fin n, (γ j : ℂ) * s2Harmonic ℓ m (xs j)‖ ^ 2) := by
  have hbase := summable_zonal_rkhs_series (s := 2 * H) (by linarith) n
    (sphereColatCoords x).1 (sphereColatCoords x).2 (sphereColatCoords_snd_mem x)
    (fun j ↦ (sphereColatCoords (xs j)).1) (fun j ↦ (sphereColatCoords (xs j)).2)
    (fun j ↦ sphereColatCoords_snd_mem (xs j)) γ
  let M : ℝ := max K₁ (K₁ * (2 : ℝ) ^ (2 * H + 2))
  have hM_nn : 0 ≤ M := by positivity
  refine Summable.of_nonneg_of_le (fun ℓ ↦ mul_nonneg (hd_nn ℓ)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (fun ℓ ↦ ?_) (hbase.mul_left M)
  have hd_le : dSpec ℓ ≤ M * (((ℓ : ℝ) + 1) ^ (-(2 * H + 2))) := by
    cases ℓ with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
      exact hd0.trans (le_max_left _ _)
    | succ m =>
      have hℓ1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hℓ_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hle2 : ((m + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hℓ1
        linarith
      have hpow : (2 * ((m + 1 : ℕ) : ℝ)) ^ (-(2 * H + 2)) ≤
          (((m + 1 : ℕ) : ℝ) + 1) ^ (-(2 * H + 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle2 (by linarith)
      have hmul : (2 * ((m + 1 : ℕ) : ℝ)) ^ (-(2 * H + 2)) =
          (2 : ℝ) ^ (-(2 * H + 2)) * ((m + 1 : ℕ) : ℝ) ^ (-(2 * H + 2)) :=
        Real.mul_rpow zero_le_two hℓ_pos.le
      have hdiv : ((m + 1 : ℕ) : ℝ) ^ (-(2 * H + 2)) ≤
          (2 : ℝ) ^ (2 * H + 2) * (((m + 1 : ℕ) : ℝ) + 1) ^ (-(2 * H + 2)) := by
        rw [hmul, Real.rpow_neg zero_le_two] at hpow
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * H + 2) := by positivity
        calc ((m + 1 : ℕ) : ℝ) ^ (-(2 * H + 2))
            = (2 : ℝ) ^ (2 * H + 2) *
                (((2 : ℝ) ^ (2 * H + 2))⁻¹ * ((m + 1 : ℕ) : ℝ) ^ (-(2 * H + 2))) := by
              field_simp [h2pos.ne']
          _ ≤ (2 : ℝ) ^ (2 * H + 2) * (((m + 1 : ℕ) : ℝ) + 1) ^ (-(2 * H + 2)) :=
              mul_le_mul_of_nonneg_left hpow h2pos.le
      calc dSpec (m + 1)
          ≤ K₁ * ((m + 1 : ℕ) : ℝ) ^ (-(2 * H + 2)) := hd_hi (m + 1) hℓ1
        _ ≤ K₁ * ((2 : ℝ) ^ (2 * H + 2) * (((m + 1 : ℕ) : ℝ) + 1) ^ (-(2 * H + 2))) :=
            mul_le_mul_of_nonneg_left hdiv hK₁.le
        _ = (K₁ * (2 : ℝ) ^ (2 * H + 2)) * (((m + 1 : ℕ) : ℝ) + 1) ^ (-(2 * H + 2)) := by ring
        _ ≤ M * (((m + 1 : ℕ) : ℝ) + 1) ^ (-(2 * H + 2)) := by
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
      ‖s2Harmonic ℓ m x - ∑ j : Fin n, (γ j : ℂ) * s2Harmonic ℓ m (xs j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simpa [s2Harmonic_def, mul_assoc] using mul_le_mul_of_nonneg_right hd_le hsum_nn

/-- Lemma 3.1 (Eq. (17)) in general separation form: for any $0 < H \le 1/2$ and any
spectral sequence `dSpec : ℕ → ℝ` satisfying two-sided $\ell^{-(2H+2)}$ bounds, there exists
$C_2 > 0$ such that the weighted spherical harmonic RKHS energy dominates $C_2 \varepsilon^{2H}$
whenever $\varepsilon \in [0, \pi]$ separates $x$ from all nodes `xs j`. -/
theorem sphericalHarmonic_rkhs_lower_bound_of_sep {H K₁ : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2)
    (hK₁ : 0 < K₁) {dSpec : ℕ → ℝ} (hd0_lo : K₁⁻¹ ≤ dSpec 0) (hd0_hi : dSpec 0 ≤ K₁)
    (hd_lo : ∀ ℓ : ℕ, 1 ≤ ℓ → K₁⁻¹ * (ℓ : ℝ) ^ (-(2 * H + 2)) ≤ dSpec ℓ)
    (hd_hi : ∀ ℓ : ℕ, 1 ≤ ℓ → dSpec ℓ ≤ K₁ * (ℓ : ℝ) ^ (-(2 * H + 2))) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (n : ℕ) (x : S2) (xs : Fin n → S2) (γ : Fin n → ℝ)
      {ε : ℝ}, 0 ≤ ε → ε ≤ π → (∀ j : Fin n, ε ≤ geodesicDistS2 x (xs j)) →
      C₂ * ε ^ (2 * H) ≤ ∑' ℓ : ℕ, dSpec ℓ *
        ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
          ‖s2Harmonic ℓ m x - ∑ j : Fin n, (γ j : ℂ) * s2Harmonic ℓ m (xs j)‖ ^ 2 := by
  obtain ⟨C, hC_pos, hC_bound⟩ := zonal_rkhs_lower_bound (s := 2 * H) (by linarith) (by linarith)
  refine ⟨C / K₁, div_pos hC_pos hK₁, fun n x xs γ {ε} hε0 hεπ hsep ↦ ?_⟩
  have hcos_sep : ∀ j : Fin n,
      sphericalCos (sphereColatCoords x).1 (sphereColatCoords x).2
        (sphereColatCoords (xs j)).1 (sphereColatCoords (xs j)).2 ≤ Real.cos ε := by
    intro j
    rw [← inner_eq_sphericalCos_sphereColatCoords, ← cos_geodesicDistS2]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hε0 (geodesicDistS2_le_pi x (xs j)) (hsep j)
  have hzonal := hC_bound n (sphereColatCoords x).1 (sphereColatCoords x).2
    (sphereColatCoords_snd_mem x) (fun j ↦ (sphereColatCoords (xs j)).1)
    (fun j ↦ (sphereColatCoords (xs j)).2) (fun j ↦ sphereColatCoords_snd_mem (xs j))
    γ hε0 hεπ hcos_sep
  have hd_nn : ∀ ℓ : ℕ, 0 ≤ dSpec ℓ := fun ℓ ↦ by
    cases ℓ with
    | zero => exact (inv_nonneg.mpr hK₁.le).trans hd0_lo
    | succ m =>
      exact (mul_nonneg (inv_nonneg.mpr hK₁.le) (by positivity)).trans (hd_lo _ (by omega))
  have hsum_z := summable_zonal_rkhs_series (s := 2 * H) (by linarith) n
    (sphereColatCoords x).1 (sphereColatCoords x).2 (sphereColatCoords_snd_mem x)
    (fun j ↦ (sphereColatCoords (xs j)).1) (fun j ↦ (sphereColatCoords (xs j)).2)
    (fun j ↦ sphereColatCoords_snd_mem (xs j)) γ
  have hsum_d := sphericalHarmonic_rkhs_series_summable hH0 hK₁ hd_nn hd0_hi hd_hi n x xs γ
  have hterm_le : ∀ ℓ : ℕ,
      (((ℓ : ℝ) + 1) ^ (-(2 * H + 2))) *
          ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
            ‖sphericalHarmonic ℓ m (sphereColatCoords x).1 (sphereColatCoords x).2 -
              ∑ j : Fin n, (γ j : ℂ) *
                sphericalHarmonic ℓ m (sphereColatCoords (xs j)).1
                  (sphereColatCoords (xs j)).2‖ ^ 2 ≤
        K₁ * (dSpec ℓ * ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
          ‖s2Harmonic ℓ m x - ∑ j : Fin n, (γ j : ℂ) * s2Harmonic ℓ m (xs j)‖ ^ 2) := by
    intro ℓ
    have hcoeff : ((ℓ : ℝ) + 1) ^ (-(2 * H + 2)) ≤ K₁ * dSpec ℓ := by
      cases ℓ with
      | zero =>
        simp only [Nat.cast_zero, zero_add, Real.one_rpow]
        calc (1 : ℝ) = K₁ * K₁⁻¹ := (mul_inv_cancel₀ hK₁.ne').symm
          _ ≤ K₁ * dSpec 0 := mul_le_mul_of_nonneg_left hd0_lo hK₁.le
      | succ m =>
        have hℓ1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
        have hℓ_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hle : (((m + 1 : ℕ) : ℝ) + 1) ^ (-(2 * H + 2)) ≤
            ((m + 1 : ℕ) : ℝ) ^ (-(2 * H + 2)) :=
          Real.rpow_le_rpow_of_nonpos hℓ_pos (by linarith) (by linarith)
        calc (((m + 1 : ℕ) : ℝ) + 1) ^ (-(2 * H + 2))
            ≤ ((m + 1 : ℕ) : ℝ) ^ (-(2 * H + 2)) := hle
          _ = K₁ * (K₁⁻¹ * ((m + 1 : ℕ) : ℝ) ^ (-(2 * H + 2))) := by
              rw [← mul_assoc, mul_inv_cancel₀ hK₁.ne', one_mul]
          _ ≤ K₁ * dSpec (m + 1) := mul_le_mul_of_nonneg_left (hd_lo (m + 1) hℓ1) hK₁.le
    have hS : 0 ≤ ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
        ‖s2Harmonic ℓ m x - ∑ j : Fin n, (γ j : ℂ) * s2Harmonic ℓ m (xs j)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simpa [s2Harmonic_def, mul_assoc] using mul_le_mul_of_nonneg_right hcoeff hS
  have htsum := hsum_z.tsum_le_tsum hterm_le (hsum_d.mul_left K₁)
  rw [tsum_mul_left] at htsum
  calc (C / K₁) * ε ^ (2 * H) = K₁⁻¹ * (C * ε ^ (2 * H)) := by ring
    _ ≤ K₁⁻¹ * (K₁ * ∑' ℓ : ℕ, dSpec ℓ * ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
          ‖s2Harmonic ℓ m x - ∑ j : Fin n, (γ j : ℂ) * s2Harmonic ℓ m (xs j)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hzonal.trans htsum) (inv_nonneg.mpr hK₁.le)
    _ = ∑' ℓ : ℕ, dSpec ℓ * ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
          ‖s2Harmonic ℓ m x - ∑ j : Fin n, (γ j : ℂ) * s2Harmonic ℓ m (xs j)‖ ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hK₁.ne', one_mul]

/-- Lemma 3.1 (Eq. (17)) of Lan and Xiao for nonempty node sets
$n \ge 1$ with $\varepsilon = \min_{1 \le k \le n} d_{\mathbb{S}^2}(x, x_k)$. -/
theorem sphericalHarmonic_rkhs_lower_bound_of_spectrum_bounds {H K₁ : ℝ} (hH0 : 0 < H)
    (hH1 : H ≤ 1 / 2) (hK₁ : 0 < K₁) {dSpec : ℕ → ℝ} (hd0_lo : K₁⁻¹ ≤ dSpec 0)
    (hd0_hi : dSpec 0 ≤ K₁)
    (hd_lo : ∀ ℓ : ℕ, 1 ≤ ℓ → K₁⁻¹ * (ℓ : ℝ) ^ (-(2 * H + 2)) ≤ dSpec ℓ)
    (hd_hi : ∀ ℓ : ℕ, 1 ≤ ℓ → dSpec ℓ ≤ K₁ * (ℓ : ℝ) ^ (-(2 * H + 2))) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {n : ℕ} (hn : 1 ≤ n) (x : S2) (xs : Fin n → S2) (γ : Fin n → ℝ),
      let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
      let ε : ℝ := Finset.univ.inf' hne (fun j ↦ geodesicDistS2 x (xs j))
      C₂ * ε ^ (2 * H) ≤ ∑' ℓ : ℕ, dSpec ℓ *
        ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
          ‖s2Harmonic ℓ m x - ∑ j : Fin n, (γ j : ℂ) * s2Harmonic ℓ m (xs j)‖ ^ 2 := by
  obtain ⟨C₂, hC₂_pos, hbound⟩ := sphericalHarmonic_rkhs_lower_bound_of_sep hH0 hH1 hK₁
    hd0_lo hd0_hi hd_lo hd_hi
  refine ⟨C₂, hC₂_pos, fun {n} hn x xs γ ↦ ?_⟩
  let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
  let ε : ℝ := Finset.univ.inf' hne (fun j ↦ geodesicDistS2 x (xs j))
  have hε0 : 0 ≤ ε := (Finset.le_inf'_iff _ _).mpr fun j _ ↦ geodesicDistS2_nonneg x (xs j)
  have hεπ : ε ≤ π := (Finset.inf'_le (fun j ↦ geodesicDistS2 x (xs j))
    (Finset.mem_univ (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩ : Fin n))).trans
    (geodesicDistS2_le_pi _ _)
  have hsep : ∀ j : Fin n, ε ≤ geodesicDistS2 x (xs j) :=
    fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
  exact hbound n x xs γ hε0 hεπ hsep

-- ## Harmonic quadratic-form identity and Eq. (20)

/-- Pointwise Legendre series expansion of $d_{\mathbb{S}^2}(u, v)^{2H}$ on
$\mathbb{S}^2 \times \mathbb{S}^2$ for $0 < H < 1/2$. -/
theorem geodesicDistS2_rpow_eq_tsum_legendre {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (u v : S2) :
    Summable (fun ℓ : ℕ ↦ ((2 * (ℓ : ℝ) + 1) / 2) * angularPowerSpectrum H ℓ *
        (Polynomial.legendre ℓ).eval ⟪(u : E3), (v : E3)⟫) ∧
      (geodesicDistS2 u v) ^ (2 * H) =
        ∑' ℓ : ℕ, ((2 * (ℓ : ℝ) + 1) / 2) * angularPowerSpectrum H ℓ *
          (Polynomial.legendre ℓ).eval ⟪(u : E3), (v : E3)⟫ := by
  let f : ℝ → ℝ := fun t ↦ (Real.arccos t) ^ (2 * H)
  have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) :=
    (Real.continuous_arccos.rpow_const (fun _ ↦ Or.inr (by positivity))).continuousOn
  have hcoeff : ∀ ℓ : ℕ, legendreCoeff f ℓ = angularPowerSpectrum H ℓ := fun ℓ ↦ by
    rw [legendreCoeff_def, angularPowerSpectrum_eq_integral_Icc hH0 ℓ]
  have hf_sum : Summable (fun ℓ : ℕ ↦ (2 * (ℓ : ℝ) + 1) * |legendreCoeff f ℓ|) := by
    simp_rw [hcoeff]
    exact summable_two_mul_add_one_mul_abs_angularPowerSpectrum hH0 hH1
  have hmem := inner_mem_Icc_of_mem_sphere u v
  refine ⟨?_, ?_⟩
  · simpa [hcoeff] using summable_legendreCoeff_mul_legendre hf_sum hmem
  · have htsum := tsum_legendreCoeff_mul_legendre_eq hf_cont hf_sum hmem
    simpa [f, geodesicDistS2_def, hcoeff] using htsum.symm

/-- For $0 < H < 1/2$ and any zero-sum weights $\sum_r \alpha_r = 0$, the variogram quadratic
form $-\frac{1}{2}\sum_{r,s} \alpha_r \alpha_s d_{\mathbb{S}^2}(z_r, z_s)^{2H}$ equals the
nonnegative spherical harmonic RKHS energy
$\pi \sum_{\ell=0}^\infty d_\ell^{\mathrm{spec}} \sum_{m=-\ell}^\ell
\bigl\|\sum_r \alpha_r Y_{\ell m}(z_r)\bigr\|^2$. -/
theorem tsum_angularPowerSpectrum_zero_sum_eq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {m : ℕ} (z : Fin m → S2) (α : Fin m → ℝ) (hsum : ∑ r : Fin m, α r = 0) :
    -(1 / 2 : ℝ) *
        ∑ r : Fin m, ∑ s : Fin m, α r * α s * (geodesicDistS2 (z r) (z s)) ^ (2 * H) =
      π * ∑' ℓ : ℕ, signedAngularPowerSpectrum H ℓ *
        ∑ q ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
          ‖∑ r : Fin m, (α r : ℂ) * s2Harmonic ℓ q (z r)‖ ^ 2 := by
  let a : Fin m → Fin m → ℕ → ℝ := fun r s ℓ ↦
    α r * α s * (((2 * (ℓ : ℝ) + 1) / 2) * angularPowerSpectrum H ℓ *
      (Polynomial.legendre ℓ).eval ⟪(z r : E3), (z s : E3)⟫)
  have ha_sum (r s : Fin m) : Summable (a r s) :=
    ((geodesicDistS2_rpow_eq_tsum_legendre hH0 hH1 (z r) (z s)).1).mul_left (α r * α s)
  have ha_eq (r s : Fin m) :
      α r * α s * (geodesicDistS2 (z r) (z s)) ^ (2 * H) = ∑' ℓ : ℕ, a r s ℓ := by
    rw [(geodesicDistS2_rpow_eq_tsum_legendre hH0 hH1 (z r) (z s)).2, tsum_mul_left]
  have hswap1 : ∑ r : Fin m, ∑ s : Fin m, ∑' ℓ : ℕ, a r s ℓ =
      ∑' ℓ : ℕ, ∑ r : Fin m, ∑ s : Fin m, a r s ℓ := by
    have hinner (r : Fin m) : ∑ s : Fin m, ∑' ℓ : ℕ, a r s ℓ =
        ∑' ℓ : ℕ, ∑ s : Fin m, a r s ℓ :=
      (Summable.tsum_finsetSum (fun s _ ↦ ha_sum r s)).symm
    simp_rw [hinner]
    exact (Summable.tsum_finsetSum (fun r _ ↦ summable_sum fun s _ ↦ ha_sum r s)).symm
  have hterm (ℓ : ℕ) :
      -(1 / 2 : ℝ) * (∑ r : Fin m, ∑ s : Fin m, a r s ℓ) =
        π * (signedAngularPowerSpectrum H ℓ *
          ∑ q ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
            ‖∑ r : Fin m, (α r : ℂ) * s2Harmonic ℓ q (z r)‖ ^ 2) := by
    cases ℓ with
    | zero =>
      have hL : ∑ r : Fin m, ∑ s : Fin m, a r s 0 = 0 := by
        have hterm0 : ∀ r s : Fin m, a r s 0 =
            ((1 / 2 : ℝ) * angularPowerSpectrum H 0) * (α r * α s) := fun r s ↦ by
          dsimp [a]
          simp only [Nat.cast_zero, mul_zero, zero_add, Polynomial.legendre_zero,
            Polynomial.eval_one, mul_one]
          ring
        simp_rw [hterm0, ← Finset.mul_sum]
        have hfac : ∑ r : Fin m, α r * ∑ s : Fin m, α s =
            (∑ r : Fin m, α r) * (∑ s : Fin m, α s) := by
          rw [Finset.sum_mul]
        rw [hfac, hsum, zero_mul, mul_zero]
      have hR : ∑ q ∈ Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ),
          ‖∑ r : Fin m, (α r : ℂ) * s2Harmonic 0 q (z r)‖ ^ 2 = 0 := by
        simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
          s2Harmonic_zero_zero, ← Finset.sum_mul, ← Complex.ofReal_sum, hsum,
          Complex.ofReal_zero, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
      rw [hL, hR, mul_zero, mul_zero, mul_zero]
    | succ k =>
      have hℓ_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      rw [signedAngularPowerSpectrum_of_ne_zero H hℓ_ne]
      apply Complex.ofReal_inj.mp
      have hadd (r s : Fin m) :
          ((((Polynomial.legendre (k + 1)).eval ⟪(z r : E3), (z s : E3)⟫ : ℝ) : ℂ)) =
            ((4 * π / (2 * ((k + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ) *
              ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
                s2Harmonic (k + 1) q (z r) * star (s2Harmonic (k + 1) q (z s)) := by
        rw [inner_eq_sphericalCos_sphereColatCoords]
        exact legendre_sphericalCos (k + 1) (sphereColatCoords (z r)).1
          (sphereColatCoords (z s)).1 (sphereColatCoords_snd_mem (z r))
          (sphereColatCoords_snd_mem (z s))
      have ha_C (r s : Fin m) : (a r s (k + 1) : ℂ) =
          (2 * (π : ℂ) * (angularPowerSpectrum H (k + 1) : ℂ)) *
            ((α r : ℂ) * (α s : ℂ) *
              ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
                s2Harmonic (k + 1) q (z r) * star (s2Harmonic (k + 1) q (z s))) := by
        dsimp [a]
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
          hadd r s]
        push_cast
        have hden : 2 * ((k : ℂ) + 1) + 1 ≠ 0 := by
          have : (2 * ((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
          exact_mod_cast this
        have hfac : ((2 * ((k : ℂ) + 1) + 1) / 2) *
            ((4 * (π : ℂ) / (2 * ((k : ℂ) + 1) + 1))) = 2 * (π : ℂ) := by
          field_simp [hden]
          ring
        calc (α r : ℂ) * (α s : ℂ) *
              (((2 * ((k : ℂ) + 1) + 1) / 2) * (angularPowerSpectrum H (k + 1) : ℂ) *
                ((4 * (π : ℂ) / (2 * ((k : ℂ) + 1) + 1)) *
                  ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
                    s2Harmonic (k + 1) q (z r) * star (s2Harmonic (k + 1) q (z s))))
            = (angularPowerSpectrum H (k + 1) : ℂ) *
                (((2 * ((k : ℂ) + 1) + 1) / 2) *
                  ((4 * (π : ℂ) / (2 * ((k : ℂ) + 1) + 1)))) *
                ((α r : ℂ) * (α s : ℂ) *
                  ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
                    s2Harmonic (k + 1) q (z r) * star (s2Harmonic (k + 1) q (z s))) := by
              ring
          _ = (2 * (π : ℂ) * (angularPowerSpectrum H (k + 1) : ℂ)) *
                ((α r : ℂ) * (α s : ℂ) *
                  ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
                    s2Harmonic (k + 1) q (z r) * star (s2Harmonic (k + 1) q (z s))) := by
              rw [hfac]; ring
      have hquad : ∑ r : Fin m, ∑ s : Fin m, ((α r : ℂ) * (α s : ℂ) *
            ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
              s2Harmonic (k + 1) q (z r) * star (s2Harmonic (k + 1) q (z s))) =
          ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
            ((‖∑ r : Fin m, (α r : ℂ) * s2Harmonic (k + 1) q (z r)‖ ^ 2 : ℝ) : ℂ) := by
        have hstep1 : ∀ r s : Fin m, (α r : ℂ) * (α s : ℂ) *
              ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
                s2Harmonic (k + 1) q (z r) * star (s2Harmonic (k + 1) q (z s)) =
            ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
              ((α r : ℂ) * s2Harmonic (k + 1) q (z r)) *
                star ((α s : ℂ) * s2Harmonic (k + 1) q (z s)) := fun r s ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
          ring
        simp_rw [hstep1]
        have hswap_r : ∑ r : Fin m, ∑ s : Fin m,
              ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
                ((α r : ℂ) * s2Harmonic (k + 1) q (z r)) *
                  star ((α s : ℂ) * s2Harmonic (k + 1) q (z s)) =
            ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
              ∑ r : Fin m, ∑ s : Fin m,
                ((α r : ℂ) * s2Harmonic (k + 1) q (z r)) *
                  star ((α s : ℂ) * s2Harmonic (k + 1) q (z s)) := by
          calc ∑ r : Fin m, ∑ s : Fin m,
                ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
                  ((α r : ℂ) * s2Harmonic (k + 1) q (z r)) *
                    star ((α s : ℂ) * s2Harmonic (k + 1) q (z s))
              = ∑ r : Fin m, ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
                  ∑ s : Fin m,
                    ((α r : ℂ) * s2Harmonic (k + 1) q (z r)) *
                      star ((α s : ℂ) * s2Harmonic (k + 1) q (z s)) := by
                refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
            _ = ∑ q ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
                  ∑ r : Fin m, ∑ s : Fin m,
                    ((α r : ℂ) * s2Harmonic (k + 1) q (z r)) *
                      star ((α s : ℂ) * s2Harmonic (k + 1) q (z s)) := Finset.sum_comm
        rw [hswap_r]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hswap_rs : ∑ r : Fin m, ∑ s : Fin m,
              ((α r : ℂ) * s2Harmonic (k + 1) q (z r)) *
                star ((α s : ℂ) * s2Harmonic (k + 1) q (z s)) =
            (∑ r : Fin m, (α r : ℂ) * s2Harmonic (k + 1) q (z r)) *
              star (∑ s : Fin m, (α s : ℂ) * s2Harmonic (k + 1) q (z s)) := by
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
        rw [hswap_rs, Complex.star_def, Complex.mul_conj']
        push_cast
        rfl
      push_cast
      simp_rw [ha_C, ← Finset.mul_sum]
      rw [hquad]
      push_cast
      ring
  calc -(1 / 2 : ℝ) *
        ∑ r : Fin m, ∑ s : Fin m, α r * α s * (geodesicDistS2 (z r) (z s)) ^ (2 * H)
      = -(1 / 2 : ℝ) * ∑ r : Fin m, ∑ s : Fin m, ∑' ℓ : ℕ, a r s ℓ := by
        congr 1
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ha_eq r s
    _ = -(1 / 2 : ℝ) * ∑' ℓ : ℕ, ∑ r : Fin m, ∑ s : Fin m, a r s ℓ := by rw [hswap1]
    _ = ∑' ℓ : ℕ, -(1 / 2 : ℝ) * ∑ r : Fin m, ∑ s : Fin m, a r s ℓ := by rw [tsum_mul_left]
    _ = ∑' ℓ : ℕ, π * (signedAngularPowerSpectrum H ℓ *
          ∑ q ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
            ‖∑ r : Fin m, (α r : ℂ) * s2Harmonic ℓ q (z r)‖ ^ 2) :=
        tsum_congr hterm
    _ = π * ∑' ℓ : ℕ, signedAngularPowerSpectrum H ℓ *
          ∑ q ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
            ‖∑ r : Fin m, (α r : ℂ) * s2Harmonic ℓ q (z r)‖ ^ 2 := tsum_mul_left

/-- Harmonic representation (Eq. (20)) for the mean squared linear prediction error of an
SFBM $B$ of index $0 < H < 1/2$:
$\mathbb{E}[(B(x) - \sum_{j=1}^n \gamma_j B(x_j))^2] =
\pi \sum_{\ell=0}^\infty d_\ell^{\mathrm{spec}} \sum_{m=-\ell}^\ell
\|Y_{\ell m}(x) - \sum_{k=0}^n \gamma_k Y_{\ell m}(x_k)\|^2$,
where $x_0 = N$ and $\gamma_0 = 1 - \sum_{j=1}^n \gamma_j$. -/
theorem integral_linear_comb_sq_eq_tsum_s2Harmonic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) {B : S2 → Ω → ℝ}
    (hB : IsSphericalFractionalBrownianMotion H B P) {n : ℕ} (x : S2) (xs : Fin n → S2)
    (γ : Fin n → ℝ) :
    let γ₀ : ℝ := 1 - ∑ j : Fin n, γ j
    let xs0 : Fin (n + 1) → S2 := Fin.cons northPole xs
    let γext : Fin (n + 1) → ℝ := Fin.cons γ₀ γ
    ∫ ω, (B x ω - ∑ j : Fin n, γ j * B (xs j) ω) ^ 2 ∂P =
      π * ∑' ℓ : ℕ, signedAngularPowerSpectrum H ℓ *
        ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
          ‖s2Harmonic ℓ m x -
            ∑ k : Fin (n + 1), (γext k : ℂ) * s2Harmonic ℓ m (xs0 k)‖ ^ 2 := by
  intro γ₀ xs0 γext
  let z : Fin (n + 2) → S2 := Fin.cons x xs0
  let α : Fin (n + 2) → ℝ := Fin.cons 1 (fun k ↦ -γext k)
  have hsum : ∑ r : Fin (n + 2), α r = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [α, Fin.cons_zero, Fin.cons_succ, Finset.sum_neg_distrib,
      Fin.sum_univ_succ, γext, γ₀]
    ring
  have hae : (fun ω ↦ (B x ω - ∑ j : Fin n, γ j * B (xs j) ω) ^ 2) =ᵐ[P]
      fun ω ↦ (∑ r : Fin (n + 2), α r * B (z r) ω) ^ 2 := by
    filter_upwards [hB.eval_northPole_ae_eq_zero] with ω hN
    have hlin : ∑ r : Fin (n + 2), α r * B (z r) ω =
        B x ω - ∑ j : Fin n, γ j * B (xs j) ω := by
      rw [Fin.sum_univ_succ]
      simp only [α, z, Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul,
        Finset.sum_neg_distrib, Fin.sum_univ_succ, xs0, γext, hN, mul_zero, zero_add]
      ring
    rw [hlin]
  have hhar (ℓ : ℕ) (m : ℤ) :
      ‖∑ r : Fin (n + 2), (α r : ℂ) * s2Harmonic ℓ m (z r)‖ ^ 2 =
        ‖s2Harmonic ℓ m x - ∑ k : Fin (n + 1), (γext k : ℂ) * s2Harmonic ℓ m (xs0 k)‖ ^ 2 := by
    have hlin : ∑ r : Fin (n + 2), (α r : ℂ) * s2Harmonic ℓ m (z r) =
        s2Harmonic ℓ m x - ∑ k : Fin (n + 1), (γext k : ℂ) * s2Harmonic ℓ m (xs0 k) := by
      rw [Fin.sum_univ_succ]
      simp only [α, z, Fin.cons_zero, Fin.cons_succ, Complex.ofReal_one, one_mul,
        Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    rw [hlin]
  rw [integral_congr_ae hae, hB.integral_linear_comb_sq_eq_variogram_sum z α hsum,
    tsum_angularPowerSpectrum_zero_sum_eq hH0 hH1 z α hsum]
  simp_rw [hhar]

-- ## Covariance kernel positive semidefiniteness and SFBM existence for $0 < H \le 1/2$

/-- The SFBM covariance kernel $K_H(x, y)$ is positive semidefinite for all Hurst indices
$0 < H \le 1/2$. -/
theorem isCovarianceKernel_sfbmCov {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) :
    IsCovarianceKernel (sfbmCov H) := by
  have hpsd_lt : ∀ {H' : ℝ}, 0 < H' → H' < 1 / 2 →
      ∀ (I : Finset S2) (v : I → ℝ),
        0 ≤ (star v) ⬝ᵥ ((Matrix.of fun x y : I ↦ sfbmCov H' x y).mulVec v) := by
    intro H' hH'0 hH'1 I v
    let n : ℕ := I.card
    let e : I ≃ Fin n := I.equivFin
    let xs : Fin n → S2 := fun j ↦ (e.symm j : S2)
    let w : Fin n → ℝ := fun j ↦ v (e.symm j)
    let z : Fin (n + 1) → S2 := Fin.cons northPole xs
    let α : Fin (n + 1) → ℝ := Fin.cons (-∑ j : Fin n, w j) w
    have hsum : ∑ r : Fin (n + 1), α r = 0 := by
      rw [Fin.sum_univ_succ]
      simp [α]
    have hquad : (star v) ⬝ᵥ ((Matrix.of fun x y : I ↦ sfbmCov H' x y).mulVec v) =
        -(1 / 2 : ℝ) * ∑ r : Fin (n + 1), ∑ s : Fin (n + 1),
          α r * α s * (geodesicDistS2 (z r) (z s)) ^ (2 * H') := by
      have hdot : (star v) ⬝ᵥ ((Matrix.of fun x y : I ↦ sfbmCov H' x y).mulVec v) =
          ∑ r : Fin n, ∑ s : Fin n, w r * w s * sfbmCov H' (xs r) (xs s) := by
        simp only [dotProduct, star_trivial, Matrix.mulVec, Matrix.of_apply]
        have hrew1 : ∑ x : I, v x * ∑ y : I, sfbmCov H' x y * v y =
            ∑ r : Fin n, v (e.symm r) * ∑ y : I, sfbmCov H' (e.symm r : S2) (y : S2) * v y :=
          (Equiv.sum_comp e.symm _).symm
        rw [hrew1]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hrew2 : ∑ y : I, sfbmCov H' (e.symm r : S2) (y : S2) * v y =
            ∑ s : Fin n, sfbmCov H' (e.symm r : S2) (e.symm s : S2) * v (e.symm s) :=
          (Equiv.sum_comp e.symm _).symm
        rw [hrew2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by dsimp [w, xs]; ring
      rw [hdot]
      rw [Fin.sum_univ_succ]
      simp_rw [Fin.sum_univ_succ]
      simp only [α, z, Fin.cons_zero, Fin.cons_succ, geodesicDistS2_self,
        Real.zero_rpow (by linarith : (2 * H') ≠ 0), mul_zero, zero_add]
      have hcross1 : ∑ s : Fin n, (-∑ j : Fin n, w j) * w s *
            (geodesicDistS2 northPole (xs s)) ^ (2 * H') =
          -(∑ j : Fin n, w j) *
            ∑ s : Fin n, w s * (geodesicDistS2 (xs s) northPole) ^ (2 * H') := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [geodesicDistS2_comm northPole (xs s)]
        ring
      have hcross2 : ∑ r : Fin n, w r * (-∑ j : Fin n, w j) *
            (geodesicDistS2 (xs r) northPole) ^ (2 * H') =
          -(∑ j : Fin n, w j) *
            ∑ r : Fin n, w r * (geodesicDistS2 (xs r) northPole) ^ (2 * H') := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      have hsplit : ∑ r : Fin n, ∑ s : Fin n, w r * w s * sfbmCov H' (xs r) (xs s) =
          (∑ j : Fin n, w j) * ∑ r : Fin n, w r * (geodesicDistS2 (xs r) northPole) ^ (2 * H') -
            (1 / 2 : ℝ) * ∑ r : Fin n, ∑ s : Fin n,
              w r * w s * (geodesicDistS2 (xs r) (xs s)) ^ (2 * H') := by
        simp only [sfbmCov_def]
        have hterm (r : Fin n) :
            ∑ s : Fin n, w r * w s * (((geodesicDistS2 (xs r) northPole) ^ (2 * H') +
              (geodesicDistS2 (xs s) northPole) ^ (2 * H') -
              (geodesicDistS2 (xs r) (xs s)) ^ (2 * H')) / 2) =
            (1 / 2 : ℝ) * (w r * (geodesicDistS2 (xs r) northPole) ^ (2 * H')) * ∑ s : Fin n, w s +
            (1 / 2 : ℝ) * w r * ∑ s : Fin n, w s * (geodesicDistS2 (xs s) northPole) ^ (2 * H') -
            (1 / 2 : ℝ) * ∑ s : Fin n, w r * w s * (geodesicDistS2 (xs r) (xs s)) ^ (2 * H') := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum]
        ring
      rw [Finset.sum_add_distrib, hcross1, hcross2, hsplit]
      ring
    rw [hquad, tsum_angularPowerSpectrum_zero_sum_eq hH'0 hH'1 z α hsum]
    refine mul_nonneg Real.pi_pos.le (tsum_nonneg fun ℓ ↦ mul_nonneg ?_
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    cases ℓ with
    | zero => exact (angularPowerSpectrum_zero_pos hH'0).le
    | succ k =>
      rw [signedAngularPowerSpectrum_of_ne_zero H' (Nat.succ_ne_zero k)]
      exact (angularPowerSpectrum_neg_of_lt_half hH'0 hH'1 (Nat.succ_le_succ (Nat.zero_le k))).le
  rw [isCovarianceKernel_iff]
  intro I
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext x y
    simp [sfbmCov_symm]
  · rcases lt_or_eq_of_le hH1 with hlt | rfl
    · exact hpsd_lt hH0 hlt I v
    · let Hseq : ℕ → ℝ := fun k ↦ 1 / 2 - 1 / ((k : ℝ) + 4)
      have hHseq_lim : Tendsto Hseq atTop (𝓝 (1 / 2 : ℝ)) := by
        have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 4)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [Hseq] using tendsto_const_nhds.sub h0
      have hdot_lim : Tendsto
          (fun k : ℕ ↦
            (star v) ⬝ᵥ ((Matrix.of fun x y : I ↦ sfbmCov (Hseq k) x y).mulVec v))
          atTop
          (𝓝 ((star v) ⬝ᵥ ((Matrix.of fun x y : I ↦ sfbmCov (1 / 2) x y).mulVec v))) := by
        simp only [dotProduct, star_trivial, Matrix.mulVec, Matrix.of_apply]
        have hsum_t : ∀ {α : Type} (s : Finset α) (f : α → ℕ → ℝ) (g : α → ℝ),
            (∀ a ∈ s, Tendsto (f a) atTop (𝓝 (g a))) →
              Tendsto (fun k : ℕ ↦ ∑ a ∈ s, f a k) atTop (𝓝 (∑ a ∈ s, g a)) := by
          intro α s f g hf
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hf a (Finset.mem_insert_self a s)).add
              (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
        refine hsum_t (α := ↥I) Finset.univ
          (fun (x : I) (k : ℕ) ↦ v x * ∑ y : I, sfbmCov (Hseq k) x.1 y.1 * v y)
          (fun (x : I) ↦ v x * ∑ y : I, sfbmCov (1 / 2) x.1 y.1 * v y) fun x _ ↦
          tendsto_const_nhds.mul (hsum_t (α := ↥I) Finset.univ
            (fun (y : I) (k : ℕ) ↦ sfbmCov (Hseq k) x.1 y.1 * v y)
            (fun (y : I) ↦ sfbmCov (1 / 2) x.1 y.1 * v y) fun y _ ↦ ?_)
        refine Tendsto.mul_const _ ?_
        have hrpow (a b : S2) : Tendsto (fun k : ℕ ↦ (geodesicDistS2 a b) ^ (2 * Hseq k))
            atTop (𝓝 ((geodesicDistS2 a b) ^ (2 * (1 / 2 : ℝ)))) :=
          tendsto_const_nhds.rpow (tendsto_const_nhds.mul hHseq_lim) (Or.inr (by norm_num))
        exact (((hrpow x.1 northPole).add (hrpow y.1 northPole)).sub (hrpow x.1 y.1)).div_const 2
      exact ge_of_tendsto hdot_lim (Eventually.of_forall fun k ↦
        hpsd_lt (by
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hlt4 : (1 : ℝ) / ((k : ℝ) + 4) ≤ 1 / 4 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          dsimp [Hseq]
          linarith)
          (by
            have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            dsimp [Hseq]
            linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 4) by positivity]) I v)

/-- Non-vacuity of Definition 2.1: for every Hurst index $H \in (0, 1/2]$, there exists a genuine
probability space `(Ω, mΩ, P)` and a stochastic process `B : S2 → Ω → ℝ` satisfying
`IsSphericalFractionalBrownianMotion H B P` (realized canonically via `gaussianProcessLaw`). -/
theorem exists_sfbm {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : S2 → Ω → ℝ),
      IsSphericalFractionalBrownianMotion H B P := by
  have hK := isCovarianceKernel_sfbmCov hH0 hH1
  let P : Measure (S2 → ℝ) := gaussianProcessLaw 0 (sfbmCov H) hK
  let B : S2 → (S2 → ℝ) → ℝ := fun x ω ↦ ω x
  have hGP : IsGaussianProcess B P := isGaussianProcess_eval_gaussianProcessLaw 0 (sfbmCov H) hK
  have hN_zero : ∀ᵐ ω ∂P, B northPole ω = 0 := by
    have hvar : Var[B northPole; P] = 0 := by
      rw [variance_eval_gaussianProcessLaw 0 (sfbmCov H) hK northPole]
      simp [sfbmCov_def, geodesicDistS2_self, Real.zero_rpow (by linarith : (2 * H) ≠ 0)]
    have hint0 : ∫ ω, B northPole ω ∂P = 0 :=
      integral_eval_gaussianProcessLaw 0 (sfbmCov H) hK northPole
    have hsq0 : ∫ ω, B northPole ω ^ 2 ∂P = 0 := by
      have h1 := variance_eq_sub (hGP.hasGaussianLaw_eval northPole).memLp_two
      rw [hvar, hint0] at h1
      simpa using h1.symm
    have hae_sq : (fun ω ↦ B northPole ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hGP.hasGaussianLaw_eval northPole).memLp_two.integrable_sq).mp hsq0
    filter_upwards [hae_sq] with ω hω
    exact sq_eq_zero_iff.mp hω
  refine ⟨S2 → ℝ, inferInstance, P, B,
    ⟨hH0, hH1, hGP, fun x ↦ measurable_pi_apply x,
      fun x ↦ integral_eval_gaussianProcessLaw 0 (sfbmCov H) hK x, hN_zero, fun x y ↦ ?_⟩⟩
  have hmem (u : S2) : MemLp (B u) 2 P := (hGP.hasGaussianLaw_eval u).memLp_two
  have hint_sq (u : S2) : ∫ ω, B u ω ^ 2 ∂P = sfbmCov H u u := by
    have h1 := variance_eq_sub (hmem u)
    have h2 : ∫ ω, B u ω ∂P = 0 := integral_eval_gaussianProcessLaw 0 (sfbmCov H) hK u
    have h3 : Var[B u; P] = sfbmCov H u u := variance_eval_gaussianProcessLaw 0 (sfbmCov H) hK u
    rw [h3, h2, zero_pow two_ne_zero, sub_zero] at h1
    simpa [B] using h1.symm
  have hint_prod : ∫ ω, B x ω * B y ω ∂P = sfbmCov H x y := by
    have h1 := covariance_eq_sub (hmem x) (hmem y)
    have h2 : ∫ ω, B x ω ∂P = 0 := integral_eval_gaussianProcessLaw 0 (sfbmCov H) hK x
    have h3 : ∫ ω, B y ω ∂P = 0 := integral_eval_gaussianProcessLaw 0 (sfbmCov H) hK y
    have h4 : cov[B x, B y; P] = sfbmCov H x y :=
      covariance_eval_gaussianProcessLaw 0 (sfbmCov H) hK x y
    rw [h4, h2, h3, mul_zero, sub_zero] at h1
    simpa [B] using h1.symm
  have hx2 : Integrable (fun ω ↦ B x ω ^ 2) P := (hmem x).integrable_sq
  have hy2 : Integrable (fun ω ↦ B y ω ^ 2) P := (hmem y).integrable_sq
  have hxy : Integrable (fun ω ↦ B x ω * B y ω) P :=
    memLp_one_iff_integrable.mp ((hmem x).mul (hmem y))
  have hsub : (fun ω ↦ (B x ω - B y ω) ^ 2) =
      fun ω ↦ (B x ω ^ 2 - 2 * (B x ω * B y ω)) + B y ω ^ 2 := by
    ext ω
    ring
  have hdiff : Integrable (fun ω ↦ B x ω ^ 2 - 2 * (B x ω * B y ω)) P :=
    hx2.sub (hxy.const_mul 2)
  rw [hsub, integral_add hdiff hy2,
    integral_sub hx2 (hxy.const_mul 2), integral_const_mul, hint_sq x, hint_sq y, hint_prod]
  simp only [sfbmCov_def, geodesicDistS2_self, Real.zero_rpow (by linarith : (2 * H) ≠ 0)]
  ring

-- ## Theorem 3.2 (Eq. (18)): Strong local nondeterminism for $0 < H < 1/2$

/-- **Theorem 3.2 (Eq. (18)) — sharp form on $0 < H < 1/2$**:
for any $0 < H < 1/2$, there exists a constant $K_2 > 0$ depending only on $H$ such that for every
SFBM `B` of index $H$, every finite tuple of nodes $x_1, \dots, x_n \in \mathbb{S}^2$ ($n \in
\mathbb{N}$, covering all $n \ge 1$), and every $x \in \mathbb{S}^2$,
$\mathrm{Var}(B(x) \mid B(x_1), \dots, B(x_n)) \ge K_2 \min_{0 \le k \le n}
d_{\mathbb{S}^2}(x, x_k)^{2H}$ almost surely, where $x_0 = N$. -/
theorem slnd_of_lt_half {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω} {B : S2 → Ω → ℝ},
        IsSphericalFractionalBrownianMotion H B P →
        ∀ {n : ℕ} (x : S2) (xs : Fin n → S2),
          let xs0 : Fin (n + 1) → S2 := Fin.cons northPole xs
          let ε : ℝ :=
            Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n + 1) ↦ geodesicDistS2 x (xs0 k))
          ∀ᵐ ω ∂P, K₂ * ε ^ (2 * H) ≤
            (Var[B x; P |
              MeasurableSpace.comap (fun ω (j : Fin n) ↦ B (xs j) ω) inferInstance]) ω := by
  obtain ⟨K₁, hK₁_pos, h0_lo, h0_hi, h_tail⟩ := signedAngularPowerSpectrum_bounds hH0 hH1
  obtain ⟨C₂, hC₂_pos, hIng⟩ := sphericalHarmonic_rkhs_lower_bound_of_sep hH0 hH1.le hK₁_pos
    h0_lo h0_hi (fun ℓ hℓ ↦ (h_tail ℓ hℓ).1) (fun ℓ hℓ ↦ (h_tail ℓ hℓ).2)
  refine ⟨π * C₂, mul_pos Real.pi_pos hC₂_pos,
    fun {Ω} {_} {P} {B} hB {n} x xs ↦ ?_⟩
  classical
  let xs0 : Fin (n + 1) → S2 := Fin.cons northPole xs
  let ε : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n + 1) ↦ geodesicDistS2 x (xs0 k))
  let I : Finset S2 := insert x (Finset.image xs Finset.univ)
  let L : (I → ℝ) →L[ℝ] ℝ × (Fin n → ℝ) :=
    ({ toFun := fun v ↦ (v ⟨x, Finset.mem_insert_self x _⟩,
         fun j ↦ v ⟨xs j, Finset.mem_insert_of_mem
           (Finset.mem_image_of_mem xs (Finset.mem_univ j))⟩)
       map_add' := fun _ _ ↦ by ext <;> rfl
       map_smul' := fun _ _ ↦ by ext <;> rfl } :
      (I → ℝ) →ₗ[ℝ] ℝ × (Fin n → ℝ)).toContinuousLinearMap
  have hXY : HasGaussianLaw (fun ω ↦ (B x ω, fun j : Fin n ↦ B (xs j) ω)) P :=
    (hB.isGaussianProcess.hasGaussianLaw I).map_fun L
  obtain ⟨γ, hγ⟩ := exists_normal_equations_sol hXY
  have hcond := condVar_ae_eq_variance_residual hXY (hB.measurable x)
    (fun j ↦ hB.measurable (xs j)) hγ
  have hres_mem : MemLp (fun ω ↦ B x ω - ∑ j : Fin n, γ j * B (xs j) ω) 2 P := by
    refine (hB.memLp_two_eval x).sub ?_
    convert memLp_finsetSum' Finset.univ fun j _ ↦ (hB.memLp_two_eval (xs j)).const_mul (γ j)
    simp
  have hres_mean : ∫ ω, (B x ω - ∑ j : Fin n, γ j * B (xs j) ω) ∂P = 0 := by
    have hint_sum : Integrable (fun ω ↦ ∑ j : Fin n, γ j * B (xs j) ω) P :=
      integrable_finsetSum Finset.univ fun j _ ↦ (hB.integrable_eval (xs j)).const_mul (γ j)
    rw [integral_sub (hB.integrable_eval x) hint_sum, hB.integral_eval x,
      integral_finsetSum Finset.univ fun j _ ↦ (hB.integrable_eval (xs j)).const_mul (γ j)]
    simp_rw [integral_const_mul, hB.integral_eval, mul_zero, Finset.sum_const_zero, sub_zero]
  have hvar_eq : Var[fun ω ↦ B x ω - ∑ j : Fin n, γ j * B (xs j) ω; P] =
      ∫ ω, (B x ω - ∑ j : Fin n, γ j * B (xs j) ω) ^ 2 ∂P :=
    variance_of_integral_eq_zero hres_mem.aemeasurable hres_mean
  let γ₀ : ℝ := 1 - ∑ j : Fin n, γ j
  let γext : Fin (n + 1) → ℝ := Fin.cons γ₀ γ
  have hEq2 := integral_linear_comb_sq_eq_tsum_s2Harmonic hH0 hH1 hB x xs γ
  have hε0 : 0 ≤ ε := (Finset.le_inf'_iff _ _).mpr fun k _ ↦ geodesicDistS2_nonneg x (xs0 k)
  have hεπ : ε ≤ π := (Finset.inf'_le (fun k ↦ geodesicDistS2 x (xs0 k))
    (Finset.mem_univ (0 : Fin (n + 1)))).trans (geodesicDistS2_le_pi _ _)
  have hsep : ∀ k : Fin (n + 1), ε ≤ geodesicDistS2 x (xs0 k) :=
    fun k ↦ Finset.inf'_le _ (Finset.mem_univ k)
  have hIng_val := hIng (n + 1) x xs0 γext hε0 hεπ hsep
  have hlower : (π * C₂) * ε ^ (2 * H) ≤
      Var[fun ω ↦ B x ω - ∑ j : Fin n, γ j * B (xs j) ω; P] := by
    rw [hvar_eq, hEq2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hIng_val Real.pi_pos.le
  filter_upwards [hcond] with ω hω
  simpa only [hω] using hlower

/-- Integrated expectation form of Theorem 3.2 (Eq. (18)) for $0 < H < 1/2$:
$K_2 \min_{0 \le k \le n} d_{\mathbb{S}^2}(x, x_k)^{2H} \le
\mathbb{E}[\mathrm{Var}(B(x) \mid B(x_1), \dots, B(x_n))]$. -/
theorem integral_slnd_of_lt_half {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω} {B : S2 → Ω → ℝ},
        IsSphericalFractionalBrownianMotion H B P →
        ∀ {n : ℕ} (x : S2) (xs : Fin n → S2),
          let xs0 : Fin (n + 1) → S2 := Fin.cons northPole xs
          let ε : ℝ :=
            Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n + 1) ↦ geodesicDistS2 x (xs0 k))
          K₂ * ε ^ (2 * H) ≤
            ∫ ω, (Var[B x; P | MeasurableSpace.comap
              (fun ω (j : Fin n) ↦ B (xs j) ω) inferInstance]) ω ∂P := by
  obtain ⟨K₂, hK₂, hslnd⟩ := slnd_of_lt_half hH0 hH1
  refine ⟨K₂, hK₂, fun {Ω} {_} {P} {B} hB {n} x xs ↦ ?_⟩
  have := hB.isProbabilityMeasure
  have hint := integral_mono_ae (integrable_const _) integrable_condVar (hslnd hB x xs)
  simpa using hint

end Papers.arxiv_1707_05021
