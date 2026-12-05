module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohong Lan, Yimin Xiao, "Strong Local
   Nondeterminism of Spherical Fractional Brownian Motion", arXiv:1707.05021v2,
   https://arxiv.org/abs/1707.05021v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Definitions and Basic Properties for Spherical Fractional Brownian Motion

Formalizes the geometric setting on the unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$
(north pole $N = (0, 0, 1)$, geodesic distance
$d_{\mathbb{S}^2}(x, y) = \arccos\langle x, y\rangle$),
the definition of spherical fractional Brownian motion (SFBM) $B = \{B(x), x \in \mathbb{S}^2\}$
with Hurst index $H \in (0, 1/2]$ (Definition 2.1), its covariance and variogram calculus, and the
angular power spectrum $\{d_\ell : \ell \in \mathbb{N}\}$ together with its polar-coordinate
integral representation.

## Main declarations

* `Papers.arxiv_1707_05021.E3`, `Papers.arxiv_1707_05021.S2`,
  `Papers.arxiv_1707_05021.northPole`, `Papers.arxiv_1707_05021.antipode`,
  `Papers.arxiv_1707_05021.geodesicDistS2`,
  `Papers.arxiv_1707_05021.geodesicDistS2_sphereParam_northPole`,
  `Papers.arxiv_1707_05021.inner_sphereParamSphere_eq_sphericalCos`,
  `Papers.arxiv_1707_05021.sphereColatCoords`, `Papers.arxiv_1707_05021.s2Harmonic`.
* `Papers.arxiv_1707_05021.IsSphericalFractionalBrownianMotion`,
  `Papers.arxiv_1707_05021.IsSphericalFractionalBrownianMotion.isProbabilityMeasure`,
  `Papers.arxiv_1707_05021.IsSphericalFractionalBrownianMotion.measurable`,
  `Papers.arxiv_1707_05021.IsSphericalFractionalBrownianMotion.variance_eval`,
  `Papers.arxiv_1707_05021.IsSphericalFractionalBrownianMotion.covariance_eval`,
  `IsSphericalFractionalBrownianMotion.integral_linear_comb_sq_eq_variogram_sum`,
  `Papers.arxiv_1707_05021.sfbmCov`.
* `Papers.arxiv_1707_05021.angularPowerSpectrum`,
  `Papers.arxiv_1707_05021.signedAngularPowerSpectrum`,
  `Papers.arxiv_1707_05021.angularPowerSpectrum_eq_integral`.

## Source correspondence

* Source: Xiaohong Lan and Yimin Xiao, *Strong Local Nondeterminism of Spherical Fractional
  Brownian Motion*, `arXiv:1707.05021v2` (revised 2017-11-16; v1 2017-07-17; CC0 1.0 Public
  Domain Dedication), `main.tex`:
  - Definition 2.1 (Eqs. (2)–(3)): `IsSphericalFractionalBrownianMotion`.
  - Eq. (7): `angularPowerSpectrum`, `signedAngularPowerSpectrum`.
  - Eq. (10): `angularPowerSpectrum_eq_integral`.

## Formalization notes

* In `main.tex` (Eq. (7)), $d_\ell$ is defined without a minus sign for $\ell \ge 1$, which makes
  $d_\ell < 0$ for $\ell \ge 1$ (e.g. $d_1 = -\pi/4$ at $H = 1/2$). We define
  `angularPowerSpectrum H ℓ` verbatim as in Eq. (7) and introduce `signedAngularPowerSpectrum H ℓ`
  ($d_0$ at $\ell = 0$, $-d_\ell$ for $\ell \ge 1$) for the positive spectral weights used in the
  Karhunen–Loève and SLND inequalities.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set SphericalHarmonic
open PaperLib.SphericalHarmonic (sphereParam sphereParamSphere sphereParam_colatitude
  exists_sphereParam_eq integral_toSphere_fin_three_real)
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_1707_05021

-- ## Spherical geometry on $\mathbb{S}^2$

/-- Ambient three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The canonical unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
abbrev S2 := Metric.sphere (0 : E3) 1

private lemma norm_northPole_vec : ‖(WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) : E3)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) : E3)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- The north pole $N = (0, 0, 1) \in \mathbb{S}^2$. -/
def northPole : S2 :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by simp [norm_northPole_vec]⟩

/-- Definitional unfolding of `northPole`. -/
lemma northPole_def :
    northPole = ⟨WithLp.toLp 2 ![0, 0, 1], by simp [norm_northPole_vec]⟩ := rfl

@[simp, grind =]
lemma northPole_apply_zero : (northPole : E3) 0 = 0 := rfl

@[simp, grind =]
lemma northPole_apply_one : (northPole : E3) 1 = 0 := rfl

@[simp, grind =]
lemma northPole_apply_two : (northPole : E3) 2 = 1 := rfl

/-- Inner product with the north pole equals the third Cartesian coordinate:
$\langle x, N \rangle = x_2$. -/
@[simp, grind =]
theorem inner_northPole_eq (x : S2) : ⟪(x : E3), (northPole : E3)⟫ = (x : E3) 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp

/-- The spherical parameterization `(0, π / 2)` (azimuth $0$, latitude $\pi/2$) evaluates to
`northPole`. -/
theorem sphereParamSphere_zero_pi_div_two : sphereParamSphere 0 (π / 2) = northPole := by
  have h : (sphereParamSphere 0 (π / 2) : E3) = (northPole : E3) := by
    have h0 : sphereParam 0 (π / 2 - 0) =
        WithLp.toLp 2 ![Real.sin 0 * Real.cos 0, Real.sin 0 * Real.sin 0, Real.cos 0] :=
      sphereParam_colatitude 0 0
    rw [sub_zero] at h0
    change sphereParam 0 (π / 2) = (northPole : E3)
    rw [h0]
    ext i
    fin_cases i <;> simp
  exact Subtype.ext h

/-- Geodesic (great-circle) distance $d_{\mathbb{S}^2}(x, y) = \arccos\langle x, y \rangle$ on
$\mathbb{S}^2$. -/
def geodesicDistS2 (x y : S2) : ℝ :=
  Real.arccos ⟪(x : E3), (y : E3)⟫

/-- Definitional unfolding of `geodesicDistS2`. -/
lemma geodesicDistS2_def (x y : S2) :
    geodesicDistS2 x y = Real.arccos ⟪(x : E3), (y : E3)⟫ := rfl

/-- Nonnegativity of `geodesicDistS2`. -/
theorem geodesicDistS2_nonneg (x y : S2) : 0 ≤ geodesicDistS2 x y :=
  Real.arccos_nonneg _

/-- Upper bound `geodesicDistS2 x y ≤ π`. -/
theorem geodesicDistS2_le_pi (x y : S2) : geodesicDistS2 x y ≤ π :=
  Real.arccos_le_pi _

/-- The inner product on $\mathbb{S}^2$ lies in $[-1, 1]$. -/
theorem inner_mem_Icc_of_mem_sphere (x y : S2) :
    ⟪(x : E3), (y : E3)⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
  have hx : ‖(x : E3)‖ = 1 := by simp
  have hy : ‖(y : E3)‖ = 1 := by simp
  have habs : |⟪(x : E3), (y : E3)⟫| ≤ 1 := by
    calc |⟪(x : E3), (y : E3)⟫| ≤ ‖(x : E3)‖ * ‖(y : E3)‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [hx, hy, mul_one]
  exact abs_le.mp habs

/-- Cosine of the geodesic distance recovers the Euclidean inner product on $\mathbb{S}^2$. -/
@[simp, grind =]
theorem cos_geodesicDistS2 (x y : S2) :
    Real.cos (geodesicDistS2 x y) = ⟪(x : E3), (y : E3)⟫ := by
  have hmem := inner_mem_Icc_of_mem_sphere x y
  exact Real.cos_arccos hmem.1 hmem.2

/-- Symmetry of `geodesicDistS2`. -/
theorem geodesicDistS2_comm (x y : S2) : geodesicDistS2 x y = geodesicDistS2 y x := by
  rw [geodesicDistS2_def, geodesicDistS2_def, real_inner_comm]

/-- Vanishing of `geodesicDistS2` on identical points. -/
@[simp, grind =]
theorem geodesicDistS2_self (x : S2) : geodesicDistS2 x x = 0 := by
  have hx : ‖(x : E3)‖ = 1 := by simp
  rw [geodesicDistS2_def, real_inner_self_eq_norm_sq, hx, one_pow, Real.arccos_one]

/-- Geodesic distance from a point with colatitude $\theta \in [0, \pi]$ and azimuth $\phi$ to the
north pole equals $\theta$. -/
theorem geodesicDistS2_sphereParam_northPole (φ : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) :
    geodesicDistS2 (sphereParamSphere φ (π / 2 - θ)) northPole = θ := by
  rw [geodesicDistS2_def, inner_northPole_eq]
  have h : (sphereParamSphere φ (π / 2 - θ) : E3) =
      WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] :=
    sphereParam_colatitude φ θ
  rw [h]
  simp only [Matrix.cons_val_two]
  exact Real.arccos_cos hθ.1 hθ.2

/-- Euclidean inner product of two spherical points parameterized by azimuth and colatitude equals
`SphericalHarmonic.sphericalCos`. -/
theorem inner_sphereParamSphere_eq_sphericalCos (φ₁ θ₁ φ₂ θ₂ : ℝ) :
    ⟪(sphereParamSphere φ₁ (π / 2 - θ₁) : E3), (sphereParamSphere φ₂ (π / 2 - θ₂) : E3)⟫ =
      sphericalCos φ₁ θ₁ φ₂ θ₂ := by
  have h1 : (sphereParamSphere φ₁ (π / 2 - θ₁) : E3) =
      WithLp.toLp 2 ![Real.sin θ₁ * Real.cos φ₁, Real.sin θ₁ * Real.sin φ₁, Real.cos θ₁] :=
    sphereParam_colatitude φ₁ θ₁
  have h2 : (sphereParamSphere φ₂ (π / 2 - θ₂) : E3) =
      WithLp.toLp 2 ![Real.sin θ₂ * Real.cos φ₂, Real.sin θ₂ * Real.sin φ₂, Real.cos θ₂] :=
    sphereParam_colatitude φ₂ θ₂
  rw [h1, h2, PiLp.inner_apply, Fin.sum_univ_three]
  simp [sphericalCos_def, Real.cos_sub]
  ring

-- ## Definition of Spherical Fractional Brownian Motion (Definition 2.1)

section SFBMDef

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A centered real-valued Gaussian random field $B = \{B(x), x \in \mathbb{S}^2\}$ on `(Ω, P)`
is a **spherical fractional Brownian motion** (SFBM) with Hurst index $H \in (0, 1/2]$ if
$B(N) = 0$ $P$-almost surely and $\mathbb{E}[(B(x) - B(y))^2] = d_{\mathbb{S}^2}(x, y)^{2H}$ for
all $x, y \in \mathbb{S}^2$. -/
structure IsSphericalFractionalBrownianMotion (H : ℝ) (B : S2 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- Positivity of the Hurst index $0 < H$. -/
  hurst_pos : 0 < H
  /-- Upper bound $H \le 1/2$ on the Hurst index. -/
  hurst_le_half : H ≤ 1 / 2
  /-- $B$ is a Gaussian random field under $P$. -/
  isGaussianProcess : IsGaussianProcess B P
  /-- Each coordinate $B(x)$ is measurable with respect to $m_\Omega$, ensuring
  $\sigma(B(x_1), \dots, B(x_n)) \le m_\Omega$ in conditional expectations and variances. -/
  measurable_eval : ∀ x : S2, Measurable (B x)
  /-- $B(x)$ is centered for every $x \in \mathbb{S}^2$. -/
  integral_eval : ∀ x : S2, ∫ ω, B x ω ∂P = 0
  /-- $B(N) = 0$ $P$-almost surely at the north pole $N$. -/
  eval_northPole_ae_eq_zero : ∀ᵐ ω ∂P, B northPole ω = 0
  /-- Variogram identity $\mathbb{E}[(B(x) - B(y))^2] = d_{\mathbb{S}^2}(x, y)^{2H}$. -/
  variogram_eval : ∀ x y : S2, ∫ ω, (B x ω - B y ω) ^ 2 ∂P = (geodesicDistS2 x y) ^ (2 * H)

namespace IsSphericalFractionalBrownianMotion

variable {H : ℝ} {B : S2 → Ω → ℝ} {P : Measure Ω}

/-- The underlying measure $P$ of an SFBM is a probability measure. -/
theorem isProbabilityMeasure (hB : IsSphericalFractionalBrownianMotion H B P) :
    IsProbabilityMeasure P :=
  hB.isGaussianProcess.isProbabilityMeasure

/-- Each coordinate $B(x)$ of an SFBM is measurable. -/
theorem measurable (hB : IsSphericalFractionalBrownianMotion H B P) (x : S2) :
    Measurable (B x) :=
  hB.measurable_eval x

/-- Each coordinate $B(x)$ of an SFBM is $P$-a.e. measurable. -/
theorem aemeasurable (hB : IsSphericalFractionalBrownianMotion H B P) (x : S2) :
    AEMeasurable (B x) P :=
  hB.isGaussianProcess.aemeasurable x

/-- Each coordinate $B(x)$ of an SFBM has a Gaussian law under $P$. -/
theorem hasGaussianLaw_eval (hB : IsSphericalFractionalBrownianMotion H B P) (x : S2) :
    HasGaussianLaw (B x) P :=
  hB.isGaussianProcess.hasGaussianLaw_eval x

/-- Each coordinate $B(x)$ of an SFBM is $P$-integrable. -/
theorem integrable_eval (hB : IsSphericalFractionalBrownianMotion H B P) (x : S2) :
    Integrable (B x) P :=
  (hB.hasGaussianLaw_eval x).integrable

/-- Each coordinate $B(x)$ of an SFBM belongs to $L^2(P)$. -/
theorem memLp_two_eval (hB : IsSphericalFractionalBrownianMotion H B P) (x : S2) :
    MemLp (B x) 2 P :=
  (hB.hasGaussianLaw_eval x).memLp_two

/-- Second moment $\mathbb{E}[B(x)^2] = d_{\mathbb{S}^2}(x, N)^{2H}$. -/
theorem integral_sq_eval (hB : IsSphericalFractionalBrownianMotion H B P) (x : S2) :
    ∫ ω, B x ω ^ 2 ∂P = (geodesicDistS2 x northPole) ^ (2 * H) := by
  have hae : (fun ω ↦ B x ω ^ 2) =ᵐ[P] fun ω ↦ (B x ω - B northPole ω) ^ 2 := by
    filter_upwards [hB.eval_northPole_ae_eq_zero] with ω hω
    simp [hω]
  rw [integral_congr_ae hae, hB.variogram_eval]

/-- Variance $\mathrm{Var}(B(x)) = d_{\mathbb{S}^2}(x, N)^{2H}$. -/
theorem variance_eval (hB : IsSphericalFractionalBrownianMotion H B P) (x : S2) :
    Var[B x; P] = (geodesicDistS2 x northPole) ^ (2 * H) := by
  have := hB.isProbabilityMeasure
  rw [variance_eq_sub (hB.memLp_two_eval x)]
  simp only [Pi.pow_apply, hB.integral_sq_eval x, hB.integral_eval x]
  ring

/-- Covariance kernel of SFBM:
$\mathrm{Cov}(B(x), B(y)) = \frac{1}{2}(d_{\mathbb{S}^2}(x, N)^{2H} +
d_{\mathbb{S}^2}(y, N)^{2H} - d_{\mathbb{S}^2}(x, y)^{2H})$. -/
theorem covariance_eval (hB : IsSphericalFractionalBrownianMotion H B P) (x y : S2) :
    cov[B x, B y; P] =
      ((geodesicDistS2 x northPole) ^ (2 * H) + (geodesicDistS2 y northPole) ^ (2 * H) -
        (geodesicDistS2 x y) ^ (2 * H)) / 2 := by
  have := hB.isProbabilityMeasure
  have hx2 : Integrable (fun ω ↦ B x ω ^ 2) P := (hB.memLp_two_eval x).integrable_sq
  have hy2 : Integrable (fun ω ↦ B y ω ^ 2) P := (hB.memLp_two_eval y).integrable_sq
  have hxy : Integrable (fun ω ↦ B x ω * B y ω) P :=
    memLp_one_iff_integrable.mp ((hB.memLp_two_eval x).mul (hB.memLp_two_eval y))
  have hcov : cov[B x, B y; P] = ∫ ω, B x ω * B y ω ∂P := by
    rw [covariance_eq_sub (hB.memLp_two_eval x) (hB.memLp_two_eval y)]
    simp only [Pi.mul_apply, hB.integral_eval x, hB.integral_eval y, mul_zero, sub_zero]
  have hvar : ∫ ω, (B x ω - B y ω) ^ 2 ∂P =
      ∫ ω, B x ω ^ 2 ∂P - 2 * ∫ ω, B x ω * B y ω ∂P + ∫ ω, B y ω ^ 2 ∂P := by
    have heq : (fun ω ↦ (B x ω - B y ω) ^ 2) =
        ((fun ω ↦ B x ω ^ 2) - fun ω ↦ 2 * (B x ω * B y ω)) + fun ω ↦ B y ω ^ 2 := by
      ext ω
      dsimp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hadd := integral_add (hx2.sub (hxy.const_mul 2)) hy2
    dsimp only [Pi.sub_apply] at hadd
    have hsub := integral_sub hx2 (hxy.const_mul 2)
    have hcm := integral_const_mul (μ := P) (2 : ℝ) (fun ω ↦ B x ω * B y ω)
    rw [heq]
    exact hadd.trans (by rw [hsub, hcm])
  rw [hB.variogram_eval x y, hB.integral_sq_eval x, hB.integral_sq_eval y] at hvar
  linarith

/-- For any finite family of points $z_0, \dots, z_{m-1} \in \mathbb{S}^2$ and weights
$\alpha_0, \dots, \alpha_{m-1} \in \mathbb{R}$ summing to zero ($\sum_r \alpha_r = 0$),
$\mathbb{E}[(\sum_r \alpha_r B(z_r))^2] =
-\frac{1}{2} \sum_{r, s} \alpha_r \alpha_s d_{\mathbb{S}^2}(z_r, z_s)^{2H}$. -/
theorem integral_linear_comb_sq_eq_variogram_sum
    (hB : IsSphericalFractionalBrownianMotion H B P) {m : ℕ} (z : Fin m → S2)
    (α : Fin m → ℝ) (hsum : ∑ r : Fin m, α r = 0) :
    ∫ ω, (∑ r : Fin m, α r * B (z r) ω) ^ 2 ∂P =
      -(1 / 2 : ℝ) *
        ∑ r : Fin m, ∑ s : Fin m, α r * α s * (geodesicDistS2 (z r) (z s)) ^ (2 * H) := by
  have := hB.isProbabilityMeasure
  have h1 : ∀ ω, (∑ r : Fin m, α r * B (z r) ω) ^ 2 =
      ∑ r : Fin m, ∑ s : Fin m, α r * α s * (B (z r) ω * B (z s) ω) := by
    intro ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hint : ∀ r s : Fin m,
      Integrable (fun ω ↦ α r * α s * (B (z r) ω * B (z s) ω)) P := by
    intro r s
    exact (memLp_one_iff_integrable.mp
      ((hB.memLp_two_eval (z r)).mul (hB.memLp_two_eval (z s)))).const_mul _
  simp_rw [h1]
  rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint r s]
  have hterm : ∀ r s : Fin m,
      ∫ ω, α r * α s * (B (z r) ω * B (z s) ω) ∂P =
        α r * α s * (((geodesicDistS2 (z r) northPole) ^ (2 * H) +
          (geodesicDistS2 (z s) northPole) ^ (2 * H) -
          (geodesicDistS2 (z r) (z s)) ^ (2 * H)) / 2) := by
    intro r s
    rw [integral_const_mul]
    have hcov : cov[B (z r), B (z s); P] = ∫ ω, B (z r) ω * B (z s) ω ∂P := by
      rw [covariance_eq_sub (hB.memLp_two_eval (z r)) (hB.memLp_two_eval (z s))]
      simp only [Pi.mul_apply, hB.integral_eval (z r), hB.integral_eval (z s), mul_zero, sub_zero]
    rw [← hcov, hB.covariance_eval]
  have hsum2 : ∑ r : Fin m, ∫ ω, ∑ s : Fin m, α r * α s * (B (z r) ω * B (z s) ω) ∂P =
      ∑ r : Fin m, ∑ s : Fin m, α r * α s * (((geodesicDistS2 (z r) northPole) ^ (2 * H) +
        (geodesicDistS2 (z s) northPole) ^ (2 * H) -
        (geodesicDistS2 (z r) (z s)) ^ (2 * H)) / 2) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum _ fun s _ ↦ hint r s]
    exact Finset.sum_congr rfl fun s _ ↦ hterm r s
  rw [hsum2]
  have hsplit : ∑ r : Fin m, ∑ s : Fin m, α r * α s *
      (((geodesicDistS2 (z r) northPole) ^ (2 * H) +
        (geodesicDistS2 (z s) northPole) ^ (2 * H) -
        (geodesicDistS2 (z r) (z s)) ^ (2 * H)) / 2) =
      (1 / 2 : ℝ) * (∑ r : Fin m, α r * (geodesicDistS2 (z r) northPole) ^ (2 * H)) *
        (∑ s : Fin m, α s) +
      (1 / 2 : ℝ) * (∑ r : Fin m, α r) *
        (∑ s : Fin m, α s * (geodesicDistS2 (z s) northPole) ^ (2 * H)) -
      (1 / 2 : ℝ) *
        ∑ r : Fin m, ∑ s : Fin m, α r * α s * (geodesicDistS2 (z r) (z s)) ^ (2 * H) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsplit, hsum]
  ring

end IsSphericalFractionalBrownianMotion

end SFBMDef

-- ## Angular power spectrum (Equations (7) and (10))

/-- The raw angular power spectrum integral $d_\ell = \frac{1}{2\pi}\int_{\mathbb{S}^2}
d_{\mathbb{S}^2}(x, N)^{2H} P_\ell(\langle x, N\rangle)\,d\sigma(x)$ (Eq. (7)). -/
def angularPowerSpectrum (H : ℝ) (ℓ : ℕ) : ℝ :=
  (1 / (2 * π)) *
    ∫ x : Metric.sphere (0 : E3) 1, (geodesicDistS2 x northPole) ^ (2 * H) *
      (Polynomial.legendre ℓ).eval ⟪(x : E3), (northPole : E3)⟫ ∂(volume : Measure E3).toSphere

/-- Definitional unfolding of `angularPowerSpectrum`. -/
lemma angularPowerSpectrum_def (H : ℝ) (ℓ : ℕ) :
    angularPowerSpectrum H ℓ = (1 / (2 * π)) *
      ∫ x : Metric.sphere (0 : E3) 1, (geodesicDistS2 x northPole) ^ (2 * H) *
        (Polynomial.legendre ℓ).eval ⟪(x : E3), (northPole : E3)⟫
        ∂(volume : Measure E3).toSphere := rfl

/-- Sign-corrected angular power spectrum $d_\ell^{\mathrm{spec}}$, equal to $d_0$ at $\ell = 0$
and $-d_\ell$ for $\ell \ge 1$ so that $d_\ell^{\mathrm{spec}} > 0$ for all $\ell \in \mathbb{N}$
and $H \in (0, 1/2)$. -/
def signedAngularPowerSpectrum (H : ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then angularPowerSpectrum H 0 else -angularPowerSpectrum H ℓ

/-- Definitional unfolding of `signedAngularPowerSpectrum`. -/
lemma signedAngularPowerSpectrum_def (H : ℝ) (ℓ : ℕ) :
    signedAngularPowerSpectrum H ℓ =
      if ℓ = 0 then angularPowerSpectrum H 0 else -angularPowerSpectrum H ℓ := rfl

@[simp, grind =]
theorem signedAngularPowerSpectrum_zero (H : ℝ) :
    signedAngularPowerSpectrum H 0 = angularPowerSpectrum H 0 := rfl

@[simp, grind =]
theorem signedAngularPowerSpectrum_of_ne_zero (H : ℝ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    signedAngularPowerSpectrum H ℓ = -angularPowerSpectrum H ℓ := by
  simp [signedAngularPowerSpectrum_def, hℓ]

/-- Spherical-coordinate reduction of the angular power spectrum (Eq. (10)):
$d_\ell = \int_0^\pi \theta^{2H} P_\ell(\cos\theta)\sin\theta\,d\theta$. -/
theorem angularPowerSpectrum_eq_integral {H : ℝ} (hH : 0 < H) (ℓ : ℕ) :
    angularPowerSpectrum H ℓ =
      ∫ θ in (0 : ℝ)..π, θ ^ (2 * H) * (Polynomial.legendre ℓ).eval (Real.cos θ) * Real.sin θ := by
  rw [angularPowerSpectrum_def]
  let g : E3 → ℝ := fun v ↦
    (Real.arccos (v 2)) ^ (2 * H) * (Polynomial.legendre ℓ).eval (v 2)
  have hg_cont : Continuous g := by
    dsimp only [g]
    have hv2 : Continuous (fun v : E3 ↦ v 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
    exact ((Real.continuous_arccos.comp hv2).rpow_const (fun _ ↦ Or.inr (by positivity))).mul
      ((Polynomial.legendre ℓ).continuous.comp hv2)
  have hsphere : (fun x : Metric.sphere (0 : E3) 1 ↦ (geodesicDistS2 x northPole) ^ (2 * H) *
      (Polynomial.legendre ℓ).eval ⟪(x : E3), (northPole : E3)⟫) =
      fun x : Metric.sphere (0 : E3) 1 ↦ g (x : E3) := by
    ext x
    simp only [g, geodesicDistS2_def, inner_northPole_eq]
  have hint_sphere : Integrable (fun x : Metric.sphere (0 : E3) 1 ↦ g (x : E3))
      (volume : Measure E3).toSphere :=
    (hg_cont.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hsphere, integral_toSphere_fin_three_real hint_sphere]
  have hinner : ∀ φ ∈ Set.Icc (-π / 2) (π / 2),
      ∫ θ in (-π)..π, g (sphereParam θ φ) =
        2 * π * ((π / 2 - φ) ^ (2 * H) * (Polynomial.legendre ℓ).eval (Real.sin φ)) := by
    intro φ hφ
    have hconst : ∀ θ : ℝ, g (sphereParam θ φ) =
        (π / 2 - φ) ^ (2 * H) * (Polynomial.legendre ℓ).eval (Real.sin φ) := by
      intro θ
      have harg : Real.arccos (Real.sin φ) = π / 2 - φ := by
        rw [← Real.cos_pi_div_two_sub, Real.arccos_cos (by linarith [hφ.2]) (by linarith [hφ.1])]
      have h2 : (sphereParam θ φ) 2 = Real.sin φ := by
        have hcol := sphereParam_colatitude θ (π / 2 - φ)
        rw [show π / 2 - (π / 2 - φ) = φ by ring] at hcol
        rw [hcol]
        simp [Real.cos_pi_div_two_sub]
      simp [g, h2, harg]
    simp_rw [hconst]
    rw [intervalIntegral.integral_const, sub_neg_eq_add, two_mul, smul_eq_mul]
    ring
  have hcongr : ∫ φ in (-π / 2)..(π / 2), Real.cos φ * ∫ θ in (-π)..π, g (sphereParam θ φ) =
      ∫ φ in (-π / 2)..(π / 2),
        (2 * π) * ((π / 2 - φ) ^ (2 * H) *
          (Polynomial.legendre ℓ).eval (Real.sin φ) * Real.cos φ) := by
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
    rw [hinner φ hφ]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ θ ^ (2 * H) * (Polynomial.legendre ℓ).eval (Real.cos θ) * Real.sin θ) (π / 2)
    (a := -π / 2) (b := π / 2)
  have htrig : (fun φ : ℝ ↦
      (π / 2 - φ) ^ (2 * H) * (Polynomial.legendre ℓ).eval (Real.cos (π / 2 - φ)) *
        Real.sin (π / 2 - φ)) =
      fun φ : ℝ ↦ (π / 2 - φ) ^ (2 * H) *
        (Polynomial.legendre ℓ).eval (Real.sin φ) * Real.cos φ := by
    ext φ
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  rw [htrig, show π / 2 - π / 2 = 0 by ring, show π / 2 - -π / 2 = π by ring] at hsub
  rw [hsub]
  field_simp [Real.pi_ne_zero]

-- ## Antipodal symmetry, covariance kernel, and spherical harmonic coordinates on $\mathbb{S}^2$

/-- Antipodal map $x \mapsto -x$ on $\mathbb{S}^2$. -/
def antipode (x : S2) : S2 :=
  ⟨-(x : E3), by simp⟩

/-- Definitional unfolding of `antipode`. -/
lemma antipode_def (x : S2) : (antipode x : E3) = -(x : E3) := rfl

@[simp, grind =]
theorem antipode_coe (x : S2) : (antipode x : E3) = -(x : E3) := rfl

/-- Antipodal reflection complements geodesic distance:
$d_{\mathbb{S}^2}(-x, y) = \pi - d_{\mathbb{S}^2}(x, y)$. -/
theorem geodesicDistS2_antipode_left (x y : S2) :
    geodesicDistS2 (antipode x) y = π - geodesicDistS2 x y := by
  rw [geodesicDistS2_def, geodesicDistS2_def, antipode_coe, inner_neg_left, Real.arccos_neg]

/-- Antipodal reflection complements geodesic distance on the right:
$d_{\mathbb{S}^2}(x, -y) = \pi - d_{\mathbb{S}^2}(x, y)$. -/
theorem geodesicDistS2_antipode_right (x y : S2) :
    geodesicDistS2 x (antipode y) = π - geodesicDistS2 x y := by
  rw [geodesicDistS2_comm, geodesicDistS2_antipode_left, geodesicDistS2_comm]

/-- Geodesic distance between antipodal points equals $\pi$. -/
@[simp, grind =]
theorem geodesicDistS2_antipode_self (x : S2) : geodesicDistS2 x (antipode x) = π := by
  rw [geodesicDistS2_antipode_right, geodesicDistS2_self, sub_zero]

/-- Antipodal symmetry preserves geodesic distance. -/
theorem geodesicDistS2_antipode_antipode (x y : S2) :
    geodesicDistS2 (antipode x) (antipode y) = geodesicDistS2 x y := by
  rw [geodesicDistS2_def, geodesicDistS2_def, antipode_coe, antipode_coe, inner_neg_neg]

/-- The SFBM covariance kernel
$K_H(x, y) = \frac{1}{2}(d_{\mathbb{S}^2}(x, N)^{2H} + d_{\mathbb{S}^2}(y, N)^{2H} -
d_{\mathbb{S}^2}(x, y)^{2H})$. -/
def sfbmCov (H : ℝ) (x y : S2) : ℝ :=
  ((geodesicDistS2 x northPole) ^ (2 * H) + (geodesicDistS2 y northPole) ^ (2 * H) -
    (geodesicDistS2 x y) ^ (2 * H)) / 2

/-- Definitional unfolding of `sfbmCov`. -/
lemma sfbmCov_def (H : ℝ) (x y : S2) :
    sfbmCov H x y =
      ((geodesicDistS2 x northPole) ^ (2 * H) + (geodesicDistS2 y northPole) ^ (2 * H) -
        (geodesicDistS2 x y) ^ (2 * H)) / 2 := rfl

/-- Symmetry of `sfbmCov`. -/
theorem sfbmCov_symm (H : ℝ) (x y : S2) : sfbmCov H x y = sfbmCov H y x := by
  rw [sfbmCov_def, sfbmCov_def, geodesicDistS2_comm x y]
  ring

/-- Every point $x \in \mathbb{S}^2$ admits spherical azimuth-colatitude coordinates
$(\theta, \psi) \in \mathbb{R} \times [0, \pi]$. -/
theorem exists_sphereColatCoords (x : S2) :
    ∃ p : ℝ × ℝ, p.2 ∈ Set.Icc 0 π ∧ sphereParamSphere p.1 (π / 2 - p.2) = x := by
  have hx : ‖(x : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  obtain ⟨θ, _, φ, hφ, hparam⟩ := exists_sphereParam_eq hx
  refine ⟨(θ, π / 2 - φ), ⟨by linarith [hφ.2], by linarith [hφ.1]⟩, ?_⟩
  ext i
  change (sphereParam θ (π / 2 - (π / 2 - φ))) i = (x : E3) i
  rw [show π / 2 - (π / 2 - φ) = φ by ring, hparam]

/-- Canonical azimuth-colatitude coordinates $(\theta, \psi) \in \mathbb{R} \times [0, \pi]$ for
any point $x \in \mathbb{S}^2$. -/
def sphereColatCoords (x : S2) : ℝ × ℝ :=
  Classical.choose (exists_sphereColatCoords x)

/-- The colatitude coordinate `(sphereColatCoords x).2` lies in `[0, π]`. -/
theorem sphereColatCoords_snd_mem (x : S2) : (sphereColatCoords x).2 ∈ Set.Icc 0 π :=
  (Classical.choose_spec (exists_sphereColatCoords x)).1

/-- Recovering $x \in \mathbb{S}^2$ from `sphereColatCoords x`. -/
@[simp, grind =]
theorem sphereParamSphere_sphereColatCoords (x : S2) :
    sphereParamSphere (sphereColatCoords x).1 (π / 2 - (sphereColatCoords x).2) = x :=
  (Classical.choose_spec (exists_sphereColatCoords x)).2

/-- Euclidean inner product on $\mathbb{S}^2$ expressed in canonical colatitude coordinates. -/
theorem inner_eq_sphericalCos_sphereColatCoords (x y : S2) :
    ⟪(x : E3), (y : E3)⟫ =
      sphericalCos (sphereColatCoords x).1 (sphereColatCoords x).2
        (sphereColatCoords y).1 (sphereColatCoords y).2 := by
  calc ⟪(x : E3), (y : E3)⟫
      = ⟪(sphereParamSphere (sphereColatCoords x).1 (π / 2 - (sphereColatCoords x).2) : E3),
          (sphereParamSphere (sphereColatCoords y).1 (π / 2 - (sphereColatCoords y).2) : E3)⟫ := by
          rw [sphereParamSphere_sphereColatCoords, sphereParamSphere_sphereColatCoords]
    _ = sphericalCos (sphereColatCoords x).1 (sphereColatCoords x).2
          (sphereColatCoords y).1 (sphereColatCoords y).2 :=
        inner_sphereParamSphere_eq_sphericalCos _ _ _ _

/-- Complex spherical harmonic $Y_{\ell m}(x)$ evaluated on $\mathbb{S}^2$ via
`sphereColatCoords`. -/
def s2Harmonic (ℓ : ℕ) (m : ℤ) (x : S2) : ℂ :=
  sphericalHarmonic ℓ m (sphereColatCoords x).1 (sphereColatCoords x).2

/-- Definitional unfolding of `s2Harmonic`. -/
lemma s2Harmonic_def (ℓ : ℕ) (m : ℤ) (x : S2) :
    s2Harmonic ℓ m x = sphericalHarmonic ℓ m (sphereColatCoords x).1 (sphereColatCoords x).2 := rfl

/-- Degree-zero spherical harmonic $Y_{00}(x) = (4\pi)^{-1/2}$ is constant on $\mathbb{S}^2$. -/
theorem s2Harmonic_zero_zero (x : S2) :
    s2Harmonic 0 0 x = ((Real.sqrt (1 / (4 * π)) : ℝ) : ℂ) := by
  rw [s2Harmonic_def, sphericalHarmonic_zero_right]
  simp

end Papers.arxiv_1707_05021
