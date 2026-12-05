module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohong Lan, Yimin Xiao, "Strong Local
   Nondeterminism of Spherical Fractional Brownian Motion", arXiv:1707.05021v2,
   https://arxiv.org/abs/1707.05021v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1707_05021.LocalNondeterminism

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Disproof Witnesses and Source Discrepancy Verification

Formalizes explicit standard-Lean-axiom counterexamples and disproofs for the literal discrepancies
in Xiaohong Lan and Yimin Xiao (`arXiv:1707.05021v2`, `main.tex`),
complementing the sharp repairs on $0 < H < 1/2$ in `PowerSpectrumBounds` and
`LocalNondeterminism`:

1. **Theorem 2.2 (Eq. (9)) sign and $H = 1/2$ disproofs**:
   * `not_apsBound_of_Ioc` & `not_apsBound_uniform`: the literal lower bound
     $K_1^{-1} \ell^{-(2H+2)} \le d_\ell$ fails for every $H \in (0, 1/2]$ because
     $d_\ell < 0$ for all $\ell \ge 1$ when $0 < H < 1/2$, while $d_1 = -\pi/4 < 0$ at $H = 1/2$.
   * `not_apsBound_abs_at_half`: even replacing $d_\ell$ by $|d_\ell|$ (or $-d_\ell$) fails at
     $H = 1/2$ because $d_{2k}(1/2) = 0$ for every $k \ge 1$.
2. **Eq. (20) raw-spectrum sign disproof**:
   * `not_eq2_raw_angularPowerSpectrum`: inserting raw `angularPowerSpectrum H ℓ` without
     negating $\ell \ge 1$ fails Eq. (20) for every $0 < H < 1/2$ (yielding $-\mathbb{E}[\dots]
     < 0 < \mathbb{E}[\dots]$).
3. **Theorem 3.2 (Eq. (18)) failure at $H = 1/2$ (Lévy Brownian motion)**:
   * `sfbm_half_antipodal_ae_eq`: for any SFBM at $H = 1/2$ and any $x \in \mathbb{S}^2$,
     $B(x) + B(-x) = B(-N)$ almost surely.
   * `condVar_half_equator_ae_eq_zero`: taking $x = (1, 0, 0)$, $x_1 = -x$, $x_2 = -N$ gives
     $\min_{0 \le k \le 2} d_{\mathbb{S}^2}(x, x_k) = \pi / 2 > 0$ yet
     $\mathrm{Var}(B(x) \mid B(x_1), B(x_2)) = 0$ almost surely.
   * `not_slnd_at_half`, `not_slnd_exists_half_counterexample`, `not_integral_slnd_at_half`,
     paired with the standing-hypothesis non-vacuity witness `nonempty_sfbm_half`.

## Source correspondence

* Source: Xiaohong Lan and Yimin Xiao, *Strong Local Nondeterminism of Spherical Fractional
  Brownian Motion*, `arXiv:1707.05021v2` (revised 2017-11-16; v1 2017-07-17; CC0 1.0 Public
  Domain Dedication), `main.tex`:
  - Theorem 2.2 (Eq. (9), lines 346–359).
  - Eq. (20) (lines 661–664).
  - Theorem 3.2 (Eq. (18), lines 598–611).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology RealInnerProductSpace

namespace Papers.arxiv_1707_05021

-- ## 1. Disproofs of literal Theorem 2.2 (Eq. (9))

/-- For every $H \in (0, 1/2]$, there is no constant $K_1 \in \mathbb{R}$ satisfying the literal
two-sided bounds of Theorem 2.2 (Eq. (9)) for the unnegated angular power spectrum
`angularPowerSpectrum H ℓ` (since $d_0 > 0$ forces $K_1 > 0$ while $d_1 < 0$). -/
theorem not_apsBound_of_Ioc {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2) :
    ¬ ∃ K₁ : ℝ, K₁⁻¹ ≤ angularPowerSpectrum H 0 ∧ angularPowerSpectrum H 0 ≤ K₁ ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ →
        K₁⁻¹ * (ℓ : ℝ) ^ (-(2 * H + 2)) ≤ angularPowerSpectrum H ℓ ∧
        angularPowerSpectrum H ℓ ≤ K₁ * (ℓ : ℝ) ^ (-(2 * H + 2)) := by
  rintro ⟨K₁, _, hd0_hi, h_tail⟩
  have hK₁_pos : 0 < K₁ := (angularPowerSpectrum_zero_pos hH0).trans_le hd0_hi
  have h1 := (h_tail 1 le_rfl).1
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1
  have h1_pos : 0 < angularPowerSpectrum H 1 := (inv_pos.mpr hK₁_pos).trans_le h1
  rcases lt_or_eq_of_le hH1 with hlt | rfl
  · have hneg := angularPowerSpectrum_neg_of_lt_half hH0 hlt (ℓ := 1) le_rfl
    linarith
  · rw [angularPowerSpectrum_one_half] at h1_pos
    linarith [Real.pi_pos]

/-- Uniform version across $H \in (0, 1/2]$: no constant $K_1 \in \mathbb{R}$ satisfies the
literal bounds of Eq. (9) across $H \in (0, 1/2]$. -/
theorem not_apsBound_uniform :
    ¬ ∃ K₁ : ℝ, ∀ {H : ℝ}, 0 < H → H ≤ 1 / 2 →
      K₁⁻¹ ≤ angularPowerSpectrum H 0 ∧ angularPowerSpectrum H 0 ≤ K₁ ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ →
        K₁⁻¹ * (ℓ : ℝ) ^ (-(2 * H + 2)) ≤ angularPowerSpectrum H ℓ ∧
        angularPowerSpectrum H ℓ ≤ K₁ * (ℓ : ℝ) ^ (-(2 * H + 2)) := by
  rintro ⟨K₁, hK₁⟩
  exact not_apsBound_of_Ioc (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    ⟨K₁, hK₁ (by norm_num) (by norm_num)⟩

/-- Even after taking absolute values $|d_\ell|$, the $\ell^{-(2H+2)}$ lower bound of Theorem 2.2
(Eq. (9)) fails at the Brownian endpoint $H = 1/2$ because $d_2(1/2) = 0$. -/
theorem not_apsBound_abs_at_half :
    ¬ ∃ K₁ : ℝ, K₁⁻¹ ≤ |angularPowerSpectrum (1 / 2) 0| ∧
      |angularPowerSpectrum (1 / 2) 0| ≤ K₁ ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ →
        K₁⁻¹ * (ℓ : ℝ) ^ (-(2 * (1 / 2 : ℝ) + 2)) ≤ |angularPowerSpectrum (1 / 2) ℓ| ∧
        |angularPowerSpectrum (1 / 2) ℓ| ≤ K₁ * (ℓ : ℝ) ^ (-(2 * (1 / 2 : ℝ) + 2)) := by
  rintro ⟨K₁, _, hd0_hi, h_tail⟩
  have hK₁_pos : 0 < K₁ := by
    rw [angularPowerSpectrum_zero_half, abs_of_pos Real.pi_pos] at hd0_hi
    exact Real.pi_pos.trans_le hd0_hi
  have h2 := (h_tail 2 (by omega)).1
  have hd2 : angularPowerSpectrum (1 / 2) 2 = 0 :=
    angularPowerSpectrum_half_even_eq_zero (k := 1) le_rfl
  rw [hd2, abs_zero] at h2
  have hpos : 0 < K₁⁻¹ * (2 : ℝ) ^ (-(2 * (1 / 2 : ℝ) + 2)) := by positivity
  linarith

-- ## 2. Disproof of literal raw-spectrum Eq. (20) for $0 < H < 1/2$

/-- Using the raw (unnegated) coefficients `angularPowerSpectrum H ℓ` in Eq. (20) fails for
every $0 < H < 1/2$ (and every SFBM `B` of index $H$): for $x = -N$, $x_1 = N$, $\gamma_1 = 0$,
the mean squared error equals $\pi^{2H} > 0$, whereas the raw spherical-harmonic series equals
$-\pi^{2H} < 0$. -/
theorem not_eq2_raw_angularPowerSpectrum {Ω : Type*} {_ : MeasurableSpace Ω}
    {P : Measure Ω} {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) {B : S2 → Ω → ℝ}
    (hB : IsSphericalFractionalBrownianMotion H B P) :
    let x : S2 := antipode northPole
    let xs : Fin 1 → S2 := ![northPole]
    let γ : Fin 1 → ℝ := ![0]
    let γ₀ : ℝ := 1 - ∑ j : Fin 1, γ j
    let xs0 : Fin 2 → S2 := Fin.cons northPole xs
    let γext : Fin 2 → ℝ := Fin.cons γ₀ γ
    ∫ ω, (B x ω - ∑ j : Fin 1, γ j * B (xs j) ω) ^ 2 ∂P ≠
      π * ∑' ℓ : ℕ, angularPowerSpectrum H ℓ *
        ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
          ‖s2Harmonic ℓ m x -
            ∑ k : Fin 2, (γext k : ℂ) * s2Harmonic ℓ m (xs0 k)‖ ^ 2 := by
  intro x xs γ γ₀ xs0 γext
  have hLHS : ∫ ω, (B x ω - ∑ j : Fin 1, γ j * B (xs j) ω) ^ 2 ∂P = π ^ (2 * H) := by
    have hfn : (fun ω ↦ (B x ω - ∑ j : Fin 1, γ j * B (xs j) ω) ^ 2) =
        fun ω ↦ B (antipode northPole) ω ^ 2 := by
      ext ω
      simp [x, γ]
    rw [hfn, hB.integral_sq_eval (antipode northPole), geodesicDistS2_comm,
      geodesicDistS2_antipode_self]
  have hEq2 := integral_linear_comb_sq_eq_tsum_s2Harmonic hH0 hH1 hB x xs γ
  have hsum_sign : ∑' ℓ : ℕ, angularPowerSpectrum H ℓ *
      ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
        ‖s2Harmonic ℓ m x - ∑ k : Fin 2, (γext k : ℂ) * s2Harmonic ℓ m (xs0 k)‖ ^ 2 =
      -(∑' ℓ : ℕ, signedAngularPowerSpectrum H ℓ *
        ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
          ‖s2Harmonic ℓ m x - ∑ k : Fin 2, (γext k : ℂ) * s2Harmonic ℓ m (xs0 k)‖ ^ 2) := by
    rw [← tsum_neg]
    refine tsum_congr fun ℓ ↦ ?_
    cases ℓ with
    | zero =>
      have h0 : ∑ m ∈ Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ),
          ‖s2Harmonic 0 m x - ∑ k : Fin 2, (γext k : ℂ) * s2Harmonic 0 m (xs0 k)‖ ^ 2 = 0 := by
        simp [γext, γ₀, γ, s2Harmonic_zero_zero]
      rw [h0, mul_zero, mul_zero, neg_zero]
    | succ k =>
      rw [signedAngularPowerSpectrum_of_ne_zero H (Nat.succ_ne_zero k)]
      ring
  intro heq
  have hLHS' := hLHS
  rw [heq, hsum_sign, mul_neg] at hLHS'
  dsimp only at hEq2 hLHS'
  have hpi_pos : (0 : ℝ) < π ^ (2 * H) := Real.rpow_pos_of_pos Real.pi_pos _
  linarith

-- ## 3. Failure of Theorem 3.2 (Eq. (18)) at the Brownian endpoint $H = 1/2$

private lemma norm_equator_vec : ‖(WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ) : E3)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ) : E3)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- The canonical equatorial base point $(1, 0, 0) \in \mathbb{S}^2$. -/
def equatorPoint : S2 :=
  ⟨WithLp.toLp 2 ![1, 0, 0], by simp [norm_equator_vec]⟩

/-- Definitional unfolding of `equatorPoint`. -/
lemma equatorPoint_def :
    equatorPoint = ⟨WithLp.toLp 2 ![1, 0, 0], by simp [norm_equator_vec]⟩ := by
  rw [equatorPoint]

@[simp, grind =]
lemma equatorPoint_apply_zero : (equatorPoint : E3) 0 = 1 := by
  simp [equatorPoint_def]

@[simp, grind =]
lemma equatorPoint_apply_one : (equatorPoint : E3) 1 = 0 := by
  simp [equatorPoint_def]

@[simp, grind =]
lemma equatorPoint_apply_two : (equatorPoint : E3) 2 = 0 := by
  simp [equatorPoint_def]

/-- The equatorial point `(1, 0, 0)` lies at geodesic distance $\pi / 2$ from `northPole`. -/
@[simp, grind =]
theorem geodesicDistS2_equatorPoint_northPole :
    geodesicDistS2 equatorPoint northPole = π / 2 := by
  rw [geodesicDistS2_def, inner_northPole_eq, equatorPoint_apply_two, Real.arccos_zero]

/-- The equatorial point `(1, 0, 0)` lies at geodesic distance $\pi / 2$ from
`antipode northPole`. -/
@[simp, grind =]
theorem geodesicDistS2_equatorPoint_antipode_northPole :
    geodesicDistS2 equatorPoint (antipode northPole) = π / 2 := by
  rw [geodesicDistS2_antipode_right, geodesicDistS2_equatorPoint_northPole]
  ring

/-- **Lévy spherical Brownian motion antipodal identity ($H = 1/2$)**: for every SFBM `B` with
index $H = 1/2$ and every point $x \in \mathbb{S}^2$,
$B(x) + B(-x) = B(-N)$ almost surely. -/
theorem sfbm_half_antipodal_ae_eq {Ω : Type*} {_ : MeasurableSpace Ω}
    {P : Measure Ω} {B : S2 → Ω → ℝ}
    (hB : IsSphericalFractionalBrownianMotion (1 / 2) B P) (x : S2) :
    (fun ω ↦ B x ω + B (antipode x) ω) =ᵐ[P] fun ω ↦ B (antipode northPole) ω := by
  let z : Fin 4 → S2 := ![x, antipode x, antipode northPole, northPole]
  let α : Fin 4 → ℝ := ![1, 1, -1, -1]
  have hsum : ∑ r : Fin 4, α r = 0 := by
    rw [Fin.sum_univ_four]
    norm_num [α]
  have hvar := hB.integral_linear_comb_sq_eq_variogram_sum z α hsum
  have hquad : -(1 / 2 : ℝ) * ∑ r : Fin 4, ∑ s : Fin 4,
      α r * α s * (geodesicDistS2 (z r) (z s)) ^ (2 * (1 / 2 : ℝ)) = 0 := by
    have h_an_x : geodesicDistS2 (antipode northPole) x = π - geodesicDistS2 x northPole := by
      rw [geodesicDistS2_antipode_left, geodesicDistS2_comm]
    have h_nx : geodesicDistS2 northPole x = geodesicDistS2 x northPole :=
      geodesicDistS2_comm northPole x
    have h_n_ax : geodesicDistS2 northPole (antipode x) = π - geodesicDistS2 x northPole := by
      rw [geodesicDistS2_antipode_right, geodesicDistS2_comm]
    have h_ax_x : geodesicDistS2 (antipode x) x = π := by
      rw [geodesicDistS2_comm, geodesicDistS2_antipode_self]
    have h_an_n : geodesicDistS2 (antipode northPole) northPole = π := by
      rw [geodesicDistS2_comm, geodesicDistS2_antipode_self]
    have h_x_an : geodesicDistS2 x (antipode northPole) = π - geodesicDistS2 x northPole :=
      geodesicDistS2_antipode_right x northPole
    have h_ax_n : geodesicDistS2 (antipode x) northPole = π - geodesicDistS2 x northPole :=
      geodesicDistS2_antipode_left x northPole
    have h_ax_an :
        geodesicDistS2 (antipode x) (antipode northPole) = geodesicDistS2 x northPole :=
      geodesicDistS2_antipode_antipode x northPole
    have h_an_ax :
        geodesicDistS2 (antipode northPole) (antipode x) = geodesicDistS2 x northPole := by
      rw [geodesicDistS2_antipode_antipode, geodesicDistS2_comm]
    simp only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    simp [Fin.sum_univ_four, z, α, h_an_x, h_nx, h_n_ax, h_ax_x, h_an_n, h_x_an,
      h_ax_n, h_ax_an, h_an_ax]
    ring
  rw [hquad] at hvar
  have hmem_sum : MemLp (fun ω ↦ ∑ r : Fin 4, α r * B (z r) ω) 2 P := by
    convert memLp_finsetSum' Finset.univ fun r _ ↦ (hB.memLp_two_eval (z r)).const_mul (α r)
    simp
  have hae_sq : (fun ω ↦ (∑ r : Fin 4, α r * B (z r) ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hmem_sum.integrable_sq).mp hvar
  filter_upwards [hae_sq, hB.eval_northPole_ae_eq_zero] with ω hsq hN
  have h0 : ∑ r : Fin 4, α r * B (z r) ω = 0 := sq_eq_zero_iff.mp hsq
  simp [Fin.sum_univ_four, z, α, hN] at h0
  linarith

/-- For every SFBM at $H = 1/2$, conditioning $B(x)$ at $x = (1, 0, 0)$ on
$(B(-x), B(-N))$ annihilates the conditional variance almost surely, even though the minimum
separation $\min_{0 \le k \le 2} d_{\mathbb{S}^2}(x, x_k) = \pi / 2 > 0$. -/
theorem condVar_half_equator_ae_eq_zero {Ω : Type*} {_ : MeasurableSpace Ω}
    {P : Measure Ω} {B : S2 → Ω → ℝ}
    (hB : IsSphericalFractionalBrownianMotion (1 / 2) B P) :
    let x : S2 := equatorPoint
    let xs : Fin 2 → S2 := ![antipode equatorPoint, antipode northPole]
    Var[B x; P |
      MeasurableSpace.comap (fun ω (j : Fin 2) ↦ B (xs j) ω) inferInstance] =ᵐ[P] 0 := by
  classical
  let x : S2 := equatorPoint
  let xs : Fin 2 → S2 := ![antipode equatorPoint, antipode northPole]
  let I : Finset S2 := insert x (Finset.image xs Finset.univ)
  let L : (I → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ) :=
    ({ toFun := fun v ↦ (v ⟨x, Finset.mem_insert_self x _⟩,
         fun j ↦ v ⟨xs j, Finset.mem_insert_of_mem
           (Finset.mem_image_of_mem xs (Finset.mem_univ j))⟩)
       map_add' := fun _ _ ↦ by ext <;> rfl
       map_smul' := fun _ _ ↦ by ext <;> rfl } :
      (I → ℝ) →ₗ[ℝ] ℝ × (Fin 2 → ℝ)).toContinuousLinearMap
  have hXY : HasGaussianLaw (fun ω ↦ (B x ω, fun j : Fin 2 ↦ B (xs j) ω)) P :=
    (hB.isGaussianProcess.hasGaussianLaw I).map_fun L
  let γ : Fin 2 → ℝ := ![-1, 1]
  have hle := condVar_ae_le_integral_sub_sq hXY (hB.measurable x)
    (fun j ↦ hB.measurable (xs j)) (hB.integral_eval x) (fun j ↦ hB.integral_eval (xs j)) γ
  have hae_res : (fun ω ↦ (B x ω - ∑ j : Fin 2, γ j * B (xs j) ω) ^ 2) =ᵐ[P] 0 := by
    filter_upwards [sfbm_half_antipodal_ae_eq hB equatorPoint] with ω hω
    have hlin : B x ω - ∑ j : Fin 2, γ j * B (xs j) ω = 0 := by
      simp [Fin.sum_univ_two, x, xs, γ]
      linarith
    rw [hlin]
    simp
  have hint_zero : ∫ ω, (B x ω - ∑ j : Fin 2, γ j * B (xs j) ω) ^ 2 ∂P = 0 := by
    rw [integral_congr_ae hae_res]
    simp
  rw [hint_zero] at hle
  obtain ⟨γ₀, hγ₀⟩ := exists_normal_equations_sol hXY
  have heq := condVar_ae_eq_variance_residual hXY (hB.measurable x)
    (fun j ↦ hB.measurable (xs j)) hγ₀
  filter_upwards [hle, heq] with ω hleω heqω
  have hnn : 0 ≤ (Var[B x; P |
      MeasurableSpace.comap (fun ω (j : Fin 2) ↦ B (xs j) ω) inferInstance]) ω := by
    rw [heqω]
    exact variance_nonneg _ P
  exact le_antisymm hleω hnn

/-- **Disproof of Theorem 3.2 (Eq. (18)) at $H = 1/2$**: for **every** SFBM `B` of
index $H = 1/2$, no constant $K_2 > 0$ can satisfy Eq. (18) over all $n \ge 1$ and
$x, x_1, \dots, x_n \in \mathbb{S}^2$. -/
theorem not_slnd_at_half {Ω : Type*} {_ : MeasurableSpace Ω}
    {P : Measure Ω} {B : S2 → Ω → ℝ}
    (hB : IsSphericalFractionalBrownianMotion (1 / 2) B P) :
    ¬ ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ (x : S2) (xs : Fin n → S2),
        let xs0 : Fin (n + 1) → S2 := Fin.cons northPole xs
        let ε : ℝ :=
          Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n + 1) ↦ geodesicDistS2 x (xs0 k))
        ∀ᵐ ω ∂P, K₂ * ε ^ (2 * (1 / 2 : ℝ)) ≤
          (Var[B x; P |
            MeasurableSpace.comap (fun ω (j : Fin n) ↦ B (xs j) ω) inferInstance]) ω := by
  have hprob : IsProbabilityMeasure P := hB.isProbabilityMeasure
  rintro ⟨K₂, hK₂, hslnd⟩
  let x : S2 := equatorPoint
  let xs : Fin 2 → S2 := ![antipode equatorPoint, antipode northPole]
  let xs0 : Fin 3 → S2 := Fin.cons northPole xs
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 3 ↦ geodesicDistS2 x (xs0 k))
  have hε : ε = π / 2 := by
    apply le_antisymm
    · refine (Finset.inf'_le (fun k : Fin 3 ↦ geodesicDistS2 x (xs0 k))
        (Finset.mem_univ (0 : Fin 3))).trans ?_
      simp [x, xs0]
    · refine (Finset.le_inf'_iff _ _).mpr fun k _ ↦ ?_
      fin_cases k
      · simp [x, xs0]
      · simp [x, xs0, xs, le_of_lt Real.pi_pos]
      · simp [x, xs0, xs]
  have hlow : ∀ᵐ ω ∂P, K₂ * ε ^ (2 * (1 / 2 : ℝ)) ≤
      (Var[B x; P |
        MeasurableSpace.comap (fun ω (j : Fin 2) ↦ B (xs j) ω) inferInstance]) ω :=
    hslnd (n := 2) (by omega) x xs
  have hzero := condVar_half_equator_ae_eq_zero hB
  have hcontra : ∀ᵐ ω ∂P, False := by
    filter_upwards [hlow, hzero] with ω h1 h2
    rw [hε, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    rw [Pi.zero_apply] at h2
    have hpos : 0 < K₂ * (π / 2) := mul_pos hK₂ (half_pos Real.pi_pos)
    linarith
  exact NeZero.ne P (by simpa using hcontra)

/-- Non-vacuity witness for the standing hypotheses at the Brownian endpoint $H = 1/2$:
there exists a genuine SFBM `(Ω, mΩ, P, B)` satisfying `IsSphericalFractionalBrownianMotion (1 / 2)
B P`. -/
theorem nonempty_sfbm_half :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : S2 → Ω → ℝ),
      IsSphericalFractionalBrownianMotion (1 / 2) B P :=
  exists_sfbm (by norm_num) le_rfl

/-- **Global refutation of Theorem 3.2 (Eq. (18)) at $H = 1/2$**: combining the existence
witness `nonempty_sfbm_half` with `not_slnd_at_half`, there is no $K_2 > 0$ satisfying
Eq. (18) across all $H = 1/2$ SFBMs. -/
theorem not_slnd_exists_half_counterexample :
    ¬ ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {Ω : Type} {_ : MeasurableSpace Ω} {P : Measure Ω} {B : S2 → Ω → ℝ},
        IsSphericalFractionalBrownianMotion (1 / 2) B P →
        ∀ {n : ℕ}, 1 ≤ n → ∀ (x : S2) (xs : Fin n → S2),
          let xs0 : Fin (n + 1) → S2 := Fin.cons northPole xs
          let ε : ℝ :=
            Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n + 1) ↦ geodesicDistS2 x (xs0 k))
          ∀ᵐ ω ∂P, K₂ * ε ^ (2 * (1 / 2 : ℝ)) ≤
            (Var[B x; P |
              MeasurableSpace.comap (fun ω (j : Fin n) ↦ B (xs j) ω) inferInstance]) ω := by
  obtain ⟨Ω, mΩ, P, B, hB⟩ := nonempty_sfbm_half
  rintro ⟨K₂, hK₂, hslnd⟩
  exact not_slnd_at_half hB ⟨K₂, hK₂, @hslnd Ω mΩ P B hB⟩

/-- Integrated expectation form of Theorem 3.2 (Eq. (18)) likewise fails at $H = 1/2$
for every SFBM `B` of index $H = 1/2$. -/
theorem not_integral_slnd_at_half {Ω : Type*} {_ : MeasurableSpace Ω}
    {P : Measure Ω} {B : S2 → Ω → ℝ}
    (hB : IsSphericalFractionalBrownianMotion (1 / 2) B P) :
    ¬ ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ (x : S2) (xs : Fin n → S2),
        let xs0 : Fin (n + 1) → S2 := Fin.cons northPole xs
        let ε : ℝ :=
          Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n + 1) ↦ geodesicDistS2 x (xs0 k))
        K₂ * ε ^ (2 * (1 / 2 : ℝ)) ≤
          ∫ ω, (Var[B x; P |
            MeasurableSpace.comap (fun ω (j : Fin n) ↦ B (xs j) ω) inferInstance]) ω ∂P := by
  rintro ⟨K₂, hK₂, hslnd⟩
  let x : S2 := equatorPoint
  let xs : Fin 2 → S2 := ![antipode equatorPoint, antipode northPole]
  let xs0 : Fin 3 → S2 := Fin.cons northPole xs
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 3 ↦ geodesicDistS2 x (xs0 k))
  have hε : ε = π / 2 := by
    apply le_antisymm
    · refine (Finset.inf'_le (fun k : Fin 3 ↦ geodesicDistS2 x (xs0 k))
        (Finset.mem_univ (0 : Fin 3))).trans ?_
      simp [x, xs0]
    · refine (Finset.le_inf'_iff _ _).mpr fun k _ ↦ ?_
      fin_cases k
      · simp [x, xs0]
      · simp [x, xs0, xs, le_of_lt Real.pi_pos]
      · simp [x, xs0, xs]
  have hlow : K₂ * ε ^ (2 * (1 / 2 : ℝ)) ≤
      ∫ ω, (Var[B x; P |
        MeasurableSpace.comap (fun ω (j : Fin 2) ↦ B (xs j) ω) inferInstance]) ω ∂P :=
    hslnd (n := 2) (by omega) x xs
  have hint0 : ∫ ω, (Var[B x; P |
      MeasurableSpace.comap (fun ω (j : Fin 2) ↦ B (xs j) ω) inferInstance]) ω ∂P = 0 := by
    rw [integral_congr_ae (condVar_half_equator_ae_eq_zero hB)]
    simp
  rw [hε, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, hint0] at hlow
  have hpos : 0 < K₂ * (π / 2) := mul_pos hK₂ (half_pos Real.pi_pos)
  linarith

end Papers.arxiv_1707_05021
