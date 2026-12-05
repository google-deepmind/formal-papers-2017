module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramakrishna Tipireddy, Panos Stinis,
   Alexandre Tartakovsky, "Stochastic basis adaptation and spatial domain decomposition for PDEs
   with random coefficients", arXiv:1709.02488v1, https://arxiv.org/abs/1709.02488. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1709_02488.ChaosExpansion

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Linear Richards Equation (Gardner–Russo Model)

This module formalizes under standard Lean axioms the saturation-based one-dimensional linear
Richards boundary-value problem from Subsection 5.1 of Tipireddy, Stinis, and Tartakovsky,
*Stochastic basis adaptation and spatial domain decomposition for PDEs with random coefficients*
(`arXiv:1709.02488v1`):

1. **Gardner–Russo exponential constitutive model (`gardnerConductivity`, `gardnerSaturation`,
   `gardnerHead`)**: mutual inversion between pressure head $\psi$ and water saturation $\theta$,
   derivative $d\psi/d\theta = (\alpha\theta)^{-1}$, and exact diffusivity cancellation
   $K(\psi(\theta))\,d\psi/d\theta = K_s/(\alpha\theta_s)$ reducing the unsaturated flow PDE to a
   linear constant-coefficient flux ODE.
2. **Integrating-factor existence, uniqueness, and constant-$K_s$ closed form
   (`IsClassicalLinearRichardsSol`, `linearRichardsSol`,
   `isClassicalLinearRichardsSol_linearRichardsSol`,
   `eqOn_linearRichardsSol_of_isClassicalLinearRichardsSol`, `linearRichardsDenom_const`,
   `isClassicalLinearRichardsSol_const_of_nonpos_flux`)**: exact closed-form solution on $[0, L]$
   with bottom Dirichlet condition $\theta(0) = \Theta_0$ and top Neumann flux condition
   $(K\,d\psi/d\theta\,d\theta/dz)|_{z=L} = -q$, uniqueness among classical positive solutions, and
   unconditional positivity and classical solvability for constant $K_s > 0$ under nonpositive top
   flux $q \le 0$.
3. **Two-layer heterogeneous soil transmission (`IsTwoLayerLinearRichardsSol`,
   `twoLayerLinearRichards_saturation_jump`,
   `twoLayerLinearRichards_interface_discontinuity_witness`)**: continuity of pressure head and
   total Darcy flux across an interface $z_0 \in (0, L)$, exact saturation jump ratio
   $\theta_2(z_0)/\theta_1(z_0) = (\theta_{s,2}/\theta_{s,1})\exp((\alpha_2 - \alpha_1)\psi(z_0))$,
   and concrete realization on the two-layer soil parameters $K_1 = 1$, $K_2 = 10$, $\alpha_1 = 2$,
   $\alpha_2 = 1$, $z_0 = 6$, $L = 10$.
4. **Log-normal random field positivity (`logNormalKLField_linearRichards_pos`)**: pointwise strict
   positivity of every Karhunen–Loève log-normal hydraulic conductivity realization.

## Main declarations

* `Papers.arxiv_1709_02488.gardnerConductivity`,
  `Papers.arxiv_1709_02488.gardnerSaturation`, `Papers.arxiv_1709_02488.gardnerHead`,
  `Papers.arxiv_1709_02488.gardnerDiffusivity_eq`.
* `Papers.arxiv_1709_02488.linearRichardsTotalFlux`,
  `Papers.arxiv_1709_02488.IsClassicalLinearRichardsSol`,
  `Papers.arxiv_1709_02488.isClassicalLinearRichardsSol_iff`,
  `Papers.arxiv_1709_02488.linearRichardsComplianceInt`,
  `Papers.arxiv_1709_02488.linearRichardsDenom`,
  `Papers.arxiv_1709_02488.linearRichardsFluxConst`,
  `Papers.arxiv_1709_02488.linearRichardsSol`.
* `Papers.arxiv_1709_02488.isClassicalLinearRichardsSol_linearRichardsSol`,
  `Papers.arxiv_1709_02488.eqOn_linearRichardsSol_of_isClassicalLinearRichardsSol`,
  `Papers.arxiv_1709_02488.linearRichardsDenom_const`,
  `Papers.arxiv_1709_02488.isClassicalLinearRichardsSol_const_of_nonpos_flux`.
* `Papers.arxiv_1709_02488.IsTwoLayerLinearRichardsSol`,
  `Papers.arxiv_1709_02488.twoLayerLinearRichards_saturation_jump`,
  `Papers.arxiv_1709_02488.twoLayerLinearRichards_interface_discontinuity_witness`,
  `Papers.arxiv_1709_02488.logNormalKLField_linearRichards_pos`.

## Source correspondence

Corresponds to `JUQ_StochDD_revision_final.tex` (`arXiv:1709.02488v1`), lines 462–515:
Subsection 5.1, Eqs. (44)–(47).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set TopologicalSpace intervalIntegral Filter

namespace Papers.arxiv_1709_02488

private lemma eq_of_continuousOn_Icc_hasDerivAt_zero {J : ℝ → ℝ} {a b x y : ℝ}
    (hcont : ContinuousOn J (Icc a b)) (hderiv : ∀ z ∈ Ioo a b, HasDerivAt J 0 z)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : J x = J y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    (hcont.mono (Icc_subset_Icc hx.1 hy.2))
    (fun z hz ↦ hderiv z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩)
    intervalIntegrable_const
  simpa [sub_eq_zero, eq_comm] using hftc

/-- Gardner–Russo exponential hydraulic conductivity `K(ψ) = K_s exp(α ψ)`. -/
def gardnerConductivity (K_s alpha psi : ℝ) : ℝ := K_s * Real.exp (alpha * psi)

/-- Definitional expansion of `gardnerConductivity`. -/
theorem gardnerConductivity_def (K_s alpha psi : ℝ) :
    gardnerConductivity K_s alpha psi = K_s * Real.exp (alpha * psi) := by rfl

/-- Gardner–Russo exponential saturation `θ(ψ) = θ_s exp(α ψ)`. -/
def gardnerSaturation (theta_s alpha psi : ℝ) : ℝ := theta_s * Real.exp (alpha * psi)

/-- Definitional expansion of `gardnerSaturation`. -/
theorem gardnerSaturation_def (theta_s alpha psi : ℝ) :
    gardnerSaturation theta_s alpha psi = theta_s * Real.exp (alpha * psi) := by rfl

/-- Inverse pressure head `ψ(θ) = α⁻¹ log(θ / θ_s)` of the Gardner–Russo saturation model. -/
def gardnerHead (theta_s alpha theta : ℝ) : ℝ := (1 / alpha) * Real.log (theta / theta_s)

/-- Definitional expansion of `gardnerHead`. -/
theorem gardnerHead_def (theta_s alpha theta : ℝ) :
    gardnerHead theta_s alpha theta = (1 / alpha) * Real.log (theta / theta_s) := by rfl

/-- Right-inverse identity `θ(ψ(θ)) = θ` for `0 < θ`, `0 < θ_s`, and `α ≠ 0`. -/
theorem gardnerSaturation_gardnerHead {theta_s alpha theta : ℝ} (hts : 0 < theta_s)
    (ha : alpha ≠ 0) (ht : 0 < theta) :
    gardnerSaturation theta_s alpha (gardnerHead theta_s alpha theta) = theta := by
  rw [gardnerSaturation_def, gardnerHead_def, ← mul_assoc, mul_one_div_cancel ha, one_mul,
    Real.exp_log (div_pos ht hts), mul_div_cancel₀ _ hts.ne']

/-- Left-inverse identity `ψ(θ(ψ)) = ψ` for `0 < θ_s` and `α ≠ 0`. -/
theorem gardnerHead_gardnerSaturation {theta_s alpha psi : ℝ} (hts : 0 < theta_s)
    (ha : alpha ≠ 0) :
    gardnerHead theta_s alpha (gardnerSaturation theta_s alpha psi) = psi := by
  rw [gardnerHead_def, gardnerSaturation_def, mul_div_cancel_left₀ _ hts.ne', Real.log_exp,
    ← mul_assoc, one_div_mul_cancel ha, one_mul]

/-- Linear saturation-conductivity relation `K(ψ(θ)) = (K_s / θ_s) * θ`. -/
theorem gardnerConductivity_gardnerHead {K_s theta_s alpha theta : ℝ} (hts : 0 < theta_s)
    (ha : alpha ≠ 0) (ht : 0 < theta) :
    gardnerConductivity K_s alpha (gardnerHead theta_s alpha theta) = (K_s / theta_s) * theta := by
  rw [gardnerConductivity_def, gardnerHead_def, ← mul_assoc, mul_one_div_cancel ha, one_mul,
    Real.exp_log (div_pos ht hts)]
  ring

/-- Derivative `dψ/dθ = 1 / (α θ)` of `gardnerHead theta_s alpha` for `0 < θ_s` and `0 < θ`. -/
theorem hasDerivAt_gardnerHead {theta_s alpha theta : ℝ} (hts : 0 < theta_s) (ht : 0 < theta) :
    HasDerivAt (gardnerHead theta_s alpha) (1 / (alpha * theta)) theta := by
  have h1 : HasDerivAt (fun t ↦ t / theta_s) (1 / theta_s) theta := by
    simpa [one_div] using (hasDerivAt_id theta).div_const theta_s
  have hlog := (h1.log (div_pos ht hts).ne').const_mul (1 / alpha)
  refine hlog.congr_deriv ?_
  field_simp [hts.ne', ht.ne']

/-- Exact diffusivity cancellation `K(ψ(θ)) * (dψ/dθ) = K_s / (α θ_s)` reducing the 1D
Gardner–Russo Richards equation to a linear ODE in saturation `θ`. -/
theorem gardnerDiffusivity_eq {K_s theta_s alpha theta : ℝ} (hts : 0 < theta_s)
    (ha : alpha ≠ 0) (ht : 0 < theta) :
    gardnerConductivity K_s alpha (gardnerHead theta_s alpha theta) * (1 / (alpha * theta)) =
      K_s / (alpha * theta_s) := by
  rw [gardnerConductivity_gardnerHead hts ha ht]
  field_simp [hts.ne', ha, ht.ne']

/-- Total Darcy flux `(K_s z / (α θ_s)) θ'(z) + (K_s z / θ_s) θ(z)` for 1D Gardner–Russo flow. -/
def linearRichardsTotalFlux (K_s : ℝ → ℝ) (theta_s alpha : ℝ) (theta theta' : ℝ → ℝ) (z : ℝ) :
    ℝ :=
  (K_s z / (alpha * theta_s)) * theta' z + (K_s z / theta_s) * theta z

/-- Definitional expansion of `linearRichardsTotalFlux`. -/
theorem linearRichardsTotalFlux_def (K_s : ℝ → ℝ) (theta_s alpha : ℝ) (theta theta' : ℝ → ℝ)
    (z : ℝ) : linearRichardsTotalFlux K_s theta_s alpha theta theta' z =
      (K_s z / (alpha * theta_s)) * theta' z + (K_s z / theta_s) * theta z := by rfl

/-- Classical solution predicate for the 1D linear saturation-based Richards BVP on `[0, L]`:
`d/dz [ K(z, θ) (dψ/dθ) (dθ/dz) ] + dK(z, θ)/dz = 0` on `(0, L)`, `θ(0) = Θ₀`,
`(K(z, θ) (dψ/dθ) (dθ/dz))|_{z=L} = -q`, and `0 < θ(z)` on `[0, L]`. -/
structure IsClassicalLinearRichardsSol (K_s : ℝ → ℝ) (theta_s alpha L Theta_0 q : ℝ)
    (theta : ℝ → ℝ) : Prop where
  /-- Bottom Dirichlet condition `θ(0) = Θ₀`. -/
  bottom_eq : theta 0 = Theta_0
  /-- Strict positivity of saturation `0 < θ(z)` on `[0, L]`. -/
  pos_on : ∀ z ∈ Icc 0 L, 0 < theta z
  /-- Continuous total Darcy flux solving `(K dψ/dθ θ' + K)' = 0` and top Neumann condition. -/
  exists_deriv : ∃ theta' : ℝ → ℝ,
    (∀ z ∈ Icc 0 L, HasDerivWithinAt theta (theta' z) (Icc 0 L) z) ∧
    ContinuousOn (linearRichardsTotalFlux K_s theta_s alpha theta theta') (Icc 0 L) ∧
    (∀ z ∈ Ioo 0 L, HasDerivAt
      (fun w ↦ gardnerConductivity (K_s w) alpha (gardnerHead theta_s alpha (theta w)) *
        (1 / (alpha * theta w)) * theta' w +
        gardnerConductivity (K_s w) alpha (gardnerHead theta_s alpha (theta w))) 0 z) ∧
    gardnerConductivity (K_s L) alpha (gardnerHead theta_s alpha (theta L)) *
      (1 / (alpha * theta L)) * theta' L = -q

/-- Characterization of `IsClassicalLinearRichardsSol` in terms of its boundary and differential
conditions. -/
theorem isClassicalLinearRichardsSol_iff {K_s : ℝ → ℝ} {theta_s alpha L Theta_0 q : ℝ}
    {theta : ℝ → ℝ} :
    IsClassicalLinearRichardsSol K_s theta_s alpha L Theta_0 q theta ↔
      theta 0 = Theta_0 ∧ (∀ z ∈ Icc 0 L, 0 < theta z) ∧
      ∃ theta' : ℝ → ℝ,
        (∀ z ∈ Icc 0 L, HasDerivWithinAt theta (theta' z) (Icc 0 L) z) ∧
        ContinuousOn (linearRichardsTotalFlux K_s theta_s alpha theta theta') (Icc 0 L) ∧
        (∀ z ∈ Ioo 0 L, HasDerivAt
          (fun w ↦ gardnerConductivity (K_s w) alpha (gardnerHead theta_s alpha (theta w)) *
            (1 / (alpha * theta w)) * theta' w +
            gardnerConductivity (K_s w) alpha (gardnerHead theta_s alpha (theta w))) 0 z) ∧
        gardnerConductivity (K_s L) alpha (gardnerHead theta_s alpha (theta L)) *
          (1 / (alpha * theta L)) * theta' L = -q :=
  ⟨fun h ↦ ⟨h.bottom_eq, h.pos_on, h.exists_deriv⟩, fun ⟨hb, hp, hd⟩ ↦ ⟨hb, hp, hd⟩⟩

/-- Compliance integral `∫ s in 0..z, exp(α s) / K_s(s)` arising in the integrating-factor
solution of the 1D linear Richards equation. -/
def linearRichardsComplianceInt (K_s : ℝ → ℝ) (alpha z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..z, Real.exp (alpha * s) / K_s s

/-- Boundary denominator `1 - K_s(L) α exp(-α L) ∫_0^L exp(α s) / K_s(s) ds`. -/
def linearRichardsDenom (K_s : ℝ → ℝ) (alpha L : ℝ) : ℝ :=
  1 - K_s L * alpha * Real.exp (-alpha * L) * linearRichardsComplianceInt K_s alpha L

/-- Total Darcy flux constant determined by the bottom Dirichlet and top Neumann BCs. -/
def linearRichardsFluxConst (K_s : ℝ → ℝ) (theta_s alpha L Theta_0 q : ℝ) : ℝ :=
  ((K_s L / theta_s) * Real.exp (-alpha * L) * Theta_0 - q) / linearRichardsDenom K_s alpha L

/-- Closed-form integrating-factor solution for the 1D linear Richards equation on `[0, L]`. -/
def linearRichardsSol (K_s : ℝ → ℝ) (theta_s alpha L Theta_0 q z : ℝ) : ℝ :=
  Real.exp (-alpha * z) *
    (Theta_0 + linearRichardsFluxConst K_s theta_s alpha L Theta_0 q * alpha * theta_s *
      linearRichardsComplianceInt K_s alpha z)

private lemma intervalIntegral_hasDerivWithinAt_right_Icc {g : ℝ → ℝ} {xL xR x : ℝ}
    (hLR : xL < xR) (hg : ContinuousOn g (Icc xL xR)) (hx : x ∈ Icc xL xR) :
    HasDerivWithinAt (fun y ↦ ∫ ξ in xL..y, g ξ) (g x) (Icc xL xR) x := by
  have hint : IntervalIntegrable g volume xL x :=
    (hg.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  rcases hx.1.eq_or_lt with hxL | hLx
  · subst hxL
    have hmem : Ioo xL xR ∈ nhdsWithin xL (Ioi xL) :=
      inter_mem_nhdsWithin (Ioi xL) (Iio_mem_nhds hLR)
    exact (intervalIntegral.integral_hasDerivWithinAt_right hint
      ⟨Ioo xL xR, hmem, (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      ((hg xL ⟨le_rfl, hLR.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset hmem Ioo_subset_Icc_self))).mono Icc_subset_Ici_self
  · rcases hx.2.eq_or_lt with hxR | hxR
    · subst hxR
      have hmem : Ioc xL x ∈ nhdsWithin x (Iic x) := by
        rw [← Ioi_inter_Iic, Set.inter_comm]
        exact inter_mem_nhdsWithin (Iic x) (Ioi_mem_nhds hLx)
      exact (intervalIntegral.integral_hasDerivWithinAt_right hint
        ⟨Ioc xL x, hmem, (hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc⟩
        ((hg x ⟨hLx.le, le_rfl⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset hmem Ioc_subset_Icc_self))).mono Icc_subset_Iic_self
    · exact (intervalIntegral.integral_hasDerivAt_right hint
        ⟨Ioo xL xR, Ioo_mem_nhds hLx hxR,
          (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        (hg.continuousAt (Icc_mem_nhds hLx hxR))).hasDerivWithinAt

private lemma hasDerivAt_linearRichardsSol_aux {K_s : ℝ → ℝ} (theta_s alpha L Theta_0 q : ℝ)
    (hL : 0 < L) (hK_cont : ContinuousOn K_s (Icc 0 L))
    (hK_pos : ∀ z ∈ Icc 0 L, 0 < K_s z) {z : ℝ} (hz : z ∈ Icc 0 L) :
    let C := linearRichardsFluxConst K_s theta_s alpha L Theta_0 q
    HasDerivWithinAt (linearRichardsSol K_s theta_s alpha L Theta_0 q)
      (-alpha * linearRichardsSol K_s theta_s alpha L Theta_0 q z +
        C * alpha * theta_s / K_s z) (Icc 0 L) z := by
  intro C
  have hint_cont : ContinuousOn (fun s ↦ Real.exp (alpha * s) / K_s s) (Icc 0 L) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).div hK_cont
      fun s hs ↦ (hK_pos s hs).ne'
  have hint_deriv : HasDerivWithinAt (linearRichardsComplianceInt K_s alpha)
      (Real.exp (alpha * z) / K_s z) (Icc 0 L) z :=
    intervalIntegral_hasDerivWithinAt_right_Icc hL hint_cont hz
  have hexp_deriv : HasDerivWithinAt (fun w ↦ Real.exp (-alpha * w))
      (-alpha * Real.exp (-alpha * z)) (Icc 0 L) z := by
    have h0 : HasDerivAt (fun w : ℝ ↦ -alpha * w) (-alpha) z := by
      simpa using (hasDerivAt_id z).const_mul (-alpha)
    exact (h0.exp.hasDerivWithinAt).congr_deriv (by ring)
  have hinner : HasDerivWithinAt
      (fun w ↦ Theta_0 + C * alpha * theta_s * linearRichardsComplianceInt K_s alpha w)
      (C * alpha * theta_s * (Real.exp (alpha * z) / K_s z)) (Icc 0 L) z :=
    (hint_deriv.const_mul (C * alpha * theta_s)).const_add Theta_0
  have hprod := hexp_deriv.mul hinner
  refine hprod.congr_deriv ?_
  rw [linearRichardsSol]
  have h0 : Real.exp (-alpha * z) * Real.exp (alpha * z) = 1 := by
    rw [← Real.exp_add, show -alpha * z + alpha * z = 0 by ring, Real.exp_zero]
  calc (-alpha * Real.exp (-alpha * z)) *
        (Theta_0 + C * alpha * theta_s * linearRichardsComplianceInt K_s alpha z) +
      Real.exp (-alpha * z) * (C * alpha * theta_s * (Real.exp (alpha * z) / K_s z))
      = -alpha * (Real.exp (-alpha * z) *
          (Theta_0 + C * alpha * theta_s * linearRichardsComplianceInt K_s alpha z)) +
        (C * alpha * theta_s / K_s z) * (Real.exp (-alpha * z) * Real.exp (alpha * z)) := by ring
    _ = -alpha * (Real.exp (-alpha * z) *
          (Theta_0 + C * alpha * theta_s * linearRichardsComplianceInt K_s alpha z)) +
        C * alpha * theta_s / K_s z := by rw [h0, mul_one]

/-- Exact total Darcy flux identity for `linearRichardsSol`:
`(K_s z / (α θ_s)) θ'(z) + (K_s z / θ_s) θ(z) = C` identically on `[0, L]`. -/
theorem linearRichardsSol_totalFlux_eq {K_s : ℝ → ℝ} {theta_s alpha L Theta_0 q : ℝ}
    (hts : theta_s ≠ 0) (ha : alpha ≠ 0) (hK_pos : ∀ z ∈ Icc 0 L, 0 < K_s z) :
    let theta := linearRichardsSol K_s theta_s alpha L Theta_0 q
    let theta' := fun z ↦ -alpha * theta z +
      linearRichardsFluxConst K_s theta_s alpha L Theta_0 q * alpha * theta_s / K_s z
    ∀ z ∈ Icc 0 L,
      linearRichardsTotalFlux K_s theta_s alpha theta theta' z =
        linearRichardsFluxConst K_s theta_s alpha L Theta_0 q := by
  intro theta theta' z hz
  dsimp only [linearRichardsTotalFlux, theta']
  have hKz : K_s z ≠ 0 := (hK_pos z hz).ne'
  field_simp [hts, ha, hKz]
  ring

/-- Existence of a classical solution to the 1D linear Richards BVP
(`IsClassicalLinearRichardsSol`) for any positive continuous `K_s` with nondegenerate boundary
denominator and positive saturation. -/
theorem isClassicalLinearRichardsSol_linearRichardsSol {K_s : ℝ → ℝ}
    {theta_s alpha L Theta_0 q : ℝ} (hL : 0 < L) (hts : 0 < theta_s) (ha : alpha ≠ 0)
    (hK_cont : ContinuousOn K_s (Icc 0 L)) (hK_pos : ∀ z ∈ Icc 0 L, 0 < K_s z)
    (hden : linearRichardsDenom K_s alpha L ≠ 0)
    (hpos : ∀ z ∈ Icc 0 L, 0 < linearRichardsSol K_s theta_s alpha L Theta_0 q z) :
    IsClassicalLinearRichardsSol K_s theta_s alpha L Theta_0 q
      (linearRichardsSol K_s theta_s alpha L Theta_0 q) := by
  let theta := linearRichardsSol K_s theta_s alpha L Theta_0 q
  let C := linearRichardsFluxConst K_s theta_s alpha L Theta_0 q
  let theta' := fun z ↦ -alpha * theta z + C * alpha * theta_s / K_s z
  refine ⟨?_, hpos, ⟨theta', ?_, ?_, ?_, ?_⟩⟩
  · simp [linearRichardsSol, linearRichardsComplianceInt]
  · exact fun z hz ↦ hasDerivAt_linearRichardsSol_aux theta_s alpha L Theta_0 q hL hK_cont hK_pos hz
  · have hconst_fn : ∀ z ∈ Icc 0 L,
        linearRichardsTotalFlux K_s theta_s alpha theta theta' z = C := fun z hz ↦
      linearRichardsSol_totalFlux_eq (Theta_0 := Theta_0) (q := q)
        hts.ne' ha hK_pos z hz
    exact continuousOn_const.congr fun z hz ↦ hconst_fn z hz
  · intro z hz
    have hconst : ∀ w ∈ Ioo 0 L,
        gardnerConductivity (K_s w) alpha (gardnerHead theta_s alpha (theta w)) *
          (1 / (alpha * theta w)) * theta' w +
          gardnerConductivity (K_s w) alpha (gardnerHead theta_s alpha (theta w)) = C := by
      intro w hw
      have hwm := Ioo_subset_Icc_self hw
      rw [gardnerDiffusivity_eq hts ha (hpos w hwm),
        gardnerConductivity_gardnerHead hts ha (hpos w hwm)]
      exact linearRichardsSol_totalFlux_eq (Theta_0 := Theta_0) (q := q) hts.ne' ha hK_pos w hwm
    exact (hasDerivAt_const z C).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) hconst)
  · have hLm : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
    rw [gardnerDiffusivity_eq hts ha (hpos L hLm)]
    have hfl := linearRichardsSol_totalFlux_eq (Theta_0 := Theta_0) (q := q)
      hts.ne' ha hK_pos L hLm
    rw [linearRichardsTotalFlux_def] at hfl
    have hC : (K_s L / theta_s) * theta L - q = C := by
      have hdiv : C * (1 - K_s L * alpha * Real.exp (-alpha * L) *
          linearRichardsComplianceInt K_s alpha L) =
          (K_s L / theta_s) * Real.exp (-alpha * L) * Theta_0 - q := by
        dsimp only [C, linearRichardsFluxConst, linearRichardsDenom]
        exact div_mul_cancel₀ _ hden
      dsimp only [theta, linearRichardsSol]
      calc (K_s L / theta_s) * (Real.exp (-alpha * L) *
            (Theta_0 + C * alpha * theta_s * linearRichardsComplianceInt K_s alpha L)) - q
          = ((K_s L / theta_s) * Real.exp (-alpha * L) * Theta_0 - q) +
              C * (K_s L * alpha * Real.exp (-alpha * L) *
                linearRichardsComplianceInt K_s alpha L) := by
            field_simp [hts.ne']; ring
        _ = C * (1 - K_s L * alpha * Real.exp (-alpha * L) *
              linearRichardsComplianceInt K_s alpha L) +
              C * (K_s L * alpha * Real.exp (-alpha * L) *
                linearRichardsComplianceInt K_s alpha L) := by rw [← hdiv]
        _ = C := by ring
    linarith [hfl, hC]

/-- **Uniqueness of 1D linear Richards classical solutions**: any `IsClassicalLinearRichardsSol`
agrees identically with `linearRichardsSol` on `[0, L]`. -/
theorem eqOn_linearRichardsSol_of_isClassicalLinearRichardsSol {K_s : ℝ → ℝ}
    {theta_s alpha L Theta_0 q : ℝ} (hL : 0 ≤ L) (hts : 0 < theta_s) (ha : alpha ≠ 0)
    (hK_cont : ContinuousOn K_s (Icc 0 L)) (hK_pos : ∀ z ∈ Icc 0 L, 0 < K_s z)
    (hden : linearRichardsDenom K_s alpha L ≠ 0) {theta : ℝ → ℝ}
    (hsol : IsClassicalLinearRichardsSol K_s theta_s alpha L Theta_0 q theta) :
    EqOn theta (linearRichardsSol K_s theta_s alpha L Theta_0 q) (Icc 0 L) := by
  obtain ⟨theta', hderiv, hcont_fl, hode, htop⟩ := hsol.exists_deriv
  have hflux_eq : ∀ z ∈ Icc 0 L,
      linearRichardsTotalFlux K_s theta_s alpha theta theta' z =
        linearRichardsTotalFlux K_s theta_s alpha theta theta' L := fun z hz ↦ by
    refine eq_of_continuousOn_Icc_hasDerivAt_zero hcont_fl (fun w hw ↦ ?_) hz ⟨hL, le_rfl⟩
    refine (hode w hw).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hw) fun y hy ↦ ?_)
    have hym := Ioo_subset_Icc_self hy
    rw [gardnerDiffusivity_eq hts ha (hsol.pos_on y hym),
      gardnerConductivity_gardnerHead hts ha (hsol.pos_on y hym),
      linearRichardsTotalFlux_def]
  set C₀ := linearRichardsTotalFlux K_s theta_s alpha theta theta' L
  have htop_fl : C₀ = (K_s L / theta_s) * theta L - q := by
    have hLm : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
    rw [gardnerDiffusivity_eq hts ha (hsol.pos_on L hLm)] at htop
    dsimp only [C₀, linearRichardsTotalFlux]
    linarith
  have hsol_exp : ∀ z ∈ Icc 0 L,
      Real.exp (alpha * z) * theta z =
        Theta_0 + C₀ * alpha * theta_s * linearRichardsComplianceInt K_s alpha z := by
    intro z hz
    have hdz : ∀ w ∈ Icc 0 z, HasDerivWithinAt (fun y ↦ Real.exp (alpha * y) * theta y)
        (C₀ * alpha * theta_s * (Real.exp (alpha * w) / K_s w)) (Icc 0 z) w := by
      intro w hw
      have hwm := Icc_subset_Icc_right hz.2 hw
      have hw1 : HasDerivWithinAt (fun y ↦ Real.exp (alpha * y))
          (alpha * Real.exp (alpha * w)) (Icc 0 z) w := by
        have hlin : HasDerivAt (fun y : ℝ ↦ alpha * y) alpha w := by
          simpa using (hasDerivAt_id w).const_mul alpha
        exact (hlin.exp.hasDerivWithinAt).congr_deriv (by ring)
      have hw2 := (hderiv w hwm).mono (Icc_subset_Icc_right hz.2)
      refine (hw1.mul hw2).congr_deriv ?_
      have hfl := hflux_eq w hwm
      rw [linearRichardsTotalFlux_def] at hfl
      have hKw := (hK_pos w hwm).ne'
      field_simp [hts.ne', ha, hKw] at hfl ⊢
      linarith
    have hint_c : ContinuousOn (fun w ↦ C₀ * alpha * theta_s * (Real.exp (alpha * w) / K_s w))
        (Icc 0 z) :=
      continuousOn_const.mul
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).div
          (hK_cont.mono (Icc_subset_Icc_right hz.2))
          fun w hw ↦ (hK_pos w (Icc_subset_Icc_right hz.2 hw)).ne')
    have hcont_th : ContinuousOn theta (Icc 0 z) := fun w hw ↦
      ((hderiv w (Icc_subset_Icc_right hz.2 hw)).continuousWithinAt).mono
        (Icc_subset_Icc_right hz.2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hcont_th)
      (fun w hw ↦ (hdz w (Ioo_subset_Icc_self hw)).hasDerivAt
        (Icc_mem_nhds hw.1 hw.2))
      ((hint_c.mono (uIcc_of_le hz.1).subset).intervalIntegrable)
    simp only [Pi.mul_apply, Function.comp_apply, Pi.mul_def, id_eq] at hftc
    rw [intervalIntegral.integral_const_mul, mul_zero, Real.exp_zero, one_mul, hsol.bottom_eq]
      at hftc
    rw [linearRichardsComplianceInt]
    linarith
  have hC₀_eq : C₀ = linearRichardsFluxConst K_s theta_s alpha L Theta_0 q := by
    have hL_eq := hsol_exp L ⟨hL, le_rfl⟩
    have hthetaL : theta L = Real.exp (-alpha * L) *
        (Theta_0 + C₀ * alpha * theta_s * linearRichardsComplianceInt K_s alpha L) := by
      rw [← hL_eq, ← mul_assoc, ← Real.exp_add, show -alpha * L + alpha * L = 0 by ring,
        Real.exp_zero, one_mul]
    rw [hthetaL] at htop_fl
    have hlin : C₀ * linearRichardsDenom K_s alpha L =
        (K_s L / theta_s) * Real.exp (-alpha * L) * Theta_0 - q := by
      dsimp only [linearRichardsDenom]
      field_simp [hts.ne'] at htop_fl ⊢
      linarith
    rw [linearRichardsFluxConst, ← hlin, mul_div_cancel_right₀ _ hden]
  intro z hz
  rw [linearRichardsSol, ← hC₀_eq, ← hsol_exp z hz, ← mul_assoc, ← Real.exp_add,
    show -alpha * z + alpha * z = 0 by ring, Real.exp_zero, one_mul]

/-- When `K_s` is constant (`≡ K₀`), the boundary denominator equals `exp (-α L)`. -/
theorem linearRichardsDenom_const {K0 alpha L : ℝ} (hK0 : K0 ≠ 0) (ha : alpha ≠ 0) :
    linearRichardsDenom (fun _ ↦ K0) alpha L = Real.exp (-alpha * L) := by
  have hint : linearRichardsComplianceInt (fun _ ↦ K0) alpha L =
      (Real.exp (alpha * L) - 1) / (alpha * K0) := by
    rw [linearRichardsComplianceInt, intervalIntegral.integral_div]
    have hderiv : ∀ s ∈ uIcc 0 L,
        HasDerivAt (fun t ↦ alpha⁻¹ * Real.exp (alpha * t)) (Real.exp (alpha * s)) s := by
      intro s _
      have hlin : HasDerivAt (fun t : ℝ ↦ alpha * t) alpha s := by
        simpa using (hasDerivAt_id s).const_mul alpha
      refine (hlin.exp.const_mul alpha⁻¹).congr_deriv ?_
      rw [mul_comm (Real.exp (alpha * s)) alpha, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    have hcont : Continuous (fun s ↦ Real.exp (alpha * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 L),
      mul_zero, Real.exp_zero, ← mul_sub]
    field_simp [ha, hK0]
  rw [linearRichardsDenom, hint]
  have h1 : Real.exp (-alpha * L) * Real.exp (alpha * L) = 1 := by
    rw [← Real.exp_add, show -alpha * L + alpha * L = 0 by ring, Real.exp_zero]
  have h2 : 1 - K0 * alpha * Real.exp (-alpha * L) *
      ((Real.exp (alpha * L) - 1) / (alpha * K0)) =
      1 - Real.exp (-alpha * L) * Real.exp (alpha * L) + Real.exp (-alpha * L) := by
    field_simp [ha, hK0]
    ring
  rw [h2, h1, sub_self, zero_add]

/-- Unconditional positivity and classical solvability for constant `K_s ≡ K₀ > 0` under
nonpositive top flux `q ≤ 0` (downward infiltration or zero-flux boundary condition). -/
theorem isClassicalLinearRichardsSol_const_of_nonpos_flux
    {K0 theta_s alpha L Theta_0 q : ℝ} (hK0 : 0 < K0) (hts : 0 < theta_s) (ha : 0 < alpha)
    (hL : 0 < L) (hT0 : 0 < Theta_0) (hq : q ≤ 0) :
    linearRichardsDenom (fun _ ↦ K0) alpha L ≠ 0 ∧
    (∀ z ∈ Icc 0 L, 0 < linearRichardsSol (fun _ ↦ K0) theta_s alpha L Theta_0 q z) ∧
    IsClassicalLinearRichardsSol (fun _ ↦ K0) theta_s alpha L Theta_0 q
      (linearRichardsSol (fun _ ↦ K0) theta_s alpha L Theta_0 q) := by
  have hden : linearRichardsDenom (fun _ ↦ K0) alpha L ≠ 0 := by
    rw [linearRichardsDenom_const hK0.ne' ha.ne']
    exact (Real.exp_pos _).ne'
  have hC_pos : 0 < linearRichardsFluxConst (fun _ ↦ K0) theta_s alpha L Theta_0 q := by
    rw [linearRichardsFluxConst, linearRichardsDenom_const hK0.ne' ha.ne']
    have hnum : 0 < (K0 / theta_s) * Real.exp (-alpha * L) * Theta_0 - q := by
      have hp : 0 < (K0 / theta_s) * Real.exp (-alpha * L) * Theta_0 :=
        mul_pos (mul_pos (div_pos hK0 hts) (Real.exp_pos _)) hT0
      linarith
    exact div_pos hnum (Real.exp_pos _)
  have hpos : ∀ z ∈ Icc 0 L,
      0 < linearRichardsSol (fun _ ↦ K0) theta_s alpha L Theta_0 q z := by
    intro z hz
    have hcomp_nn : 0 ≤ linearRichardsComplianceInt (fun _ ↦ K0) alpha z :=
      intervalIntegral.integral_nonneg hz.1 fun s _ ↦
        div_nonneg (Real.exp_pos _).le hK0.le
    rw [linearRichardsSol]
    refine mul_pos (Real.exp_pos _) ?_
    have hterm : 0 ≤ linearRichardsFluxConst (fun _ ↦ K0) theta_s alpha L Theta_0 q *
        alpha * theta_s * linearRichardsComplianceInt (fun _ ↦ K0) alpha z :=
      mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le ha.le) hts.le) hcomp_nn
    linarith
  exact ⟨hden, hpos, isClassicalLinearRichardsSol_linearRichardsSol hL hts ha.ne'
    continuousOn_const (fun _ _ ↦ hK0) hden hpos⟩

/-- Classical two-layer heterogeneous Gardner–Russo Richards solution on `[0, z₀] ∪ [z₀, L]`:
strictly positive hydraulic conductivities `K₁, K₂` and saturated water contents `θ_{s1}, θ_{s2}`,
nonzero exponents `α₁, α₂`, classical saturation-based Richards ODEs on `(0, z₀)` and `(z₀, L)`,
bottom Dirichlet condition `θ₁(0) = Θ₀`, top Neumann flux `-q` at `z = L`, and interface continuity
of pressure head `ψ₁(z₀) = ψ₂(z₀)` and total Darcy flux across `z = z₀`. -/
structure IsTwoLayerLinearRichardsSol (K1 K2 theta_s1 theta_s2 alpha1 alpha2 z0 L Theta_0 q : ℝ)
    (theta1 theta2 : ℝ → ℝ) : Prop where
  /-- Interface position `z₀` lies strictly above `0`. -/
  z0_pos : 0 < z0
  /-- Total column height `L` strictly exceeds `z₀`. -/
  z0_lt_L : z0 < L
  /-- Strictly positive lower-layer saturated hydraulic conductivity. -/
  K1_pos : 0 < K1
  /-- Strictly positive upper-layer saturated hydraulic conductivity. -/
  K2_pos : 0 < K2
  /-- Strictly positive lower-layer saturated water content. -/
  theta_s1_pos : 0 < theta_s1
  /-- Strictly positive upper-layer saturated water content. -/
  theta_s2_pos : 0 < theta_s2
  /-- Nonzero lower-layer Gardner exponent. -/
  alpha1_ne_zero : alpha1 ≠ 0
  /-- Nonzero upper-layer Gardner exponent. -/
  alpha2_ne_zero : alpha2 ≠ 0
  /-- Bottom Dirichlet boundary condition `θ₁(0) = Θ₀`. -/
  bottom_eq : theta1 0 = Theta_0
  /-- Strict positivity of lower-layer saturation on `[0, z₀]`. -/
  pos_on₁ : ∀ z ∈ Icc 0 z0, 0 < theta1 z
  /-- Strict positivity of upper-layer saturation on `[z₀, L]`. -/
  pos_on₂ : ∀ z ∈ Icc z0 L, 0 < theta2 z
  /-- Continuity of pressure head `ψ₁(z₀) = ψ₂(z₀)` across the soil interface `z₀`. -/
  head_continuous :
    gardnerHead theta_s1 alpha1 (theta1 z0) = gardnerHead theta_s2 alpha2 (theta2 z0)
  /-- Layerwise classical Richards equations, interface Darcy-flux continuity, and top flux BC. -/
  exists_deriv : ∃ theta1' theta2' : ℝ → ℝ,
    (∀ z ∈ Icc 0 z0, HasDerivWithinAt theta1 (theta1' z) (Icc 0 z0) z) ∧
    (∀ z ∈ Icc z0 L, HasDerivWithinAt theta2 (theta2' z) (Icc z0 L) z) ∧
    ContinuousOn (linearRichardsTotalFlux (fun _ ↦ K1) theta_s1 alpha1 theta1 theta1')
      (Icc 0 z0) ∧
    ContinuousOn (linearRichardsTotalFlux (fun _ ↦ K2) theta_s2 alpha2 theta2 theta2')
      (Icc z0 L) ∧
    (∀ z ∈ Ioo 0 z0, HasDerivAt
      (fun w ↦ gardnerConductivity K1 alpha1 (gardnerHead theta_s1 alpha1 (theta1 w)) *
        (1 / (alpha1 * theta1 w)) * theta1' w +
        gardnerConductivity K1 alpha1 (gardnerHead theta_s1 alpha1 (theta1 w))) 0 z) ∧
    (∀ z ∈ Ioo z0 L, HasDerivAt
      (fun w ↦ gardnerConductivity K2 alpha2 (gardnerHead theta_s2 alpha2 (theta2 w)) *
        (1 / (alpha2 * theta2 w)) * theta2' w +
        gardnerConductivity K2 alpha2 (gardnerHead theta_s2 alpha2 (theta2 w))) 0 z) ∧
    linearRichardsTotalFlux (fun _ ↦ K1) theta_s1 alpha1 theta1 theta1' z0 =
      linearRichardsTotalFlux (fun _ ↦ K2) theta_s2 alpha2 theta2 theta2' z0 ∧
    gardnerConductivity K2 alpha2 (gardnerHead theta_s2 alpha2 (theta2 L)) *
      (1 / (alpha2 * theta2 L)) * theta2' L = -q

private lemma layer_flux_const_and_exp {a b K ts alpha : ℝ} {theta theta' : ℝ → ℝ}
    (hab : a < b) (hK : 0 < K) (hts : 0 < ts) (ha : alpha ≠ 0)
    (hpos : ∀ z ∈ Icc a b, 0 < theta z)
    (hderiv : ∀ z ∈ Icc a b, HasDerivWithinAt theta (theta' z) (Icc a b) z)
    (hcont : ContinuousOn (linearRichardsTotalFlux (fun _ ↦ K) ts alpha theta theta') (Icc a b))
    (hode : ∀ z ∈ Ioo a b, HasDerivAt
      (fun w ↦ gardnerConductivity K alpha (gardnerHead ts alpha (theta w)) *
        (1 / (alpha * theta w)) * theta' w +
        gardnerConductivity K alpha (gardnerHead ts alpha (theta w))) 0 z) :
    let C := linearRichardsTotalFlux (fun _ ↦ K) ts alpha theta theta' a
    linearRichardsTotalFlux (fun _ ↦ K) ts alpha theta theta' b = C ∧
    ∀ z ∈ Icc a b,
      theta z = theta a * Real.exp (-alpha * (z - a)) +
        (C * ts / K) * (1 - Real.exp (-alpha * (z - a))) := by
  intro C
  have hflux : ∀ z ∈ Icc a b,
      linearRichardsTotalFlux (fun _ ↦ K) ts alpha theta theta' z = C := fun z hz ↦ by
    refine eq_of_continuousOn_Icc_hasDerivAt_zero hcont (fun w hw ↦ ?_) hz ⟨le_rfl, hab.le⟩
    refine (hode w hw).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hw) fun y hy ↦ ?_)
    have hym := Ioo_subset_Icc_self hy
    rw [gardnerDiffusivity_eq hts ha (hpos y hym),
      gardnerConductivity_gardnerHead hts ha (hpos y hym), linearRichardsTotalFlux_def]
  refine ⟨hflux b ⟨hab.le, le_rfl⟩, fun z hz ↦ ?_⟩
  have hdz : ∀ w ∈ Icc a z,
      HasDerivWithinAt
        (fun y ↦ Real.exp (alpha * (y - a)) * theta y -
          (C * ts / K) * Real.exp (alpha * (y - a))) 0 (Icc a z) w := by
    intro w hw
    have hwm : w ∈ Icc a b := ⟨hw.1, hw.2.trans hz.2⟩
    have hexp : HasDerivWithinAt (fun y ↦ Real.exp (alpha * (y - a)))
        (alpha * Real.exp (alpha * (w - a))) (Icc a z) w := by
      have hlin : HasDerivAt (fun y : ℝ ↦ alpha * (y - a)) alpha w := by
        simpa using ((hasDerivAt_id w).sub_const a).const_mul alpha
      exact (hlin.exp.hasDerivWithinAt).congr_deriv (by ring)
    have hth := (hderiv w hwm).mono (Icc_subset_Icc_right hz.2)
    refine ((hexp.mul hth).sub (hexp.const_mul (C * ts / K))).congr_deriv ?_
    have hfl := hflux w hwm
    rw [linearRichardsTotalFlux_def] at hfl
    field_simp [hK.ne', hts.ne', ha] at hfl ⊢
    have h0 : K * (alpha * theta w + theta' w) - alpha * ts * C = 0 := by linarith
    rw [h0]; ring
  have hcont_th : ContinuousOn theta (Icc a z) := fun w hw ↦
    ((hderiv w ⟨hw.1, hw.2.trans hz.2⟩).continuousWithinAt).mono (Icc_subset_Icc_right hz.2)
  let F : ℝ → ℝ := fun y ↦
    Real.exp (alpha * (y - a)) * theta y - (C * ts / K) * Real.exp (alpha * (y - a))
  have hcontF : ContinuousOn F (Icc a z) :=
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
      ).continuousOn).mul hcont_th).sub
      (continuousOn_const.mul
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn))
  have hFa_eq : F z = F a := eq_of_continuousOn_Icc_hasDerivAt_zero hcontF
    (fun w hw ↦ (hdz w (Ioo_subset_Icc_self hw)).hasDerivAt (Icc_mem_nhds hw.1 hw.2))
    ⟨hz.1, le_rfl⟩ ⟨le_rfl, hz.1⟩
  dsimp only [F] at hFa_eq
  rw [sub_self, mul_zero, Real.exp_zero, one_mul, mul_one] at hFa_eq
  have hmul : Real.exp (-alpha * (z - a)) * Real.exp (alpha * (z - a)) = 1 := by
    rw [← Real.exp_add, show -alpha * (z - a) + alpha * (z - a) = 0 by ring, Real.exp_zero]
  calc theta z = Real.exp (-alpha * (z - a)) * (Real.exp (alpha * (z - a)) * theta z) := by
          rw [← mul_assoc, hmul, one_mul]
    _ = Real.exp (-alpha * (z - a)) *
          (theta a - C * ts / K + (C * ts / K) * Real.exp (alpha * (z - a))) := by
          congr 1; linarith
    _ = theta a * Real.exp (-alpha * (z - a)) +
          (C * ts / K) * (1 - Real.exp (-alpha * (z - a))) := by
          have h1 : Real.exp (-alpha * (z - a)) *
              ((C * ts / K) * Real.exp (alpha * (z - a))) = C * ts / K := by
            calc Real.exp (-alpha * (z - a)) * ((C * ts / K) * Real.exp (alpha * (z - a)))
                = (C * ts / K) * (Real.exp (-alpha * (z - a)) * Real.exp (alpha * (z - a))) := by
                    ring
              _ = C * ts / K := by rw [hmul, mul_one]
          linarith

private lemma layer_exp_solves_ode {a b K ts alpha C theta_a : ℝ} {theta : ℝ → ℝ}
    (hK : 0 < K) (hts : 0 < ts) (ha : alpha ≠ 0)
    (hpos : ∀ z ∈ Icc a b, 0 < theta z)
    (hexp : ∀ z ∈ Icc a b,
      theta z = theta_a * Real.exp (-alpha * (z - a)) +
        (C * ts / K) * (1 - Real.exp (-alpha * (z - a)))) :
    let theta' : ℝ → ℝ := fun z ↦
      (-alpha * theta_a + C * ts * alpha / K) * Real.exp (-alpha * (z - a))
    (∀ z ∈ Icc a b, HasDerivWithinAt theta (theta' z) (Icc a b) z) ∧
    (∀ z ∈ Icc a b, linearRichardsTotalFlux (fun _ ↦ K) ts alpha theta theta' z = C) ∧
    ContinuousOn (linearRichardsTotalFlux (fun _ ↦ K) ts alpha theta theta') (Icc a b) ∧
    (∀ z ∈ Ioo a b, HasDerivAt
      (fun w ↦ gardnerConductivity K alpha (gardnerHead ts alpha (theta w)) *
        (1 / (alpha * theta w)) * theta' w +
        gardnerConductivity K alpha (gardnerHead ts alpha (theta w))) 0 z) := by
  intro theta'
  let g : ℝ → ℝ := fun z ↦
    theta_a * Real.exp (-alpha * (z - a)) + (C * ts / K) * (1 - Real.exp (-alpha * (z - a)))
  have hderiv : ∀ z ∈ Icc a b, HasDerivWithinAt theta (theta' z) (Icc a b) z := by
    intro z hz
    have he : HasDerivAt (fun w : ℝ ↦ Real.exp (-alpha * (w - a)))
        (-alpha * Real.exp (-alpha * (z - a))) z := by
      have hlin : HasDerivAt (fun w : ℝ ↦ -alpha * (w - a)) (-alpha) z := by
        simpa using ((hasDerivAt_id z).sub_const a).const_mul (-alpha)
      exact hlin.exp.congr_deriv (by ring)
    have hg : HasDerivAt g (theta' z) z := by
      refine ((he.const_mul theta_a).add
        (((hasDerivAt_const z (1 : ℝ)).sub he).const_mul (C * ts / K))).congr_deriv ?_
      dsimp only [theta']; field_simp [hK.ne']; ring
    exact hg.hasDerivWithinAt.congr hexp (hexp z hz)
  have hfl : ∀ z ∈ Icc a b, linearRichardsTotalFlux (fun _ ↦ K) ts alpha theta theta' z = C := by
    intro z hz
    rw [linearRichardsTotalFlux_def, hexp z hz]
    dsimp only [theta']; field_simp [hK.ne', hts.ne', ha]; ring
  have hcont : ContinuousOn (linearRichardsTotalFlux (fun _ ↦ K) ts alpha theta theta')
      (Icc a b) := continuousOn_const.congr fun z hz ↦ hfl z hz
  refine ⟨hderiv, hfl, hcont, fun z hz ↦ ?_⟩
  refine (hasDerivAt_const z C).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) fun y hy ↦ ?_)
  have hym := Ioo_subset_Icc_self hy
  rw [gardnerDiffusivity_eq hts ha (hpos y hym),
    gardnerConductivity_gardnerHead hts ha (hpos y hym)]
  exact hfl y hym

/-- Exact piecewise exponential characterization of classical two-layer Gardner–Russo solutions
under strictly positive conductivities and saturated water contents (`0 < K₁, K₂, θ_{s1}, θ_{s2}`)
and nonzero exponents (`α₁, α₂ ≠ 0`). -/
theorem isTwoLayerLinearRichardsSol_iff_exp
    {K1 K2 theta_s1 theta_s2 alpha1 alpha2 z0 L Theta_0 q : ℝ} {theta1 theta2 : ℝ → ℝ}
    (hz0 : 0 < z0) (hL : z0 < L) (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hts1 : 0 < theta_s1) (hts2 : 0 < theta_s2) (ha1 : alpha1 ≠ 0) (ha2 : alpha2 ≠ 0) :
    IsTwoLayerLinearRichardsSol K1 K2 theta_s1 theta_s2 alpha1 alpha2 z0 L Theta_0 q
        theta1 theta2 ↔
      theta1 0 = Theta_0 ∧
      (∀ z ∈ Icc 0 z0, 0 < theta1 z) ∧ (∀ z ∈ Icc z0 L, 0 < theta2 z) ∧
      gardnerHead theta_s1 alpha1 (theta1 z0) = gardnerHead theta_s2 alpha2 (theta2 z0) ∧
      ∃ C : ℝ,
        (∀ z ∈ Icc 0 z0, theta1 z =
          Theta_0 * Real.exp (-alpha1 * z) + (C * theta_s1 / K1) * (1 - Real.exp (-alpha1 * z))) ∧
        (∀ z ∈ Icc z0 L, theta2 z =
          theta2 z0 * Real.exp (-alpha2 * (z - z0)) +
            (C * theta_s2 / K2) * (1 - Real.exp (-alpha2 * (z - z0)))) ∧
        C - (K2 / theta_s2) * theta2 L = -q := by
  constructor
  · intro hsol
    rcases hsol.exists_deriv with ⟨t1', t2', hd1, hd2, hc1, hc2, ho1, ho2, hfl_z0, htop⟩
    rcases layer_flux_const_and_exp hz0 hK1 hts1 ha1 hsol.pos_on₁ hd1 hc1 ho1 with ⟨hb1, hexp1⟩
    rcases layer_flux_const_and_exp hL hK2 hts2 ha2 hsol.pos_on₂ hd2 hc2 ho2 with ⟨hb2, hexp2⟩
    let C := linearRichardsTotalFlux (fun _ ↦ K2) theta_s2 alpha2 theta2 t2' z0
    have hC1 : linearRichardsTotalFlux (fun _ ↦ K1) theta_s1 alpha1 theta1 t1' 0 = C := by
      rw [← hb1, hfl_z0]
    refine ⟨hsol.bottom_eq, hsol.pos_on₁, hsol.pos_on₂, hsol.head_continuous, ⟨C, ?_, hexp2, ?_⟩⟩
    · intro z hz
      have h := hexp1 z hz
      rwa [hsol.bottom_eq, sub_zero, hC1] at h
    · have hLm : L ∈ Icc z0 L := ⟨hL.le, le_rfl⟩
      rw [gardnerDiffusivity_eq hts2 ha2 (hsol.pos_on₂ L hLm)] at htop
      rw [linearRichardsTotalFlux_def] at hb2
      linarith
  · rintro ⟨hb, hp1, hp2, hhead, ⟨C, hexp1, hexp2, htop_C⟩⟩
    have hexp1' : ∀ z ∈ Icc 0 z0, theta1 z =
        Theta_0 * Real.exp (-alpha1 * (z - 0)) +
          (C * theta_s1 / K1) * (1 - Real.exp (-alpha1 * (z - 0))) := by
      intro z hz; simpa [sub_zero] using hexp1 z hz
    rcases layer_exp_solves_ode hK1 hts1 ha1 hp1 hexp1' with ⟨hd1, hfl1, hc1, ho1⟩
    rcases layer_exp_solves_ode hK2 hts2 ha2 hp2 hexp2 with ⟨hd2, hfl2, hc2, ho2⟩
    refine ⟨hz0, hL, hK1, hK2, hts1, hts2, ha1, ha2, hb, hp1, hp2, hhead,
      ⟨_, _, hd1, hd2, hc1, hc2, ho1, ho2, ?_, ?_⟩⟩
    · rw [hfl1 z0 ⟨hz0.le, le_rfl⟩, hfl2 z0 ⟨le_rfl, hL.le⟩]
    · have hLm : L ∈ Icc z0 L := ⟨hL.le, le_rfl⟩
      have hflL := hfl2 L hLm
      rw [linearRichardsTotalFlux_def] at hflL
      rw [gardnerDiffusivity_eq hts2 ha2 (hp2 L hLm)]
      linarith

/-- **Saturation Jump at a Two-Layer Soil Interface**: whenever `(θ₁, θ₂)` is a classical
two-layer Gardner–Russo solution across `z₀ ∈ (0, L)`, the saturation exhibits the exact jump
ratio `θ₂(z₀) / θ₁(z₀) = (θ_{s2} / θ_{s1}) exp((α₂ - α₁) ψ(z₀))`. -/
theorem twoLayerLinearRichards_saturation_jump {K1 K2 theta_s1 theta_s2 alpha1 alpha2 z0 L
    Theta_0 q : ℝ} {theta1 theta2 : ℝ → ℝ}
    (hsol : IsTwoLayerLinearRichardsSol K1 K2 theta_s1 theta_s2 alpha1 alpha2 z0 L Theta_0 q
      theta1 theta2) :
    let psi0 := gardnerHead theta_s1 alpha1 (theta1 z0)
    theta2 z0 / theta1 z0 = (theta_s2 / theta_s1) * Real.exp ((alpha2 - alpha1) * psi0) := by
  intro psi0
  have h1 : theta1 z0 = gardnerSaturation theta_s1 alpha1 psi0 :=
    (gardnerSaturation_gardnerHead hsol.theta_s1_pos hsol.alpha1_ne_zero
      (hsol.pos_on₁ z0 ⟨hsol.z0_pos.le, le_rfl⟩)).symm
  have h2 : theta2 z0 =
      gardnerSaturation theta_s2 alpha2 (gardnerHead theta_s2 alpha2 (theta2 z0)) :=
    (gardnerSaturation_gardnerHead hsol.theta_s2_pos hsol.alpha2_ne_zero
      (hsol.pos_on₂ z0 ⟨le_rfl, hsol.z0_lt_L.le⟩)).symm
  rw [← hsol.head_continuous] at h2
  change theta2 z0 = gardnerSaturation theta_s2 alpha2 psi0 at h2
  rw [h1, h2, gardnerSaturation_def, gardnerSaturation_def, sub_mul, Real.exp_sub]
  field_simp [hsol.theta_s1_pos.ne', (Real.exp_pos (alpha1 * psi0)).ne']

/-- Explicit two-layer classical solution witness on the heterogeneous soil geometry `z₀ = 6`,
`L = 10`, `α₁ = 2`, `α₂ = 1`, `K₁ = 1`, `K₂ = 10`, `θ_{s1} = θ_{s2} = 1`, inhabiting
`IsTwoLayerLinearRichardsSol` and exhibiting the interface saturation jump
`θ₁(6) = exp (-2) ≠ exp (-1) = θ₂(6)`. -/
theorem twoLayerLinearRichards_interface_discontinuity_witness :
    let Theta_0 : ℝ := Real.exp 10
    let q : ℝ := 10 * Real.exp (-5)
    let theta1 : ℝ → ℝ := fun z ↦ Real.exp (-2 * z) * Real.exp 10
    let theta2 : ℝ → ℝ := fun z ↦ Real.exp (-(z - 6)) * Real.exp (-1)
    IsTwoLayerLinearRichardsSol 1 10 1 1 2 1 6 10 Theta_0 q theta1 theta2 ∧
      theta1 6 = Real.exp (-2) ∧ theta2 6 = Real.exp (-1) ∧ theta1 6 ≠ theta2 6 := by
  intro Theta_0 q theta1 theta2
  have h1 : theta1 6 = Real.exp (-2) := by
    dsimp only [theta1]; rw [← Real.exp_add]; congr 1; ring
  have h2 : theta2 6 = Real.exp (-1) := by simp [theta2]
  have hhead : gardnerHead 1 2 (theta1 6) = gardnerHead 1 1 (theta2 6) := by
    rw [h1, h2, gardnerHead_def, gardnerHead_def, div_one, div_one, Real.log_exp]
    norm_num [Real.log_exp]
  have hsol : IsTwoLayerLinearRichardsSol 1 10 1 1 2 1 6 10 Theta_0 q theta1 theta2 := by
    rw [isTwoLayerLinearRichardsSol_iff_exp (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    refine ⟨by simp [theta1, Theta_0], fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _),
      fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _), hhead, ⟨0, ?_, ?_, ?_⟩⟩
    · intro z _; dsimp only [theta1, Theta_0]; ring
    · intro z _; rw [h2]; dsimp only [theta2]; simp only [neg_one_mul]; ring
    · have h2_10 : theta2 10 = Real.exp (-5) := by
        dsimp only [theta2]; rw [← Real.exp_add]; congr 1; ring
      rw [h2_10]; dsimp only [q]; ring
  refine ⟨hsol, h1, h2, ?_⟩
  rw [h1, h2, ne_eq, Real.exp_eq_exp]
  norm_num

/-- **Log-Normal Random Field Realization Positivity**: for any truncated KL expansion
`K_s(z, ξ) = logNormalKLField g0 lam g z ξ`, `K_s(·, ξ)` is strictly positive everywhere. -/
theorem logNormalKLField_linearRichards_pos {d : ℕ} (g0 : ℝ → ℝ) (lam : Fin d → ℝ)
    (g : Fin d → ℝ → ℝ) (z : ℝ) (ξ : Fin d → ℝ) :
    0 < logNormalKLField g0 lam g z ξ :=
  logNormalKLField_pos g0 lam g z ξ

end Papers.arxiv_1709_02488
