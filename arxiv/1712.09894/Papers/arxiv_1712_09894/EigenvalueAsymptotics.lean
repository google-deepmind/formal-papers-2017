module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Dehghan, Angelo B. Mingarelli,
   "Fractional Sturm-Liouville eigenvalue problems, II", arXiv:1712.09894 (v2),
   https://arxiv.org/abs/1712.09894, DOI: https://doi.org/10.3390/fractalfract6090487. Original
   paper copyright (c) 2017–2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1712_09894.EigenvalueExistence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial

/-!
# Dispersion Relation, Real-Spectrum Finiteness, and Eigenvalue Asymptotics (Section 7, Part II)

Formalizes the second half of Section 7 (`Existence and asymptotic distribution of the eigenvalues`)
and Section 8 (`Closing remarks`) of Dehghan and Mingarelli, *Fractional Sturm-Liouville eigenvalue
problems, II* (`arXiv:1712.09894v2`):

- exact dispersion relation (`Equation (7.7)`) with the exact Mittag-Leffler shift term
  $-\Gamma(1 - \alpha)^{-1}$ and $-\lambda^{-1}$ sign, together with the $O(\lambda^{-3/2})$
  (hence $O(\lambda^{-1/2})$) real-axis characteristic remainder bound for $\lambda \to +\infty$;
- unconditional finiteness of the set of real eigenvalues and unconditional infinitude of the set
  of non-real eigenvalues for every $1/2 < \alpha < 1$ and $q \in AC[0, 1]$;
- continuity of $\alpha \mapsto E_{2\alpha, 2}(-\lambda)$ as $\alpha \to 1^-$ and unconditional
  unbounded growth of the number of real eigenvalues for $q \equiv 0$ as $\alpha \to 1^-$;
- zero-enclosing intervals $I_n(\alpha)$ (`Equation (7.8)`), their nonemptiness and pairwise
  disjointness, coupled localization of the first real eigenvalue $\lambda_{2n}(\alpha)$
  (`Equation (7.9)`), genuine characterization of the classical Dirichlet spectrum
  (`IsClassicalDirichletEigenvalue`), endpoint limits as $\alpha \to 1^-$, and Weyl asymptotics
  for any strictly increasing enumeration of the classical Dirichlet eigenvalues.

## Main declarations

- `Papers.arxiv_1712_09894.mittagLeffler_add_one_eq_inv_mul_sub`,
  `Papers.arxiv_1712_09894.characteristicFun_eq_disp`,
  `Papers.arxiv_1712_09894.exists_characteristicFun_sub_mittagLeffler_le_div_rpow_three_halves`,
  `Papers.arxiv_1712_09894.exists_characteristicFun_sub_mittagLeffler_le_div_sqrt`
- `Papers.arxiv_1712_09894.eventually_characteristicFun_pos_real_ne_zero`,
  `Papers.arxiv_1712_09894.eventually_characteristicFun_neg_real_ne_zero`,
  `Papers.arxiv_1712_09894.finite_real_characteristicFun_zeros`,
  `Papers.arxiv_1712_09894.finite_real_isFractionalSLEigenvalue`,
  `Papers.arxiv_1712_09894.infinite_nonreal_characteristicFun_zeros`,
  `Papers.arxiv_1712_09894.infinite_nonreal_isFractionalSLEigenvalue`
- `Papers.arxiv_1712_09894.tendsto_real_mittagLeffler_two_mul_two_nhdsLT_one`,
  `Papers.arxiv_1712_09894.exists_many_real_eigenvalues_zero_potential`
- `Papers.arxiv_1712_09894.eigenvalueIntervalLeft`,
  `Papers.arxiv_1712_09894.eigenvalueIntervalRight`,
  `Papers.arxiv_1712_09894.eigenvalueInterval`,
  `Papers.arxiv_1712_09894.eigenvalueApprox`,
  `Papers.arxiv_1712_09894.eigenvalueIntervalLeft_pos`,
  `Papers.arxiv_1712_09894.eigenvalueIntervalLeft_lt_right`,
  `Papers.arxiv_1712_09894.eigenvalueIntervalRight_lt_next_left`,
  `Papers.arxiv_1712_09894.eigenvalueInterval_pairwiseDisjoint`,
  `Papers.arxiv_1712_09894.exists_first_eigenvalue_in_eigenvalueInterval`
- `Papers.arxiv_1712_09894.IsClassicalDirichletEigenvalue`,
  `Papers.arxiv_1712_09894.isClassicalDirichletEigenvalue_iff`,
  `Papers.arxiv_1712_09894.tendsto_eigenvalueIntervalLeft_nhdsLT_one`,
  `Papers.arxiv_1712_09894.tendsto_eigenvalueIntervalRight_nhdsLT_one`,
  `Papers.arxiv_1712_09894.tendsto_eigenvalueApprox_nhdsLT_one`,
  `Papers.arxiv_1712_09894.classicalDirichletEigenvalue_is_zero_mittagLeffler`,
  `Papers.arxiv_1712_09894.tendsto_classicalDirichletEigenvalue_weyl`

## Source correspondence

- `main.tex` (`arXiv:1712.09894v2`, Sections 7–8):
  - Equation (7.7) and real-ray asymptotic dispersion relation:
    `mittagLeffler_add_one_eq_inv_mul_sub`, `characteristicFun_eq_disp`,
    `exists_characteristicFun_sub_mittagLeffler_le_div_rpow_three_halves`,
    `exists_characteristicFun_sub_mittagLeffler_le_div_sqrt`
  - Finiteness of real eigenvalues and infinitude of non-real eigenvalues (Sections 7–8):
    `eventually_characteristicFun_pos_real_ne_zero`,
    `eventually_characteristicFun_neg_real_ne_zero`,
    `finite_real_characteristicFun_zeros`, `finite_real_isFractionalSLEigenvalue`,
    `infinite_nonreal_characteristicFun_zeros`, `infinite_nonreal_isFractionalSLEigenvalue`
  - Unbounded growth of real eigenvalues as $\alpha \to 1^-$ (Section 7):
    `tendsto_real_mittagLeffler_two_mul_two_nhdsLT_one`,
    `exists_many_real_eigenvalues_zero_potential`
  - Equations (7.8)–(7.9), classical Dirichlet limit, and Weyl asymptotics:
    `eigenvalueIntervalLeft`, `eigenvalueIntervalRight`, `eigenvalueInterval`,
    `eigenvalueApprox`, `eigenvalueIntervalLeft_pos`, `eigenvalueIntervalLeft_lt_right`,
    `eigenvalueIntervalRight_lt_next_left`, `eigenvalueInterval_pairwiseDisjoint`,
    `exists_first_eigenvalue_in_eigenvalueInterval`, `IsClassicalDirichletEigenvalue`,
    `isClassicalDirichletEigenvalue_iff`, `tendsto_eigenvalueIntervalLeft_nhdsLT_one`,
    `tendsto_eigenvalueIntervalRight_nhdsLT_one`, `tendsto_eigenvalueApprox_nhdsLT_one`,
    `classicalDirichletEigenvalue_is_zero_mittagLeffler`,
    `tendsto_classicalDirichletEigenvalue_weyl`
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_1712_09894

/-! ### Exact Dispersion Relation (`Equation (7.7)`) and Real-Ray Asymptotics -/

/-- Exact Mittag-Leffler index-shift identity for $E_{2\alpha, \alpha + 1}$:
for $\alpha > 0$ and $z \neq 0$,
$$E_{2\alpha, \alpha + 1}(z) =
  z^{-1}\bigl(E_{2\alpha, 1 - \alpha}(z) - \Gamma(1 - \alpha)^{-1}\bigr).$$ -/
theorem mittagLeffler_add_one_eq_inv_mul_sub {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : z ≠ 0) :
    Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) z =
      z⁻¹ * (Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((1 - α : ℝ) : ℂ) z -
        (Complex.Gamma ((1 - α : ℝ) : ℂ))⁻¹) := by
  have h2α : (0 : ℝ) < (((2 * α : ℝ) : ℂ)).re := by simpa using mul_pos two_pos hα
  have hsh := Complex.mul_mittagLeffler_add_left h2α ((1 - α : ℝ) : ℂ) z
  have hparam : ((2 * α : ℝ) : ℂ) + ((1 - α : ℝ) : ℂ) = ((α + 1 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hparam] at hsh
  calc Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) z
      = z⁻¹ * (z * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) z) := by
        rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    _ = z⁻¹ * (Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((1 - α : ℝ) : ℂ) z -
          (Complex.Gamma ((1 - α : ℝ) : ℂ))⁻¹) := by rw [hsh]

/-- Exact dispersion relation (`Equation (7.7)`): for $1/2 < \alpha < 1$, $q \in L^\infty(0, 1)$,
and $\lambda \neq 0$,
$$\Delta(\lambda) = E_{2\alpha, 2}(-\lambda) -
  \frac{1}{\lambda} \int_0^1
    \frac{E_{2\alpha, 1 - \alpha}(-\lambda (1 - s)^{2\alpha}) - \Gamma(1 - \alpha)^{-1}}
      {(1 - s)^\alpha}\, q(s) y(s, \lambda)\,ds.$$ -/
theorem characteristicFun_eq_disp {α Q : ℝ} {q : ℝ → ℂ} {lam : ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) (hlam : lam ≠ 0) :
    characteristicFun α q lam =
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (-lam) -
        lam⁻¹ * ∫ s in Ioo 0 1,
          ((Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((1 - α : ℝ) : ℂ)
              (-lam * (((1 - s) ^ (2 * α) : ℝ) : ℂ)) -
            (Complex.Gamma ((1 - α : ℝ) : ℂ))⁻¹) / (((1 - s) ^ α : ℝ) : ℂ)) *
            (q s * volterraSol α lam 0 1 q s) := by
  have hα0 : 0 < α := by linarith
  rw [characteristicFun_eq_mittagLeffler_add_integral hα_lo hα_hi hQ hq_meas hq_bdd,
    sub_eq_add_neg, ← neg_mul, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hu : 0 < 1 - s := sub_pos.mpr hs.2
  have huα : (((1 - s) ^ α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu _).ne'
  have hu2α : (((1 - s) ^ (2 * α) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu _).ne'
  have hz : -lam * (((1 - s) ^ (2 * α) : ℝ) : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hlam) hu2α
  have hpow : (((1 - s) ^ α : ℝ) : ℂ) * (((1 - s) ^ α : ℝ) : ℂ) =
      (((1 - s) ^ (2 * α) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hu, show α + α = 2 * α by ring]
  rw [mittagLeffler_add_one_eq_inv_mul_sub hα0 hz, neg_mul]
  field_simp [hlam, huα, hu2α]
  linear_combination
    -(Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((1 - α : ℝ) : ℂ)
        (-(lam * (((1 - s) ^ (2 * α) : ℝ) : ℂ))) -
      (Complex.Gamma ((1 - α : ℝ) : ℂ))⁻¹) * (q s * volterraSol α lam 0 1 q s) * hpow

/-- Sharp real-ray characteristic remainder bound: for $1/2 < \alpha < 1$ and
$q \in L^\infty(0, 1)$, there exists $C > 0$ such that for every real $x \ge 1$,
$$\left\|\Delta(x) - E_{2\alpha, 2}(-x)\right\| \le \frac{C}{x^{3/2}}.$$ -/
theorem exists_characteristicFun_sub_mittagLeffler_le_div_rpow_three_halves {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      ‖characteristicFun α q (x : ℂ) - Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (-(x : ℂ))‖ ≤
        C / x ^ (3 / 2 : ℝ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα_hi
  have h2α : 0 < 2 * α := by linarith
  let μ : ℝ := (α * Real.pi + Real.pi) / 2
  have hμ₁ : α * Real.pi < μ := by dsimp [μ]; nlinarith [Real.pi_pos]
  have hμ₂ : μ < Real.pi := by dsimp [μ]; nlinarith [Real.pi_pos]
  have hμ₁' : Real.pi * (2 * α) / 2 < μ := by linarith
  have hμ₂' : μ < min Real.pi (Real.pi * (2 * α)) :=
    lt_min hμ₂ (lt_of_lt_of_le hμ₂ (by nlinarith [Real.pi_pos]))
  obtain ⟨C_ml, hC_ml, hbd_ml⟩ :=
    Complex.exists_norm_mittagLeffler_le_div_one_add_norm h2α ((α + 1 : ℝ) : ℂ) hμ₁' hμ₂'
  obtain ⟨C_y, hC_y, hbd_y⟩ :=
    exists_norm_volterraSol_sector_le_div_sqrt hα_lo hα_hi hμ₁ hμ₂ hQ hq_meas hq_bdd
  let C : ℝ := max (C_ml * Q * C_y / (1 - α)) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx1 ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hxn : ‖(x : ℂ)‖ = x := by simp [Real.norm_of_nonneg hx0.le]
  have harg : μ ≤ |Complex.arg (-(x : ℂ))| := by
    have hneg : (-(x : ℂ)) = ((-x : ℝ) : ℂ) := by simp
    rw [hneg, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hx0), abs_of_pos Real.pi_pos]
    exact hμ₂.le
  rw [characteristicFun_eq_mittagLeffler_add_integral hα_lo hα_hi hQ hq_meas hq_bdd,
    add_sub_cancel_left]
  have hdom : IntegrableOn (fun s : ℝ ↦ (C_ml * Q * C_y / x ^ (3 / 2 : ℝ)) * (1 - s) ^ (1 - α - 1))
      (Ioo 0 1) := (Real.integrableOn_sub_rpow_Ioo h1α 1).const_mul _
  refine (norm_integral_le_of_norm_le hdom ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hu : 0 < 1 - s := sub_pos.mpr hs.2
    have huα : 0 < (1 - s) ^ α := Real.rpow_pos_of_pos hu _
    have hu2α : 0 < (1 - s) ^ (2 * α) := Real.rpow_pos_of_pos hu _
    have harg_s : μ ≤ |Complex.arg (-(x : ℂ) * (((1 - s) ^ (2 * α) : ℝ) : ℂ))| := by
      rw [mul_comm, Complex.arg_real_mul (-(x : ℂ)) hu2α]
      exact harg
    have hzn : ‖-(x : ℂ) * (((1 - s) ^ (2 * α) : ℝ) : ℂ)‖ = x * (1 - s) ^ (2 * α) := by
      rw [norm_mul, norm_neg, hxn, Complex.norm_real, Real.norm_of_nonneg hu2α.le]
    have hml := hbd_ml (-(x : ℂ) * (((1 - s) ^ (2 * α) : ℝ) : ℂ)) harg_s
    rw [hzn] at hml
    have hml' : (1 - s) ^ α *
        ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
          (-(x : ℂ) * (((1 - s) ^ (2 * α) : ℝ) : ℂ))‖ ≤
        C_ml / (x * (1 - s) ^ α) := by
      have hdiv : C_ml / (1 + x * (1 - s) ^ (2 * α)) ≤ C_ml / (x * (1 - s) ^ (2 * α)) :=
        div_le_div_of_nonneg_left hC_ml.le (mul_pos hx0 hu2α) (by linarith)
      have hpow : (1 - s) ^ (2 * α) = (1 - s) ^ α * (1 - s) ^ α := by
        rw [← Real.rpow_add hu, show α + α = 2 * α by ring]
      calc (1 - s) ^ α * _
          ≤ (1 - s) ^ α * (C_ml / (x * (1 - s) ^ (2 * α))) :=
            mul_le_mul_of_nonneg_left (hml.trans hdiv) huα.le
        _ = C_ml / (x * (1 - s) ^ α) := by rw [hpow]; field_simp [hx0.ne', huα.ne']
    have hy := hbd_y (x : ℂ) (by rwa [hxn]) harg s (Ioo_subset_Icc_self hs)
    rw [hxn] at hy
    have hx32 : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx0.le (by norm_num)]
      norm_num
    have hpow_neg : ((1 - s) ^ α)⁻¹ = (1 - s) ^ (1 - α - 1) := by
      rw [show 1 - α - 1 = -α by ring, Real.rpow_neg hu.le]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg huα.le]
    calc (1 - s) ^ α * ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
            (-(x : ℂ) * (((1 - s) ^ (2 * α) : ℝ) : ℂ))‖ *
          (‖q s‖ * ‖volterraSol α (x : ℂ) 0 1 q s‖)
        ≤ (C_ml / (x * (1 - s) ^ α)) * (Q * (C_y / Real.sqrt x)) :=
          mul_le_mul hml' (mul_le_mul (hq_bdd s hs) hy (norm_nonneg _) hQ)
            (by positivity) (by positivity)
      _ = (C_ml * Q * C_y / (x * Real.sqrt x)) * ((1 - s) ^ α)⁻¹ := by
          field_simp [hx0.ne', huα.ne', (Real.sqrt_pos.mpr hx0).ne']
      _ = (C_ml * Q * C_y / x ^ (3 / 2 : ℝ)) * (1 - s) ^ (1 - α - 1) := by
          rw [hx32, hpow_neg]
  · rw [integral_const_mul, Real.integral_sub_rpow_Ioo h1α zero_le_one, Real.one_rpow]
    have heq : C_ml * Q * C_y / x ^ (3 / 2 : ℝ) * (1 / (1 - α)) =
        (C_ml * Q * C_y / (1 - α)) / x ^ (3 / 2 : ℝ) := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx0.le _)

/-- Real-ray asymptotic characteristic equation $E_{2\alpha, 2}(-\lambda) + O(\lambda^{-1/2}) = 0$
(Section 7): for $1/2 < \alpha < 1$ and $q \in L^\infty(0, 1)$, there exists $C > 0$ such that for
every real $x \ge 1$,
$$\left\|\Delta(x) - E_{2\alpha, 2}(-x)\right\| \le \frac{C}{\sqrt{x}}.$$ -/
theorem exists_characteristicFun_sub_mittagLeffler_le_div_sqrt {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      ‖characteristicFun α q (x : ℂ) - Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (-(x : ℂ))‖ ≤
        C / Real.sqrt x := by
  obtain ⟨C, hC, hbd⟩ := exists_characteristicFun_sub_mittagLeffler_le_div_rpow_three_halves
    hα_lo hα_hi hQ hq_meas hq_bdd
  refine ⟨C, hC, fun x hx1 ↦ (hbd x hx1).trans ?_⟩
  have hle : Real.sqrt x ≤ x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  exact div_le_div_of_nonneg_left hC.le (Real.sqrt_pos.mpr (zero_lt_one.trans_le hx1)) hle

/-! ### Unconditional Finiteness of Real Eigenvalues and Infinitude of Non-Real Eigenvalues -/

/-- Nonvanishing of `characteristicFun α q` for all sufficiently large positive real $x$:
for $1/2 < \alpha < 1$ and $q \in L^\infty(0, 1)$, $\Delta(x) \neq 0$ eventually as
$x \to +\infty$. -/
theorem eventually_characteristicFun_pos_real_ne_zero {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    ∀ᶠ x : ℝ in atTop, characteristicFun α q (x : ℂ) ≠ 0 := by
  have h2α : 0 < 2 * α := by linarith
  have h2α_lt : 2 * α < 2 := by linarith
  have hG_pos : 0 < Real.Gamma (2 - 2 * α) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨C_ml, hC_ml, hbd_ml⟩ :=
    Real.exists_abs_mittagLeffler_neg_le_div_one_add h2α h2α_lt (2 - 2 * α)
  obtain ⟨C_rem, hC_rem, hbd_rem⟩ :=
    exists_characteristicFun_sub_mittagLeffler_le_div_rpow_three_halves
      hα_lo hα_hi hQ hq_meas hq_bdd
  have hsqrt_top : Tendsto (fun x : ℝ ↦ Real.sqrt x) atTop atTop := Real.tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hsqrt_top.eventually_gt_atTop (Real.Gamma (2 - 2 * α) * (C_ml + C_rem))] with x hx1 hgt
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hshift : Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (-(x : ℂ)) =
      (((Real.Gamma (2 - 2 * α) * x)⁻¹ : ℝ) : ℂ) -
        (x : ℂ)⁻¹ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 - 2 * α : ℝ) : ℂ) (-(x : ℂ)) := by
    have hsh := Complex.mul_mittagLeffler_add_left (α := ((2 * α : ℝ) : ℂ))
      (by simpa using h2α) ((2 - 2 * α : ℝ) : ℂ) (-(x : ℂ))
    have hparam : ((2 * α : ℝ) : ℂ) + ((2 - 2 * α : ℝ) : ℂ) = 2 := by push_cast; ring
    rw [hparam] at hsh
    have hG_ofReal : Complex.Gamma ((2 - 2 * α : ℝ) : ℂ) = ((Real.Gamma (2 - 2 * α) : ℝ) : ℂ) :=
      Complex.Gamma_ofReal (2 - 2 * α)
    rw [hG_ofReal] at hsh
    have hneg : (-(x : ℂ)) * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (-(x : ℂ)) =
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 - 2 * α : ℝ) : ℂ) (-(x : ℂ)) -
          (((Real.Gamma (2 - 2 * α))⁻¹ : ℝ) : ℂ) := by
      simpa [Complex.ofReal_inv] using hsh
    have hmul := congrArg (fun w : ℂ ↦ -(x : ℂ)⁻¹ * w) hneg
    simp only [neg_mul, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ hxC, one_mul, mul_sub]
      at hmul
    rw [hmul, sub_neg_eq_add, Complex.ofReal_inv, Complex.ofReal_mul]
    push_cast
    ring
  have hml_tail : ‖(x : ℂ)⁻¹ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 - 2 * α : ℝ) : ℂ)
      (-(x : ℂ))‖ ≤ C_ml / x ^ (3 / 2 : ℝ) := by
    have hof : ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 - 2 * α : ℝ) : ℂ) (-(x : ℂ))‖ =
        |Real.mittagLeffler (2 * α) (2 - 2 * α) (-x)| := by
      have h1 : (-(x : ℂ)) = ((-x : ℝ) : ℂ) := by simp
      rw [h1, ← Complex.ofReal_mittagLeffler, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le, hof]
    have h1 := hbd_ml x hx0.le
    have h2 : C_ml / (1 + x) ≤ C_ml / x := div_le_div_of_nonneg_left hC_ml.le hx0 (by linarith)
    have h3 : x ^ (3 / 2 : ℝ) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    calc x⁻¹ * |Real.mittagLeffler (2 * α) (2 - 2 * α) (-x)|
        ≤ x⁻¹ * (C_ml / x) := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hx0.le)
      _ = C_ml / x ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
      _ ≤ C_ml / x ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_left hC_ml.le (Real.rpow_pos_of_pos hx0 _) h3
  have hml_lb : (Real.Gamma (2 - 2 * α) * x)⁻¹ - C_ml / x ^ (3 / 2 : ℝ) ≤
      ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (-(x : ℂ))‖ := by
    rw [hshift]
    have hrev := norm_sub_norm_le (((Real.Gamma (2 - 2 * α) * x)⁻¹ : ℝ) : ℂ)
      ((x : ℂ)⁻¹ * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 - 2 * α : ℝ) : ℂ) (-(x : ℂ)))
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hrev
    linarith
  have hrem := hbd_rem x hx1
  have hrev2 := norm_sub_norm_le (Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (-(x : ℂ)))
    (Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (-(x : ℂ)) - characteristicFun α q (x : ℂ))
  rw [sub_sub_cancel, norm_sub_rev] at hrev2
  have hpos_diff : 0 < (Real.Gamma (2 - 2 * α) * x)⁻¹ - (C_ml + C_rem) / x ^ (3 / 2 : ℝ) := by
    have hx32 : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx0.le (by norm_num)]; norm_num
    rw [sub_pos, hx32, inv_eq_one_div,
      div_lt_div_iff₀ (mul_pos hx0 (Real.sqrt_pos.mpr hx0)) (mul_pos hG_pos hx0), one_mul]
    have h1 := mul_lt_mul_of_pos_right hgt hx0
    linarith
  have hnorm_pos : 0 < ‖characteristicFun α q (x : ℂ)‖ := by
    have hsum : C_ml / x ^ (3 / 2 : ℝ) + C_rem / x ^ (3 / 2 : ℝ) =
        (C_ml + C_rem) / x ^ (3 / 2 : ℝ) := by ring
    linarith
  exact norm_pos_iff.mp hnorm_pos

/-- Nonvanishing of `characteristicFun α q` for all sufficiently large negative real $-R$:
for $1/2 < \alpha < 1$ and $q \in L^\infty(0, 1)$, $\Delta(-R) \neq 0$ eventually as
$R \to +\infty$. -/
theorem eventually_characteristicFun_neg_real_ne_zero {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    ∀ᶠ R : ℝ in atTop, characteristicFun α q (-(R : ℂ)) ≠ 0 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_norm_characteristicFun_neg_real_ge hα_lo hα_hi hQ hq_meas hq_bdd] with R hR hlb
  have hpos : 0 < (4 * α)⁻¹ * R ^ (-(1 / (2 * α))) * Real.exp (R ^ (1 / (2 * α))) := by
    have h4 : 0 < 4 * α := by linarith
    exact mul_pos (mul_pos (inv_pos.mpr h4) (Real.rpow_pos_of_pos hR _)) (Real.exp_pos _)
  exact norm_pos_iff.mp (hpos.trans_le hlb)

/-- Unconditional finiteness of real zeros of `characteristicFun α q` (Sections 7–8):
for every $1/2 < \alpha < 1$ and $q \in L^\infty(0, 1)$, the set
$\{x \in \mathbb{R} \mid \Delta(x) = 0\}$ is finite. -/
theorem finite_real_characteristicFun_zeros {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    {x : ℝ | characteristicFun α q (x : ℂ) = 0}.Finite := by
  have hdiff := differentiable_characteristicFun hα_lo hα_hi hQ hq_meas hq_bdd
  have hne := characteristicFun_ne_zero hα_lo hα_hi hQ hq_meas hq_bdd
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    (eventually_characteristicFun_pos_real_ne_zero hα_lo hα_hi hQ hq_meas hq_bdd)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
    (eventually_characteristicFun_neg_real_ne_zero hα_lo hα_hi hQ hq_meas hq_bdd)
  let R : ℝ := max (max R₁ R₂) 1
  have hfin_ball :
      {w : ℂ | w ∈ Function.support (Complex.nonzeroZeroDivisor (characteristicFun α q)) ∧
        ‖w‖ ≤ R}.Finite :=
    (Complex.isCanonicalDivisor_iff.mp
      (Complex.isCanonicalDivisor_nonzeroZeroDivisor (characteristicFun α q))).2 R
  have hfin_pre : ((Complex.ofReal : ℝ → ℂ) ⁻¹'
      {w : ℂ | w ∈ Function.support (Complex.nonzeroZeroDivisor (characteristicFun α q)) ∧
        ‖w‖ ≤ R}).Finite :=
    hfin_ball.preimage Complex.ofReal_injective.injOn
  refine ((finite_singleton (0 : ℝ)).union hfin_pre).subset fun x hx ↦ ?_
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  · right
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
    have hsupp : (x : ℂ) ∈ Function.support (Complex.nonzeroZeroDivisor (characteristicFun α q)) :=
      (Complex.mem_support_nonzeroZeroDivisor_iff hdiff hne).mpr ⟨hxC, hx⟩
    have hleR : ‖(x : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      by_contra hgt
      push Not at hgt
      rcases le_total 0 x with hx_nn | hx_np
      · rw [abs_of_nonneg hx_nn] at hgt
        exact hR₁ x (((le_max_left R₁ R₂).trans (le_max_left _ _)).trans hgt.le) hx
      · rw [abs_of_nonpos hx_np] at hgt
        have hneg : ((-x : ℝ) : ℂ) = -(x : ℂ) := by simp
        have hne' := hR₂ (-x) (((le_max_right R₁ R₂).trans (le_max_left _ _)).trans hgt.le)
        rw [Complex.ofReal_neg, neg_neg] at hne'
        exact hne' hx
    exact ⟨hsupp, hleR⟩

/-- Unconditional finiteness of real eigenvalues (Sections 7–8): for every $1/2 < \alpha < 1$
and $q \in AC[0, 1]$, the fractional Sturm-Liouville problem has only finitely many real
eigenvalues. -/
theorem finite_real_isFractionalSLEigenvalue {α : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hq_ac : AbsolutelyContinuousOnInterval q 0 1) :
    {x : ℝ | IsFractionalSLEigenvalue α q (x : ℂ)}.Finite := by
  have hqc : ContinuousOn q (Icc 0 1) := by simpa [uIcc_of_le zero_le_one] using hq_ac.continuousOn
  obtain ⟨Q₀, hQ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hqc
  have hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)) :=
    (hqc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ max Q₀ 0 := fun s hs ↦
    (hQ₀ s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)
  have hset : {x : ℝ | IsFractionalSLEigenvalue α q (x : ℂ)} =
      {x : ℝ | characteristicFun α q (x : ℂ) = 0} := by
    ext x
    simpa [characteristicFun_def] using
      isFractionalSLEigenvalue_iff_leftRLIntegral_one_eq_zero (lam := (x : ℂ)) hα_lo hα_hi hq_ac
  rw [hset]
  exact finite_real_characteristicFun_zeros hα_lo hα_hi (le_max_right _ _) hq_meas hq_bdd

/-- Unconditional infinitude of non-real zeros of `characteristicFun α q` (Sections 7–8):
for $1/2 < \alpha < 1$ and $q \in L^\infty(0, 1)$, $\Delta$ has infinitely many zeros with
nonzero imaginary part. -/
theorem infinite_nonreal_characteristicFun_zeros {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    {lam : ℂ | lam.im ≠ 0 ∧ characteristicFun α q lam = 0}.Infinite := by
  have hinf := infinite_characteristicFun_zeros hα_lo hα_hi hQ hq_meas hq_bdd
  have hfin_real : (Complex.ofReal '' {x : ℝ | characteristicFun α q (x : ℂ) = 0}).Finite :=
    (finite_real_characteristicFun_zeros hα_lo hα_hi hQ hq_meas hq_bdd).image Complex.ofReal
  intro hfin_nr
  have hsub : {lam : ℂ | characteristicFun α q lam = 0} ⊆
      {lam : ℂ | lam.im ≠ 0 ∧ characteristicFun α q lam = 0} ∪
        (Complex.ofReal '' {x : ℝ | characteristicFun α q (x : ℂ) = 0}) := by
    intro lam hlam
    by_cases him : lam.im = 0
    · right
      refine ⟨lam.re, ?_, Complex.ext rfl (by simpa using him.symm)⟩
      have heq : (lam.re : ℂ) = lam := Complex.ext rfl (by simpa using him.symm)
      simpa [heq] using hlam
    · exact Or.inl ⟨him, hlam⟩
  exact hinf ((hfin_nr.union hfin_real).subset hsub)

/-- Unconditional infinitude of non-real eigenvalues (Sections 7–8): for every
$1/2 < \alpha < 1$ and $q \in AC[0, 1]$, the fractional Sturm-Liouville problem has infinitely
many non-real complex eigenvalues. -/
theorem infinite_nonreal_isFractionalSLEigenvalue {α : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hq_ac : AbsolutelyContinuousOnInterval q 0 1) :
    {lam : ℂ | lam.im ≠ 0 ∧ IsFractionalSLEigenvalue α q lam}.Infinite := by
  have hqc : ContinuousOn q (Icc 0 1) := by simpa [uIcc_of_le zero_le_one] using hq_ac.continuousOn
  obtain ⟨Q₀, hQ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hqc
  have hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)) :=
    (hqc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ max Q₀ 0 := fun s hs ↦
    (hQ₀ s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)
  have hset : {lam : ℂ | lam.im ≠ 0 ∧ IsFractionalSLEigenvalue α q lam} =
      {lam : ℂ | lam.im ≠ 0 ∧ characteristicFun α q lam = 0} := by
    ext lam
    simpa [characteristicFun_def] using
      and_congr_right fun _ ↦
        isFractionalSLEigenvalue_iff_leftRLIntegral_one_eq_zero (lam := lam) hα_lo hα_hi hq_ac
  rw [hset]
  exact infinite_nonreal_characteristicFun_zeros hα_lo hα_hi (le_max_right _ _) hq_meas hq_bdd

/-! ### Continuity as $\alpha \to 1^-$ and Unbounded Growth of Real Eigenvalues ($q \equiv 0$) -/

private lemma factorial_mul_Gamma_le_Gamma_add (y : ℝ) (hy : 1 ≤ y) :
    ∀ k : ℕ, (k.factorial : ℝ) * Real.Gamma y ≤ Real.Gamma (y + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hyk : 0 < y + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hrec : Real.Gamma (y + ((k + 1 : ℕ) : ℝ)) = (y + k) * Real.Gamma (y + k) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hyk.ne']
    rw [hrec, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ y + k := by push_cast; linarith
    exact mul_le_mul hk1 ih (by positivity) hyk.le

/-- Continuity of $\alpha \mapsto E_{2\alpha, 2}(-x)$ at $\alpha = 1^-$ for every fixed
$x \in \mathbb{R}$. -/
theorem tendsto_real_mittagLeffler_two_mul_two_nhdsLT_one (x : ℝ) :
    Tendsto (fun α : ℝ ↦ Real.mittagLeffler (2 * α) 2 (-x)) (𝓝[<] 1)
      (𝓝 (Real.mittagLeffler 2 2 (-x))) := by
  have hG_cont : ContinuousOn Real.Gamma (Icc (1 : ℝ) 2) := fun u hu ↦
    (Real.differentiableAt_Gamma fun m ↦ by
      have : (0 : ℝ) < u := lt_of_lt_of_le zero_lt_one hu.1
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hG_cont
  let c : ℝ := Real.Gamma y₀
  have hc : 0 < c := Real.Gamma_pos_of_pos (lt_of_lt_of_le zero_lt_one hy₀.1)
  have htsum_cont : ContinuousOn (fun α : ℝ ↦
      ∑' n : ℕ, (-x) ^ n / Real.Gamma (2 * α * (n : ℝ) + 2)) (Icc (1 / 2 : ℝ) 1) := by
    refine continuousOn_tsum (u := fun n : ℕ ↦ c⁻¹ * (|x| ^ n / (n.factorial : ℝ))) ?_
      ((Real.summable_pow_div_factorial |x|).mul_left c⁻¹) ?_
    · intro n α hα
      have harg_pos : 0 < 2 * α * (n : ℝ) + 2 := by
        have : 0 ≤ 2 * α * (n : ℝ) := by nlinarith [hα.1, Nat.cast_nonneg (α := ℝ) n]
        linarith
      have hG_at : ContinuousAt (fun r : ℝ ↦ Real.Gamma (2 * r * (n : ℝ) + 2)) α :=
        (Real.differentiableAt_Gamma fun m ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp (by fun_prop)
      exact (continuousAt_const.div hG_at (Real.Gamma_pos_of_pos harg_pos).ne').continuousWithinAt
    · intro n α hα
      have hu_ge : (n : ℝ) + 2 ≤ 2 * α * (n : ℝ) + 2 := by
        nlinarith [hα.1, Nat.cast_nonneg (α := ℝ) n]
      let u : ℝ := 2 * α * (n : ℝ) + 2
      have hu1 : 1 ≤ u - 1 := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) n]
      let m : ℕ := ⌊u - 1⌋₊
      have hm_le : (m : ℝ) ≤ u - 1 := Nat.floor_le (by linarith)
      have hm_lt : u - 1 < (m : ℝ) + 1 := Nat.lt_floor_add_one (u - 1)
      have hn_le_m : n ≤ m := by
        have h1 : (n : ℝ) ≤ u - 1 := by dsimp [u]; linarith
        exact Nat.le_floor h1
      let y : ℝ := u - (m : ℝ)
      have hy_mem : y ∈ Icc (1 : ℝ) 2 := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
      have hG_lb : (n.factorial : ℝ) * c ≤ Real.Gamma u := by
        have h1 := factorial_mul_Gamma_le_Gamma_add y hy_mem.1 m
        have hy_add : y + (m : ℝ) = u := by dsimp [y]; ring
        rw [hy_add] at h1
        have hfac : (n.factorial : ℝ) ≤ (m.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le hn_le_m
        have hc_le : c ≤ Real.Gamma y := hmin hy_mem
        exact (mul_le_mul hfac hc_le hc.le (Nat.cast_nonneg _)).trans h1
      have hGu_pos : 0 < Real.Gamma u := Real.Gamma_pos_of_pos (by dsimp [u]; linarith)
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos hGu_pos]
      calc |x| ^ n / Real.Gamma u
          ≤ |x| ^ n / ((n.factorial : ℝ) * c) :=
            div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) (by positivity) hG_lb
        _ = c⁻¹ * (|x| ^ n / (n.factorial : ℝ)) := by ring
  have hlim := (htsum_cont 1 ⟨by norm_num, le_rfl⟩).tendsto.mono_left
    (nhdsWithin_mono 1 (show Ioo (1 / 2 : ℝ) 1 ⊆ Icc (1 / 2) 1 from Ioo_subset_Icc_self))
  have hlim' := hlim.mono_left
    (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)))
  have hval1 : (∑' n : ℕ, (-x) ^ n / Real.Gamma (2 * (1 : ℝ) * (n : ℝ) + 2)) =
      Real.mittagLeffler 2 2 (-x) := by
    simpa [mul_one] using (Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 2) 2 (-x)).tsum_eq
  rw [hval1] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with α hα
  exact (Real.hasSum_mittagLeffler (by linarith [hα.1] : 0 < 2 * α) 2 (-x)).tsum_eq

/-- Unconditional unbounded growth of the number of real eigenvalues for $q \equiv 0$ as
$\alpha \to 1^-$ (Section 7): for every $N \in \mathbb{N}$, there exists $\delta \in (1/2, 1)$
such that for all $\alpha \in (\delta, 1)$, the fractional Dirichlet Sturm-Liouville problem with
$q \equiv 0$ has at least $N$ distinct real eigenvalues. -/
theorem exists_many_real_eigenvalues_zero_potential (N : ℕ) :
    ∃ δ ∈ Ioo (1 / 2 : ℝ) 1, ∀ α ∈ Ioo δ 1,
      ∃ S : Finset ℝ, S.card = N ∧ ∀ lam ∈ S, IsFractionalSLEigenvalue α 0 (lam : ℂ) := by
  let x : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1 / 2) * Real.pi) ^ 2
  have hx_strict : StrictMono x := fun a b hab ↦ by
    dsimp only [x]
    have ha : 0 < ((a : ℝ) + 1 / 2) * Real.pi := by positivity
    have hlt : ((a : ℝ) + 1 / 2) * Real.pi < ((b : ℝ) + 1 / 2) * Real.pi := by
      have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      nlinarith [Real.pi_pos]
    nlinarith
  have hml2_sign : ∀ k : ℕ,
      (Even k → 0 < Real.mittagLeffler 2 2 (-x k)) ∧
      (Odd k → Real.mittagLeffler 2 2 (-x k) < 0) := fun k ↦ by
    have hu : 0 < ((k : ℝ) + 1 / 2) * Real.pi := by positivity
    have hval : Real.mittagLeffler 2 2 (-x k) =
        Real.sin (((k : ℝ) + 1 / 2) * Real.pi) / (((k : ℝ) + 1 / 2) * Real.pi) := by
      have h := Real.mul_mittagLeffler_two_two_neg_sq (((k : ℝ) + 1 / 2) * Real.pi)
      dsimp only [x]
      rw [eq_div_iff hu.ne', mul_comm]
      exact h
    have hsin : Real.sin (((k : ℝ) + 1 / 2) * Real.pi) = (-1 : ℝ) ^ k := by
      rw [add_mul, Real.sin_add, Real.sin_nat_mul_pi, zero_mul, zero_add, Real.cos_nat_mul_pi,
        show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    rw [hval, hsin]
    constructor
    · intro hev
      rw [hev.neg_one_pow]
      exact div_pos one_pos hu
    · intro hodd
      rw [hodd.neg_one_pow]
      exact div_neg_of_neg_of_pos (by norm_num) hu
  have hev_k : ∀ k : ℕ, ∀ᶠ α : ℝ in 𝓝[<] 1,
      (Even k → 0 < Real.mittagLeffler (2 * α) 2 (-x k)) ∧
      (Odd k → Real.mittagLeffler (2 * α) 2 (-x k) < 0) := fun k ↦ by
    have hlim := tendsto_real_mittagLeffler_two_mul_two_nhdsLT_one (x k)
    rcases Nat.even_or_odd k with hev | hodd
    · filter_upwards [hlim.eventually (lt_mem_nhds ((hml2_sign k).1 hev))] with α hpos
      exact ⟨fun _ ↦ hpos, fun ho ↦ False.elim ((Nat.not_odd_iff_even.mpr hev) ho)⟩
    · filter_upwards [hlim.eventually (gt_mem_nhds ((hml2_sign k).2 hodd))] with α hneg
      exact ⟨fun he ↦ False.elim ((Nat.not_even_iff_odd.mpr hodd) he), fun _ ↦ hneg⟩
  have hev_all : ∀ᶠ α : ℝ in 𝓝[<] 1, ∀ k ∈ Finset.range (N + 1),
      (Even k → 0 < Real.mittagLeffler (2 * α) 2 (-x k)) ∧
      (Odd k → Real.mittagLeffler (2 * α) 2 (-x k) < 0) :=
    (Filter.eventually_all_finset (Finset.range (N + 1))).mpr fun k _ ↦ hev_k k
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_all
  obtain ⟨ε, hε, hball⟩ := hev_all
  let δ' : ℝ := max (3 / 4 : ℝ) (1 - ε / 2)
  refine ⟨δ', ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith)⟩, fun α hα ↦ ?_⟩
  have hα_lo : 1 / 2 < α := lt_trans (by norm_num) (lt_of_le_of_lt (le_max_left _ _) hα.1)
  have hα_hi : α < 1 := hα.2
  have hα_dist : dist α 1 < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hα.2)]
    linarith [le_max_right (3 / 4 : ℝ) (1 - ε / 2), hα.1]
  have hsign := hball hα_dist hα.2
  have hcont : Continuous fun lam : ℝ ↦ Real.mittagLeffler (2 * α) 2 (-lam) :=
    (Real.contDiff_mittagLeffler (by linarith : 0 < 2 * α) 2).continuous.comp continuous_neg
  have hex_root : ∀ k : Fin N, ∃ lam ∈ Ioo (x k.1) (x (k.1 + 1)),
      Real.mittagLeffler (2 * α) 2 (-lam) = 0 := fun k ↦ by
    have hk_mem : k.1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hk1_mem : k.1 + 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hlt : x k.1 < x (k.1 + 1) := hx_strict (Nat.lt_succ_self k.1)
    rcases Nat.even_or_odd k.1 with hev | hodd
    · have hpos : 0 < Real.mittagLeffler (2 * α) 2 (-x k.1) := (hsign k.1 hk_mem).1 hev
      have hneg : Real.mittagLeffler (2 * α) 2 (-x (k.1 + 1)) < 0 :=
        (hsign (k.1 + 1) hk1_mem).2 (hev.add_one)
      obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc' hlt.le hcont.continuousOn
        ⟨hneg.le, hpos.le⟩
      refine ⟨lam, ⟨lt_of_le_of_ne hlam_mem.1 fun h ↦ by rw [← h] at hlam_eq; linarith,
        lt_of_le_of_ne hlam_mem.2 fun h ↦ by rw [h] at hlam_eq; linarith⟩, hlam_eq⟩
    · have hneg : Real.mittagLeffler (2 * α) 2 (-x k.1) < 0 := (hsign k.1 hk_mem).2 hodd
      have hpos : 0 < Real.mittagLeffler (2 * α) 2 (-x (k.1 + 1)) :=
        (hsign (k.1 + 1) hk1_mem).1 (hodd.add_one)
      obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc hlt.le hcont.continuousOn
        ⟨hneg.le, hpos.le⟩
      refine ⟨lam, ⟨lt_of_le_of_ne hlam_mem.1 fun h ↦ by rw [← h] at hlam_eq; linarith,
        lt_of_le_of_ne hlam_mem.2 fun h ↦ by rw [h] at hlam_eq; linarith⟩, hlam_eq⟩
  choose f hf_mem hf_zero using hex_root
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : x (i.1 + 1) ≤ x j.1 := hx_strict.monotone hlt
      linarith [(hf_mem i).2, (hf_mem j).1, hij]
    · have hle : x (j.1 + 1) ≤ x i.1 := hx_strict.monotone hgt
      linarith [(hf_mem j).2, (hf_mem i).1, hij]
  refine ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin],
    fun lam hlam ↦ ?_⟩
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hlam
  have h0_ac : AbsolutelyContinuousOnInterval (0 : ℝ → ℂ) 0 1 := by
    rw [absolutelyContinuousOnInterval_iff]
    exact fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by simpa using hε⟩
  rw [isFractionalSLEigenvalue_iff_leftRLIntegral_one_eq_zero hα_lo hα_hi h0_ac,
    ← characteristicFun_def, characteristicFun_zero_potential hα_lo hα_hi]
  have hof : Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (-(f k : ℂ)) =
      ((Real.mittagLeffler (2 * α) 2 (-f k) : ℝ) : ℂ) := by
    simp [Complex.ofReal_ofNat, Complex.ofReal_neg]
  rw [hof, hf_zero k, Complex.ofReal_zero]

/-! ### Zero-Enclosing Intervals (`Equations (7.8)–(7.9)`), Classical Limit, and Weyl Asymptotics -/

/-- Left endpoint
$\left(\frac{(2n + \frac{1}{2} + \frac{1}{2\alpha})\pi}{\sin(\frac{\pi}{2\alpha})}\right)^{2\alpha}$
of the zero-enclosing interval $I_n(\alpha)$ (`Equation (7.8)`). -/
noncomputable def eigenvalueIntervalLeft (α : ℝ) (n : ℕ) : ℝ :=
  (((2 * (n : ℝ) + 1 / 2 + 1 / (2 * α)) * Real.pi) / Real.sin (Real.pi / (2 * α))) ^ (2 * α)

/-- Definitional unfolding of `eigenvalueIntervalLeft`. -/
lemma eigenvalueIntervalLeft_def (α : ℝ) (n : ℕ) :
    eigenvalueIntervalLeft α n =
      (((2 * (n : ℝ) + 1 / 2 + 1 / (2 * α)) * Real.pi) /
        Real.sin (Real.pi / (2 * α))) ^ (2 * α) := by
  rw [eigenvalueIntervalLeft]

/-- Right endpoint
$\left(\frac{(2n + \frac{3}{2} + \frac{1}{2\alpha})\pi}{\sin(\frac{\pi}{2\alpha})}\right)^{2\alpha}$
of the zero-enclosing interval $I_n(\alpha)$ (`Equation (7.8)`). -/
noncomputable def eigenvalueIntervalRight (α : ℝ) (n : ℕ) : ℝ :=
  (((2 * (n : ℝ) + 3 / 2 + 1 / (2 * α)) * Real.pi) / Real.sin (Real.pi / (2 * α))) ^ (2 * α)

/-- Definitional unfolding of `eigenvalueIntervalRight`. -/
lemma eigenvalueIntervalRight_def (α : ℝ) (n : ℕ) :
    eigenvalueIntervalRight α n =
      (((2 * (n : ℝ) + 3 / 2 + 1 / (2 * α)) * Real.pi) /
        Real.sin (Real.pi / (2 * α))) ^ (2 * α) := by
  rw [eigenvalueIntervalRight]

/-- Zero-enclosing interval $I_n(\alpha)$ (`Equation (7.8)`). -/
noncomputable def eigenvalueInterval (α : ℝ) (n : ℕ) : Set ℝ :=
  Ioo (eigenvalueIntervalLeft α n) (eigenvalueIntervalRight α n)

/-- Definitional unfolding of `eigenvalueInterval`. -/
lemma eigenvalueInterval_def (α : ℝ) (n : ℕ) :
    eigenvalueInterval α n = Ioo (eigenvalueIntervalLeft α n) (eigenvalueIntervalRight α n) := by
  rw [eigenvalueInterval]

/-- Asymptotic approximation $\left(\frac{(2n + 2)\pi}{\sin(\frac{\pi}{2\alpha})}\right)^{2\alpha}$
for $\lambda_{2n}(\alpha)$ near $\alpha = 1$ (Section 7). -/
noncomputable def eigenvalueApprox (α : ℝ) (n : ℕ) : ℝ :=
  (((2 * (n : ℝ) + 2) * Real.pi) / Real.sin (Real.pi / (2 * α))) ^ (2 * α)

/-- Definitional unfolding of `eigenvalueApprox`. -/
lemma eigenvalueApprox_def (α : ℝ) (n : ℕ) :
    eigenvalueApprox α n =
      (((2 * (n : ℝ) + 2) * Real.pi) / Real.sin (Real.pi / (2 * α))) ^ (2 * α) := by
  rw [eigenvalueApprox]

private lemma sin_pi_div_two_mul_pos {α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1) :
    0 < Real.sin (Real.pi / (2 * α)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith)) ?_
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

/-- Positivity of the left endpoint of $I_n(\alpha)$ for $1/2 < \alpha < 1$. -/
theorem eigenvalueIntervalLeft_pos {α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (n : ℕ) :
    0 < eigenvalueIntervalLeft α n := by
  rw [eigenvalueIntervalLeft_def]
  have hsin := sin_pi_div_two_mul_pos hα_lo hα_hi
  have hnum : 0 < (2 * (n : ℝ) + 1 / 2 + 1 / (2 * α)) * Real.pi :=
    mul_pos (by positivity) Real.pi_pos
  exact Real.rpow_pos_of_pos (div_pos hnum hsin) _

/-- Strict ordering of the endpoints of $I_n(\alpha)$ (`Equation (7.8)`) for
$1/2 < \alpha < 1$. -/
theorem eigenvalueIntervalLeft_lt_right {α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (n : ℕ) :
    eigenvalueIntervalLeft α n < eigenvalueIntervalRight α n := by
  rw [eigenvalueIntervalLeft_def, eigenvalueIntervalRight_def]
  have hsin := sin_pi_div_two_mul_pos hα_lo hα_hi
  have hnum1 : 0 < (2 * (n : ℝ) + 1 / 2 + 1 / (2 * α)) * Real.pi :=
    mul_pos (by positivity) Real.pi_pos
  have hlt : ((2 * (n : ℝ) + 1 / 2 + 1 / (2 * α)) * Real.pi) / Real.sin (Real.pi / (2 * α)) <
      ((2 * (n : ℝ) + 3 / 2 + 1 / (2 * α)) * Real.pi) / Real.sin (Real.pi / (2 * α)) :=
    div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hsin
  exact Real.rpow_lt_rpow (div_pos hnum1 hsin).le hlt (by linarith)

/-- Strict separation between consecutive intervals $I_n(\alpha)$ and $I_{n + 1}(\alpha)$ for
$1/2 < \alpha < 1$. -/
theorem eigenvalueIntervalRight_lt_next_left {α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (n : ℕ) :
    eigenvalueIntervalRight α n < eigenvalueIntervalLeft α (n + 1) := by
  rw [eigenvalueIntervalRight_def, eigenvalueIntervalLeft_def]
  have hsin := sin_pi_div_two_mul_pos hα_lo hα_hi
  have hnum2 : 0 < (2 * (n : ℝ) + 3 / 2 + 1 / (2 * α)) * Real.pi :=
    mul_pos (by positivity) Real.pi_pos
  have hlt : ((2 * (n : ℝ) + 3 / 2 + 1 / (2 * α)) * Real.pi) / Real.sin (Real.pi / (2 * α)) <
      ((2 * ((n + 1 : ℕ) : ℝ) + 1 / 2 + 1 / (2 * α)) * Real.pi) /
        Real.sin (Real.pi / (2 * α)) := by
    refine div_lt_div_of_pos_right ?_ hsin
    push_cast
    nlinarith [Real.pi_pos]
  exact Real.rpow_lt_rpow (div_pos hnum2 hsin).le hlt (by linarith)

/-- Pairwise disjointness of the intervals $\{I_n(\alpha)\}_{n \in \mathbb{N}}$ for
$1/2 < \alpha < 1$. -/
theorem eigenvalueInterval_pairwiseDisjoint {α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1) :
    Pairwise fun m n ↦ Disjoint (eigenvalueInterval α m) (eigenvalueInterval α n) := by
  have hmono : StrictMono fun n : ℕ ↦ eigenvalueIntervalLeft α n :=
    strictMono_nat_of_lt_succ fun n ↦
      (eigenvalueIntervalLeft_lt_right hα_lo hα_hi n).trans
        (eigenvalueIntervalRight_lt_next_left hα_lo hα_hi n)
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · rw [Set.disjoint_left]
    intro x hxm hxn
    rw [eigenvalueInterval_def] at hxm hxn
    have hstep : eigenvalueIntervalRight α m ≤ eigenvalueIntervalLeft α n :=
      (eigenvalueIntervalRight_lt_next_left hα_lo hα_hi m).le.trans (hmono.monotone hlt)
    linarith [hxm.2, hxn.1]
  · rw [Set.disjoint_left]
    intro x hxm hxn
    rw [eigenvalueInterval_def] at hxm hxn
    have hstep : eigenvalueIntervalRight α n ≤ eigenvalueIntervalLeft α m :=
      (eigenvalueIntervalRight_lt_next_left hα_lo hα_hi n).le.trans (hmono.monotone hgt)
    linarith [hxn.2, hxm.1]

/-- Coupled localization and *a priori* estimate (`Equation (7.9)`) for the first real eigenvalue
$\lambda_{2n}(\alpha)$ in $I_n(\alpha)$ for $q \equiv 0$: given the two-zeros-per-interval
property from Dehghan–Mingarelli (2020) for $n < N^*$, the infimum of the zeros of
$E_{2\alpha, 2}(-\lambda)$ in $I_n(\alpha)$ is a genuine real eigenvalue of the fractional
Sturm-Liouville problem (`IsFractionalSLEigenvalue α 0`) satisfying the explicit bounds
`Equation (7.9)`. -/
theorem exists_first_eigenvalue_in_eigenvalueInterval {α : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) {N_star : ℕ}
    (hzeros : ∀ n < N_star, ∃ lam₁ ∈ eigenvalueInterval α n, ∃ lam₂ ∈ eigenvalueInterval α n,
      lam₁ < lam₂ ∧ Real.mittagLeffler (2 * α) 2 (-lam₁) = 0 ∧
      Real.mittagLeffler (2 * α) 2 (-lam₂) = 0)
    {n : ℕ} (hn : n < N_star) :
    ∃ lam_first : ℝ,
      (((2 * (n : ℝ) + 1 / 2 + 1 / (2 * α)) * Real.pi) /
          Real.sin (Real.pi / (2 * α))) ^ (2 * α) ≤ lam_first ∧
      lam_first ≤
        (((2 * (n : ℝ) + 3 / 2 + 1 / (2 * α)) * Real.pi) /
          Real.sin (Real.pi / (2 * α))) ^ (2 * α) ∧
      IsFractionalSLEigenvalue α 0 (lam_first : ℂ) ∧
      ∀ lam ∈ eigenvalueInterval α n,
        IsFractionalSLEigenvalue α 0 (lam : ℂ) → lam_first ≤ lam := by
  let Z : Set ℝ := {lam ∈ eigenvalueInterval α n | Real.mittagLeffler (2 * α) 2 (-lam) = 0}
  obtain ⟨lam₁, hlam₁_mem, _, _, _, hlam₁_zero, _⟩ := hzeros n hn
  have hZ_ne : Z.Nonempty := ⟨lam₁, hlam₁_mem, hlam₁_zero⟩
  have hZ_bdd : BddBelow Z := ⟨eigenvalueIntervalLeft α n, fun lam hlam ↦ by
    have hmem : lam ∈ eigenvalueInterval α n := hlam.1
    rw [eigenvalueInterval_def] at hmem; exact hmem.1.le⟩
  have hcont : Continuous fun lam : ℝ ↦ Real.mittagLeffler (2 * α) 2 (-lam) :=
    (Real.contDiff_mittagLeffler (by linarith : 0 < 2 * α) 2).continuous.comp continuous_neg
  have hclosed : IsClosed {lam : ℝ | Real.mittagLeffler (2 * α) 2 (-lam) = 0} :=
    isClosed_eq hcont continuous_const
  obtain ⟨u, _, hu_tendsto, hu_mem⟩ := exists_seq_tendsto_sInf hZ_ne hZ_bdd
  have hinf_zero : Real.mittagLeffler (2 * α) 2 (-sInf Z) = 0 :=
    hclosed.mem_of_tendsto hu_tendsto (Eventually.of_forall fun k ↦ (hu_mem k).2)
  have heig_iff : ∀ lam : ℝ,
      IsFractionalSLEigenvalue α 0 (lam : ℂ) ↔ Real.mittagLeffler (2 * α) 2 (-lam) = 0 :=
    fun lam ↦ by
    have h0_ac : AbsolutelyContinuousOnInterval (0 : ℝ → ℂ) 0 1 := by
      rw [absolutelyContinuousOnInterval_iff]
      exact fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by simpa using hε⟩
    rw [isFractionalSLEigenvalue_iff_leftRLIntegral_one_eq_zero hα_lo hα_hi h0_ac,
      ← characteristicFun_def, characteristicFun_zero_potential hα_lo hα_hi]
    have hof : Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (-(lam : ℂ)) =
        ((Real.mittagLeffler (2 * α) 2 (-lam) : ℝ) : ℂ) := by
      simp [Complex.ofReal_ofNat, Complex.ofReal_neg]
    rw [hof, Complex.ofReal_eq_zero]
  refine ⟨sInf Z, ?_, ?_, (heig_iff (sInf Z)).mpr hinf_zero, fun lam hlam heig ↦
    csInf_le hZ_bdd ⟨hlam, (heig_iff lam).mp heig⟩⟩
  · rw [← eigenvalueIntervalLeft_def]
    exact le_csInf hZ_ne fun lam hlam ↦ by
      have hmem : lam ∈ eigenvalueInterval α n := hlam.1
      rw [eigenvalueInterval_def] at hmem; exact hmem.1.le
  · rw [← eigenvalueIntervalRight_def]
    have hlam₁_mem' := hlam₁_mem
    rw [eigenvalueInterval_def] at hlam₁_mem'
    exact (csInf_le hZ_bdd ⟨hlam₁_mem, hlam₁_zero⟩).trans hlam₁_mem'.2.le

/-- Genuine classical Dirichlet Sturm-Liouville eigenvalue predicate for $-y'' = \lambda y$ on
$[0, 1]$ with $y(0) = y(1) = 0$ and $y \not\equiv 0$ on $(0, 1)$. -/
def IsClassicalDirichletEigenvalue (lam : ℝ) : Prop :=
  ∃ y : ℝ → ℝ, ContDiff ℝ 2 y ∧ (∃ t ∈ Ioo (0 : ℝ) 1, y t ≠ 0) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, -deriv (deriv y) t = lam * y t) ∧ y 0 = 0 ∧ y 1 = 0

/-- Definitional unfolding of `IsClassicalDirichletEigenvalue`. -/
lemma isClassicalDirichletEigenvalue_iff (lam : ℝ) :
    IsClassicalDirichletEigenvalue lam ↔
      ∃ y : ℝ → ℝ, ContDiff ℝ 2 y ∧ (∃ t ∈ Ioo (0 : ℝ) 1, y t ≠ 0) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, -deriv (deriv y) t = lam * y t) ∧ y 0 = 0 ∧ y 1 = 0 := by
  rw [IsClassicalDirichletEigenvalue]

private lemma eq_apply_zero_of_deriv_eq_zero_Ioo {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 1))
    (hdiff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f t)
    (hder : ∀ t ∈ Ioo (0 : ℝ) 1, deriv f t = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = f 0 := by
  have hmono : MonotoneOn f (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hdiff t ht).differentiableWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; rw [hder t ht])
  have hanti : AntitoneOn f (Icc 0 1) := antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hdiff t ht).differentiableWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; rw [hder t ht])
  intro t ht
  exact le_antisymm (hanti ⟨le_rfl, zero_le_one⟩ ht ht.1) (hmono ⟨le_rfl, zero_le_one⟩ ht ht.1)

/-- Exact characterization of the classical Dirichlet Sturm-Liouville spectrum on $[0, 1]$:
$\lambda \in \mathbb{R}$ is a Dirichlet eigenvalue of $-y'' = \lambda y$ if and only if
$\lambda = k^2 \pi^2$ for some integer $k \ge 1$. -/
theorem isClassicalDirichletEigenvalue_iff_exists_nat (lam : ℝ) :
    IsClassicalDirichletEigenvalue lam ↔ ∃ k : ℕ, 1 ≤ k ∧ lam = ((k : ℝ) * Real.pi) ^ 2 := by
  rw [isClassicalDirichletEigenvalue_iff]
  constructor
  · rintro ⟨y, hy_c2, ⟨t₀, ht₀, hyt₀⟩, hode, hy0, hy1⟩
    have ⟨hy_diff, _, hy'_c1⟩ := (contDiff_succ_iff_deriv (n := 1)).mp hy_c2
    have hy'_diff : Differentiable ℝ (deriv y) := hy'_c1.differentiable (by norm_num)
    rcases le_or_gt lam 0 with hlam_np | hlam_pos
    · exfalso
      let f : ℝ → ℝ := fun t ↦ (deriv y t) ^ 2 - lam * (y t) ^ 2
      have hf_cont : Continuous f :=
        ((hy'_c1.continuous.pow 2).sub (continuous_const.mul (hy_c2.continuous.pow 2)))
      have hderiv_yy' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ y s * deriv y s) (f t) t := by
        intro t ht
        have h1 := (hy_diff t).hasDerivAt.mul (hy'_diff t).hasDerivAt
        refine h1.congr_deriv ?_
        have hode_t : deriv (deriv y) t = -lam * y t := by linarith [hode t ht]
        dsimp only [f]
        rw [hode_t]; ring
      have hint_zero : ∫ t in Ioo (0 : ℝ) 1, f t = 0 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
          (hy_c2.continuous.mul hy'_c1.continuous).continuousOn hderiv_yy'
          (hf_cont.intervalIntegrable 0 1)
        rw [hftc]
        simp [Pi.mul_apply, hy0, hy1]
      have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun t ↦ by
        dsimp only [f]
        have h1 : 0 ≤ (deriv y t) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ -lam * (y t) ^ 2 := mul_nonneg (neg_nonneg.mpr hlam_np) (sq_nonneg _)
        linarith
      have hf_ae : f =ᵐ[volume.restrict (Ioo 0 1)] 0 := by
        rw [← integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun t ↦ hf_nn t)
          (hf_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
        exact hint_zero
      have hy'_zero : ∀ t ∈ Ioo (0 : ℝ) 1, deriv y t = 0 := by
        intro t ht
        have hf0 : f t = 0 := by
          by_contra hne
          have hpos_f : 0 < f t := lt_of_le_of_ne (hf_nn t) (Ne.symm hne)
          have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩ {s : ℝ | 0 < f s}) :=
            isOpen_Ioo.inter (isOpen_lt continuous_const hf_cont)
          have hpos_m : 0 < volume (Ioo (0 : ℝ) 1 ∩ {s : ℝ | 0 < f s}) :=
            hopen.measure_pos volume ⟨t, ht, hpos_f⟩
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hf_ae
          have hnull : volume (Ioo (0 : ℝ) 1 ∩ {s : ℝ | 0 < f s}) = 0 := by
            refine measure_mono_null (fun s ⟨hs1, hs2⟩ ↦ ?_) hf_ae
            exact fun h ↦ hs2.ne' (h hs1)
          exact hpos_m.ne' hnull
        have h1 : (deriv y t) ^ 2 = 0 := by
          have h2 : 0 ≤ -lam * (y t) ^ 2 := mul_nonneg (neg_nonneg.mpr hlam_np) (sq_nonneg _)
          nlinarith [sq_nonneg (deriv y t)]
        exact sq_eq_zero_iff.mp h1
      have hyt₀0 : y t₀ = y 0 := eq_apply_zero_of_deriv_eq_zero_Ioo hy_c2.continuous.continuousOn
        (fun t _ ↦ hy_diff t) hy'_zero t₀ (Ioo_subset_Icc_self ht₀)
      rw [hy0] at hyt₀0
      exact hyt₀ hyt₀0
    · let ω : ℝ := Real.sqrt lam
      have hω_pos : 0 < ω := Real.sqrt_pos.mpr hlam_pos
      have hω_sq : ω ^ 2 = lam := Real.sq_sqrt hlam_pos.le
      let W : ℝ → ℝ := fun t ↦ y t * Real.cos (ω * t) - (deriv y t / ω) * Real.sin (ω * t)
      let V : ℝ → ℝ := fun t ↦ y t * Real.sin (ω * t) + (deriv y t / ω) * Real.cos (ω * t)
      have hW_cont : Continuous W :=
        (hy_c2.continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
          ((hy'_c1.continuous.div_const ω).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
      have hV_cont : Continuous V :=
        (hy_c2.continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).add
          ((hy'_c1.continuous.div_const ω).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      have hcos_der : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
        fun t ↦ (((hasDerivAt_id t).const_mul ω).cos).congr_deriv (by simp only [id]; ring)
      have hsin_der : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
        fun t ↦ (((hasDerivAt_id t).const_mul ω).sin).congr_deriv (by simp only [id]; ring)
      have hW_has : ∀ t : ℝ, HasDerivAt W
          (deriv y t * Real.cos (ω * t) + y t * (-Real.sin (ω * t) * ω) -
            (deriv (deriv y) t / ω * Real.sin (ω * t) +
              deriv y t / ω * (Real.cos (ω * t) * ω))) t := fun t ↦
        ((hy_diff t).hasDerivAt.mul (hcos_der t)).sub
          (((hy'_diff t).hasDerivAt.div_const ω).mul (hsin_der t))
      have hV_has : ∀ t : ℝ, HasDerivAt V
          (deriv y t * Real.sin (ω * t) + y t * (Real.cos (ω * t) * ω) +
            (deriv (deriv y) t / ω * Real.cos (ω * t) +
              deriv y t / ω * (-Real.sin (ω * t) * ω))) t := fun t ↦
        ((hy_diff t).hasDerivAt.mul (hsin_der t)).add
          (((hy'_diff t).hasDerivAt.div_const ω).mul (hcos_der t))
      have hW_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, deriv W t = 0 := fun t ht ↦ by
        rw [(hW_has t).deriv]
        have hode_t : deriv (deriv y) t = -(ω ^ 2) * y t := by rw [hω_sq]; linarith [hode t ht]
        rw [hode_t]
        field_simp [hω_pos.ne']
        ring
      have hV_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, deriv V t = 0 := fun t ht ↦ by
        rw [(hV_has t).deriv]
        have hode_t : deriv (deriv y) t = -(ω ^ 2) * y t := by rw [hω_sq]; linarith [hode t ht]
        rw [hode_t]
        field_simp [hω_pos.ne']
        ring
      have hW_const := eq_apply_zero_of_deriv_eq_zero_Ioo hW_cont.continuousOn
        (fun t _ ↦ (hW_has t).differentiableAt) hW_deriv
      have hV_const := eq_apply_zero_of_deriv_eq_zero_Ioo hV_cont.continuousOn
        (fun t _ ↦ (hV_has t).differentiableAt) hV_deriv
      have hy_form : ∀ t ∈ Icc (0 : ℝ) 1, y t = (deriv y 0 / ω) * Real.sin (ω * t) := fun t ht ↦ by
        have hWt : W t = 0 := by
          rw [hW_const t ht]; simp [W, hy0]
        have hVt : V t = deriv y 0 / ω := by
          rw [hV_const t ht]; simp [V, hy0]
        have hid : W t * Real.cos (ω * t) + V t * Real.sin (ω * t) = y t := by
          dsimp only [W, V]
          linear_combination y t * (Real.cos_sq_add_sin_sq (ω * t))
        rw [← hid, hWt, hVt, zero_mul, zero_add]
      have hcoeff_ne : deriv y 0 / ω ≠ 0 := by
        intro hc0
        have h0 := hy_form t₀ (Ioo_subset_Icc_self ht₀)
        rw [hc0, zero_mul] at h0
        exact hyt₀ h0
      have hsin_zero : Real.sin ω = 0 := by
        have h1 := hy_form 1 ⟨zero_le_one, le_rfl⟩
        rw [hy1, mul_one] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left hcoeff_ne
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin_zero
      have hn_pos : (0 : ℤ) < n := by
        by_contra hnp
        push Not at hnp
        have hle : (n : ℝ) ≤ 0 := by exact_mod_cast hnp
        have : (n : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle Real.pi_pos.le
        linarith
      refine ⟨n.toNat, by omega, ?_⟩
      have hnat : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn_pos.le
      rw [← hω_sq, ← hn, hnat]
  · rintro ⟨k, hk, rfl⟩
    let ω : ℝ := (k : ℝ) * Real.pi
    have hω_pos : 0 < ω := mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
    refine ⟨fun t ↦ Real.sin (ω * t), ?_, ?_, ?_, by simp, ?_⟩
    · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    · refine ⟨1 / (2 * (k : ℝ)), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_one (by positivity)]
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      · dsimp only
        have harg : ω * (1 / (2 * (k : ℝ))) = Real.pi / 2 := by
          dsimp only [ω]
          have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
          field_simp [hk_ne]
        rw [harg, Real.sin_pi_div_two]
        exact one_ne_zero
    · intro t _
      have hd1 : ∀ s : ℝ, deriv (fun u ↦ Real.sin (ω * u)) s = ω * Real.cos (ω * s) := fun s ↦ by
        have h : HasDerivAt (fun u ↦ Real.sin (ω * u)) (Real.cos (ω * s) * (ω * 1)) s :=
          ((hasDerivAt_id s).const_mul ω).sin
        rw [h.deriv]; ring
      have hd2 : deriv (deriv (fun u ↦ Real.sin (ω * u))) t = -(ω ^ 2) * Real.sin (ω * t) := by
        rw [show deriv (fun u ↦ Real.sin (ω * u)) = fun s ↦ ω * Real.cos (ω * s) from funext hd1]
        have h : HasDerivAt (fun s ↦ ω * Real.cos (ω * s))
            (ω * (-Real.sin (ω * t) * (ω * 1))) t :=
          (((hasDerivAt_id t).const_mul ω).cos).const_mul ω
        rw [h.deriv]; ring
      rw [hd2]; ring
    · simp [ω, Real.sin_nat_mul_pi]

private lemma tendsto_div_sin_rpow_two_mul_nhdsLT_one {num : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hnum : Tendsto num (𝓝 1) (𝓝 ((k : ℝ) * Real.pi))) :
    Tendsto (fun α : ℝ ↦ (num α / Real.sin (Real.pi / (2 * α))) ^ (2 * α)) (𝓝[<] 1)
      (𝓝 (((k : ℝ) * Real.pi) ^ 2)) := by
  have h2_ne : (2 : ℝ) * 1 ≠ 0 := by norm_num
  have hsin : Real.sin (Real.pi / (2 * (1 : ℝ))) = 1 := by
    rw [show Real.pi / (2 * (1 : ℝ)) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hden : Tendsto (fun α : ℝ ↦ Real.sin (Real.pi / (2 * α))) (𝓝 1) (𝓝 1) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ Real.sin (Real.pi / (2 * α))) 1 :=
      Real.continuous_sin.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.mul continuousAt_id) h2_ne)
    simpa [hsin] using hcont.tendsto
  have hbase : Tendsto (fun α : ℝ ↦ num α / Real.sin (Real.pi / (2 * α))) (𝓝 1)
      (𝓝 ((k : ℝ) * Real.pi)) := by
    convert hnum.div hden one_ne_zero using 1
    rw [div_one]
  have hexp : Tendsto (fun α : ℝ ↦ 2 * α) (𝓝 1) (𝓝 2) := by
    simpa using (tendsto_id (x := 𝓝 (1 : ℝ))).const_mul 2
  have hpos : 0 < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
  have hpow := (hbase.rpow hexp (Or.inl hpos.ne')).mono_left
    (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  rw [← Real.rpow_two]
  exact hpow.congr fun _ ↦ rfl

/-- Limit of the left endpoint of $I_n(\alpha)$ as $\alpha \to 1^-$ (Section 7):
$$\lim_{\alpha \to 1^-}
  \left(\frac{(2n + \frac{1}{2} + \frac{1}{2\alpha})\pi}{\sin(\frac{\pi}{2\alpha})}\right)^{2\alpha}
  = (2n + 1)^2 \pi^2,$$
and the limit value is a genuine classical Dirichlet eigenvalue. -/
theorem tendsto_eigenvalueIntervalLeft_nhdsLT_one (n : ℕ) :
    Tendsto (fun α : ℝ ↦ eigenvalueIntervalLeft α n) (𝓝[<] 1)
      (𝓝 ((((2 * n + 1 : ℕ) : ℝ) * Real.pi) ^ 2)) ∧
      IsClassicalDirichletEigenvalue ((((2 * n + 1 : ℕ) : ℝ) * Real.pi) ^ 2) := by
  refine ⟨?_, (isClassicalDirichletEigenvalue_iff_exists_nat _).mpr ⟨2 * n + 1, by omega, rfl⟩⟩
  have hfun : (fun α : ℝ ↦ eigenvalueIntervalLeft α n) =
      fun α ↦ (((2 * (n : ℝ) + 1 / 2 + 1 / (2 * α)) * Real.pi) /
        Real.sin (Real.pi / (2 * α))) ^ (2 * α) :=
    funext fun α ↦ eigenvalueIntervalLeft_def α n
  rw [hfun]
  refine tendsto_div_sin_rpow_two_mul_nhdsLT_one (by omega) ?_
  have hlim : Tendsto (fun α : ℝ ↦ (2 * (n : ℝ) + 1 / 2 + 1 / (2 * α)) * Real.pi)
      (𝓝 1) (𝓝 ((2 * (n : ℝ) + 1 / 2 + 1 / (2 * 1)) * Real.pi)) :=
    (tendsto_const_nhds.add
      (tendsto_const_nhds.div (tendsto_id.const_mul 2) (by norm_num))).mul_const Real.pi
  convert hlim using 2
  push_cast
  ring

/-- Limit of the right endpoint of $I_n(\alpha)$ as $\alpha \to 1^-$ (Section 7):
$$\lim_{\alpha \to 1^-}
  \left(\frac{(2n + \frac{3}{2} + \frac{1}{2\alpha})\pi}{\sin(\frac{\pi}{2\alpha})}\right)^{2\alpha}
  = (2n + 2)^2 \pi^2,$$
and the limit value is a genuine classical Dirichlet eigenvalue. -/
theorem tendsto_eigenvalueIntervalRight_nhdsLT_one (n : ℕ) :
    Tendsto (fun α : ℝ ↦ eigenvalueIntervalRight α n) (𝓝[<] 1)
      (𝓝 ((((2 * n + 2 : ℕ) : ℝ) * Real.pi) ^ 2)) ∧
      IsClassicalDirichletEigenvalue ((((2 * n + 2 : ℕ) : ℝ) * Real.pi) ^ 2) := by
  refine ⟨?_, (isClassicalDirichletEigenvalue_iff_exists_nat _).mpr ⟨2 * n + 2, by omega, rfl⟩⟩
  have hfun : (fun α : ℝ ↦ eigenvalueIntervalRight α n) =
      fun α ↦ (((2 * (n : ℝ) + 3 / 2 + 1 / (2 * α)) * Real.pi) /
        Real.sin (Real.pi / (2 * α))) ^ (2 * α) :=
    funext fun α ↦ eigenvalueIntervalRight_def α n
  rw [hfun]
  refine tendsto_div_sin_rpow_two_mul_nhdsLT_one (by omega) ?_
  have hlim : Tendsto (fun α : ℝ ↦ (2 * (n : ℝ) + 3 / 2 + 1 / (2 * α)) * Real.pi)
      (𝓝 1) (𝓝 ((2 * (n : ℝ) + 3 / 2 + 1 / (2 * 1)) * Real.pi)) :=
    (tendsto_const_nhds.add
      (tendsto_const_nhds.div (tendsto_id.const_mul 2) (by norm_num))).mul_const Real.pi
  convert hlim using 2
  push_cast
  ring

/-- Limit of the asymptotic approximation `eigenvalueApprox α n` as $\alpha \to 1^-$ (Section 7):
$$\lim_{\alpha \to 1^-}
  \left(\frac{(2n + 2)\pi}{\sin(\frac{\pi}{2\alpha})}\right)^{2\alpha} = (2n + 2)^2 \pi^2.$$ -/
theorem tendsto_eigenvalueApprox_nhdsLT_one (n : ℕ) :
    Tendsto (fun α : ℝ ↦ eigenvalueApprox α n) (𝓝[<] 1)
      (𝓝 ((((2 * n + 2 : ℕ) : ℝ) * Real.pi) ^ 2)) := by
  have hfun : (fun α : ℝ ↦ eigenvalueApprox α n) =
      fun α ↦ (((2 * (n : ℝ) + 2) * Real.pi) / Real.sin (Real.pi / (2 * α))) ^ (2 * α) :=
    funext fun α ↦ eigenvalueApprox_def α n
  rw [hfun]
  refine tendsto_div_sin_rpow_two_mul_nhdsLT_one (by omega) ?_
  convert tendsto_const_nhds using 2
  push_cast
  ring

/-- Every classical Dirichlet eigenvalue $\lambda$ is a zero of the classical limit characteristic
function $E_{2, 2}(-\lambda) = \frac{\sin(\sqrt{\lambda})}{\sqrt{\lambda}}$. -/
theorem classicalDirichletEigenvalue_is_zero_mittagLeffler {lam : ℝ}
    (hlam : IsClassicalDirichletEigenvalue lam) :
    Real.mittagLeffler 2 2 (-lam) = 0 := by
  obtain ⟨k, hk, rfl⟩ := (isClassicalDirichletEigenvalue_iff_exists_nat lam).mp hlam
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hx : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero hk_pos.ne' Real.pi_ne_zero
  have h := Real.mul_mittagLeffler_two_two_neg_sq ((k : ℝ) * Real.pi)
  rw [Real.sin_nat_mul_pi] at h
  exact (mul_eq_zero.mp h).resolve_left hx

/-- Genuine classical Weyl eigenvalue asymptotics (Section 7): any strictly increasing enumeration
$\{\lambda_n\}_{n \ge 0}$ of the classical Dirichlet spectrum
$\{\lambda \in \mathbb{R} \mid \mathrm{IsClassicalDirichletEigenvalue}\,\lambda\}$ satisfies
$\lambda_n = (n + 1)^2 \pi^2$ for every $n \in \mathbb{N}$ and hence
$\lim_{n \to \infty} \frac{\lambda_n}{n^2 \pi^2} = 1$. -/
theorem tendsto_classicalDirichletEigenvalue_weyl {lam : ℕ → ℝ}
    (hmono : StrictMono lam)
    (hrange : Set.range lam = {x : ℝ | IsClassicalDirichletEigenvalue x}) :
    (∀ n : ℕ, lam n = (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2) ∧
      Tendsto (fun n : ℕ ↦ lam n / ((n : ℝ) ^ 2 * Real.pi ^ 2)) atTop (𝓝 1) := by
  let g : ℕ → ℝ := fun n ↦ (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2
  have hg_mono : StrictMono g := fun a b hab ↦ by
    dsimp only [g]
    have ha : 0 < (((a + 1 : ℕ) : ℝ) * Real.pi) := by positivity
    have hlt : (((a + 1 : ℕ) : ℝ) * Real.pi) < (((b + 1 : ℕ) : ℝ) * Real.pi) := by
      have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      push_cast; nlinarith [Real.pi_pos]
    nlinarith
  have hg_range : Set.range g = {x : ℝ | IsClassicalDirichletEigenvalue x} := by
    ext x
    rw [Set.mem_range, Set.mem_ofPred_eq, isClassicalDirichletEigenvalue_iff_exists_nat]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n + 1, Nat.succ_pos n, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k - 1, by dsimp [g]; rw [Nat.sub_add_cancel hk]⟩
  have h_eq : ∀ n : ℕ, lam n = g n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hmem_lam : lam n ∈ Set.range g := hg_range ▸ hrange ▸ Set.mem_range_self n
      obtain ⟨m, hm⟩ := hmem_lam
      have hmem_g : g n ∈ Set.range lam := hrange ▸ hg_range ▸ Set.mem_range_self n
      obtain ⟨p, hp⟩ := hmem_g
      have hm_ge : n ≤ m := by
        by_contra hlt
        push Not at hlt
        have h1 : lam m = g m := ih m hlt
        have h2 : lam m < lam n := hmono hlt
        linarith
      have hp_ge : n ≤ p := by
        by_contra hlt
        push Not at hlt
        have h1 : lam p = g p := ih p hlt
        have h2 : g p < g n := hg_mono hlt
        linarith
      have hle1 : g n ≤ lam n := hm ▸ hg_mono.monotone hm_ge
      have hle2 : lam n ≤ g n := hp ▸ hmono.monotone hp_ge
      exact le_antisymm hle2 hle1
  refine ⟨h_eq, ?_⟩
  have hlin : Tendsto (fun n : ℕ ↦ (1 + (1 : ℝ) / (n : ℝ)) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using h1.pow 2
  refine hlin.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [h_eq n]
  dsimp only [g]
  push_cast
  field_simp [hn_pos.ne', Real.pi_ne_zero]

end Papers.arxiv_1712_09894
