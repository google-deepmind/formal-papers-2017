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

public import Papers.arxiv_1712_09894.DirichletProblem
public import Papers.arxiv_1712_09894.ParameterAnalyticity
public import PaperLib.Analysis.Complex.EntireGrowthOrder

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptoticsExt
import PaperLib.Analysis.SpecialFunctions.MittagLefflerExpansion

/-!
# Complex Sector Asymptotics, Growth Order, and Existence of Eigenvalues (Section 7, Part I)

Formalizes the first half of Section 7 (`Existence and asymptotic distribution of the eigenvalues`)
of Dehghan and Mingarelli, *Fractional Sturm-Liouville eigenvalue problems, II*
(`arXiv:1712.09894v2`):

- complex-sector Mittag-Leffler decay bounds on the repaired exterior sector
  $\mu \le |\arg(-\lambda)|$ with $\alpha\pi < \mu < \pi$ (`Lemmas 7.1–7.3`), paired with explicit
  refutation witnesses showing exponential divergence along $\lambda = -R \to -\infty$ inside the
  manuscript's reversed printed sector $|\arg(-\lambda)| \le \mu$;
- global weighted Gronwall growth bounds and exterior-sector $O(\|\lambda\|^{-1/2})$ decay for
  the continuous solution $y(t, \lambda) = \mathrm{volterraSol}\,\alpha\,\lambda\,0\,1\,q\,t$
  (`Lemma 7.4`), proving growth order at most $1/(2\alpha)$;
- entirety and growth-order bounds (both the sharp $1/(2\alpha)$ and the manuscript's $2\alpha$)
  for $\lambda \mapsto \mathcal{I}_{0^+}^{1 - \alpha} y(t, \lambda)$ and the spectral
  characteristic function $\Delta(\lambda) = \mathcal{I}_{0^+}^{1 - \alpha} y(1, \lambda)$
  (`Lemma 7.5`);
- exact lower asymptotics along the negative real ray $\lambda = -R \to -\infty$, establishing the
  exact fractional growth order $\rho(\Delta) = 1/(2\alpha) \in (1/2, 1)$, nonvanishing of $\Delta$,
  and the unconditional existence of infinitely many complex eigenvalues via Hadamard factorization
  (`Lemma 7.6`).

## Main declarations

- `Papers.arxiv_1712_09894.exists_norm_rpow_mul_mittagLeffler_add_one_sector_le`,
  `Papers.arxiv_1712_09894.tendsto_rpow_mul_mittagLeffler_add_one_sector`,
  `Papers.arxiv_1712_09894.tendsto_norm_rpow_mul_mittagLeffler_add_one_neg_real_atTop`
- `Papers.arxiv_1712_09894.exists_norm_volterraKernel_sector_le_rpow`,
  `Papers.arxiv_1712_09894.tendsto_neg_div_mittagLeffler_zero_sector`,
  `Papers.arxiv_1712_09894.tendsto_norm_neg_div_mittagLeffler_zero_neg_real_atTop`
- `Papers.arxiv_1712_09894.exists_norm_mittagLeffler_one_sub_div_sector_le`,
  `Papers.arxiv_1712_09894.tendsto_mittagLeffler_one_sub_div_sector`
- `Papers.arxiv_1712_09894.exists_norm_rpow_mul_mittagLeffler_add_one_global_le`,
  `Papers.arxiv_1712_09894.exists_norm_volterraKernel_global_le`,
  `Papers.arxiv_1712_09894.exists_norm_volterraSol_le_div_sqrt_mul_exp`,
  `Papers.arxiv_1712_09894.exists_norm_volterraSol_sector_le_div_sqrt`,
  `Papers.arxiv_1712_09894.orderLE_volterraSol`
- `Papers.arxiv_1712_09894.characteristicFun`,
  `Papers.arxiv_1712_09894.characteristicFun_def`,
  `Papers.arxiv_1712_09894.characteristicFun_eq_mittagLeffler_add_integral`,
  `Papers.arxiv_1712_09894.characteristicFun_zero_potential`,
  `Papers.arxiv_1712_09894.differentiable_leftRLIntegral_volterraSol`,
  `Papers.arxiv_1712_09894.differentiable_characteristicFun`,
  `Papers.arxiv_1712_09894.orderLE_leftRLIntegral_volterraSol`,
  `Papers.arxiv_1712_09894.orderLE_leftRLIntegral_volterraSol_two_mul`,
  `Papers.arxiv_1712_09894.orderLE_characteristicFun`
- `Papers.arxiv_1712_09894.eventually_norm_characteristicFun_neg_real_ge`,
  `Papers.arxiv_1712_09894.exactGrowthOrder_characteristicFun`,
  `Papers.arxiv_1712_09894.characteristicFun_ne_zero`,
  `Papers.arxiv_1712_09894.infinite_characteristicFun_zeros`,
  `Papers.arxiv_1712_09894.infinite_isFractionalSLEigenvalue`

## Source correspondence

- `main.tex` (`arXiv:1712.09894v2`, Section 7):
  - Lemma 7.1: `exists_norm_rpow_mul_mittagLeffler_add_one_sector_le`,
    `tendsto_rpow_mul_mittagLeffler_add_one_sector`,
    `tendsto_norm_rpow_mul_mittagLeffler_add_one_neg_real_atTop`
  - Lemma 7.2: `exists_norm_volterraKernel_sector_le_rpow`,
    `tendsto_neg_div_mittagLeffler_zero_sector`,
    `tendsto_norm_neg_div_mittagLeffler_zero_neg_real_atTop`
  - Lemma 7.3: `exists_norm_mittagLeffler_one_sub_div_sector_le`,
    `tendsto_mittagLeffler_one_sub_div_sector`
  - Lemma 7.4: `exists_norm_volterraSol_le_div_sqrt_mul_exp`,
    `exists_norm_volterraSol_sector_le_div_sqrt`, `orderLE_volterraSol`
  - Lemma 7.5: `characteristicFun`, `differentiable_leftRLIntegral_volterraSol`,
    `differentiable_characteristicFun`, `orderLE_leftRLIntegral_volterraSol`,
    `orderLE_leftRLIntegral_volterraSol_two_mul`, `orderLE_characteristicFun`
  - Lemma 7.6: `eventually_norm_characteristicFun_neg_real_ge`,
    `exactGrowthOrder_characteristicFun`, `characteristicFun_ne_zero`,
    `infinite_characteristicFun_zeros`, `infinite_isFractionalSLEigenvalue`
-/

public section

open Filter MeasureTheory Metric Set
open scoped Real Topology

namespace Papers.arxiv_1712_09894

/-! ### Continuous Integral Gronwall Inequality and Elementary Power Helpers -/

/-- Elementary continuous integral Gronwall inequality on $[0, 1]$: if $g \in C[0, 1]$ satisfies
$0 \le g(t) \le A + B \int_0^t g(s)\,ds$ with $A, B \ge 0$, then
$g(t) \le A \exp(B t)$ for all $t \in [0, 1]$. -/
private lemma continuous_gronwall_Icc {g : ℝ → ℝ} {A B : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg_cont : ContinuousOn g (Icc 0 1))
    (hgron : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ A + B * ∫ s in Ioo 0 t, g s) :
    ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ A * Real.exp (B * t) := by
  let F : ℝ → ℝ := fun t ↦ A + B * ∫ s in (0 : ℝ)..t, g s
  let H : ℝ → ℝ := fun t ↦ Real.exp (-B * t) * F t
  have hI_cont : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) (Icc 0 1) := by
    have hg_uIcc : IntegrableOn g (uIcc (0 : ℝ) 1) volume := by
      rw [uIcc_of_le zero_le_one]
      exact hg_cont.integrableOn_Icc
    have h := intervalIntegral.continuousOn_primitive_interval hg_uIcc
    simpa [uIcc_of_le zero_le_one] using h
  have hH_cont : ContinuousOn H (Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_const.add (continuousOn_const.mul hI_cont))
  have hH_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt H (Real.exp (-B * t) * (B * (g t - F t))) t := fun t ht ↦ by
    have hI_der : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, g s) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
        ⟨Ioo 0 1, Ioo_mem_nhds ht.1 ht.2,
          (hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        (hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
    have hF_der : HasDerivAt F (B * g t) t := (hI_der.const_mul B).const_add A
    have hE_der : HasDerivAt (fun r : ℝ ↦ Real.exp (-B * r)) (-B * Real.exp (-B * t)) t :=
      (((hasDerivAt_id t).const_mul (-B)).exp).congr_deriv (by simp only [id]; ring)
    refine (hE_der.mul hF_der).congr_deriv ?_
    ring
  have hH_anti : AntitoneOn H (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hH_cont
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hH_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hH_deriv t ht).deriv]
        have hF_eq : F t = A + B * ∫ s in Ioo 0 t, g s := by
          dsimp only [F]
          rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
        have hle : g t ≤ F t := hF_eq ▸ hgron t (Ioo_subset_Icc_self ht)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr hle)))
  intro t ht
  have hH_le : H t ≤ H 0 := hH_anti ⟨le_rfl, zero_le_one⟩ ht ht.1
  have hH0 : H 0 = A := by simp [H, F]
  rw [hH0] at hH_le
  have hF_le : F t ≤ A * Real.exp (B * t) := by
    have hexp_pos : 0 < Real.exp (B * t) := Real.exp_pos _
    calc F t = Real.exp (B * t) * (Real.exp (-B * t) * F t) := by
          rw [← mul_assoc, ← Real.exp_add, show B * t + -B * t = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ Real.exp (B * t) * A := mul_le_mul_of_nonneg_left hH_le hexp_pos.le
      _ = A * Real.exp (B * t) := mul_comm _ _
  have hF_eq : F t = A + B * ∫ s in Ioo 0 t, g s := by
    dsimp only [F]
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  exact (hgron t ht).trans (hF_eq ▸ hF_le)

private lemma rpow_le_one_add {x θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    x ^ θ ≤ 1 + x := by
  rcases le_total x 1 with hx1 | hx1
  · exact (Real.rpow_le_one hx hx1 hθ0).trans (by linarith)
  · calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθ1
      _ = x := Real.rpow_one x
      _ ≤ 1 + x := by linarith

private lemma re_cpow_inv_two_mul_le {α : ℝ} (hα : 0 < α) (z : ℂ) :
    (z ^ ((1 / (2 * α) : ℝ) : ℂ)).re ≤ ‖z‖ ^ (1 / (2 * α)) := by
  have hpos : 0 < 1 / (2 * α) := by positivity
  by_cases hz : z = 0
  · subst hz
    rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hpos.ne'), norm_zero, Real.zero_rpow hpos.ne']
    simp
  · calc (z ^ ((1 / (2 * α) : ℝ) : ℂ)).re
        ≤ ‖z ^ ((1 / (2 * α) : ℝ) : ℂ)‖ := Complex.re_le_norm _
      _ = ‖z‖ ^ (1 / (2 * α)) := by
          rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, Complex.mul_re, Complex.log_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
            Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

/-! ### Complex-Sector Decay Estimates (`Lemmas 7.1–7.3`) and Reversed-Sector Witnesses -/

/-- `Lemma 7.1` (repaired exterior-sector uniform $O(\|\lambda\|^{-1/2})$ bound): for
$1/2 < \alpha < 1$ and $\alpha\pi < \mu < \pi$, there exists $C > 0$ such that for all
$\lambda \in \mathbb{C} \setminus \{0\}$ with $\mu \le |\arg(-\lambda)|$ and all $t \in [0, 1]$,
$$\left\|t^\alpha E_{2\alpha, \alpha + 1}(-\lambda t^{2\alpha})\right\| \le
  \frac{C}{\sqrt{\|\lambda\|}}.$$ -/
theorem exists_norm_rpow_mul_mittagLeffler_add_one_sector_le {α μ : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hμ₁ : α * Real.pi < μ) (hμ₂ : μ < Real.pi) :
    ∃ C > 0, ∀ lam : ℂ, lam ≠ 0 → μ ≤ |Complex.arg (-lam)| → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖((t ^ α : ℝ) : ℂ) * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
        (-lam * ((t ^ (2 * α) : ℝ) : ℂ))‖ ≤ C / Real.sqrt ‖lam‖ := by
  have hα0 : 0 < α := by linarith
  have h2α : 0 < 2 * α := by linarith
  have hμ₁' : Real.pi * (2 * α) / 2 < μ := by linarith
  have hμ₂' : μ < min Real.pi (Real.pi * (2 * α)) :=
    lt_min hμ₂ (lt_of_lt_of_le hμ₂ (by nlinarith [Real.pi_pos]))
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_mittagLeffler_le_div_one_add_norm
    h2α ((α + 1 : ℝ) : ℂ) hμ₁' hμ₂'
  refine ⟨C, hC, fun lam hlam harg t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [Real.zero_rpow hα0.ne', Complex.ofReal_zero, zero_mul, norm_zero]
    positivity
  · have ht2α : 0 < t ^ (2 * α) := Real.rpow_pos_of_pos ht0 _
    have harg' : μ ≤ |Complex.arg (-lam * ((t ^ (2 * α) : ℝ) : ℂ))| := by
      rw [mul_comm, Complex.arg_real_mul (-lam) ht2α]
      exact harg
    have hzn : ‖-lam * ((t ^ (2 * α) : ℝ) : ℂ)‖ = ‖lam‖ * t ^ (2 * α) := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht2α.le]
    have hml := hbd (-lam * ((t ^ (2 * α) : ℝ) : ℂ)) harg'
    rw [hzn] at hml
    have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht0 _
    have hsq : Real.sqrt ‖lam‖ * t ^ α ≤ 1 + ‖lam‖ * t ^ (2 * α) := by
      have hmul : (Real.sqrt ‖lam‖ * t ^ α) ^ 2 = ‖lam‖ * t ^ (2 * α) := by
        rw [mul_pow, Real.sq_sqrt (norm_nonneg lam), ← Real.rpow_natCast (t ^ α),
          ← Real.rpow_mul ht0.le]
        ring_nf
      nlinarith [sq_nonneg (Real.sqrt ‖lam‖ * t ^ α - 1)]
    have hfrac : t ^ α / (1 + ‖lam‖ * t ^ (2 * α)) ≤ 1 / Real.sqrt ‖lam‖ := by
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (norm_pos_iff.mpr hlam))]
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htα.le]
    calc t ^ α * _ ≤ t ^ α * (C / (1 + ‖lam‖ * t ^ (2 * α))) := by gcongr
      _ = C * (t ^ α / (1 + ‖lam‖ * t ^ (2 * α))) := by ring
      _ ≤ C * (1 / Real.sqrt ‖lam‖) := mul_le_mul_of_nonneg_left hfrac hC.le
      _ = C / Real.sqrt ‖lam‖ := by ring

private lemma tendsto_zero_of_sector_norm_le {μ : ℝ} {f : ℂ → ℂ} {g : ℂ → ℝ}
    (hg : Tendsto g (Bornology.cobounded ℂ ⊓ 𝓟 {lam : ℂ | μ ≤ |Complex.arg (-lam)|}) (𝓝 0))
    (hbd : ∀ lam : ℂ, lam ≠ 0 → μ ≤ |Complex.arg (-lam)| → ‖f lam‖ ≤ g lam) :
    Tendsto f (Bornology.cobounded ℂ ⊓ 𝓟 {lam : ℂ | μ ≤ |Complex.arg (-lam)|}) (𝓝 0) := by
  have hnorm_top : Tendsto (fun lam : ℂ ↦ ‖lam‖)
      (Bornology.cobounded ℂ ⊓ 𝓟 {lam : ℂ | μ ≤ |Complex.arg (-lam)|}) atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [hnorm_top.eventually_ge_atTop 1,
    mem_inf_of_right (mem_principal_self _)] with lam hlam1 harg
  exact hbd lam (norm_pos_iff.mp (zero_lt_one.trans_le hlam1)) harg

/-- `Lemma 7.1` (repaired exterior-sector limit): for each $t \in [0, 1]$, $1/2 < \alpha < 1$, and
$\alpha\pi < \mu < \pi$, $t^\alpha E_{2\alpha, \alpha + 1}(-\lambda t^{2\alpha}) \to 0$ as
$\|\lambda\| \to \infty$ inside the exterior sector $\mu \le |\arg(-\lambda)|$. -/
theorem tendsto_rpow_mul_mittagLeffler_add_one_sector {α μ t : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hμ₁ : α * Real.pi < μ) (hμ₂ : μ < Real.pi)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun lam : ℂ ↦ ((t ^ α : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
          (-lam * ((t ^ (2 * α) : ℝ) : ℂ)))
      (Bornology.cobounded ℂ ⊓ 𝓟 {lam : ℂ | μ ≤ |Complex.arg (-lam)|}) (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := exists_norm_rpow_mul_mittagLeffler_add_one_sector_le hα_lo hα_hi hμ₁ hμ₂
  have hnorm_top : Tendsto (fun lam : ℂ ↦ ‖lam‖)
      (Bornology.cobounded ℂ ⊓ 𝓟 {lam : ℂ | μ ≤ |Complex.arg (-lam)|}) atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  exact tendsto_zero_of_sector_norm_le
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hnorm_top))
    fun lam hlam harg ↦ hbd lam hlam harg t ht

private lemma tendsto_rpow_neg_mul_exp_sub_atTop {c p a b K : ℝ}
    (hc : 0 < c) (hp : 0 < p) (ha : 0 < a) (_hb : 0 ≤ b) :
    Tendsto (fun R : ℝ ↦ c * R ^ (-b) * Real.exp (a * R ^ p) - K) atTop atTop := by
  have hpow : Tendsto (fun R : ℝ ↦ R ^ p) atTop atTop := tendsto_rpow_atTop hp
  have hlin : Tendsto (fun R : ℝ ↦ (a / 2) * R ^ p) atTop atTop :=
    hpow.const_mul_atTop (half_pos ha)
  have hsub_dom : ∀ᶠ R : ℝ in atTop,
      Real.exp ((a / 2) * R ^ p) ≤ c * R ^ (-b) * Real.exp (a * R ^ p) := by
    have hlog_o : Tendsto (fun R : ℝ ↦ Real.log R / R ^ p) atTop (𝓝 0) :=
      isLittleO_log_rpow_atTop hp |>.tendsto_div_nhds_zero
    have hconst_o : Tendsto (fun R : ℝ ↦ (-Real.log c) / R ^ p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpow
    have hcomb : Tendsto (fun R : ℝ ↦ (-Real.log c) / R ^ p + b * (Real.log R / R ^ p))
        atTop (𝓝 0) := by simpa using hconst_o.add (hlog_o.const_mul b)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hcomb.eventually (gt_mem_nhds (half_pos ha))] with R hR hlt
    have hrp : 0 < R ^ p := Real.rpow_pos_of_pos hR _
    have hmul_lt : -Real.log c + b * Real.log R < (a / 2) * R ^ p := by
      have h1 := mul_lt_mul_of_pos_right hlt hrp
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hrp.ne', div_mul_cancel₀ _ hrp.ne'] at h1
      exact h1
    have hrhs : c * R ^ (-b) * Real.exp (a * R ^ p) =
        Real.exp (a * R ^ p + Real.log c - b * Real.log R) := by
      rw [Real.rpow_def_of_pos hR]
      nth_rw 1 [← Real.exp_log hc]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hrhs]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmain : Tendsto (fun R : ℝ ↦ Real.exp ((a / 2) * R ^ p) - K) atTop atTop :=
    (Real.tendsto_exp_atTop.comp hlin).atTop_add tendsto_const_nhds
  exact tendsto_atTop_mono' atTop (hsub_dom.mono fun R hR ↦ sub_le_sub_right hR _) hmain

/-- Refutation witness for the manuscript's reversed sector $|\arg(-\lambda)| \le \mu$ in
`Lemma 7.1`: for $1/2 < \alpha < 1$ and $t \in (0, 1]$, along $\lambda = -R$ ($R \to +\infty$,
where $|\arg(-\lambda)| = \arg(R) = 0 \le \mu$),
$\|t^\alpha E_{2\alpha, \alpha + 1}(R t^{2\alpha})\| \to +\infty$. -/
theorem tendsto_norm_rpow_mul_mittagLeffler_add_one_neg_real_atTop {α t : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (ht : 0 < t) :
    Tendsto (fun R : ℝ ↦ ‖((t ^ α : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
          (-(-(R : ℂ)) * ((t ^ (2 * α) : ℝ) : ℂ))‖)
      atTop atTop := by
  have h2α : 0 < 2 * α := by linarith
  let μ : ℝ := (α * Real.pi + Real.pi) / 2
  have hμ₁ : Real.pi * (2 * α) / 2 < μ := by dsimp [μ]; nlinarith [Real.pi_pos]
  have hμ₂ : μ < min Real.pi (Real.pi * (2 * α)) :=
    lt_min (by dsimp [μ]; nlinarith [Real.pi_pos]) (by dsimp [μ]; nlinarith [Real.pi_pos])
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_mittagLeffler_sub_mittagLefflerExpLead_le
    h2α ((α + 1 : ℝ) : ℂ) hμ₁ hμ₂
  have hexp_top := tendsto_rpow_neg_mul_exp_sub_atTop (c := (2 * α)⁻¹) (p := 1 / (2 * α))
    (a := t) (b := 1 / 2) (K := C * t ^ α) (by positivity) (by positivity) ht (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hexp_top
  have hRt : Tendsto (fun R : ℝ ↦ R * t ^ (2 * α)) atTop atTop :=
    tendsto_id.atTop_mul_const (Real.rpow_pos_of_pos ht _)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRt.eventually_ge_atTop 1] with R hR hRt1
  let z : ℂ := ((R * t ^ (2 * α) : ℝ) : ℂ)
  have hRt_pos : 0 < R * t ^ (2 * α) := mul_pos hR (Real.rpow_pos_of_pos ht _)
  have hz_eq : -(-(R : ℂ)) * ((t ^ (2 * α) : ℝ) : ℂ) = z := by simp [z]
  have hz_norm : ‖z‖ = R * t ^ (2 * α) := by
    dsimp only [z]
    rw [Complex.norm_real, Real.norm_of_nonneg hRt_pos.le]
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (by rw [hz_norm]; exact hRt_pos)
  have hz_arg : z.arg = 0 := Complex.arg_ofReal_of_nonneg hRt_pos.le
  have hlead : ‖Complex.mittagLefflerExpLead ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) z‖ =
      (2 * α)⁻¹ * (R * t ^ (2 * α)) ^ (-(1 / 2 : ℝ)) * Real.exp (t * R ^ (1 / (2 * α))) := by
    rw [Complex.norm_mittagLefflerExpLead_ofReal h2α (α + 1) hz_ne, hz_norm, hz_arg, zero_div,
      Real.cos_zero, mul_one, show (1 - (α + 1)) / (2 * α) = -(1 / 2 : ℝ) by
        field_simp [hα_lo.ne']; ring]
    have hexp : (R * t ^ (2 * α)) ^ (2 * α)⁻¹ = t * R ^ (1 / (2 * α)) := by
      rw [Real.mul_rpow hR.le (Real.rpow_pos_of_pos ht _).le, ← Real.rpow_mul ht.le,
        mul_inv_cancel₀ h2α.ne', Real.rpow_one, one_div, mul_comm]
    rw [hexp]
  have hrem : ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) z -
      Complex.mittagLefflerExpLead ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) z‖ ≤ C := by
    have h1 := hbd z (by rwa [hz_norm])
      (by rw [hz_arg, abs_zero]; dsimp only [μ]; nlinarith [Real.pi_pos])
    rw [hz_norm] at h1
    exact h1.trans (div_le_self hC.le hRt1)
  have hrev := norm_sub_norm_le
    (Complex.mittagLefflerExpLead ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) z)
    (Complex.mittagLefflerExpLead ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) z -
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) z)
  rw [sub_sub_cancel, norm_sub_rev, hlead] at hrev
  have htα_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht _
  have hcancel : t ^ α * (R * t ^ (2 * α)) ^ (-(1 / 2 : ℝ)) = R ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow hR.le (Real.rpow_pos_of_pos ht _).le, ← Real.rpow_mul ht.le,
      show 2 * α * -(1 / 2 : ℝ) = -α by ring, ← mul_assoc, mul_comm (t ^ α), mul_assoc,
      ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg htα_pos.le]
  calc (2 * α)⁻¹ * R ^ (-(1 / 2 : ℝ)) * Real.exp (t * R ^ (1 / (2 * α))) - C * t ^ α
      = t ^ α * ((2 * α)⁻¹ * (R * t ^ (2 * α)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (t * R ^ (1 / (2 * α))) - C) := by
        linear_combination -((2 * α)⁻¹ * Real.exp (t * R ^ (1 / (2 * α)))) * hcancel
    _ ≤ t ^ α * ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) z‖ :=
        mul_le_mul_of_nonneg_left ((sub_le_sub_left hrem _).trans hrev) htα_pos.le

/-- `Lemma 7.2` (uniform exterior-sector kernel bound): for $1/2 < \alpha < 1$ and
$\alpha\pi < \mu < \pi$, there exists $C > 0$ such that for all
$\lambda \in \mathbb{C} \setminus \{0\}$ with $\mu \le |\arg(-\lambda)|$ and all $u \in [0, 1]$,
$$\|K_\alpha(u; \lambda)\| \le \frac{C}{\|\lambda\|^{(2\alpha - 1)/(2\alpha)}}.$$ -/
theorem exists_norm_volterraKernel_sector_le_rpow {α μ : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hμ₁ : α * Real.pi < μ) (hμ₂ : μ < Real.pi) :
    ∃ C > 0, ∀ lam : ℂ, lam ≠ 0 → μ ≤ |Complex.arg (-lam)| → ∀ u ∈ Icc (0 : ℝ) 1,
      ‖volterraKernel α lam u‖ ≤ C / ‖lam‖ ^ ((2 * α - 1) / (2 * α)) := by
  have h2α : 0 < 2 * α := by linarith
  have h2α1 : 0 < 2 * α - 1 := by linarith
  have hθ0 : 0 ≤ (2 * α - 1) / (2 * α) := div_nonneg h2α1.le h2α.le
  have hθ1 : (2 * α - 1) / (2 * α) ≤ 1 := by rw [div_le_one h2α]; linarith
  obtain ⟨C, hC, hbd⟩ := exists_norm_volterraKernel_le_div hα_lo hα_hi hμ₁ hμ₂
  refine ⟨C, hC, fun lam hlam harg u hu ↦ ?_⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [volterraKernel_def, Real.zero_rpow h2α1.ne', Complex.ofReal_zero, zero_mul, norm_zero]
    positivity
  · have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
    have hu2α : 0 < u ^ (2 * α) := Real.rpow_pos_of_pos hu0 _
    have hpow_le : (‖lam‖ * u ^ (2 * α)) ^ ((2 * α - 1) / (2 * α)) ≤ 1 + ‖lam‖ * u ^ (2 * α) :=
      rpow_le_one_add (mul_nonneg hlam_pos.le hu2α.le) hθ0 hθ1
    have hsplit : (‖lam‖ * u ^ (2 * α)) ^ ((2 * α - 1) / (2 * α)) =
        ‖lam‖ ^ ((2 * α - 1) / (2 * α)) * u ^ (2 * α - 1) := by
      rw [Real.mul_rpow hlam_pos.le hu2α.le, ← Real.rpow_mul hu0.le,
        mul_div_cancel₀ _ h2α.ne']
    rw [hsplit] at hpow_le
    refine (hbd lam harg u hu0).trans ?_
    rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hlam_pos _)]
    have h1 : C * u ^ (2 * α - 1) * ‖lam‖ ^ ((2 * α - 1) / (2 * α)) =
        C * (‖lam‖ ^ ((2 * α - 1) / (2 * α)) * u ^ (2 * α - 1)) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hpow_le hC.le

/-- `Lemma 7.2` (repaired exterior-sector limit): for $1/2 < \alpha < 1$, $\alpha\pi < \mu < \pi$,
and $0 \le s < t \le 1$,
$$\frac{E_{2\alpha, 0}(-\lambda(t - s)^{2\alpha})}{\lambda(t - s)} \to 0$$
as $\|\lambda\| \to \infty$ inside the exterior sector $\mu \le |\arg(-\lambda)|$. -/
theorem tendsto_neg_div_mittagLeffler_zero_sector {α μ s t : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hμ₁ : α * Real.pi < μ) (hμ₂ : μ < Real.pi)
    (hs0 : 0 ≤ s) (hst : s < t) (ht1 : t ≤ 1) :
    Tendsto (fun lam : ℂ ↦
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 0 (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) /
          (lam * ((t - s : ℝ) : ℂ)))
      (Bornology.cobounded ℂ ⊓ 𝓟 {lam : ℂ | μ ≤ |Complex.arg (-lam)|}) (𝓝 0) := by
  have h2α : 0 < 2 * α := by linarith
  have h2α1 : 0 < 2 * α - 1 := by linarith
  obtain ⟨C, _, hbd⟩ := exists_norm_volterraKernel_sector_le_rpow hα_lo hα_hi hμ₁ hμ₂
  have hnorm_top : Tendsto (fun lam : ℂ ↦ ‖lam‖)
      (Bornology.cobounded ℂ ⊓ 𝓟 {lam : ℂ | μ ≤ |Complex.arg (-lam)|}) atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  refine tendsto_zero_of_sector_norm_le
    (tendsto_const_nhds (x := C) |>.div_atTop
      ((tendsto_rpow_atTop (div_pos h2α1 h2α)).comp hnorm_top))
    fun lam hlam harg ↦ ?_
  have hker := volterraKernel_eq_neg_div (by linarith : 0 < α) hlam (sub_pos.mpr hst)
  rw [neg_div] at hker
  have hnorm_eq : ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 0
      (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) / (lam * ((t - s : ℝ) : ℂ))‖ =
      ‖volterraKernel α lam (t - s)‖ := by
    rw [hker, norm_neg]
  rw [hnorm_eq]
  exact hbd lam hlam harg (t - s) ⟨(sub_pos.mpr hst).le, by linarith⟩

/-- Refutation witness for the manuscript's reversed sector $|\arg(-\lambda)| \le \mu$ in
`Lemma 7.2`: for $1/2 < \alpha < 1$ and $s < t$, along $\lambda = -R$ ($R \to +\infty$),
$\|E_{2\alpha, 0}(R (t - s)^{2\alpha}) / (-R (t - s))\| \to +\infty$. -/
theorem tendsto_norm_neg_div_mittagLeffler_zero_neg_real_atTop {α s t : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hst : s < t) :
    Tendsto (fun R : ℝ ↦
        ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 0
          (-(-(R : ℂ)) * (((t - s) ^ (2 * α) : ℝ) : ℂ)) / (-(R : ℂ) * ((t - s : ℝ) : ℂ))‖)
      atTop atTop := by
  have h2α : 0 < 2 * α := by linarith
  have hu : 0 < t - s := sub_pos.mpr hst
  let μ : ℝ := (α * Real.pi + Real.pi) / 2
  have hμ₁ : Real.pi * (2 * α) / 2 < μ := by dsimp [μ]; nlinarith [Real.pi_pos]
  have hμ₂ : μ < min Real.pi (Real.pi * (2 * α)) :=
    lt_min (by dsimp [μ]; nlinarith [Real.pi_pos]) (by dsimp [μ]; nlinarith [Real.pi_pos])
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_mittagLeffler_sub_mittagLefflerExpLead_le
    h2α ((2 * α : ℝ) : ℂ) hμ₁ hμ₂
  have hexp_top := tendsto_rpow_neg_mul_exp_sub_atTop (c := (2 * α)⁻¹) (p := 1 / (2 * α))
    (a := t - s) (b := (2 * α - 1) / (2 * α)) (K := C * (t - s) ^ (2 * α - 1))
    (by positivity) (by positivity) hu (div_nonneg (by linarith) h2α.le)
  refine tendsto_atTop_mono' atTop ?_ hexp_top
  have hRu : Tendsto (fun R : ℝ ↦ R * (t - s) ^ (2 * α)) atTop atTop :=
    tendsto_id.atTop_mul_const (Real.rpow_pos_of_pos hu _)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRu.eventually_ge_atTop 1] with R hR hRu1
  have hlam : (-(R : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hR.ne')
  have hker := volterraKernel_eq_neg_div (by linarith : 0 < α) hlam hu
  rw [neg_div] at hker
  have hnorm_eq : ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 0
      (-(-(R : ℂ)) * (((t - s) ^ (2 * α) : ℝ) : ℂ)) / (-(R : ℂ) * ((t - s : ℝ) : ℂ))‖ =
      ‖volterraKernel α (-(R : ℂ)) (t - s)‖ := by rw [hker, norm_neg]
  rw [hnorm_eq, volterraKernel_def]
  let z : ℂ := ((R * (t - s) ^ (2 * α) : ℝ) : ℂ)
  have hRu_pos : 0 < R * (t - s) ^ (2 * α) := mul_pos hR (Real.rpow_pos_of_pos hu _)
  have hz_eq : -(-(R : ℂ)) * (((t - s) ^ (2 * α) : ℝ) : ℂ) = z := by simp [z]
  have hz_norm : ‖z‖ = R * (t - s) ^ (2 * α) := by
    dsimp only [z]
    rw [Complex.norm_real, Real.norm_of_nonneg hRu_pos.le]
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (by rw [hz_norm]; exact hRu_pos)
  have hz_arg : z.arg = 0 := Complex.arg_ofReal_of_nonneg hRu_pos.le
  have hlead : ‖Complex.mittagLefflerExpLead ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ) z‖ =
      (2 * α)⁻¹ * (R * (t - s) ^ (2 * α)) ^ (-((2 * α - 1) / (2 * α))) *
        Real.exp ((t - s) * R ^ (1 / (2 * α))) := by
    rw [Complex.norm_mittagLefflerExpLead_ofReal h2α (2 * α) hz_ne, hz_norm, hz_arg, zero_div,
      Real.cos_zero, mul_one, show (1 - 2 * α) / (2 * α) = -((2 * α - 1) / (2 * α)) by ring]
    have hexp : (R * (t - s) ^ (2 * α)) ^ (2 * α)⁻¹ = (t - s) * R ^ (1 / (2 * α)) := by
      rw [Real.mul_rpow hR.le (Real.rpow_pos_of_pos hu _).le, ← Real.rpow_mul hu.le,
        mul_inv_cancel₀ h2α.ne', Real.rpow_one, one_div, mul_comm]
    rw [hexp]
  have hrem : ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ) z -
      Complex.mittagLefflerExpLead ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ) z‖ ≤ C := by
    have h1 := hbd z (by rwa [hz_norm])
      (by rw [hz_arg, abs_zero]; dsimp only [μ]; nlinarith [Real.pi_pos])
    rw [hz_norm] at h1
    exact h1.trans (div_le_self hC.le hRu1)
  have hrev := norm_sub_norm_le
    (Complex.mittagLefflerExpLead ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ) z)
    (Complex.mittagLefflerExpLead ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ) z -
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ) z)
  rw [sub_sub_cancel, norm_sub_rev, hlead] at hrev
  have hu2α1 : 0 < (t - s) ^ (2 * α - 1) := Real.rpow_pos_of_pos hu _
  have hcancel : (t - s) ^ (2 * α - 1) * (R * (t - s) ^ (2 * α)) ^ (-((2 * α - 1) / (2 * α))) =
      R ^ (-((2 * α - 1) / (2 * α))) := by
    rw [Real.mul_rpow hR.le (Real.rpow_pos_of_pos hu _).le, ← Real.rpow_mul hu.le,
      show 2 * α * -((2 * α - 1) / (2 * α)) = -(2 * α - 1) by field_simp [h2α.ne'],
      ← mul_assoc, mul_comm ((t - s) ^ (2 * α - 1)), mul_assoc, ← Real.rpow_add hu,
      add_neg_cancel, Real.rpow_zero, mul_one]
  rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu2α1.le]
  calc (2 * α)⁻¹ * R ^ (-((2 * α - 1) / (2 * α))) * Real.exp ((t - s) * R ^ (1 / (2 * α))) -
          C * (t - s) ^ (2 * α - 1)
      = (t - s) ^ (2 * α - 1) * ((2 * α)⁻¹ *
          (R * (t - s) ^ (2 * α)) ^ (-((2 * α - 1) / (2 * α))) *
          Real.exp ((t - s) * R ^ (1 / (2 * α))) - C) := by
        linear_combination -((2 * α)⁻¹ * Real.exp ((t - s) * R ^ (1 / (2 * α)))) * hcancel
    _ ≤ (t - s) ^ (2 * α - 1) *
          ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ) z‖ :=
        mul_le_mul_of_nonneg_left ((sub_le_sub_left hrem _).trans hrev) hu2α1.le

/-- `Lemma 7.3` (quantitative exterior-sector bound): for $1/2 < \alpha < 1$ and
$\alpha\pi < \mu < \pi$, there exists $C > 0$ such that for all
$\lambda \in \mathbb{C} \setminus \{0\}$ with $\mu \le |\arg(-\lambda)|$ and all $u > 0$,
$$\left\|\frac{E_{2\alpha, 1 - \alpha}(-\lambda u^{2\alpha})}{\lambda u^\alpha}\right\| \le
  \frac{C}{\|\lambda\| u^\alpha}.$$ -/
theorem exists_norm_mittagLeffler_one_sub_div_sector_le {α μ : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hμ₁ : α * Real.pi < μ) (hμ₂ : μ < Real.pi) :
    ∃ C > 0, ∀ lam : ℂ, lam ≠ 0 → μ ≤ |Complex.arg (-lam)| → ∀ u : ℝ, 0 < u →
      ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((1 - α : ℝ) : ℂ)
          (-lam * ((u ^ (2 * α) : ℝ) : ℂ)) / (lam * ((u ^ α : ℝ) : ℂ))‖ ≤
        C / (‖lam‖ * u ^ α) := by
  have h2α : 0 < 2 * α := by linarith
  have hμ₁' : Real.pi * (2 * α) / 2 < μ := by linarith
  have hμ₂' : μ < min Real.pi (Real.pi * (2 * α)) :=
    lt_min hμ₂ (lt_of_lt_of_le hμ₂ (by nlinarith [Real.pi_pos]))
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_mittagLeffler_le_div_one_add_norm
    h2α ((1 - α : ℝ) : ℂ) hμ₁' hμ₂'
  refine ⟨C, hC, fun lam _hlam harg u hu ↦ ?_⟩
  have hu2α : 0 < u ^ (2 * α) := Real.rpow_pos_of_pos hu _
  have huα : 0 < u ^ α := Real.rpow_pos_of_pos hu _
  have harg' : μ ≤ |Complex.arg (-lam * ((u ^ (2 * α) : ℝ) : ℂ))| := by
    rw [mul_comm, Complex.arg_real_mul (-lam) hu2α]
    exact harg
  have hml : ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((1 - α : ℝ) : ℂ)
      (-lam * ((u ^ (2 * α) : ℝ) : ℂ))‖ ≤ C :=
    (hbd (-lam * ((u ^ (2 * α) : ℝ) : ℂ)) harg').trans
      (div_le_self hC.le (by linarith [norm_nonneg (-lam * ((u ^ (2 * α) : ℝ) : ℂ))]))
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg huα.le]
  exact div_le_div_of_nonneg_right hml (mul_nonneg (norm_nonneg lam) huα.le)

/-- `Lemma 7.3` (repaired exterior-sector limit): for $1/2 < \alpha < 1$, $\alpha\pi < \mu < \pi$,
and $0 \le s < t \le 1$,
$$\frac{E_{2\alpha, 1 - \alpha}(-\lambda(t - s)^{2\alpha})}{\lambda(t - s)^\alpha} \to 0$$
as $\|\lambda\| \to \infty$ inside the exterior sector $\mu \le |\arg(-\lambda)|$. -/
theorem tendsto_mittagLeffler_one_sub_div_sector {α μ s t : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hμ₁ : α * Real.pi < μ) (hμ₂ : μ < Real.pi)
    (hst : s < t) :
    Tendsto (fun lam : ℂ ↦
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((1 - α : ℝ) : ℂ)
          (-lam * (((t - s) ^ (2 * α) : ℝ) : ℂ)) / (lam * (((t - s) ^ α : ℝ) : ℂ)))
      (Bornology.cobounded ℂ ⊓ 𝓟 {lam : ℂ | μ ≤ |Complex.arg (-lam)|}) (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := exists_norm_mittagLeffler_one_sub_div_sector_le hα_lo hα_hi hμ₁ hμ₂
  have hu : 0 < t - s := sub_pos.mpr hst
  have huα : 0 < (t - s) ^ α := Real.rpow_pos_of_pos hu _
  have hnorm_top : Tendsto (fun lam : ℂ ↦ ‖lam‖)
      (Bornology.cobounded ℂ ⊓ 𝓟 {lam : ℂ | μ ≤ |Complex.arg (-lam)|}) atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  exact tendsto_zero_of_sector_norm_le
    (tendsto_const_nhds.div_atTop (hnorm_top.atTop_mul_const huα))
    fun lam hlam harg ↦ hbd lam hlam harg (t - s) hu

/-! ### Global Weighted Growth Bounds and Growth Order of $y(t, \lambda)$ (`Lemma 7.4`) -/

/-- Global weighted estimate for the inhomogeneous Mittag-Leffler term: for $1/2 < \alpha < 1$,
there exists $C > 0$ such that for all $\lambda \in \mathbb{C} \setminus \{0\}$ and $t \in [0, 1]$,
$$\left\|t^\alpha E_{2\alpha, \alpha + 1}(-\lambda t^{2\alpha})\right\| \le
  \frac{C}{\sqrt{\|\lambda\|}} \exp\!\left(t \|\lambda\|^{1/(2\alpha)}\right).$$ -/
theorem exists_norm_rpow_mul_mittagLeffler_add_one_global_le {α : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) :
    ∃ C > 0, ∀ lam : ℂ, lam ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖((t ^ α : ℝ) : ℂ) * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
        (-lam * ((t ^ (2 * α) : ℝ) : ℂ))‖ ≤
        (C / Real.sqrt ‖lam‖) * Real.exp (t * ‖lam‖ ^ (1 / (2 * α))) := by
  have hα0 : 0 < α := by linarith
  have h2α : 0 < 2 * α := by linarith
  let μ : ℝ := (α * Real.pi + Real.pi) / 2
  have hμ₁ : Real.pi * (2 * α) / 2 < μ := by dsimp [μ]; nlinarith [Real.pi_pos]
  have hμ₂ : μ < min Real.pi (Real.pi * (2 * α)) :=
    lt_min (by dsimp [μ]; nlinarith [Real.pi_pos]) (by dsimp [μ]; nlinarith [Real.pi_pos])
  obtain ⟨M₁, hM₁, M₂, hM₂, hin, hout⟩ :=
    Complex.exists_podlubny_mittagLeffler_bounds h2α (α + 1) hμ₁ hμ₂
  refine ⟨M₁ + M₂, by positivity, fun lam hlam t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [Real.zero_rpow hα0.ne', Complex.ofReal_zero, zero_mul, norm_zero]
    positivity
  · let z : ℂ := -lam * ((t ^ (2 * α) : ℝ) : ℂ)
    have ht2α : 0 < t ^ (2 * α) := Real.rpow_pos_of_pos ht0 _
    have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht0 _
    have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
    have hzn : ‖z‖ = ‖lam‖ * t ^ (2 * α) := by
      simp [z, norm_neg, Real.norm_of_nonneg ht2α.le]
    have hzn_pow : ‖z‖ ^ (1 / (2 * α)) = t * ‖lam‖ ^ (1 / (2 * α)) := by
      rw [hzn, Real.mul_rpow hlam_pos.le ht2α.le, ← Real.rpow_mul ht0.le,
        mul_one_div_cancel h2α.ne', Real.rpow_one, mul_comm]
    have hexp_ge1 : 1 ≤ Real.exp (t * ‖lam‖ ^ (1 / (2 * α))) :=
      Real.one_le_exp (by positivity)
    have hinv_le : (1 + ‖z‖) ^ (-(1 / 2 : ℝ)) ≤ (Real.sqrt ‖lam‖ * t ^ α)⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      refine inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hlam_pos) htα) ?_
      have hsq : Real.sqrt (‖lam‖ * t ^ (2 * α)) = Real.sqrt ‖lam‖ * t ^ α := by
        rw [Real.sqrt_mul hlam_pos.le, Real.sqrt_eq_rpow (t ^ (2 * α)), ← Real.rpow_mul ht0.le,
          show 2 * α * (1 / 2 : ℝ) = α by ring]
      rw [← hsq, hzn]
      exact Real.sqrt_le_sqrt (by linarith)
    have hdiv_le : 1 / (1 + ‖z‖) ≤ (1 + ‖z‖) ^ (-(1 / 2 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one (1 + ‖z‖)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (by norm_num)
    have hml_le : ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) z‖ ≤
        (M₁ + M₂) * (Real.sqrt ‖lam‖ * t ^ α)⁻¹ * Real.exp (t * ‖lam‖ ^ (1 / (2 * α))) := by
      rcases le_total |Complex.arg z| μ with harg | harg
      · have h1 := hin z harg
        rw [show (1 - (α + 1)) / (2 * α) = -(1 / 2 : ℝ) by field_simp [hα0.ne']; ring] at h1
        have hre : Real.exp (z ^ ((1 / (2 * α) : ℝ) : ℂ)).re ≤
            Real.exp (t * ‖lam‖ ^ (1 / (2 * α))) :=
          Real.exp_le_exp.mpr ((re_cpow_inv_two_mul_le hα0 z).trans_eq hzn_pow)
        have h2 : M₂ / (1 + ‖z‖) ≤ M₂ * (Real.sqrt ‖lam‖ * t ^ α)⁻¹ *
            Real.exp (t * ‖lam‖ ^ (1 / (2 * α))) := by
          calc M₂ / (1 + ‖z‖) = M₂ * (1 / (1 + ‖z‖)) * 1 := by ring
            _ ≤ M₂ * (Real.sqrt ‖lam‖ * t ^ α)⁻¹ * Real.exp (t * ‖lam‖ ^ (1 / (2 * α))) := by
              gcongr
              exact hdiv_le.trans hinv_le
        have h3 : M₁ * (1 + ‖z‖) ^ (-(1 / 2 : ℝ)) * Real.exp (z ^ ((1 / (2 * α) : ℝ) : ℂ)).re ≤
            M₁ * (Real.sqrt ‖lam‖ * t ^ α)⁻¹ * Real.exp (t * ‖lam‖ ^ (1 / (2 * α))) := by
          gcongr
        linarith
      · have h1 := hout z harg
        have h2 : M₂ / (1 + ‖z‖) ≤ M₂ * (Real.sqrt ‖lam‖ * t ^ α)⁻¹ *
            Real.exp (t * ‖lam‖ ^ (1 / (2 * α))) := by
          calc M₂ / (1 + ‖z‖) = M₂ * (1 / (1 + ‖z‖)) * 1 := by ring
            _ ≤ M₂ * (Real.sqrt ‖lam‖ * t ^ α)⁻¹ * Real.exp (t * ‖lam‖ ^ (1 / (2 * α))) := by
              gcongr
              exact hdiv_le.trans hinv_le
        refine h1.trans (h2.trans ?_)
        have hnn : 0 ≤ (Real.sqrt ‖lam‖ * t ^ α)⁻¹ * Real.exp (t * ‖lam‖ ^ (1 / (2 * α))) := by
          positivity
        nlinarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htα.le]
    calc t ^ α * ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ) z‖
        ≤ t ^ α * ((M₁ + M₂) * (Real.sqrt ‖lam‖ * t ^ α)⁻¹ *
            Real.exp (t * ‖lam‖ ^ (1 / (2 * α)))) :=
          mul_le_mul_of_nonneg_left hml_le htα.le
      _ = ((M₁ + M₂) / Real.sqrt ‖lam‖) * Real.exp (t * ‖lam‖ ^ (1 / (2 * α))) := by
          field_simp [htα.ne', (Real.sqrt_pos.mpr hlam_pos).ne']

/-- Global weighted estimate for the Volterra kernel $K_\alpha(u; \lambda)$: for
$1/2 < \alpha < 1$, there exists $C > 0$ such that for all $\lambda \in \mathbb{C} \setminus \{0\}$
and $u \in [0, 1]$,
$$\|K_\alpha(u; \lambda)\| \le
  C \|\lambda\|^{-(2\alpha - 1)/(2\alpha)} \exp\!\left(u \|\lambda\|^{1/(2\alpha)}\right).$$ -/
theorem exists_norm_volterraKernel_global_le {α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1) :
    ∃ C > 0, ∀ lam : ℂ, lam ≠ 0 → ∀ u ∈ Icc (0 : ℝ) 1,
      ‖volterraKernel α lam u‖ ≤
        C * ‖lam‖ ^ (-((2 * α - 1) / (2 * α))) * Real.exp (u * ‖lam‖ ^ (1 / (2 * α))) := by
  have hα0 : 0 < α := by linarith
  have h2α : 0 < 2 * α := by linarith
  have h2α1 : 0 < 2 * α - 1 := by linarith
  let μ : ℝ := (α * Real.pi + Real.pi) / 2
  have hμ₁ : Real.pi * (2 * α) / 2 < μ := by dsimp [μ]; nlinarith [Real.pi_pos]
  have hμ₂ : μ < min Real.pi (Real.pi * (2 * α)) :=
    lt_min (by dsimp [μ]; nlinarith [Real.pi_pos]) (by dsimp [μ]; nlinarith [Real.pi_pos])
  obtain ⟨M₁, hM₁, M₂, hM₂, hin, hout⟩ :=
    Complex.exists_podlubny_mittagLeffler_bounds h2α (2 * α) hμ₁ hμ₂
  refine ⟨M₁ + M₂, by positivity, fun lam hlam u hu ↦ ?_⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [volterraKernel_def, Real.zero_rpow h2α1.ne', Complex.ofReal_zero, zero_mul, norm_zero]
    positivity
  · let z : ℂ := -lam * ((u ^ (2 * α) : ℝ) : ℂ)
    have hu2α : 0 < u ^ (2 * α) := Real.rpow_pos_of_pos hu0 _
    have hu2α1 : 0 < u ^ (2 * α - 1) := Real.rpow_pos_of_pos hu0 _
    have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
    have hzn : ‖z‖ = ‖lam‖ * u ^ (2 * α) := by
      simp [z, norm_neg, Real.norm_of_nonneg hu2α.le]
    have hzn_pow : ‖z‖ ^ (1 / (2 * α)) = u * ‖lam‖ ^ (1 / (2 * α)) := by
      rw [hzn, Real.mul_rpow hlam_pos.le hu2α.le, ← Real.rpow_mul hu0.le,
        mul_one_div_cancel h2α.ne', Real.rpow_one, mul_comm]
    have hθ_pos : 0 < (2 * α - 1) / (2 * α) := div_pos h2α1 h2α
    have hθ_le1 : (2 * α - 1) / (2 * α) ≤ 1 := by rw [div_le_one h2α]; linarith
    have hexp_ge1 : 1 ≤ Real.exp (u * ‖lam‖ ^ (1 / (2 * α))) := Real.one_le_exp (by positivity)
    have hinv_le : (1 + ‖z‖) ^ (-((2 * α - 1) / (2 * α))) ≤
        ‖lam‖ ^ (-((2 * α - 1) / (2 * α))) * (u ^ (2 * α - 1))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hlam_pos.le]
      have hprod : (‖lam‖ ^ ((2 * α - 1) / (2 * α)))⁻¹ * (u ^ (2 * α - 1))⁻¹ =
          ((‖lam‖ * u ^ (2 * α)) ^ ((2 * α - 1) / (2 * α)))⁻¹ := by
        rw [Real.mul_rpow hlam_pos.le hu2α.le, ← Real.rpow_mul hu0.le,
          mul_div_cancel₀ _ h2α.ne', mul_inv]
      rw [hprod]
      refine inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hlam_pos hu2α) _) ?_
      rw [hzn]
      exact Real.rpow_le_rpow (mul_pos hlam_pos hu2α).le (by linarith) hθ_pos.le
    have hdiv_le : 1 / (1 + ‖z‖) ≤ (1 + ‖z‖) ^ (-((2 * α - 1) / (2 * α))) := by
      rw [one_div, ← Real.rpow_neg_one (1 + ‖z‖)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (by linarith)
    have hml_le : ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ) z‖ ≤
        (M₁ + M₂) * (‖lam‖ ^ (-((2 * α - 1) / (2 * α))) * (u ^ (2 * α - 1))⁻¹) *
          Real.exp (u * ‖lam‖ ^ (1 / (2 * α))) := by
      rcases le_total |Complex.arg z| μ with harg | harg
      · have h1 := hin z harg
        rw [show (1 - 2 * α) / (2 * α) = -((2 * α - 1) / (2 * α)) by ring] at h1
        have hre : Real.exp (z ^ ((1 / (2 * α) : ℝ) : ℂ)).re ≤
            Real.exp (u * ‖lam‖ ^ (1 / (2 * α))) :=
          Real.exp_le_exp.mpr ((re_cpow_inv_two_mul_le hα0 z).trans_eq hzn_pow)
        have h2 : M₂ / (1 + ‖z‖) ≤ M₂ * (‖lam‖ ^ (-((2 * α - 1) / (2 * α))) *
            (u ^ (2 * α - 1))⁻¹) * Real.exp (u * ‖lam‖ ^ (1 / (2 * α))) := by
          calc M₂ / (1 + ‖z‖) = M₂ * (1 / (1 + ‖z‖)) * 1 := by ring
            _ ≤ M₂ * (‖lam‖ ^ (-((2 * α - 1) / (2 * α))) * (u ^ (2 * α - 1))⁻¹) *
                Real.exp (u * ‖lam‖ ^ (1 / (2 * α))) := by
              gcongr
              exact hdiv_le.trans hinv_le
        have h3 : M₁ * (1 + ‖z‖) ^ (-((2 * α - 1) / (2 * α))) *
            Real.exp (z ^ ((1 / (2 * α) : ℝ) : ℂ)).re ≤
            M₁ * (‖lam‖ ^ (-((2 * α - 1) / (2 * α))) * (u ^ (2 * α - 1))⁻¹) *
              Real.exp (u * ‖lam‖ ^ (1 / (2 * α))) := by
          gcongr
        linarith
      · have h1 := hout z harg
        have h2 : M₂ / (1 + ‖z‖) ≤ M₂ * (‖lam‖ ^ (-((2 * α - 1) / (2 * α))) *
            (u ^ (2 * α - 1))⁻¹) * Real.exp (u * ‖lam‖ ^ (1 / (2 * α))) := by
          calc M₂ / (1 + ‖z‖) = M₂ * (1 / (1 + ‖z‖)) * 1 := by ring
            _ ≤ M₂ * (‖lam‖ ^ (-((2 * α - 1) / (2 * α))) * (u ^ (2 * α - 1))⁻¹) *
                Real.exp (u * ‖lam‖ ^ (1 / (2 * α))) := by
              gcongr
              exact hdiv_le.trans hinv_le
        refine h1.trans (h2.trans ?_)
        have hnn : 0 ≤ (‖lam‖ ^ (-((2 * α - 1) / (2 * α))) * (u ^ (2 * α - 1))⁻¹) *
            Real.exp (u * ‖lam‖ ^ (1 / (2 * α))) := by positivity
        nlinarith
    rw [volterraKernel_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu2α1.le]
    calc u ^ (2 * α - 1) * ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((2 * α : ℝ) : ℂ) z‖
        ≤ u ^ (2 * α - 1) * ((M₁ + M₂) *
            (‖lam‖ ^ (-((2 * α - 1) / (2 * α))) * (u ^ (2 * α - 1))⁻¹) *
            Real.exp (u * ‖lam‖ ^ (1 / (2 * α)))) :=
          mul_le_mul_of_nonneg_left hml_le hu2α1.le
      _ = (M₁ + M₂) * ‖lam‖ ^ (-((2 * α - 1) / (2 * α))) *
            Real.exp (u * ‖lam‖ ^ (1 / (2 * α))) := by
          field_simp [hu2α1.ne']

/-- Global weighted Gronwall bound for `volterraSol α lam 0 1 q` (`Lemma 7.4`, sharp form):
for $1/2 < \alpha < 1$ and $q \in L^\infty(0, 1)$, there exists $C > 0$ such that for every
$\lambda \in \mathbb{C}$ with $\|\lambda\| \ge 1$ and every $t \in [0, 1]$,
$$\left\|y(t, \lambda)\right\| \le
  \frac{C}{\sqrt{\|\lambda\|}} \exp\!\left(t \|\lambda\|^{1/(2\alpha)}\right).$$ -/
theorem exists_norm_volterraSol_le_div_sqrt_mul_exp {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    ∃ C > 0, ∀ lam : ℂ, 1 ≤ ‖lam‖ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖volterraSol α lam 0 1 q t‖ ≤
        (C / Real.sqrt ‖lam‖) * Real.exp (t * ‖lam‖ ^ (1 / (2 * α))) := by
  have hα0 : 0 < α := by linarith
  have h2α : 0 < 2 * α := by linarith
  have h2α1 : 0 < 2 * α - 1 := by linarith
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_norm_rpow_mul_mittagLeffler_add_one_global_le hα_lo hα_hi
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_norm_volterraKernel_global_le hα_lo hα_hi
  refine ⟨C₁ * Real.exp (C₂ * Q), by positivity, fun lam hlam1 t ht ↦ ?_⟩
  have hlam : lam ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hlam1)
  let r : ℝ := ‖lam‖ ^ (1 / (2 * α))
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s * r) * ‖volterraSol α lam 0 1 q s‖
  have hy_cont : ContinuousOn (volterraSol α lam 0 1 q) (Icc 0 1) :=
    (continuousOn_volterraSol_Icc_iff hα_lo hα_hi hQ hq_meas hq_bdd).mpr rfl
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn.mul
      hy_cont.norm
  have hpow_le1 : ‖lam‖ ^ (-((2 * α - 1) / (2 * α))) ≤ 1 := by
    rw [Real.rpow_neg (norm_nonneg lam)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlam1 (div_nonneg h2α1.le h2α.le))
  have hgron : ∀ u ∈ Icc (0 : ℝ) 1,
      g u ≤ C₁ / Real.sqrt ‖lam‖ + (C₂ * Q) * ∫ s in Ioo 0 u, g s := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simp only [g, volterraSol_zero_c1_zero hα0, norm_zero, mul_zero,
        Ioo_eq_empty (lt_irrefl _), Measure.restrict_empty, integral_zero_measure, add_zero]
      positivity
    · have hsol := isVolterraSLSol_iff.mp
        (isVolterraSLSol_volterraSol (lam := lam) (c₁ := 0) (c₂ := 1)
          hα_lo hα_hi hQ hq_meas hq_bdd) u ⟨hu0, hu.2⟩
      rw [volterraRHS_def, zero_mul, zero_add, one_mul, volterraConv_def] at hsol
      have hg_int : IntegrableOn g (Ioo 0 u) :=
        (hg_cont.mono (Icc_subset_Icc_right hu.2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hterm_le : ‖∫ s in Ioo 0 u,
            volterraKernel α lam (u - s) * (q s * volterraSol α lam 0 1 q s)‖ ≤
          Real.exp (u * r) * ((C₂ * Q) * ∫ s in Ioo 0 u, g s) := by
        have hdom : IntegrableOn (fun s ↦ (Real.exp (u * r) * (C₂ * Q)) * g s) (Ioo 0 u) :=
          hg_int.const_mul _
        refine (norm_integral_le_of_norm_le hdom ?_).trans ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hus : u - s ∈ Icc (0 : ℝ) 1 := ⟨(sub_pos.mpr hs.2).le, by linarith [hu.2, hs.1]⟩
          have hk := hbd₂ lam hlam (u - s) hus
          have hk' : ‖volterraKernel α lam (u - s)‖ ≤ C₂ * Real.exp ((u - s) * r) := by
            refine hk.trans ?_
            have h1 : C₂ * ‖lam‖ ^ (-((2 * α - 1) / (2 * α))) ≤ C₂ :=
              mul_le_of_le_one_right hC₂.le hpow_le1
            exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          have hq_s := hq_bdd s ⟨hs.1, hs.2.trans_le hu.2⟩
          rw [norm_mul, norm_mul]
          calc ‖volterraKernel α lam (u - s)‖ * (‖q s‖ * ‖volterraSol α lam 0 1 q s‖)
              ≤ (C₂ * Real.exp ((u - s) * r)) * (Q * ‖volterraSol α lam 0 1 q s‖) :=
                mul_le_mul hk' (mul_le_mul_of_nonneg_right hq_s (norm_nonneg _))
                  (by positivity) (by positivity)
            _ = (Real.exp (u * r) * (C₂ * Q)) * g s := by
                dsimp only [g]
                have hexp : Real.exp ((u - s) * r) = Real.exp (u * r) * Real.exp (-s * r) := by
                  rw [← Real.exp_add]; congr 1; ring
                rw [hexp]; ring
        · rw [integral_const_mul]; ring_nf; exact le_rfl
      have hy_le : ‖volterraSol α lam 0 1 q u‖ ≤
          (C₁ / Real.sqrt ‖lam‖) * Real.exp (u * r) +
            Real.exp (u * r) * ((C₂ * Q) * ∫ s in Ioo 0 u, g s) := by
        rw [hsol]
        exact (norm_add_le _ _).trans (add_le_add (hbd₁ lam hlam u hu) hterm_le)
      dsimp only [g]
      calc Real.exp (-u * r) * ‖volterraSol α lam 0 1 q u‖
          ≤ Real.exp (-u * r) * ((C₁ / Real.sqrt ‖lam‖) * Real.exp (u * r) +
              Real.exp (u * r) * ((C₂ * Q) * ∫ s in Ioo 0 u, g s)) :=
            mul_le_mul_of_nonneg_left hy_le (Real.exp_pos _).le
        _ = C₁ / Real.sqrt ‖lam‖ + (C₂ * Q) * ∫ s in Ioo 0 u, g s := by
            have hc : Real.exp (-u * r) * Real.exp (u * r) = 1 := by
              rw [← Real.exp_add, show -u * r + u * r = 0 by ring, Real.exp_zero]
            linear_combination ((C₁ / Real.sqrt ‖lam‖) + (C₂ * Q) * ∫ s in Ioo 0 u, g s) * hc
  have hG := continuous_gronwall_Icc (by positivity) (mul_nonneg hC₂.le hQ) hg_cont hgron t ht
  have hexp_t : Real.exp (C₂ * Q * t) ≤ Real.exp (C₂ * Q) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (mul_nonneg hC₂.le hQ) ht.2)
  have hgt : g t ≤ (C₁ * Real.exp (C₂ * Q)) / Real.sqrt ‖lam‖ := by
    calc g t ≤ (C₁ / Real.sqrt ‖lam‖) * Real.exp (C₂ * Q * t) := hG
      _ ≤ (C₁ / Real.sqrt ‖lam‖) * Real.exp (C₂ * Q) := by gcongr
      _ = (C₁ * Real.exp (C₂ * Q)) / Real.sqrt ‖lam‖ := by ring
  calc ‖volterraSol α lam 0 1 q t‖
      = Real.exp (t * r) * g t := by
        dsimp only [g]
        rw [← mul_assoc, ← Real.exp_add, show t * r + -t * r = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (t * r) * ((C₁ * Real.exp (C₂ * Q)) / Real.sqrt ‖lam‖) :=
        mul_le_mul_of_nonneg_left hgt (Real.exp_pos _).le
    _ = ((C₁ * Real.exp (C₂ * Q)) / Real.sqrt ‖lam‖) * Real.exp (t * r) := mul_comm _ _

/-- Exterior-sector uniform $O(\|\lambda\|^{-1/2})$ decay of `volterraSol α lam 0 1 q`: for
$1/2 < \alpha < 1$, $\alpha\pi < \mu < \pi$, and $q \in L^\infty(0, 1)$, there exists $C > 0$ such
that for every $\lambda \in \mathbb{C}$ with $\mu \le |\arg(-\lambda)|$ and $\|\lambda\| \ge 1$,
and every $t \in [0, 1]$, $\|y(t, \lambda)\| \le C / \sqrt{\|\lambda\|}$. -/
theorem exists_norm_volterraSol_sector_le_div_sqrt {α μ Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hμ₁ : α * Real.pi < μ) (hμ₂ : μ < Real.pi)
    (hQ : 0 ≤ Q) (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    ∃ C > 0, ∀ lam : ℂ, 1 ≤ ‖lam‖ → μ ≤ |Complex.arg (-lam)| → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖volterraSol α lam 0 1 q t‖ ≤ C / Real.sqrt ‖lam‖ := by
  have hα0 : 0 < α := by linarith
  have h2α : 0 < 2 * α := by linarith
  have h2α1 : 0 < 2 * α - 1 := by linarith
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_norm_rpow_mul_mittagLeffler_add_one_sector_le hα_lo hα_hi hμ₁ hμ₂
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_norm_volterraKernel_sector_le_rpow hα_lo hα_hi hμ₁ hμ₂
  refine ⟨C₁ * Real.exp (C₂ * Q), by positivity, fun lam hlam1 harg t ht ↦ ?_⟩
  have hlam : lam ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hlam1)
  let g : ℝ → ℝ := fun s ↦ ‖volterraSol α lam 0 1 q s‖
  have hy_cont : ContinuousOn (volterraSol α lam 0 1 q) (Icc 0 1) :=
    (continuousOn_volterraSol_Icc_iff hα_lo hα_hi hQ hq_meas hq_bdd).mpr rfl
  have hpow_ge1 : 1 ≤ ‖lam‖ ^ ((2 * α - 1) / (2 * α)) :=
    Real.one_le_rpow hlam1 (div_nonneg h2α1.le h2α.le)
  have hgron : ∀ u ∈ Icc (0 : ℝ) 1,
      g u ≤ C₁ / Real.sqrt ‖lam‖ + (C₂ * Q) * ∫ s in Ioo 0 u, g s := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simp only [g, volterraSol_zero_c1_zero hα0, norm_zero, mul_zero,
        Ioo_eq_empty (lt_irrefl _), Measure.restrict_empty, integral_zero_measure, add_zero]
      positivity
    · have hsol := isVolterraSLSol_iff.mp
        (isVolterraSLSol_volterraSol (lam := lam) (c₁ := 0) (c₂ := 1)
          hα_lo hα_hi hQ hq_meas hq_bdd) u ⟨hu0, hu.2⟩
      rw [volterraRHS_def, zero_mul, zero_add, one_mul, volterraConv_def] at hsol
      have hg_int : IntegrableOn g (Ioo 0 u) :=
        ((hy_cont.norm).mono (Icc_subset_Icc_right hu.2)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hterm_le : ‖∫ s in Ioo 0 u,
            volterraKernel α lam (u - s) * (q s * volterraSol α lam 0 1 q s)‖ ≤
          (C₂ * Q) * ∫ s in Ioo 0 u, g s := by
        refine (norm_integral_le_of_norm_le (hg_int.const_mul (C₂ * Q)) ?_).trans ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hus : u - s ∈ Icc (0 : ℝ) 1 := ⟨(sub_pos.mpr hs.2).le, by linarith [hu.2, hs.1]⟩
          have hk : ‖volterraKernel α lam (u - s)‖ ≤ C₂ :=
            (hbd₂ lam hlam harg (u - s) hus).trans (div_le_self hC₂.le hpow_ge1)
          have hq_s := hq_bdd s ⟨hs.1, hs.2.trans_le hu.2⟩
          rw [norm_mul, norm_mul]
          calc ‖volterraKernel α lam (u - s)‖ * (‖q s‖ * ‖volterraSol α lam 0 1 q s‖)
              ≤ C₂ * (Q * g s) :=
                mul_le_mul hk (mul_le_mul_of_nonneg_right hq_s (norm_nonneg _))
                  (by positivity) hC₂.le
            _ = (C₂ * Q) * g s := by ring
        · rw [integral_const_mul]
      dsimp only [g]
      rw [hsol]
      exact (norm_add_le _ _).trans (add_le_add (hbd₁ lam hlam harg u hu) hterm_le)
  have hG := continuous_gronwall_Icc (by positivity) (mul_nonneg hC₂.le hQ) hy_cont.norm hgron t ht
  have hexp_t : Real.exp (C₂ * Q * t) ≤ Real.exp (C₂ * Q) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (mul_nonneg hC₂.le hQ) ht.2)
  calc ‖volterraSol α lam 0 1 q t‖
      ≤ (C₁ / Real.sqrt ‖lam‖) * Real.exp (C₂ * Q * t) := hG
    _ ≤ (C₁ / Real.sqrt ‖lam‖) * Real.exp (C₂ * Q) := by gcongr
    _ = (C₁ * Real.exp (C₂ * Q)) / Real.sqrt ‖lam‖ := by ring

/-- `Lemma 7.4` (growth order of $y(t, \lambda)$): for each $t \in [0, 1]$, $1/2 < \alpha < 1$,
and $q \in L^\infty(0, 1)$, the entire function $\lambda \mapsto y(t, \lambda)$ has growth order
at most $1 / (2\alpha)$. -/
theorem orderLE_volterraSol {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.OrderLE (fun lam : ℂ ↦ volterraSol α lam 0 1 q t) (1 / (2 * α)) ∧
      Complex.exactGrowthOrder (fun lam : ℂ ↦ volterraSol α lam 0 1 q t) ≤
        ((1 / (2 * α) : ℝ) : EReal) := by
  have hdiff : Differentiable ℂ (fun lam : ℂ ↦ volterraSol α lam 0 1 q t) :=
    differentiable_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd ht
  obtain ⟨C, hC, hbd⟩ := exists_norm_volterraSol_le_div_sqrt_mul_exp hα_lo hα_hi hQ hq_meas hq_bdd
  refine Complex.exactGrowthOrder_le_of_eventually_maxModulus_le_mul_exp hdiff
    (by positivity : (0 : ℝ) ≤ 1 / (2 * α)) hC ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  refine (Complex.maxModulus_le_iff hdiff.continuous (by linarith)).mpr fun lam hlam ↦ ?_
  have hnorm : ‖lam‖ = r := by simpa [mem_sphere_zero_iff_norm] using hlam
  have h1 := hbd lam (by linarith) t ht
  rw [hnorm] at h1
  have hsqrt : 1 ≤ Real.sqrt r := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr
  have hexp : Real.exp (t * r ^ (1 / (2 * α))) ≤ Real.exp (r ^ (1 / (2 * α))) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) ht.2)
  calc ‖volterraSol α lam 0 1 q t‖
      ≤ (C / Real.sqrt r) * Real.exp (t * r ^ (1 / (2 * α))) := h1
    _ ≤ C * Real.exp (r ^ (1 / (2 * α))) :=
        mul_le_mul (div_le_self hC.le hsqrt) hexp (Real.exp_pos _).le hC.le

/-! ### Spectral Characteristic Function, Entirety, and Order (`Lemma 7.5`) -/

/-- Spectral characteristic function
$\Delta(\lambda) = \mathcal{I}_{0^+}^{1 - \alpha} y(1, \lambda)$ of the fractional Dirichlet
Sturm-Liouville problem for $y(t, \lambda) = \mathrm{volterraSol}\,\alpha\,\lambda\,0\,1\,q\,t$. -/
noncomputable def characteristicFun (α : ℝ) (q : ℝ → ℂ) (lam : ℂ) : ℂ :=
  leftRLIntegral (1 - α) 0 (volterraSol α lam 0 1 q) 1

/-- Definitional unfolding of `characteristicFun`. -/
lemma characteristicFun_def (α : ℝ) (q : ℝ → ℂ) (lam : ℂ) :
    characteristicFun α q lam = leftRLIntegral (1 - α) 0 (volterraSol α lam 0 1 q) 1 := by
  rw [characteristicFun]

/-- Exact Mittag-Leffler integral representation of `characteristicFun` (Section 7):
$$\Delta(\lambda) = E_{2\alpha, 2}(-\lambda) +
  \int_0^1 (1 - s)^\alpha E_{2\alpha, \alpha + 1}(-\lambda (1 - s)^{2\alpha})
    q(s) y(s, \lambda)\,ds.$$ -/
theorem characteristicFun_eq_mittagLeffler_add_integral {α Q : ℝ} {q : ℝ → ℂ} {lam : ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    characteristicFun α q lam =
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (-lam) +
        ∫ s in Ioo 0 1,
          (((1 - s) ^ α : ℝ) : ℂ) *
            Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
              (-lam * (((1 - s) ^ (2 * α) : ℝ) : ℂ)) *
            (q s * volterraSol α lam 0 1 q s) := by
  rw [characteristicFun_def,
    leftRLIntegral_volterraSol_eq (c₁ := 0) (c₂ := 1) hα_lo hα_hi hQ hq_meas hq_bdd
      ⟨zero_lt_one, le_rfl⟩]
  simp [Real.one_rpow]

/-- For the zero potential $q \equiv 0$, `characteristicFun α 0 lam = E_{2\alpha, 2}(-\lambda)`. -/
theorem characteristicFun_zero_potential {α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (lam : ℂ) :
    characteristicFun α 0 lam = Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (-lam) := by
  rw [characteristicFun_eq_mittagLeffler_add_integral (q := 0) (Q := 0) hα_lo hα_hi le_rfl
    aestronglyMeasurable_zero (fun _ _ ↦ by simp)]
  simp

/-- `Lemma 7.5` (entirety of $\lambda \mapsto \mathcal{I}_{0^+}^{1 - \alpha} y(t, \lambda)$):
for every $t \in [0, 1]$, $1/2 < \alpha < 1$, and $q \in L^\infty(0, 1)$,
$\lambda \mapsto \mathcal{I}_{0^+}^{1 - \alpha} y(t, \lambda)$ is an entire function on
$\mathbb{C}$. -/
theorem differentiable_leftRLIntegral_volterraSol {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Differentiable ℂ (fun lam : ℂ ↦ leftRLIntegral (1 - α) 0 (volterraSol α lam 0 1 q) t) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα_hi
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  intro lam₀
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hzero : (fun lam : ℂ ↦ leftRLIntegral (1 - α) 0 (volterraSol α lam 0 1 q) 0) = 0 := by
      ext lam; simp [leftRLIntegral_def]
    rw [hzero]
    exact differentiableAt_const 0
  · obtain ⟨C, hC, hLip⟩ := exists_lipschitz_volterraSol (c₂ := 1) (Λ := ‖lam₀‖ + 1)
      hα_lo hα_hi hQ (by positivity) hq_meas hq_bdd
    let K : ℝ → ℝ := fun s ↦ (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)
    let F : ℂ → ℝ → ℂ := fun lam s ↦ (K s : ℂ) * volterraSol α lam 0 1 q s
    let F' : ℂ → ℝ → ℂ := fun lam s ↦ (K s : ℂ) * deriv (fun w : ℂ ↦ volterraSol α w 0 1 q s) lam
    have hK_meas : AEStronglyMeasurable (fun s ↦ (K s : ℂ)) (volume.restrict (Ioo 0 t)) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (((continuousOn_const.sub continuousOn_id).rpow_const
          fun s (hs : s ∈ Ioo 0 t) ↦ Or.inl (sub_pos.mpr hs.2).ne').div_const _))
        |>.aestronglyMeasurable measurableSet_Ioo
    have hK_int : IntegrableOn K (Ioo 0 t) :=
      (Real.integrableOn_sub_rpow_Ioo h1α t).div_const _
    have hderiv_le : ∀ lam ∈ ball lam₀ 1, ∀ s ∈ Ioo (0 : ℝ) t,
        ‖deriv (fun w : ℂ ↦ volterraSol α w 0 1 q s) lam‖ ≤ C := by
      intro lam hlam s hs
      have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hd := (differentiable_volterraSol (c₂ := 1) hα_lo hα_hi hQ hq_meas hq_bdd
        hsIcc lam).hasDerivAt
      have hslope : Tendsto (fun w : ℂ ↦
            ‖(w - lam)⁻¹ * (volterraSol α w 0 1 q s - volterraSol α lam 0 1 q s)‖)
          (𝓝[≠] lam) (𝓝 ‖deriv (fun w : ℂ ↦ volterraSol α w 0 1 q s) lam‖) := by
        simpa [hasDerivAt_iff_tendsto_slope, slope_def_field, div_eq_inv_mul] using
          (hasDerivAt_iff_tendsto_slope.mp hd).norm
      have hmem : ball lam₀ 1 ∈ 𝓝 lam := isOpen_ball.mem_nhds hlam
      have hlam_norm : ‖lam‖ ≤ ‖lam₀‖ + 1 := by
        rw [mem_ball, dist_eq_norm] at hlam
        calc ‖lam‖ = ‖(lam - lam₀) + lam₀‖ := by ring_nf
          _ ≤ ‖lam - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
          _ ≤ ‖lam₀‖ + 1 := by linarith
      refine le_of_tendsto hslope ?_
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with w hw hne
      rw [mem_ball, dist_eq_norm] at hw
      have hw_norm : ‖w‖ ≤ ‖lam₀‖ + 1 := by
        calc ‖w‖ = ‖(w - lam₀) + lam₀‖ := by ring_nf
          _ ≤ ‖w - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
          _ ≤ ‖lam₀‖ + 1 := by linarith
      have hne' : ‖w - lam‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
      rw [norm_mul, norm_inv]
      calc ‖w - lam‖⁻¹ * ‖volterraSol α w 0 1 q s - volterraSol α lam 0 1 q s‖
          ≤ ‖w - lam‖⁻¹ * (C * ‖w - lam‖) :=
            mul_le_mul_of_nonneg_left (hLip w lam hw_norm hlam_norm s hsIcc)
              (inv_nonneg.mpr (norm_nonneg _))
        _ = C := by field_simp [hne']
    have hF_meas : ∀ᶠ lam in 𝓝 lam₀, AEStronglyMeasurable (F lam) (volume.restrict (Ioo 0 t)) := by
      refine Eventually.of_forall fun lam ↦ hK_meas.mul ?_
      have hc := (continuousOn_volterraSol_Icc_iff (lam := lam) (c₂ := 1)
        hα_lo hα_hi hQ hq_meas hq_bdd).mpr rfl
      exact (hc.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
        measurableSet_Ioo
    have hF_int : Integrable (F lam₀) (volume.restrict (Ioo 0 t)) := by
      have hc := (continuousOn_volterraSol_Icc_iff (lam := lam₀) (c₂ := 1)
        hα_lo hα_hi hQ hq_meas hq_bdd).mpr rfl
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      refine (hK_int.mul_const (max M 0)).mono' (hF_meas.self_of_nhds) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hK_nn : 0 ≤ K s :=
        div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG1α.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK_nn]
      exact mul_le_mul_of_nonneg_left
        ((hM s ⟨hs.1.le, hs.2.le.trans ht.2⟩).trans (le_max_left _ _)) hK_nn
    have hF'_meas : AEStronglyMeasurable (F' lam₀) (volume.restrict (Ioo 0 t)) := by
      refine hK_meas.mul ?_
      let g_seq : ℕ → ℝ → ℂ := fun n s ↦
        (((n + 1 : ℕ) : ℂ)) * (volterraSol α (lam₀ + (((n + 1 : ℕ) : ℂ))⁻¹) 0 1 q s -
          volterraSol α lam₀ 0 1 q s)
      have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g_seq n) (volume.restrict (Ioo 0 t)) := fun n ↦
        aestronglyMeasurable_const.mul
          (((((continuousOn_volterraSol_Icc_iff hα_lo hα_hi hQ hq_meas hq_bdd).mpr rfl).sub
            ((continuousOn_volterraSol_Icc_iff hα_lo hα_hi hQ hq_meas hq_bdd).mpr rfl)).mono
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
            measurableSet_Ioo)
      refine aestronglyMeasurable_of_tendsto_ae atTop hg_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hd := (differentiable_volterraSol (c₂ := 1) hα_lo hα_hi hQ hq_meas hq_bdd
        hsIcc lam₀).hasDerivAt
      have hseq_tend : Tendsto (fun n : ℕ ↦ lam₀ + (((n + 1 : ℕ) : ℂ))⁻¹) atTop (𝓝[≠] lam₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
        · have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ))⁻¹) atTop (𝓝 0) := by
            have hreal : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
            exact ((Complex.continuous_ofReal.tendsto 0).comp hreal).congr fun n ↦ by simp
          simpa using tendsto_const_nhds.add hinv
        · simp [Nat.cast_add_one_ne_zero]
      have hlim := (hasDerivAt_iff_tendsto_slope.mp hd).comp hseq_tend
      refine hlim.congr fun n ↦ ?_
      dsimp only [Function.comp_apply, g_seq]
      rw [slope_def_field, add_sub_cancel_left, div_inv_eq_mul, mul_comm]
    have hbound : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), ∀ lam ∈ ball lam₀ 1,
        ‖F' lam s‖ ≤ K s * C := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs lam hlam
      have hK_nn : 0 ≤ K s :=
        div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG1α.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK_nn]
      exact mul_le_mul_of_nonneg_left (hderiv_le lam hlam s hs) hK_nn
    have hdiff_ae : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), ∀ lam ∈ ball lam₀ 1,
        HasDerivAt (fun w ↦ F w s) (F' lam s) lam := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs lam _
      have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      exact ((differentiable_volterraSol (c₂ := 1) hα_lo hα_hi hQ hq_meas hq_bdd
        hsIcc lam).hasDerivAt).const_mul (K s : ℂ)
    have hhas := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds lam₀ zero_lt_one)
      hF_meas hF_int hF'_meas hbound (hK_int.mul_const C) hdiff_ae).2
    have hfun : (fun lam : ℂ ↦ ∫ s in Ioo 0 t, F lam s) =
        fun lam : ℂ ↦ leftRLIntegral (1 - α) 0 (volterraSol α lam 0 1 q) t := by
      ext lam
      rw [leftRLIntegral_def, riemannLiouvilleIntegral_def]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        simp [F, K, Complex.real_smul]
    rw [hfun] at hhas
    exact hhas.differentiableAt

/-- `Lemma 7.5` (entirety of `characteristicFun`): for $1/2 < \alpha < 1$ and
$q \in L^\infty(0, 1)$, `characteristicFun α q` is an entire function on $\mathbb{C}$. -/
theorem differentiable_characteristicFun {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    Differentiable ℂ (characteristicFun α q) := by
  have hfun : characteristicFun α q =
      fun lam : ℂ ↦ leftRLIntegral (1 - α) 0 (volterraSol α lam 0 1 q) 1 :=
    funext (characteristicFun_def α q)
  rw [hfun]
  exact differentiable_leftRLIntegral_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd
    ⟨zero_le_one, le_rfl⟩

/-- `Lemma 7.5` (sharp growth order $\le 1/(2\alpha)$): for each $t \in [0, 1]$, $1/2 < \alpha < 1$,
and $q \in L^\infty(0, 1)$, $\lambda \mapsto \mathcal{I}_{0^+}^{1 - \alpha} y(t, \lambda)$ has
growth order at most $1/(2\alpha)$. -/
theorem orderLE_leftRLIntegral_volterraSol {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.OrderLE (fun lam : ℂ ↦ leftRLIntegral (1 - α) 0 (volterraSol α lam 0 1 q) t)
      (1 / (2 * α)) ∧
      Complex.exactGrowthOrder (fun lam : ℂ ↦ leftRLIntegral (1 - α) 0 (volterraSol α lam 0 1 q) t)
        ≤ ((1 / (2 * α) : ℝ) : EReal) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα_hi
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hdiff := differentiable_leftRLIntegral_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd ht
  obtain ⟨C, hC, hbd⟩ := exists_norm_volterraSol_le_div_sqrt_mul_exp hα_lo hα_hi hQ hq_meas hq_bdd
  refine Complex.exactGrowthOrder_le_of_eventually_maxModulus_le_mul_exp hdiff
    (by positivity : (0 : ℝ) ≤ 1 / (2 * α)) (div_pos hC hG2α) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  refine (Complex.maxModulus_le_iff hdiff.continuous (by linarith)).mpr fun lam hlam ↦ ?_
  have hnorm : ‖lam‖ = r := by simpa [mem_sphere_zero_iff_norm] using hlam
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [leftRLIntegral_def, riemannLiouvilleIntegral_def, Ioo_eq_empty (lt_irrefl _),
      Measure.restrict_empty, integral_zero_measure, norm_zero]
    positivity
  · rw [leftRLIntegral_def, riemannLiouvilleIntegral_def]
    have hsqrt : 1 ≤ Real.sqrt r := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr
    have hdom : IntegrableOn (fun s : ℝ ↦
        ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) * (C * Real.exp (r ^ (1 / (2 * α)))))
        (Ioo 0 t) := ((Real.integrableOn_sub_rpow_Ioo h1α t).div_const _).mul_const _
    refine (norm_integral_le_of_norm_le hdom ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hK_nn : 0 ≤ (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) :=
        div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG1α.le
      rw [norm_smul, Real.norm_of_nonneg hK_nn]
      refine mul_le_mul_of_nonneg_left ?_ hK_nn
      have hy := hbd lam (by linarith) s ⟨hs.1.le, hs.2.le.trans ht.2⟩
      rw [hnorm] at hy
      have hexp : Real.exp (s * r ^ (1 / (2 * α))) ≤ Real.exp (r ^ (1 / (2 * α))) :=
        Real.exp_le_exp.mpr (mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _)
          (hs.2.le.trans ht.2))
      exact hy.trans (mul_le_mul (div_le_self hC.le hsqrt) hexp (Real.exp_pos _).le hC.le)
    · rw [integral_mul_const, integral_div, Real.integral_sub_rpow_Ioo h1α ht0.le]
      have hGrel : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
        simpa [show (1 - α) + 1 = 2 - α by ring] using Real.Gamma_add_one h1α.ne'
      have ht_le : t ^ (1 - α) ≤ 1 := Real.rpow_le_one ht0.le ht.2 h1α.le
      have heq : t ^ (1 - α) / (1 - α) / Real.Gamma (1 - α) * (C * Real.exp (r ^ (1 / (2 * α)))) =
          t ^ (1 - α) * (C / Real.Gamma (2 - α) * Real.exp (r ^ (1 / (2 * α)))) := by
        rw [hGrel]; field_simp [h1α.ne', hG1α.ne']
      rw [heq]
      exact mul_le_of_le_one_left (by positivity) ht_le

/-- `Lemma 7.5` (manuscript upper bound $2\alpha$): since $1/(2\alpha) < 2\alpha$ for
$1/2 < \alpha < 1$, $\lambda \mapsto \mathcal{I}_{0^+}^{1 - \alpha} y(t, \lambda)$ also has
growth order at most $2\alpha$. -/
theorem orderLE_leftRLIntegral_volterraSol_two_mul {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.OrderLE
      (fun lam : ℂ ↦ leftRLIntegral (1 - α) 0 (volterraSol α lam 0 1 q) t) (2 * α) := by
  have hle : 1 / (2 * α) ≤ 2 * α := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact (orderLE_leftRLIntegral_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd ht).1.mono hle

/-- Growth order upper bound $\le 1/(2\alpha)$ for `characteristicFun α q`. -/
theorem orderLE_characteristicFun {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    TauCeti.OrderLE (characteristicFun α q) (1 / (2 * α)) ∧
      Complex.exactGrowthOrder (characteristicFun α q) ≤ ((1 / (2 * α) : ℝ) : EReal) := by
  have hfun : characteristicFun α q =
      fun lam : ℂ ↦ leftRLIntegral (1 - α) 0 (volterraSol α lam 0 1 q) 1 :=
    funext (characteristicFun_def α q)
  rw [hfun]
  exact orderLE_leftRLIntegral_volterraSol hα_lo hα_hi hQ hq_meas hq_bdd ⟨zero_le_one, le_rfl⟩

/-! ### Exact Fractional Order $1/(2\alpha)$ and Infinitude of Eigenvalues (`Lemma 7.6`) -/

/-- Exact lower bound on `characteristicFun α q (-R)` along the negative real ray $R \to +\infty$:
$$\frac{1}{4\alpha} R^{-1/(2\alpha)} \exp\!\left(R^{1/(2\alpha)}\right) \le \|\Delta(-R)\|.$$ -/
theorem eventually_norm_characteristicFun_neg_real_ge {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    ∀ᶠ R : ℝ in atTop,
      (4 * α)⁻¹ * R ^ (-(1 / (2 * α))) * Real.exp (R ^ (1 / (2 * α))) ≤
        ‖characteristicFun α q (-(R : ℂ))‖ := by
  have h2α : 0 < 2 * α := by linarith
  have hexp_pos : 0 < 1 - 1 / (2 * α) := by
    rw [sub_pos, div_lt_one h2α]; linarith
  let μ : ℝ := (α * Real.pi + Real.pi) / 2
  have hμ₁ : Real.pi * (2 * α) / 2 < μ := by dsimp [μ]; nlinarith [Real.pi_pos]
  have hμ₂ : μ < min Real.pi (Real.pi * (2 * α)) :=
    lt_min (by dsimp [μ]; nlinarith [Real.pi_pos]) (by dsimp [μ]; nlinarith [Real.pi_pos])
  obtain ⟨C_exp, hC_exp, hbd_exp⟩ :=
    Complex.exists_norm_mittagLeffler_sub_mittagLefflerExpLead_le h2α (2 : ℂ) hμ₁ hμ₂
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_norm_rpow_mul_mittagLeffler_add_one_global_le hα_lo hα_hi
  obtain ⟨C_y, hC_y, hbd_y⟩ :=
    exists_norm_volterraSol_le_div_sqrt_mul_exp hα_lo hα_hi hQ hq_meas hq_bdd
  have hrem_small : ∀ᶠ R : ℝ in atTop,
      (C_exp + C₁ * C_y * Q) / R ≤ (4 * α)⁻¹ * R ^ (-(1 / (2 * α))) := by
    have hpow : Tendsto (fun R : ℝ ↦ R ^ (1 - 1 / (2 * α))) atTop atTop :=
      tendsto_rpow_atTop hexp_pos
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hpow.eventually_ge_atTop (4 * α * (C_exp + C₁ * C_y * Q))] with R hR hge
    have h1 : (C_exp + C₁ * C_y * Q) * R ^ (1 / (2 * α)) ≤ (4 * α)⁻¹ * R := by
      have hmul := mul_le_mul_of_nonneg_right hge (Real.rpow_pos_of_pos hR (1 / (2 * α))).le
      rw [← Real.rpow_add hR, sub_add_cancel, Real.rpow_one] at hmul
      have hpos4 : 0 < 4 * α := by positivity
      rw [inv_mul_eq_div, le_div_iff₀' hpos4]
      linarith
    rw [Real.rpow_neg hR.le, div_le_iff₀ hR]
    calc C_exp + C₁ * C_y * Q
        = ((C_exp + C₁ * C_y * Q) * R ^ (1 / (2 * α))) * (R ^ (1 / (2 * α)))⁻¹ := by
          field_simp [(Real.rpow_pos_of_pos hR _).ne']
      _ ≤ ((4 * α)⁻¹ * R) * (R ^ (1 / (2 * α)))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.rpow_pos_of_pos hR _).le)
      _ = (4 * α)⁻¹ * (R ^ (1 / (2 * α)))⁻¹ * R := by ring
  filter_upwards [eventually_ge_atTop (1 : ℝ), hrem_small] with R hR1 hsmall
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hlam : (-(R : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hR_pos.ne')
  have hlam_norm : ‖(-(R : ℂ))‖ = R := by simp [Real.norm_of_nonneg hR_pos.le]
  have hR_norm : ‖(R : ℂ)‖ = R := by simp [Real.norm_of_nonneg hR_pos.le]
  have hR_arg : ((R : ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg hR_pos.le
  have hlead : ‖Complex.mittagLefflerExpLead ((2 * α : ℝ) : ℂ) ((2 : ℝ) : ℂ) (R : ℂ)‖ =
      (2 * α)⁻¹ * R ^ (-(1 / (2 * α))) * Real.exp (R ^ (1 / (2 * α))) := by
    rw [Complex.norm_mittagLefflerExpLead_ofReal h2α 2 (Complex.ofReal_ne_zero.mpr hR_pos.ne'),
      hR_norm, hR_arg, zero_div, Real.cos_zero, mul_one,
      show (1 - (2 : ℝ)) / (2 * α) = -(1 / (2 * α)) by ring, one_div]
  have hml_lb : (2 * α)⁻¹ * R ^ (-(1 / (2 * α))) * Real.exp (R ^ (1 / (2 * α))) - C_exp / R ≤
      ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (R : ℂ)‖ := by
    have hexp := hbd_exp (R : ℂ) (by rwa [hR_norm])
      (by rw [hR_arg, abs_zero]; dsimp only [μ]; nlinarith [Real.pi_pos])
    rw [hR_norm] at hexp
    have hrev := norm_sub_norm_le
      (Complex.mittagLefflerExpLead ((2 * α : ℝ) : ℂ) 2 (R : ℂ))
      (Complex.mittagLefflerExpLead ((2 * α : ℝ) : ℂ) 2 (R : ℂ) -
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (R : ℂ))
    rw [sub_sub_cancel, norm_sub_rev] at hrev
    have hlead' : ‖Complex.mittagLefflerExpLead ((2 * α : ℝ) : ℂ) 2 (R : ℂ)‖ =
        (2 * α)⁻¹ * R ^ (-(1 / (2 * α))) * Real.exp (R ^ (1 / (2 * α))) := by
      simpa using hlead
    rw [hlead'] at hrev
    linarith
  have hint_ub : ‖∫ s in Ioo 0 1, (((1 - s) ^ α : ℝ) : ℂ) *
        Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
          ((R : ℂ) * (((1 - s) ^ (2 * α) : ℝ) : ℂ)) *
        (q s * volterraSol α (-(R : ℂ)) 0 1 q s)‖ ≤
      (C₁ * C_y * Q / R) * Real.exp (R ^ (1 / (2 * α))) := by
    let B : ℝ := (C₁ * C_y * Q / R) * Real.exp (R ^ (1 / (2 * α)))
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (C := B) (hs := measure_Ioo_lt_top.ne)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h1s : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hterm1 := hbd₁ (-(R : ℂ)) hlam (1 - s) h1s
      have hterm2 := hbd_y (-(R : ℂ)) (by rwa [hlam_norm]) s (Ioo_subset_Icc_self hs)
      rw [hlam_norm, neg_neg] at hterm1
      rw [hlam_norm] at hterm2
      rw [norm_mul, norm_mul (q s)]
      calc ‖(((1 - s) ^ α : ℝ) : ℂ) * Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
              ((R : ℂ) * (((1 - s) ^ (2 * α) : ℝ) : ℂ))‖ *
            (‖q s‖ * ‖volterraSol α (-(R : ℂ)) 0 1 q s‖)
          ≤ ((C₁ / Real.sqrt R) * Real.exp ((1 - s) * R ^ (1 / (2 * α)))) *
              (Q * ((C_y / Real.sqrt R) * Real.exp (s * R ^ (1 / (2 * α))))) :=
            mul_le_mul hterm1 (mul_le_mul (hq_bdd s hs) hterm2 (norm_nonneg _) hQ)
              (by positivity) (by positivity)
        _ = B := by
            dsimp only [B]
            have hexp_mul : Real.exp ((1 - s) * R ^ (1 / (2 * α))) *
                Real.exp (s * R ^ (1 / (2 * α))) = Real.exp (R ^ (1 / (2 * α))) := by
              rw [← Real.exp_add]; congr 1; ring
            have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR_pos.le
            calc ((C₁ / Real.sqrt R) * Real.exp ((1 - s) * R ^ (1 / (2 * α)))) *
                  (Q * ((C_y / Real.sqrt R) * Real.exp (s * R ^ (1 / (2 * α)))))
                = (C₁ * C_y * Q / (Real.sqrt R * Real.sqrt R)) *
                    (Real.exp ((1 - s) * R ^ (1 / (2 * α))) *
                      Real.exp (s * R ^ (1 / (2 * α)))) := by ring
              _ = (C₁ * C_y * Q / R) * Real.exp (R ^ (1 / (2 * α))) := by rw [hsq, hexp_mul]
    · rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, one_smul]
  rw [characteristicFun_eq_mittagLeffler_add_integral hα_lo hα_hi hQ hq_meas hq_bdd, neg_neg]
  have hrev := norm_sub_norm_le
    (Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (R : ℂ))
    (-(∫ s in Ioo 0 1, (((1 - s) ^ α : ℝ) : ℂ) *
      Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
        ((R : ℂ) * (((1 - s) ^ (2 * α) : ℝ) : ℂ)) *
      (q s * volterraSol α (-(R : ℂ)) 0 1 q s)))
  rw [sub_neg_eq_add, norm_neg] at hrev
  have hexp_ge1 : 1 ≤ Real.exp (R ^ (1 / (2 * α))) := Real.one_le_exp (by positivity)
  have hCexp_le : C_exp / R ≤ (C_exp / R) * Real.exp (R ^ (1 / (2 * α))) :=
    le_mul_of_one_le_right (by positivity) hexp_ge1
  have hsplit : (2 * α)⁻¹ * R ^ (-(1 / (2 * α))) - (C_exp + C₁ * C_y * Q) / R ≥
      (4 * α)⁻¹ * R ^ (-(1 / (2 * α))) := by
    have hhalf : (2 * α)⁻¹ * R ^ (-(1 / (2 * α))) - (4 * α)⁻¹ * R ^ (-(1 / (2 * α))) =
        (4 * α)⁻¹ * R ^ (-(1 / (2 * α))) := by field_simp [h2α.ne']; ring
    linarith
  calc (4 * α)⁻¹ * R ^ (-(1 / (2 * α))) * Real.exp (R ^ (1 / (2 * α)))
      ≤ ((2 * α)⁻¹ * R ^ (-(1 / (2 * α))) - (C_exp + C₁ * C_y * Q) / R) *
          Real.exp (R ^ (1 / (2 * α))) :=
        mul_le_mul_of_nonneg_right hsplit (Real.exp_pos _).le
    _ = (2 * α)⁻¹ * R ^ (-(1 / (2 * α))) * Real.exp (R ^ (1 / (2 * α))) -
          (C_exp / R) * Real.exp (R ^ (1 / (2 * α))) -
          (C₁ * C_y * Q / R) * Real.exp (R ^ (1 / (2 * α))) := by ring
    _ ≤ ‖Complex.mittagLeffler ((2 * α : ℝ) : ℂ) 2 (R : ℂ)‖ -
          ‖∫ s in Ioo 0 1, (((1 - s) ^ α : ℝ) : ℂ) *
            Complex.mittagLeffler ((2 * α : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
              ((R : ℂ) * (((1 - s) ^ (2 * α) : ℝ) : ℂ)) *
            (q s * volterraSol α (-(R : ℂ)) 0 1 q s)‖ := by linarith
    _ ≤ _ := hrev

/-- Exact fractional growth order of `characteristicFun α q` (`Lemma 7.6` foundation): for
$1/2 < \alpha < 1$ and $q \in L^\infty(0, 1)$,
$$\rho(\Delta) = \frac{1}{2\alpha} \in \left(\frac{1}{2}, 1\right).$$ -/
theorem exactGrowthOrder_characteristicFun {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    Complex.exactGrowthOrder (characteristicFun α q) = ((1 / (2 * α) : ℝ) : EReal) := by
  have h2α : 0 < 2 * α := by linarith
  have hρ : 0 < 1 / (2 * α) := by positivity
  have hdiff := differentiable_characteristicFun hα_lo hα_hi hQ hq_meas hq_bdd
  refine le_antisymm (orderLE_characteristicFun hα_lo hα_hi hQ hq_meas hq_bdd).2 ?_
  let d : ℝ := (1 / 2 : ℝ) ^ (2 * α)
  have hd : 0 < d := Real.rpow_pos_of_pos (by norm_num) _
  let r : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hr_tend : Tendsto r atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine Complex.le_exactGrowthOrder_of_maxModulus_ge_seq hρ (by positivity : (0 : ℝ) < (4 * α)⁻¹)
    hd hr_tend ?_
  have hev_lb := hr_tend.eventually (eventually_norm_characteristicFun_neg_real_ge hα_lo hα_hi hQ
    hq_meas hq_bdd)
  have hev_dom : ∀ᶠ R : ℝ in atTop,
      1 ≤ R ^ (-(1 / (2 * α))) * Real.exp ((1 / 2) * R ^ (1 / (2 * α))) := by
    have hlog_o : Tendsto (fun R : ℝ ↦ Real.log R / R ^ (1 / (2 * α))) atTop (𝓝 0) :=
      isLittleO_log_rpow_atTop hρ |>.tendsto_div_nhds_zero
    have hlog_m : Tendsto (fun R : ℝ ↦ (1 / (2 * α)) * (Real.log R / R ^ (1 / (2 * α))))
        atTop (𝓝 0) := by simpa using hlog_o.const_mul (1 / (2 * α))
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlog_m.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with R hR hlt
    have hrp : 0 < R ^ (1 / (2 * α)) := Real.rpow_pos_of_pos hR _
    have h1 : (1 / (2 * α)) * Real.log R ≤ (1 / 2) * R ^ (1 / (2 * α)) := by
      have hmul := mul_le_mul_of_nonneg_right hlt.le hrp.le
      rw [mul_assoc, div_mul_cancel₀ _ hrp.ne'] at hmul
      exact hmul
    rw [Real.rpow_def_of_pos hR, ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  filter_upwards [hev_lb, hr_tend.eventually hev_dom,
    hr_tend.eventually (eventually_gt_atTop (0 : ℝ))] with k hk_lb hk_dom hk_pos
  have hd_pow : (d * r k) ^ (1 / (2 * α)) = (1 / 2) * (r k) ^ (1 / (2 * α)) := by
    dsimp only [d]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos (by norm_num) _).le hk_pos.le,
      ← Real.rpow_mul (by norm_num), mul_one_div_cancel h2α.ne', Real.rpow_one]
  have hmax : ‖characteristicFun α q (-(r k : ℂ))‖ ≤
      Complex.maxModulus (characteristicFun α q) (r k) := by
    have hnorm_eq : ‖(-(r k : ℂ))‖ = r k := by simp [Real.norm_of_nonneg hk_pos.le]
    simpa [hnorm_eq] using Complex.norm_le_maxModulus_self hdiff.continuous (-(r k : ℂ))
  have hsplit : Real.exp ((r k) ^ (1 / (2 * α))) =
      Real.exp ((1 / 2) * (r k) ^ (1 / (2 * α))) * Real.exp ((1 / 2) * (r k) ^ (1 / (2 * α))) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (4 * α)⁻¹ * Real.exp ((d * r k) ^ (1 / (2 * α)))
      = (4 * α)⁻¹ * (1 * Real.exp ((1 / 2) * (r k) ^ (1 / (2 * α)))) := by rw [hd_pow, one_mul]
    _ ≤ (4 * α)⁻¹ * (((r k) ^ (-(1 / (2 * α))) * Real.exp ((1 / 2) * (r k) ^ (1 / (2 * α)))) *
          Real.exp ((1 / 2) * (r k) ^ (1 / (2 * α)))) := by gcongr
    _ = (4 * α)⁻¹ * (r k) ^ (-(1 / (2 * α))) * Real.exp ((r k) ^ (1 / (2 * α))) := by
        rw [hsplit]; ring
    _ ≤ ‖characteristicFun α q (-(r k : ℂ))‖ := hk_lb
    _ ≤ Complex.maxModulus (characteristicFun α q) (r k) := hmax

/-- `characteristicFun α q` is not identically zero on $\mathbb{C}$. -/
theorem characteristicFun_ne_zero {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    characteristicFun α q ≠ 0 := by
  intro h0
  have hord := exactGrowthOrder_characteristicFun hα_lo hα_hi hQ hq_meas hq_bdd
  have hzero : Complex.exactGrowthOrder (characteristicFun α q) = 0 := by
    rw [h0]; exact Complex.exactGrowthOrder_const 0
  rw [hzero, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hord
  have hpos : (0 : ℝ) < 1 / (2 * α) := by positivity
  linarith

/-- `Lemma 7.6` (existence of infinitely many zeros of `characteristicFun α q` via Hadamard
factorization): for $1/2 < \alpha < 1$ and $q \in L^\infty(0, 1)$, the spectral characteristic
function $\Delta(\lambda)$ has infinitely many complex zeros. -/
theorem infinite_characteristicFun_zeros {α Q : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hQ : 0 ≤ Q)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)))
    (hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ Q) :
    {lam : ℂ | characteristicFun α q lam = 0}.Infinite := by
  have h2α : 0 < 2 * α := by linarith
  have hρ_lt : 1 / (2 * α) < 1 := by rw [div_lt_one h2α]; linarith
  have hfloor : ⌊1 / (2 * α)⌋₊ = 0 := Nat.floor_eq_zero.mpr hρ_lt
  have hdiff := differentiable_characteristicFun hα_lo hα_hi hQ hq_meas hq_bdd
  have hne := characteristicFun_ne_zero hα_lo hα_hi hQ hq_meas hq_bdd
  have hord := (orderLE_characteristicFun hα_lo hα_hi hQ hq_meas hq_bdd).1
  obtain ⟨P, hP_deg, hHadamard⟩ :=
    Complex.exists_hadamard_factorization_of_orderLE (by positivity) hdiff hne hord
  rw [hfloor] at hP_deg hHadamard
  have hP_const : P = Polynomial.C (P.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP_deg)
  intro hfin
  set D : ℂ → ℕ := Complex.nonzeroZeroDivisor (characteristicFun α q)
  have hsupp_sub : Function.support D ⊆ {lam : ℂ | characteristicFun α q lam = 0} := fun w hw ↦
    ((Complex.mem_support_nonzeroZeroDivisor_iff hdiff hne).mp hw).2
  have hsupp_fin : (Function.support D).Finite := hfin.subset hsupp_sub
  have : Fintype (Function.support D) := hsupp_fin.fintype
  let Qpoly : Polynomial ℂ :=
    ∏ ρ : Function.support D, (1 - Polynomial.C (ρ : ℂ)⁻¹ * Polynomial.X) ^ D ρ
  let Rpoly : Polynomial ℂ :=
    Polynomial.X ^ analyticOrderNatAt (characteristicFun α q) 0 *
      Polynomial.C (Complex.exp (P.coeff 0)) * Qpoly
  have hfun_eq : characteristicFun α q = Rpoly.eval := by
    ext z
    rw [hHadamard z, hP_const, Polynomial.eval_C, Complex.canonicalProduct_def,
      Complex.divisorCanonicalProduct_def]
    have htprod : (∏' ρ : Function.support D,
          Complex.weierstrassFactorWeierstrassFactor 0 (z / (ρ : ℂ)) ^ D ρ) =
        ∏ ρ : Function.support D, (1 - z / (ρ : ℂ)) ^ D ρ := by
      rw [tprod_eq_prod (s := Finset.univ) fun ρ hρ ↦ False.elim (hρ (Finset.mem_univ ρ))]
      refine Finset.prod_congr rfl fun ρ _ ↦ ?_
      rw [Complex.weierstrassFactor_zero_left_weierstrass_factor]
    rw [htprod]
    have hQeval : Qpoly.eval z = ∏ ρ : Function.support D, (1 - z / (ρ : ℂ)) ^ D ρ := by
      dsimp only [Qpoly]
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun ρ _ ↦ ?_
      simp [div_eq_inv_mul]
    simp only [Rpoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, hQeval]
  have hexact := exactGrowthOrder_characteristicFun hα_lo hα_hi hQ hq_meas hq_bdd
  rw [hfun_eq, Complex.exactGrowthOrder_polynomial Rpoly, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
    at hexact
  have hpos : (0 : ℝ) < 1 / (2 * α) := by positivity
  linarith

/-- `Lemma 7.6` (HEADLINE — existence of infinitely many complex eigenvalues of the fractional
Sturm-Liouville boundary value problem): for $1/2 < \alpha < 1$ and every $q \in AC[0, 1]$, the
fractional Sturm-Liouville problem (Equations (1.1)–(1.2)) admits infinitely many complex
eigenvalues. -/
theorem infinite_isFractionalSLEigenvalue {α : ℝ} {q : ℝ → ℂ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hq_ac : AbsolutelyContinuousOnInterval q 0 1) :
    {lam : ℂ | IsFractionalSLEigenvalue α q lam}.Infinite := by
  have hqc : ContinuousOn q (Icc 0 1) := by simpa [uIcc_of_le zero_le_one] using hq_ac.continuousOn
  obtain ⟨Q₀, hQ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hqc
  have hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo 0 1)) :=
    (hqc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hq_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, ‖q s‖ ≤ max Q₀ 0 := fun s hs ↦
    (hQ₀ s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)
  have hset : {lam : ℂ | IsFractionalSLEigenvalue α q lam} =
      {lam : ℂ | characteristicFun α q lam = 0} := by
    ext lam
    simpa [characteristicFun_def] using
      isFractionalSLEigenvalue_iff_leftRLIntegral_one_eq_zero (lam := lam) hα_lo hα_hi hq_ac
  rw [hset]
  exact infinite_characteristicFun_zeros hα_lo hα_hi (le_max_right _ _) hq_meas hq_bdd

end Papers.arxiv_1712_09894
