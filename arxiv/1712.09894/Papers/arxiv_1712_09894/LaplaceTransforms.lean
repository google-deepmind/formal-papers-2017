module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Dehghan, Angelo B. Mingarelli,
   "Fractional Sturm-Liouville eigenvalue problems, II", arXiv:1712.09894 (v1),
   https://arxiv.org/abs/1712.09894, DOI: https://doi.org/10.3390/fractalfract6090487. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import Papers.arxiv_1712_09894.Preliminaries

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unilateral Laplace Transforms, Convolution, and Fractional Transform Rules

Formalizes Subsection 2.2 (`Laplace transform`) of Dehghan and Mingarelli,
*Fractional Sturm-Liouville eigenvalue problems, II* (`arXiv:1712.09894v1`):

- unilateral Laplace transform (`LaplaceTransform.laplaceTransform`,
  `LaplaceTransform.realLaplaceTransform`), Bromwich inverse transform
  (`LaplaceTransform.bromwichHalfPlane`, `LaplaceTransform.bromwichHalfPlaneReal`), and unilateral
  convolution `unilateralConv` (`Definitions 2.4-2.6`);
- Laplace transform of power functions (`Property 2.3`, `\label{tq}`);
- inverse Laplace transform of fractional powers on the classical strip $-1 < q < 0$, together with
  a disproof at $q = 1$ (`Property 2.4`, `\label{ils}`);
- Laplace transform of derivatives (`Property 2.5`, `\label{lapder}`), unilateral convolutions
  (`Property 2.6`, `\label{con}`), and Mittag-Leffler kernels (`Property 2.7`, `\label{glap}`);
- Laplace transforms of the left Riemann-Liouville fractional integral (`Property 2.8`,
  `\label{sal}`), left Caputo fractional derivative (`Property 2.9`, `\label{lc}`), and left
  Riemann-Liouville fractional derivative (`Property 2.10`, `\label{lrl}`).

## Main declarations

- `Papers.«arxiv-1712.09894».unilateralConv`, `Papers.«arxiv-1712.09894».unilateralConv_def`,
  `Papers.«arxiv-1712.09894».unilateralConv_comm`,
  `Papers.«arxiv-1712.09894».leftRLIntegral_eq_unilateralConv`
- `Papers.«arxiv-1712.09894».realLaplaceTransform_rpow`
- `Papers.«arxiv-1712.09894».realLaplaceTransform_inv_rpow`,
  `Papers.«arxiv-1712.09894».not_exists_realLaplaceTransform_eq_id`
- `Papers.«arxiv-1712.09894».realLaplaceTransform_deriv_of_tendsto`,
  `Papers.«arxiv-1712.09894».realLaplaceTransform_deriv`,
  `Papers.«arxiv-1712.09894».realLaplaceTransform_unilateralConv`,
  `Papers.«arxiv-1712.09894».realLaplaceTransform_rpow_mul_mittagLeffler_neg`
- `Papers.«arxiv-1712.09894».realLaplaceTransform_leftRLIntegral`,
  `Papers.«arxiv-1712.09894».realLaplaceTransform_caputoDeriv`,
  `Papers.«arxiv-1712.09894».realLaplaceTransform_riemannLiouvilleDeriv`

## Source correspondence

- `main.tex` (`arXiv:1712.09894v1`):
  - Definition 2.4: `LaplaceTransform.laplaceTransform`, `LaplaceTransform.realLaplaceTransform`
  - Definition 2.5: `LaplaceTransform.bromwichHalfPlane`, `LaplaceTransform.bromwichHalfPlaneReal`
  - Definition 2.6: `unilateralConv`, `unilateralConv_def`
  - Property 2.3 (`\label{tq}`): `realLaplaceTransform_rpow`
  - Property 2.4 (`\label{ils}`): `realLaplaceTransform_inv_rpow`,
    `not_exists_realLaplaceTransform_eq_id`
  - Property 2.5 (`\label{lapder}`): `realLaplaceTransform_deriv_of_tendsto`,
    `realLaplaceTransform_deriv`
  - Property 2.6 (`\label{con}`): `realLaplaceTransform_unilateralConv`
  - Property 2.7 (`\label{glap}`): `realLaplaceTransform_rpow_mul_mittagLeffler_neg`
  - Property 2.8 (`\label{sal}`): `leftRLIntegral_eq_unilateralConv`,
    `realLaplaceTransform_leftRLIntegral`
  - Property 2.9 (`\label{lc}`): `realLaplaceTransform_caputoDeriv`
  - Property 2.10 (`\label{lrl}`): `realLaplaceTransform_riemannLiouvilleDeriv`

## Formalization notes

- Property 2.4 (`\label{ils}`): stated in the source for $\mathrm{Re}(q) > -1$, which fails for
  $\mathrm{Re}(q) \ge 0$ (e.g. $q = 1$, where $\Gamma(-1)^{-1} = 0$ and no locally integrable
  function has Laplace transform $s$). Formalized on the classical strip $-1 < q < 0$ alongside
  a counterexample at $q = 1$ (see `README.md#formalization-notes`).
-/

@[expose] public section

open Filter LaplaceTransform MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_1712_09894

/-! ### Unilateral Convolution (Definition 2.6) -/

/-- Unilateral convolution $(f \ast g)(t) = \int_0^t f(s) g(t - s)\,ds$ on $[0, \infty)$
(`Definition 2.6`). -/
noncomputable def unilateralConv (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioo 0 t, f s * g (t - s)

/-- Definitional unfolding of `unilateralConv`. -/
lemma unilateralConv_def (f g : ℝ → ℝ) (t : ℝ) :
    unilateralConv f g t = ∫ s in Ioo 0 t, f s * g (t - s) := rfl

/-- For $t \le 0$, `unilateralConv f g t = 0`. -/
@[grind =] theorem unilateralConv_of_le (f g : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    unilateralConv f g t = 0 := by
  rw [unilateralConv_def, Ioo_eq_empty_of_le ht, setIntegral_empty]

/-- At $t = 0$, `unilateralConv f g 0 = 0`. -/
@[simp, grind =] theorem unilateralConv_zero (f g : ℝ → ℝ) :
    unilateralConv f g 0 = 0 :=
  unilateralConv_of_le f g le_rfl

/-- `unilateralConv` vanishes when the left factor is zero. -/
@[simp, grind =] theorem unilateralConv_zero_left (g : ℝ → ℝ) (t : ℝ) :
    unilateralConv 0 g t = 0 := by
  simp [unilateralConv_def]

/-- `unilateralConv` vanishes when the right factor is zero. -/
@[simp, grind =] theorem unilateralConv_zero_right (f : ℝ → ℝ) (t : ℝ) :
    unilateralConv f 0 t = 0 := by
  simp [unilateralConv_def]

/-- Commutativity of unilateral convolution: $(f \ast g)(t) = (g \ast f)(t)$ for all
$t \in \mathbb{R}$. -/
theorem unilateralConv_comm (f g : ℝ → ℝ) (t : ℝ) :
    unilateralConv f g t = unilateralConv g f t := by
  rcases le_or_gt t 0 with hle | hlt
  · rw [unilateralConv_of_le f g hle, unilateralConv_of_le g f hle]
  · rw [unilateralConv_def, unilateralConv_def, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le,
      ← intervalIntegral.integral_of_le hlt.le]
    have hsub := intervalIntegral.integral_comp_sub_left
      (a := 0) (b := t) (fun s ↦ f s * g (t - s)) t
    simp only [sub_self, sub_zero] at hsub
    rw [← hsub]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [sub_sub_cancel, mul_comm]

/-- Representation of the left Riemann-Liouville fractional integral as a unilateral
convolution: for $\alpha > 0$ and $t \in \mathbb{R}$,
$\mathcal{I}_{0^+}^\alpha f(t) = \frac{1}{\Gamma(\alpha)} (f \ast (s \mapsto s^{\alpha - 1}))(t)$.
-/
theorem leftRLIntegral_eq_unilateralConv (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    leftRLIntegral α 0 f t =
      (Real.Gamma α)⁻¹ * unilateralConv f (fun u ↦ u ^ (α - 1)) t := by
  rw [leftRLIntegral_def, riemannLiouvilleIntegral_def, unilateralConv_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [smul_eq_mul]; ring

/-! ### Power Transforms and Inverse Power Transform (Properties 2.3–2.4) -/

/-- `Property 2.3` (`\label{tq}`): for $q > -1$ and $s > 0$,
$\mathfrak{L}_{\mathbb{R}}\{t^q\}(s) = \frac{\Gamma(q + 1)}{s^{q + 1}}$. -/
theorem realLaplaceTransform_rpow {q s : ℝ} (hq : -1 < q) (hs : 0 < s) :
    realLaplaceTransform (fun t ↦ t ^ q) s = Real.Gamma (q + 1) / s ^ (q + 1) := by
  rw [realLaplaceTransform_def]
  have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ q) =
      ∫ t in Ioi (0 : ℝ), t ^ ((q + 1) - 1) * Real.exp (-(s * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [add_sub_cancel_right, neg_mul, mul_comm]
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < q + 1) hs,
    one_div, Real.inv_rpow hs.le, mul_comm, ← div_eq_mul_inv]

/-- Repaired `Property 2.4` (`\label{ils}`): on the half-line $q < 0$ (which covers the classical
strip $-1 < q < 0$), for every $s > 0$,
$$\mathfrak{L}_{\mathbb{R}}\left\{t \mapsto \frac{1}{t^{q + 1} \Gamma(-q)}\right\}(s) = s^q.$$ -/
theorem realLaplaceTransform_inv_rpow {q s : ℝ} (hq_hi : q < 0) (hs : 0 < s) :
    realLaplaceTransform (fun t ↦ (t ^ (q + 1) * Real.Gamma (-q))⁻¹) s = s ^ q := by
  have hG : Real.Gamma (-q) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hcongr : realLaplaceTransform (fun t ↦ (t ^ (q + 1) * Real.Gamma (-q))⁻¹) s =
      (Real.Gamma (-q))⁻¹ * realLaplaceTransform (fun t ↦ t ^ (-q - 1)) s := by
    rw [realLaplaceTransform_def, realLaplaceTransform_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [mul_inv, Real.rpow_sub ht0, Real.rpow_neg ht0.le, Real.rpow_one, div_eq_mul_inv,
      Real.rpow_add ht0, Real.rpow_one, mul_inv]
    ring
  rw [hcongr, realLaplaceTransform_rpow (by linarith : -1 < -q - 1) hs,
    show -q - 1 + 1 = -q by ring, Real.rpow_neg hs.le, div_inv_eq_mul]
  field_simp [hG]

/-- Counterexample to `Property 2.4` (`\label{ils}`) at $q = 1 \ge 0$: the formal kernel
$t \mapsto (t^2 \Gamma(-1))^{-1}$ vanishes identically because `Real.Gamma (-1) = 0`, so its
Laplace transform is $0 \neq s$ for $s > 0$. -/
theorem realLaplaceTransform_inv_rpow_one_ne_self {s : ℝ} (hs : 0 < s) :
    realLaplaceTransform (fun t ↦ (t ^ ((1 : ℝ) + 1) * Real.Gamma (-(1 : ℝ)))⁻¹) s = 0 ∧
      realLaplaceTransform (fun t ↦ (t ^ ((1 : ℝ) + 1) * Real.Gamma (-(1 : ℝ)))⁻¹) s ≠ s := by
  have hG : Real.Gamma (-(1 : ℝ)) = 0 := by
    simpa using Real.Gamma_neg_nat_eq_zero 1
  have hzero :
      realLaplaceTransform (fun t ↦ (t ^ ((1 : ℝ) + 1) * Real.Gamma (-(1 : ℝ)))⁻¹) s = 0 := by
    simp [realLaplaceTransform_def, hG]
  exact ⟨hzero, by rw [hzero]; exact hs.ne⟩

/-- No function $f : \mathbb{R} \to \mathbb{R}$ locally integrable against $e^{-s t}$ on
$(0, \infty)$ can satisfy $\mathfrak{L}_{\mathbb{R}}\{f\}(s) = s$ for all $s > 0$. -/
theorem not_exists_realLaplaceTransform_eq_id :
    ¬ ∃ f : ℝ → ℝ, (∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0)) ∧
      ∀ s > 0, realLaplaceTransform f s = s := by
  rintro ⟨f, hint, hlap⟩
  let M : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * |f t|
  have hint1 : IntegrableOn (fun t ↦ Real.exp (-1 * t) * |f t|) (Ioi 0) := by
    have hnorm : IntegrableOn (fun t ↦ ‖Real.exp (-1 * t) * f t‖) (Ioi 0) :=
      (hint 1 zero_lt_one).norm
    refine hnorm.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hle : ∀ s ≥ 1, realLaplaceTransform f s ≤ M := by
    intro s hs1
    rw [realLaplaceTransform_def]
    calc ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t
        ≤ ‖∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t‖ := Real.le_norm_self _
      _ ≤ ∫ t in Ioi (0 : ℝ), ‖Real.exp (-s * t) * f t‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * |f t| := by
          refine setIntegral_mono_on (hint s (by linarith)).norm hint1 measurableSet_Ioi
            fun t ht ↦ ?_
          have ht0 : 0 < t := mem_Ioi.mp ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          gcongr
  have hbad := hle (max 1 (M + 1)) (le_max_left _ _)
  rw [hlap _ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hbad
  linarith [le_max_right (1 : ℝ) (M + 1)]

/-! ### Derivative, Convolution, and Mittag-Leffler Transform Rules (Properties 2.5–2.7) -/

/-- General integration-by-parts formula on $(0, \infty)$ for the unilateral Laplace transform:
if $f$ is differentiable on $(0, \infty)$ with continuous derivative $f'$, $f(t) \to y_0$ as
$t \to 0^+$, and $e^{-s t} f(t) \to 0$ as $t \to +\infty$ with $e^{-s t} f(t)$ and
$e^{-s t} f'(t)$ integrable on $(0, \infty)$, then
$\mathfrak{L}_{\mathbb{R}}\{f'\}(s) = s \mathfrak{L}_{\mathbb{R}}\{f\}(s) - y_0$. -/
theorem realLaplaceTransform_deriv_of_tendsto {f f' : ℝ → ℝ} {s y₀ : ℝ}
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf'_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * f' t) (Ioi 0))
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0))
    (htend_zero : Tendsto f (𝓝[>] 0) (𝓝 y₀))
    (htend_top : Tendsto (fun t ↦ Real.exp (-s * t) * f t) atTop (𝓝 0)) :
    realLaplaceTransform f' s = s * realLaplaceTransform f s - y₀ := by
  let F : ℝ → ℝ := fun t ↦ if t = 0 then y₀ else Real.exp (-s * t) * f t
  let F' : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * f' t - s * (Real.exp (-s * t) * f t)
  have hF_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t ht
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) (Real.exp (-s * t) * (-s)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (-s)).exp
    have hmul : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u) * f u) (F' t) t := by
      refine (he.mul (hderiv t ht)).congr_deriv ?_
      dsimp only [F']; ring
    have hev : (fun u : ℝ ↦ Real.exp (-s * u) * f u) =ᶠ[𝓝 t] F := by
      filter_upwards [Ioi_mem_nhds (mem_Ioi.mp ht)] with u hu
      dsimp only [F]
      exact (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (mem_Ioi.mp hu).ne').symm
    exact hmul.congr_of_eventuallyEq hev.symm
  have hF_int : IntegrableOn F' (Ioi 0) := hf'_int.sub (hf_int.const_mul s)
  have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 y₀) := by
    have he0 : Tendsto (fun t : ℝ ↦ Real.exp (-s * t)) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun t : ℝ ↦ Real.exp (-s * t)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hmul0 : Tendsto (fun t : ℝ ↦ Real.exp (-s * t) * f t) (𝓝[>] 0) (𝓝 y₀) := by
      simpa using he0.mul htend_zero
    refine hmul0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [F]
    exact (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (mem_Ioi.mp ht).ne').symm
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 := by
    have hIci : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
      ext x; simp [le_iff_eq_or_lt]
    rw [ContinuousWithinAt, hIci, nhdsWithin_insert, tendsto_sup]
    exact ⟨tendsto_pure_nhds F 0, by simpa [F] using hF_zero⟩
  have hF_top : Tendsto F atTop (𝓝 0) := by
    refine htend_top.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [F]
    exact (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ht.ne').symm
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hF_int hF_top
  simp only [F, ↓reduceIte, zero_sub] at hftc
  rw [integral_sub hf'_int (hf_int.const_mul s), integral_const_mul] at hftc
  rw [realLaplaceTransform_def, realLaplaceTransform_def]
  linarith

/-- `Property 2.5` (`\label{lapder}`): if $f : \mathbb{R} \to \mathbb{R}$ is differentiable on
$[0, \infty)$ with continuous derivative $f'$ and exponential bounds $|f(t)| \le C e^{\sigma_0 t}$,
$|f'(t)| \le C e^{\sigma_0 t}$ for $t \ge 0$, then for every $s > \sigma_0$,
$$\mathfrak{L}_{\mathbb{R}}\{f'\}(s) = s\,\mathfrak{L}_{\mathbb{R}}\{f\}(s) - f(0).$$ -/
theorem realLaplaceTransform_deriv {f f' : ℝ → ℝ} {C σ₀ s : ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Ici 0))
    (hf_bound : ∀ t ≥ 0, |f t| ≤ C * Real.exp (σ₀ * t))
    (hf'_bound : ∀ t ≥ 0, |f' t| ≤ C * Real.exp (σ₀ * t))
    (hs : σ₀ < s) :
    realLaplaceTransform f' s = s * realLaplaceTransform f s - f 0 := by
  have hC : 0 ≤ C := by
    have h0 := hf_bound 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hdom_int : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(s - σ₀) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(s - σ₀)) (by linarith) 0).const_mul C
  have hf_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) := by
    have hf_cont : ContinuousOn f (Ici 0) := fun t ht ↦
      (hderiv t ht).continuousAt.continuousWithinAt
    refine hdom_int.mono'
      (((Continuous.continuousOn (by fun_prop)).mul
        (hf_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-s * t) * |f t|
        ≤ Real.exp (-s * t) * (C * Real.exp (σ₀ * t)) :=
          mul_le_mul_of_nonneg_left (hf_bound t (mem_Ioi.mp ht).le) (Real.exp_pos _).le
      _ = C * Real.exp (-(s - σ₀) * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hf'_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * f' t) (Ioi 0) := by
    refine hdom_int.mono'
      (((Continuous.continuousOn (by fun_prop)).mul
        (hf'_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-s * t) * |f' t|
        ≤ Real.exp (-s * t) * (C * Real.exp (σ₀ * t)) :=
          mul_le_mul_of_nonneg_left (hf'_bound t (mem_Ioi.mp ht).le) (Real.exp_pos _).le
      _ = C * Real.exp (-(s - σ₀) * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have htend_zero : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hderiv 0 le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend_top : Tendsto (fun t ↦ Real.exp (-s * t) * f t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-(s - σ₀) * t)) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -(s - σ₀) < 0))).const_mul C
      simpa using h1
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-s * t) * |f t|
        ≤ Real.exp (-s * t) * (C * Real.exp (σ₀ * t)) :=
          mul_le_mul_of_nonneg_left (hf_bound t ht) (Real.exp_pos _).le
      _ = C * Real.exp (-(s - σ₀) * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  exact realLaplaceTransform_deriv_of_tendsto (fun t ht ↦ hderiv t (mem_Ioi.mp ht).le)
    hf'_int hf_int htend_zero htend_top

/-- Joint integrability and Laplace convolution theorem (`Property 2.6`, `\label{con}`):
if $t \mapsto e^{-s t} f(t)$ and $t \mapsto e^{-s t} g(t)$ are integrable on $(0, \infty)$, then
$t \mapsto e^{-s t} (f \ast g)(t)$ is integrable on $(0, \infty)$ and
$$\mathfrak{L}_{\mathbb{R}}\{f \ast g\}(s) =
\mathfrak{L}_{\mathbb{R}}\{f\}(s)\,\mathfrak{L}_{\mathbb{R}}\{g\}(s).$$ -/
theorem integrableOn_and_realLaplaceTransform_unilateralConv {f g : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-s * t) * g t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * unilateralConv f g t) (Ioi 0) ∧
      realLaplaceTransform (unilateralConv f g) s =
        realLaplaceTransform f s * realLaplaceTransform g s := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ × ℝ → ℝ := fun p ↦ (Real.exp (-s * p.1) * f p.1) * (Real.exp (-s * p.2) * g p.2)
  have hF_int : Integrable F (μ.prod μ) := hf.mul_prod hg
  have hprod : (∫ p : ℝ × ℝ, F p ∂(μ.prod μ)) =
      realLaplaceTransform f s * realLaplaceTransform g s := by
    have hpm := integral_prod_mul (μ := μ) (ν := μ)
      (fun t ↦ Real.exp (-s * t) * f t) (fun t ↦ Real.exp (-s * t) * g t)
    simpa only [F, realLaplaceTransform_def] using hpm
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_snd).measurableSet.inter
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  let U : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  let φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.1 + p.2, p.1)
      invFun := fun q ↦ (q.2, q.1 - q.2)
      left_inv := fun ⟨u, v⟩ ↦ by simp
      right_inv := fun ⟨x, y⟩ ↦ by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hφ_apply : ∀ p : ℝ × ℝ, φ p = (p.1 + p.2, p.1) := fun _ ↦ rfl
  have hemb : MeasurableEmbedding φ := φ.measurableEmbedding
  have hdet : MeasurePreserving φ (volume.prod volume) (volume.prod volume) := by
    refine ⟨hemb.measurable, ?_⟩
    ext A hA
    rw [Measure.map_apply hemb.measurable hA, ← lintegral_indicator_one (hemb.measurable hA),
      ← lintegral_indicator_one hA,
      lintegral_prod _ (measurable_one.indicator (hemb.measurable hA)).aemeasurable,
      lintegral_prod_symm _ (measurable_one.indicator hA).aemeasurable]
    refine lintegral_congr fun u ↦ ?_
    have hshift := lintegral_add_left_eq_self (μ := volume)
      (fun t : ℝ ↦ A.indicator (1 : ℝ × ℝ → ENNReal) (t, u)) u
    have hfun : (fun v : ℝ ↦ (⇑φ ⁻¹' A).indicator (1 : ℝ × ℝ → ENNReal) (u, v)) =
        fun v : ℝ ↦ A.indicator (1 : ℝ × ℝ → ENNReal) (u + v, u) := by
      ext v
      by_cases hv : (u + v, u) ∈ A
      · have hv' : (u, v) ∈ ⇑φ ⁻¹' A := hv
        rw [indicator_of_mem hv', indicator_of_mem hv]; rfl
      · have hv' : (u, v) ∉ ⇑φ ⁻¹' A := hv
        rw [indicator_of_notMem hv', indicator_of_notMem hv]
    rw [hfun, hshift]
  have hpre : φ ⁻¹' S = U := by
    ext ⟨u, v⟩
    simp only [mem_preimage, hφ_apply, S, U, mem_ofPred_eq, mem_prod, mem_Ioi]
    exact ⟨fun ⟨hu, huv⟩ ↦ ⟨hu, by linarith⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, by linarith⟩⟩
  have hshear_mp : MeasurePreserving φ
      ((volume.prod volume).restrict U) ((volume.prod volume).restrict S) := by
    refine ⟨hemb.measurable, ?_⟩
    ext A hA
    have hpreA : (φ ⁻¹' A) ∩ U = φ ⁻¹' (A ∩ S) := by
      rw [preimage_inter, hpre]
    rw [Measure.map_apply hemb.measurable hA, Measure.restrict_apply (hemb.measurable hA),
      Measure.restrict_apply hA, hpreA, hdet.measure_preimage (hA.inter hS).nullMeasurableSet]
  let G : ℝ × ℝ → ℝ := S.indicator fun p ↦ Real.exp (-s * p.1) * (f p.2 * g (p.1 - p.2))
  have hcomp_eq : ((fun p : ℝ × ℝ ↦ Real.exp (-s * p.1) * (f p.2 * g (p.1 - p.2))) ∘ φ) = F := by
    ext ⟨u, v⟩
    simp only [Function.comp_apply, hφ_apply, F]
    rw [add_sub_cancel_left, mul_add, Real.exp_add]
    ring
  have hcomp_int : Integrable
      ((fun p : ℝ × ℝ ↦ Real.exp (-s * p.1) * (f p.2 * g (p.1 - p.2))) ∘ φ)
      ((volume.prod volume).restrict U) := by
    rw [hcomp_eq, ← Measure.prod_restrict]
    exact hF_int
  have hG_int : Integrable G (volume.prod volume) := by
    rw [integrable_indicator_iff hS]
    exact (hshear_mp.integrable_comp_emb hemb).mp hcomp_int
  have hint_comp_eq := hshear_mp.integral_comp hemb
    (fun p : ℝ × ℝ ↦ Real.exp (-s * p.1) * (f p.2 * g (p.1 - p.2)))
  have hG_eq_F : (∫ p : ℝ × ℝ, G p ∂(volume.prod volume)) = ∫ p : ℝ × ℝ, F p ∂(μ.prod μ) := by
    rw [integral_indicator hS, ← hint_comp_eq, ← Measure.prod_restrict]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ congr_fun hcomp_eq p)
  have hslice_eq : ∀ t : ℝ, (fun u : ℝ ↦ G (t, u)) =
      (Ioo 0 t).indicator fun u ↦ Real.exp (-s * t) * (f u * g (t - u)) := by
    intro t
    ext u
    by_cases hu : u ∈ Ioo 0 t
    · have huS : (t, u) ∈ S := ⟨hu.1, hu.2⟩
      dsimp only [G]
      rw [indicator_of_mem huS, indicator_of_mem hu]
    · have huS : (t, u) ∉ S := fun h ↦ hu ⟨h.1, h.2⟩
      dsimp only [G]
      rw [indicator_of_notMem huS, indicator_of_notMem hu]
  have hG_fubini : (∫ p : ℝ × ℝ, G p ∂(volume.prod volume)) =
      realLaplaceTransform (unilateralConv f g) s := by
    rw [integral_prod G hG_int, realLaplaceTransform_def]
    have hsplit : (∫ t : ℝ, ∫ u : ℝ, G (t, u)) =
        (∫ t in Iic (0 : ℝ), ∫ u : ℝ, G (t, u)) + ∫ t in Ioi (0 : ℝ), ∫ u : ℝ, G (t, u) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hG_int.integral_prod_left.integrableOn hG_int.integral_prod_left.integrableOn,
        Iic_union_Ioi, setIntegral_univ]
    have hzero : (∫ t in Iic (0 : ℝ), ∫ u : ℝ, G (t, u)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have ht0 : t ≤ 0 := mem_Iic.mp ht
      have hinner : (fun u : ℝ ↦ G (t, u)) = 0 := by
        ext u
        have huS : (t, u) ∉ S := fun h ↦ by linarith [h.1, h.2]
        dsimp only [G]
        rw [indicator_of_notMem huS, Pi.zero_apply]
      rw [hinner]
      exact integral_zero ℝ ℝ
    rw [hsplit, hzero, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hslice_eq t, integral_indicator measurableSet_Ioo, integral_const_mul, unilateralConv_def]
  have hconv_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * unilateralConv f g t) (Ioi 0) := by
    refine hG_int.integral_prod_left.integrableOn.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [hslice_eq t, integral_indicator measurableSet_Ioo, integral_const_mul, unilateralConv_def]
  exact ⟨hconv_int, by rw [← hG_fubini, hG_eq_F, hprod]⟩

/-- `Property 2.6` (`\label{con}`): unilateral Laplace convolution theorem:
if $t \mapsto e^{-s t} f(t)$ and $t \mapsto e^{-s t} g(t)$ are integrable on $(0, \infty)$, then
$$\mathfrak{L}_{\mathbb{R}}\{f \ast g\}(s) =
\mathfrak{L}_{\mathbb{R}}\{f\}(s)\,\mathfrak{L}_{\mathbb{R}}\{g\}(s).$$ -/
theorem realLaplaceTransform_unilateralConv {f g : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-s * t) * g t) (Ioi 0)) :
    realLaplaceTransform (unilateralConv f g) s =
      realLaplaceTransform f s * realLaplaceTransform g s :=
  (integrableOn_and_realLaplaceTransform_unilateralConv hf hg).2

/-- `Property 2.7` (`\label{glap}`): for $\delta > 0$, $\theta > 0$, $\lambda \in \mathbb{R}$, and
$s > 0$ with $|\lambda| < s^\delta$,
$$\mathfrak{L}_{\mathbb{R}}\{t^{\theta - 1} E_{\delta, \theta}(-\lambda t^\delta)\}(s) =
\frac{s^{\delta - \theta}}{s^\delta + \lambda}.$$ -/
theorem realLaplaceTransform_rpow_mul_mittagLeffler_neg {δ θ lam s : ℝ}
    (hδ : 0 < δ) (hθ : 0 < θ) (hs : 0 < s) (hlam : |lam| < s ^ δ) :
    realLaplaceTransform (fun t ↦ t ^ (θ - 1) * Real.mittagLeffler δ θ (-lam * t ^ δ)) s =
      s ^ (δ - θ) / (s ^ δ + lam) := by
  have h := LaplaceTransform.realLaplaceTransform_rpow_mul_mittagLeffler
    (w := -lam) hδ hθ hs (by simpa using hlam)
  simpa [sub_neg_eq_add] using h

/-! ### Fractional Integral and Derivative Laplace Transforms (Properties 2.8–2.10) -/

/-- `Property 2.8` (`\label{sal}`): for $\alpha > 0$, $s > 0$, and $f : \mathbb{R} \to \mathbb{R}$
such that $t \mapsto e^{-s t} f(t)$ is integrable on $(0, \infty)$,
$$\mathfrak{L}_{\mathbb{R}}\{\mathcal{I}_{0^+}^\alpha f\}(s) =
s^{-\alpha}\,\mathfrak{L}_{\mathbb{R}}\{f\}(s).$$ -/
theorem realLaplaceTransform_leftRLIntegral {α s : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hs : 0 < s)
    (hf : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0)) :
    realLaplaceTransform (leftRLIntegral α 0 f) s =
      s ^ (-α) * realLaplaceTransform f s := by
  have hpow_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * t ^ (α - 1)) (Ioi 0) := by
    by_contra hnot
    have h0 := integral_undef hnot
    have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi hα hs
    have hcongr0 : (∫ t in Ioi (0 : ℝ), t ^ (α - 1) * Real.exp (-(s * t))) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (α - 1) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
    rw [hcongr0, h0] at hval
    have hpos : 0 < (1 / s) ^ α * Real.Gamma α :=
      mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hs) _) (Real.Gamma_pos_of_pos hα)
    linarith
  have hcongr : realLaplaceTransform (leftRLIntegral α 0 f) s =
      (Real.Gamma α)⁻¹ * realLaplaceTransform (unilateralConv f (fun u ↦ u ^ (α - 1))) s := by
    rw [realLaplaceTransform_def, realLaplaceTransform_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [leftRLIntegral_eq_unilateralConv]; ring
  rw [hcongr, realLaplaceTransform_unilateralConv hf hpow_int,
    realLaplaceTransform_rpow (by linarith : -1 < α - 1) hs, sub_add_cancel,
    div_eq_mul_inv, Real.rpow_neg hs.le]
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  field_simp [hG]

/-- `Property 2.9` (`\label{lc}`): for $\alpha < 1$ (covering $0 < \alpha < 1$),
$s > \max(0, \sigma_0)$, and $f$ differentiable on $[0, \infty)$ with continuous derivative $f'$
and exponential growth $\sigma_0$,
$$\mathfrak{L}_{\mathbb{R}}\{{}^c\mathcal{D}_{0^+}^\alpha f\}(s) =
s^\alpha\,\mathfrak{L}_{\mathbb{R}}\{f\}(s) - s^{\alpha - 1} f(0).$$ -/
theorem realLaplaceTransform_caputoDeriv {α C σ₀ s : ℝ} {f : ℝ → ℝ}
    (hα1 : α < 1)
    (hderiv : ∀ t ≥ 0, HasDerivAt f (deriv f t) t)
    (hf'_cont : ContinuousOn (deriv f) (Ici 0))
    (hf_bound : ∀ t ≥ 0, |f t| ≤ C * Real.exp (σ₀ * t))
    (hf'_bound : ∀ t ≥ 0, |deriv f t| ≤ C * Real.exp (σ₀ * t))
    (hs0 : 0 < s) (hs : σ₀ < s) :
    realLaplaceTransform (caputoDeriv α 0 f) s =
      s ^ α * realLaplaceTransform f s - s ^ (α - 1) * f 0 := by
  have hC : 0 ≤ C := by
    have h0 := hf_bound 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hf'_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * deriv f t) (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(s - σ₀) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -(s - σ₀)) (by linarith) 0).const_mul C
    refine hdom.mono'
      (((Continuous.continuousOn (by fun_prop)).mul
        (hf'_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-s * t) * |deriv f t|
        ≤ Real.exp (-s * t) * (C * Real.exp (σ₀ * t)) :=
          mul_le_mul_of_nonneg_left (hf'_bound t (mem_Ioi.mp ht).le) (Real.exp_pos _).le
      _ = C * Real.exp (-(s - σ₀) * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hcap : realLaplaceTransform (caputoDeriv α 0 f) s =
      realLaplaceTransform (leftRLIntegral (1 - α) 0 (deriv f)) s := by
    rw [realLaplaceTransform_def, realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [caputoDeriv_def, leftRLIntegral_def]
  have hs_pow : s ^ (-(1 - α)) * s = s ^ α := by
    calc s ^ (-(1 - α)) * s = s ^ (-(1 - α)) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = s ^ (-(1 - α) + 1) := (Real.rpow_add hs0 _ _).symm
      _ = s ^ α := by congr 1; ring
  rw [hcap, realLaplaceTransform_leftRLIntegral (by linarith : 0 < 1 - α) hs0 hf'_int,
    realLaplaceTransform_deriv hderiv hf'_cont hf_bound hf'_bound hs,
    mul_sub, ← mul_assoc, hs_pow, show -(1 - α) = α - 1 by ring]

/-- `Property 2.10` (`\label{lrl}`): for $\alpha < 1$ (covering $0 < \alpha < 1$), $s > 0$,
and $f : \mathbb{R} \to \mathbb{R}$ whose fractional integral
$I(t) = \mathcal{I}_{0^+}^{1 - \alpha} f(t)$ is differentiable on $(0, \infty)$ with continuous
derivative $I'$, right-hand limit $I_0 = \lim_{t \to 0^+} I(t)$, and exponential decay
$e^{-s t} I(t) \to 0$ as $t \to +\infty$,
$$\mathfrak{L}_{\mathbb{R}}\{\mathcal{D}_{0^+}^\alpha f\}(s) =
s^\alpha\,\mathfrak{L}_{\mathbb{R}}\{f\}(s) - I_0.$$ -/
theorem realLaplaceTransform_riemannLiouvilleDeriv {α s I₀ : ℝ} {f : ℝ → ℝ}
    (hα1 : α < 1) (hs0 : 0 < s)
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0))
    (hI_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (leftRLIntegral (1 - α) 0 f) (riemannLiouvilleDeriv α 0 f t) t)
    (hI'_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * riemannLiouvilleDeriv α 0 f t) (Ioi 0))
    (hI_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * leftRLIntegral (1 - α) 0 f t) (Ioi 0))
    (hI_zero : Tendsto (leftRLIntegral (1 - α) 0 f) (𝓝[>] 0) (𝓝 I₀))
    (hI_top : Tendsto (fun t ↦ Real.exp (-s * t) * leftRLIntegral (1 - α) 0 f t) atTop (𝓝 0)) :
    realLaplaceTransform (riemannLiouvilleDeriv α 0 f) s =
      s ^ α * realLaplaceTransform f s - I₀ := by
  have hs_pow : s * s ^ (-(1 - α)) = s ^ α := by
    calc s * s ^ (-(1 - α)) = s ^ (1 : ℝ) * s ^ (-(1 - α)) := by rw [Real.rpow_one]
      _ = s ^ (1 + -(1 - α)) := (Real.rpow_add hs0 _ _).symm
      _ = s ^ α := by congr 1; ring
  rw [realLaplaceTransform_deriv_of_tendsto hI_deriv hI'_int hI_int hI_zero hI_top,
    realLaplaceTransform_leftRLIntegral (by linarith : 0 < 1 - α) hs0 hf_int,
    ← mul_assoc, hs_pow]

end Papers.arxiv_1712_09894
