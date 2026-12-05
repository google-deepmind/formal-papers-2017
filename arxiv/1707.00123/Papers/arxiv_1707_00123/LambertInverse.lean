module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Wei Xu, Hao Xu,
   Ming Chen, "Joint Time Allocation and Power Control in Multi-Cell Networks with Load
   Coupling: Energy Saving and Rate Improvement", arXiv:1707.00123 (v1),
   https://arxiv.org/abs/1707.00123. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Special Functions and Perspective Convexity Inequalities

Closed-form inverses of `u(x) = x e^x - e^x + 1` (Appendix A) and `w(x) = x ln x - x + 1`
(Appendix B) expressed via the principal branch of the Lambert `W` function (`Real.lambertW`),
together with perspective convexity and monotonicity inequalities used in single-cell and
multi-cell TDMA optimization.

## Main declarations

- `Papers.arxiv_1707_00123.uFunc`, `Papers.arxiv_1707_00123.uInv`:
  the function `u(x) = x e^x - e^x + 1` on `[0, ∞)` and its inverse
  `u⁻¹(y) = 1 + W₀((y - 1) e⁻¹)` on `[0, ∞)`.
- `Papers.arxiv_1707_00123.wFunc`, `Papers.arxiv_1707_00123.wInv`:
  the function `w(x) = x ln x - x + 1` on `[1, ∞)` and its inverse
  `w⁻¹(y) = exp(u⁻¹(y))` on `[0, ∞)`.
- `Papers.arxiv_1707_00123.perspExp_tangent_le`, `Papers.arxiv_1707_00123.perspExp_strictAnti`:
  strict convexity tangent inequality and strict antitonicity of `m ↦ m (e^{b/m} - 1)` on
  `(0, ∞)` for `b > 0`.
- `Papers.arxiv_1707_00123.perspLog_tangent_le`, `Papers.arxiv_1707_00123.perspLog_tangent_lt`,
  `Papers.arxiv_1707_00123.perspLog_strictMono_left`:
  concavity tangent inequalities and strict monotonicity in `m` of `m ln(1 + y / m)`.

## Source correspondence

Anchored to
`Resource_power_TDMA_systems_20170617_version10_final_2.tex`:
- Appendix A, Eqs. (26)–(31) (`\label{appendixAeq1}`, `\label{eqapp1}`): `uFunc`, `uInv`,
  `perspExp_tangent_le`, `perspExp_strictAnti`.
- Appendix B, Eqs. (42)–(44) (`\label{appendixAeq2}`, `\label{eqapp2_4}`): `wFunc`, `wInv`,
  `perspLog_tangent_le`, `perspLog_tangent_lt`, `perspLog_strictMono_left`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1707_00123

/-! ### The Function `u(x) = x e^x - e^x + 1` and Its Inverse `u⁻¹(y)` -/

/-- Auxiliary function `u(x) = x e^x - e^x + 1` from Appendix A (`\label{eqapp1}`). -/
noncomputable def uFunc (x : ℝ) : ℝ :=
  x * Real.exp x - Real.exp x + 1

/-- Definitional unfolding of `uFunc`. -/
theorem uFunc_def (x : ℝ) : uFunc x = x * Real.exp x - Real.exp x + 1 :=
  rfl

/-- `u(0) = 0`. -/
@[simp]
theorem uFunc_zero : uFunc 0 = 0 := by
  simp [uFunc_def]

/-- Algebraic identity `(x - 1) e^{x - 1} = (u(x) - 1) e^{-1}`. -/
theorem sub_one_mul_exp_sub_one_eq_uFunc (x : ℝ) :
    (x - 1) * Real.exp (x - 1) = (uFunc x - 1) * Real.exp (-1) := by
  rw [uFunc_def, Real.exp_sub]
  have hexp1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hexp_neg : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  rw [hexp_neg]
  field_simp [hexp1]
  ring

/-- For all `x ∈ ℝ`, `0 ≤ u(x)`. -/
theorem uFunc_nonneg (x : ℝ) : 0 ≤ uFunc x := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : (-x + 1) * Real.exp x ≤ 1 := by
    calc
      (-x + 1) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      _ = Real.exp (-x + x) := (Real.exp_add (-x) x).symm
      _ = 1 := by simp
  unfold uFunc
  linarith

/-- For all `x ≠ 0`, `0 < u(x)`. -/
theorem uFunc_pos {x : ℝ} (hx : x ≠ 0) : 0 < uFunc x := by
  have h1 : -x + 1 < Real.exp (-x) := Real.add_one_lt_exp (neg_ne_zero.mpr hx)
  have h2 : (-x + 1) * Real.exp x < 1 := by
    calc
      (-x + 1) * Real.exp x < Real.exp (-x) * Real.exp x :=
        mul_lt_mul_of_pos_right h1 (Real.exp_pos x)
      _ = Real.exp (-x + x) := (Real.exp_add (-x) x).symm
      _ = 1 := by simp
  unfold uFunc
  linarith

/-- Strict monotonicity of `u(x)` on `[0, ∞)`. -/
theorem uFunc_strictMonoOn : StrictMonoOn uFunc (Ici 0) := by
  intro x hx y _ hxy
  have h1 : x - y + 1 < Real.exp (x - y) := Real.add_one_lt_exp (sub_ne_zero.mpr hxy.ne)
  have h2 : (x - y + 1) * Real.exp y < Real.exp x := by
    calc
      (x - y + 1) * Real.exp y < Real.exp (x - y) * Real.exp y :=
        mul_lt_mul_of_pos_right h1 (Real.exp_pos y)
      _ = Real.exp (x - y + y) := (Real.exp_add (x - y) y).symm
      _ = Real.exp x := by ring_nf
  have hx0 : (0 : ℝ) ≤ x := hx
  have h3 : x * Real.exp x ≤ x * Real.exp y :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy.le) hx0
  rw [uFunc_def, uFunc_def]
  calc
    x * Real.exp x - Real.exp x + 1
      ≤ x * Real.exp y - Real.exp x + 1 := by linarith
    _ < y * Real.exp y - Real.exp y + 1 := by linarith

/-- Closed-form inverse `u⁻¹(y) = 1 + W₀((y - 1) e⁻¹)` of `u` on `[0, ∞)`. -/
noncomputable def uInv (y : ℝ) : ℝ :=
  1 + Real.lambertW ((y - 1) * Real.exp (-1))

/-- Definitional unfolding of `uInv`. -/
theorem uInv_def (y : ℝ) : uInv y = 1 + Real.lambertW ((y - 1) * Real.exp (-1)) :=
  rfl

private lemma uInv_arg_ge {y : ℝ} (hy : 0 ≤ y) :
    -Real.exp (-1) ≤ (y - 1) * Real.exp (-1) := by
  have hpos : 0 ≤ Real.exp (-1) := (Real.exp_pos (-1)).le
  nlinarith

private lemma uInv_arg_gt {y : ℝ} (hy : 0 < y) :
    -Real.exp (-1) < (y - 1) * Real.exp (-1) := by
  have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  nlinarith

/-- `u⁻¹(0) = 0`. -/
@[simp]
theorem uInv_zero : uInv 0 = 0 := by
  rw [uInv_def]
  have harg : ((0 : ℝ) - 1) * Real.exp (-1) = -Real.exp (-1) := by ring
  rw [harg, Real.lambertW_neg_exp_neg_one]
  ring

/-- `0 ≤ u⁻¹(y)` for all `y ≥ 0`. -/
theorem uInv_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ uInv y := by
  rw [uInv_def]
  linarith [Real.lambertW_ge_neg_one (uInv_arg_ge hy)]

/-- `0 < u⁻¹(y)` for all `y > 0`. -/
theorem uInv_pos {y : ℝ} (hy : 0 < y) : 0 < uInv y := by
  rw [uInv_def]
  linarith [Real.lambertW_neg_one_lt (uInv_arg_gt hy)]

/-- Right-inverse property `u(u⁻¹(y)) = y` for all `y ≥ 0`. -/
theorem uFunc_uInv {y : ℝ} (hy : 0 ≤ y) : uFunc (uInv y) = y := by
  have hw := Real.lambertW_mul_exp (uInv_arg_ge hy)
  have hu : uInv y - 1 = Real.lambertW ((y - 1) * Real.exp (-1)) := by
    rw [uInv_def]
    ring
  rw [← hu] at hw
  have hrel := sub_one_mul_exp_sub_one_eq_uFunc (uInv y)
  rw [hw] at hrel
  have hexp_ne : Real.exp (-1) ≠ 0 := (Real.exp_pos (-1)).ne'
  have hsub : uFunc (uInv y) - 1 = y - 1 := mul_right_cancel₀ hexp_ne hrel.symm
  linarith

/-- Left-inverse property `u⁻¹(u(x)) = x` for all `x ≥ 0`. -/
theorem uInv_uFunc {x : ℝ} (hx : 0 ≤ x) : uInv (uFunc x) = x := by
  rw [uInv_def, ← sub_one_mul_exp_sub_one_eq_uFunc x]
  have hx1 : -1 ≤ x - 1 := by linarith
  rw [Real.lambertW_mul_exp_self hx1]
  ring

/-- Strict monotonicity of `u⁻¹` on `[0, ∞)`. -/
theorem uInv_strictMonoOn : StrictMonoOn uInv (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  rw [uInv_def, uInv_def]
  have harg_lt : (y₁ - 1) * Real.exp (-1) < (y₂ - 1) * Real.exp (-1) :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos (-1))
  have hw := Real.lambertW_strictMonoOn (uInv_arg_ge hy₁) (uInv_arg_ge hy₂) harg_lt
  linarith

/-- Continuity of `u⁻¹` on `[0, ∞)`. -/
theorem uInv_continuousOn : ContinuousOn uInv (Ici 0) := by
  unfold uInv
  refine continuousOn_const.add (Real.continuousOn_lambertW.comp ?_ ?_)
  · exact (continuousOn_id.sub continuousOn_const).mul continuousOn_const
  · intro y hy
    exact uInv_arg_ge hy

/-- Continuity of `u⁻¹` at every `y > 0`. -/
theorem uInv_continuousAt {y : ℝ} (hy : 0 < y) : ContinuousAt uInv y :=
  uInv_continuousOn.continuousAt (Ici_mem_nhds hy)

/-- `u⁻¹(y) → 0` as `y → 0⁺`. -/
theorem tendsto_uInv_nhdsWithin_zero : Tendsto uInv (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousWithinAt uInv (Ici 0) 0 := uInv_continuousOn 0 le_rfl
  simpa only [uInv_zero] using hcont.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

/-- `u⁻¹(y) → +∞` as `y → +∞`. -/
theorem tendsto_uInv_atTop : Tendsto uInv atTop atTop := by
  unfold uInv
  have harg : Tendsto (fun y : ℝ ↦ (y - 1) * Real.exp (-1)) atTop atTop :=
    (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_mul_const
      (Real.exp_pos (-1))
  exact tendsto_const_nhds.add_atTop (Real.tendsto_lambertW_atTop.comp harg)

/-! ### The Function `w(x) = x ln x - x + 1` and Its Inverse `w⁻¹(y)` -/

/-- Auxiliary function `w(x) = x ln x - x + 1` from Appendix B (`\label{appendixAeq2}`). -/
noncomputable def wFunc (x : ℝ) : ℝ :=
  x * Real.log x - x + 1

/-- Definitional unfolding of `wFunc`. -/
theorem wFunc_def (x : ℝ) : wFunc x = x * Real.log x - x + 1 :=
  rfl

/-- `w(1) = 0`. -/
@[simp]
theorem wFunc_one : wFunc 1 = 0 := by
  simp [wFunc_def]

/-- Relation `w(x) = u(ln x)` for `x > 0`. -/
theorem wFunc_eq_uFunc_log {x : ℝ} (hx : 0 < x) : wFunc x = uFunc (Real.log x) := by
  rw [wFunc_def, uFunc_def, Real.exp_log hx]
  ring

/-- Relation `w(e^t) = u(t)` for all `t ∈ ℝ`. -/
theorem wFunc_exp (t : ℝ) : wFunc (Real.exp t) = uFunc t := by
  rw [wFunc_eq_uFunc_log (Real.exp_pos t), Real.log_exp]

/-- `0 ≤ w(x)` for all `x > 0`. -/
theorem wFunc_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ wFunc x := by
  rw [wFunc_eq_uFunc_log hx]
  exact uFunc_nonneg (Real.log x)

/-- `0 < w(x)` for all `x > 1`. -/
theorem wFunc_pos {x : ℝ} (hx : 1 < x) : 0 < wFunc x := by
  rw [wFunc_eq_uFunc_log (zero_lt_one.trans hx)]
  exact uFunc_pos (Real.log_pos hx).ne'

/-- Strict monotonicity of `w` on `[1, ∞)`. -/
theorem wFunc_strictMonoOn : StrictMonoOn wFunc (Ici 1) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  rw [wFunc_eq_uFunc_log hx_pos, wFunc_eq_uFunc_log hy_pos]
  exact uFunc_strictMonoOn (Real.log_nonneg hx) (Real.log_nonneg hy) (Real.log_lt_log hx_pos hxy)

/-- Closed-form inverse `w⁻¹(y) = exp(u⁻¹(y))` of `w` on `[0, ∞)`. -/
noncomputable def wInv (y : ℝ) : ℝ :=
  Real.exp (uInv y)

/-- Definitional unfolding of `wInv`. -/
theorem wInv_def (y : ℝ) : wInv y = Real.exp (uInv y) :=
  rfl

/-- `w⁻¹(0) = 1`. -/
@[simp]
theorem wInv_zero : wInv 0 = 1 := by
  simp [wInv_def]

/-- `1 ≤ w⁻¹(y)` for all `y ≥ 0`. -/
theorem one_le_wInv {y : ℝ} (hy : 0 ≤ y) : 1 ≤ wInv y := by
  rw [wInv_def]
  exact Real.one_le_exp (uInv_nonneg hy)

/-- `1 < w⁻¹(y)` for all `y > 0`. -/
theorem one_lt_wInv {y : ℝ} (hy : 0 < y) : 1 < wInv y := by
  rw [wInv_def]
  exact Real.one_lt_exp_iff.mpr (uInv_pos hy)

/-- `ln(w⁻¹(y)) = u⁻¹(y)` for all `y ∈ ℝ`. -/
@[simp]
theorem log_wInv (y : ℝ) : Real.log (wInv y) = uInv y :=
  Real.log_exp (uInv y)

/-- Right-inverse property `w(w⁻¹(y)) = y` for all `y ≥ 0`. -/
theorem wFunc_wInv {y : ℝ} (hy : 0 ≤ y) : wFunc (wInv y) = y := by
  rw [wInv_def, wFunc_exp]
  exact uFunc_uInv hy

/-- Left-inverse property `w⁻¹(w(x)) = x` for all `x ≥ 1`. -/
theorem wInv_wFunc {x : ℝ} (hx : 1 ≤ x) : wInv (wFunc x) = x := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  rw [wInv_def, wFunc_eq_uFunc_log hx_pos, uInv_uFunc (Real.log_nonneg hx), Real.exp_log hx_pos]

/-- Strict monotonicity of `w⁻¹` on `[0, ∞)`. -/
theorem wInv_strictMonoOn : StrictMonoOn wInv (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  rw [wInv_def, wInv_def]
  exact Real.exp_lt_exp.mpr (uInv_strictMonoOn hy₁ hy₂ hy)

/-- Continuity of `w⁻¹` on `[0, ∞)`. -/
theorem wInv_continuousOn : ContinuousOn wInv (Ici 0) :=
  Real.continuous_exp.comp_continuousOn uInv_continuousOn

/-! ### Perspective Convexity and Monotonicity Inequalities -/

/-- Supporting-hyperplane convexity inequality for `m ↦ m (e^{b/m} - 1)` on `(0, ∞)`:
for any `b > 0`, `m > 0`, and `mStar > 0`,
`m (e^{b/m} - 1) ≥ mStar (e^{b/mStar} - 1) - u(b / mStar) * (m - mStar)`. -/
theorem perspExp_tangent_le {b m mStar : ℝ} (hb : 0 < b) (hm : 0 < m) (hmStar : 0 < mStar) :
    mStar * (Real.exp (b / mStar) - 1) - uFunc (b / mStar) * (m - mStar) ≤
      m * (Real.exp (b / m) - 1) := by
  have hdiff := Real.add_one_le_exp (b / m - b / mStar)
  have hexp : (b / m - b / mStar + 1) * Real.exp (b / mStar) ≤ Real.exp (b / m) := by
    calc
      (b / m - b / mStar + 1) * Real.exp (b / mStar)
        ≤ Real.exp (b / m - b / mStar) * Real.exp (b / mStar) :=
          mul_le_mul_of_nonneg_right hdiff (Real.exp_pos _).le
      _ = Real.exp (b / m - b / mStar + b / mStar) := (Real.exp_add _ _).symm
      _ = Real.exp (b / m) := by ring_nf
  have hmul : m * ((b / m - b / mStar + 1) * Real.exp (b / mStar)) ≤ m * Real.exp (b / m) :=
    mul_le_mul_of_nonneg_left hexp hm.le
  have hident :
      m * ((b / m - b / mStar + 1) * Real.exp (b / mStar)) - m =
        mStar * (Real.exp (b / mStar) - 1) - uFunc (b / mStar) * (m - mStar) := by
    rw [uFunc_def]
    have hm_ne : m ≠ 0 := hm.ne'
    have hmStar_ne : mStar ≠ 0 := hmStar.ne'
    field_simp [hm_ne, hmStar_ne]
    ring
  have _ := hb
  linarith

/-- Strict tangent inequality for `m ↦ m (e^{b/m} - 1)` when `m ≠ mStar`. -/
theorem perspExp_tangent_lt {b m mStar : ℝ} (hb : 0 < b) (hm : 0 < m) (hmStar : 0 < mStar)
    (hne : m ≠ mStar) :
    mStar * (Real.exp (b / mStar) - 1) - uFunc (b / mStar) * (m - mStar) <
      m * (Real.exp (b / m) - 1) := by
  have hne_arg : b / m - b / mStar ≠ 0 := by
    intro h0
    have heq : b / m = b / mStar := sub_eq_zero.mp h0
    have hmul : b * mStar = b * m := (div_eq_div_iff hm.ne' hmStar.ne').mp heq
    exact hne (mul_left_cancel₀ hb.ne' hmul).symm
  have hdiff : b / m - b / mStar + 1 < Real.exp (b / m - b / mStar) :=
    Real.add_one_lt_exp hne_arg
  have hexp : (b / m - b / mStar + 1) * Real.exp (b / mStar) < Real.exp (b / m) := by
    calc
      (b / m - b / mStar + 1) * Real.exp (b / mStar)
        < Real.exp (b / m - b / mStar) * Real.exp (b / mStar) :=
          mul_lt_mul_of_pos_right hdiff (Real.exp_pos _)
      _ = Real.exp (b / m - b / mStar + b / mStar) := (Real.exp_add _ _).symm
      _ = Real.exp (b / m) := by ring_nf
  have hmul : m * ((b / m - b / mStar + 1) * Real.exp (b / mStar)) < m * Real.exp (b / m) :=
    mul_lt_mul_of_pos_left hexp hm
  have hident :
      m * ((b / m - b / mStar + 1) * Real.exp (b / mStar)) - m =
        mStar * (Real.exp (b / mStar) - 1) - uFunc (b / mStar) * (m - mStar) := by
    rw [uFunc_def]
    have hm_ne : m ≠ 0 := hm.ne'
    have hmStar_ne : mStar ≠ 0 := hmStar.ne'
    field_simp [hm_ne, hmStar_ne]
    ring
  linarith

/-- Strict antitonicity of `m ↦ m (e^{b/m} - 1)` on `(0, ∞)` for `b > 0`:
if `0 < m₁ < m₂`, then `m₂ (e^{b/m₂} - 1) < m₁ (e^{b/m₁} - 1)`. -/
theorem perspExp_strictAnti {b m₁ m₂ : ℝ} (hb : 0 < b) (hm₁ : 0 < m₁) (hlt : m₁ < m₂) :
    m₂ * (Real.exp (b / m₂) - 1) < m₁ * (Real.exp (b / m₁) - 1) := by
  have hm₂ : 0 < m₂ := hm₁.trans hlt
  have htan := perspExp_tangent_lt hb hm₁ hm₂ hlt.ne
  have hu : 0 < uFunc (b / m₂) := uFunc_pos (div_pos hb hm₂).ne'
  have hsub : m₁ - m₂ < 0 := sub_neg.mpr hlt
  nlinarith

/-- Supporting-hyperplane concavity inequality for the perspective logarithm `m ln(1 + y / m)`:
for `m > 0`, `mStar > 0`, `y ≥ 0`, and `yStar ≥ 0`, letting `rStar = yStar / mStar`,
`m ln(1 + y / m) ≤ mStar ln(1 + rStar) + (ln(1 + rStar) - rStar / (1 + rStar)) * (m - mStar)
  + (1 / (1 + rStar)) * (y - yStar)`. -/
theorem perspLog_tangent_le {m mStar y yStar : ℝ}
    (hm : 0 < m) (hmStar : 0 < mStar) (hy : 0 ≤ y) (hyStar : 0 ≤ yStar) :
    let rStar := yStar / mStar
    m * Real.log (1 + y / m) ≤
      mStar * Real.log (1 + rStar) +
        (Real.log (1 + rStar) - rStar / (1 + rStar)) * (m - mStar) +
        (1 / (1 + rStar)) * (y - yStar) := by
  intro rStar
  have hrStar_nonneg : 0 ≤ rStar := div_nonneg hyStar hmStar.le
  have hr_nonneg : 0 ≤ y / m := div_nonneg hy hm.le
  have hpos1 : 0 < 1 + y / m := by linarith
  have hpos2 : 0 < 1 + rStar := by linarith
  have hlog : Real.log (1 + y / m) - Real.log (1 + rStar) ≤ (y / m - rStar) / (1 + rStar) := by
    have hdiv_pos : 0 < (1 + y / m) / (1 + rStar) := div_pos hpos1 hpos2
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hpos1.ne' hpos2.ne'] at h1
    have h2 : (1 + y / m) / (1 + rStar) - 1 = (y / m - rStar) / (1 + rStar) := by
      field_simp [hpos2.ne']
      ring
    linarith
  have hmul : m * Real.log (1 + y / m) ≤
      m * Real.log (1 + rStar) + m * ((y / m - rStar) / (1 + rStar)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog hm.le
    linarith
  have hident :
      m * Real.log (1 + rStar) + m * ((y / m - rStar) / (1 + rStar)) =
        mStar * Real.log (1 + rStar) +
          (Real.log (1 + rStar) - rStar / (1 + rStar)) * (m - mStar) +
          (1 / (1 + rStar)) * (y - yStar) := by
    have hm_ne : m ≠ 0 := hm.ne'
    have hmStar_ne : mStar ≠ 0 := hmStar.ne'
    dsimp only [rStar]
    field_simp [hm_ne, hmStar_ne]
    ring
  linarith

/-- Strict supporting-hyperplane concavity inequality for the perspective logarithm
`m ln(1 + y / m)`: whenever `y / m ≠ yStar / mStar`, the inequality in `perspLog_tangent_le`
is strict. -/
theorem perspLog_tangent_lt {m mStar y yStar : ℝ}
    (hm : 0 < m) (hmStar : 0 < mStar) (hy : 0 ≤ y) (hyStar : 0 ≤ yStar)
    (hne : y / m ≠ yStar / mStar) :
    let rStar := yStar / mStar
    m * Real.log (1 + y / m) <
      mStar * Real.log (1 + rStar) +
        (Real.log (1 + rStar) - rStar / (1 + rStar)) * (m - mStar) +
        (1 / (1 + rStar)) * (y - yStar) := by
  intro rStar
  have hrStar_nonneg : 0 ≤ rStar := div_nonneg hyStar hmStar.le
  have hr_nonneg : 0 ≤ y / m := div_nonneg hy hm.le
  have hpos1 : 0 < 1 + y / m := by linarith
  have hpos2 : 0 < 1 + rStar := by linarith
  have hlog : Real.log (1 + y / m) - Real.log (1 + rStar) < (y / m - rStar) / (1 + rStar) := by
    have hdiv_pos : 0 < (1 + y / m) / (1 + rStar) := div_pos hpos1 hpos2
    have hdiv_ne : (1 + y / m) / (1 + rStar) ≠ 1 := by
      intro h1
      have heq : 1 + y / m = 1 + rStar := (div_eq_one_iff_eq hpos2.ne').mp h1
      exact hne (by linarith)
    have h1 := Real.log_lt_sub_one_of_pos hdiv_pos hdiv_ne
    rw [Real.log_div hpos1.ne' hpos2.ne'] at h1
    have h2 : (1 + y / m) / (1 + rStar) - 1 = (y / m - rStar) / (1 + rStar) := by
      field_simp [hpos2.ne']
      ring
    linarith
  have hmul : m * Real.log (1 + y / m) <
      m * Real.log (1 + rStar) + m * ((y / m - rStar) / (1 + rStar)) := by
    have h1 := mul_lt_mul_of_pos_left hlog hm
    linarith
  have hident :
      m * Real.log (1 + rStar) + m * ((y / m - rStar) / (1 + rStar)) =
        mStar * Real.log (1 + rStar) +
          (Real.log (1 + rStar) - rStar / (1 + rStar)) * (m - mStar) +
          (1 / (1 + rStar)) * (y - yStar) := by
    have hm_ne : m ≠ 0 := hm.ne'
    have hmStar_ne : mStar ≠ 0 := hmStar.ne'
    dsimp only [rStar]
    field_simp [hm_ne, hmStar_ne]
    ring
  linarith

/-- Strict monotonicity of `m ↦ m ln(1 + c / m)` on `(0, ∞)` for any `c > 0`. -/
theorem perspLog_strictMono_left {c m₁ m₂ : ℝ} (hc : 0 < c) (hm₁ : 0 < m₁) (hlt : m₁ < m₂) :
    m₁ * Real.log (1 + c / m₁) < m₂ * Real.log (1 + c / m₂) := by
  have hm₂ : 0 < m₂ := hm₁.trans hlt
  have hpos1 : 0 < 1 + c / m₁ := by positivity
  have hpos2 : 0 < 1 + c / m₂ := by positivity
  have h1 : Real.log (1 + c / m₁) - Real.log (1 + c / m₂) ≤ (1 + c / m₁) / (1 + c / m₂) - 1 := by
    have hle := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
    rwa [Real.log_div hpos1.ne' hpos2.ne'] at hle
  have h2 : (1 + c / m₁) / (1 + c / m₂) - 1 = (c / m₁ - c / m₂) / (1 + c / m₂) := by
    field_simp [hpos2.ne']
    ring
  rw [h2] at h1
  have hmul : m₁ * (Real.log (1 + c / m₁) - Real.log (1 + c / m₂)) ≤
      m₁ * ((c / m₁ - c / m₂) / (1 + c / m₂)) :=
    mul_le_mul_of_nonneg_left h1 hm₁.le
  have h3 : m₁ * ((c / m₁ - c / m₂) / (1 + c / m₂)) =
      (m₂ - m₁) * ((c / m₂) / (1 + c / m₂)) := by
    field_simp [hm₁.ne', hm₂.ne']
  rw [h3] at hmul
  have h4 : (c / m₂) / (1 + c / m₂) < Real.log (1 + c / m₂) := by
    have hinv_pos : 0 < (1 + c / m₂)⁻¹ := inv_pos.mpr hpos2
    have hlog_pos : 0 < Real.log (1 + c / m₂) := Real.log_pos (by linarith [div_pos hc hm₂])
    have hlog_inv : Real.log ((1 + c / m₂)⁻¹) = -Real.log (1 + c / m₂) := Real.log_inv _
    have hne_inv : Real.log ((1 + c / m₂)⁻¹) ≠ 0 := by
      rw [hlog_inv]
      exact neg_ne_zero.mpr hlog_pos.ne'
    have h1' := Real.add_one_lt_exp hne_inv
    rw [Real.exp_log hinv_pos, hlog_inv] at h1'
    have heq : 1 - (1 + c / m₂)⁻¹ = (c / m₂) / (1 + c / m₂) := by
      field_simp [hpos2.ne']
      ring
    linarith
  have h5 : (m₂ - m₁) * ((c / m₂) / (1 + c / m₂)) < (m₂ - m₁) * Real.log (1 + c / m₂) :=
    mul_lt_mul_of_pos_left h4 (sub_pos.mpr hlt)
  have h6 : m₁ * (Real.log (1 + c / m₁) - Real.log (1 + c / m₂)) =
      m₁ * Real.log (1 + c / m₁) - m₁ * Real.log (1 + c / m₂) := by ring
  have h7 : (m₂ - m₁) * Real.log (1 + c / m₂) =
      m₂ * Real.log (1 + c / m₂) - m₁ * Real.log (1 + c / m₂) := by ring
  linarith

end Papers.arxiv_1707_00123
