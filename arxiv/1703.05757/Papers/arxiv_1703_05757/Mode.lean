module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beih S. El-Desouky, Abdelfattah Mustafa,
   and Shamsan AL-Garash, "The Beta Flexible Weibull Distribution", arXiv:1703.05757 (v1),
   https://arxiv.org/abs/1703.05757. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_05757.Distribution

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Mode and Unimodality Analysis of the Beta Flexible Weibull Distribution

Formalization of Section 3.1 (Equation `\label{mod9}`, lines 244–259) of `arXiv:1703.05757v1`:
differentiation of the Beta Flexible Weibull probability density function `bfwPDFReal` on
$(0, \infty)$, the critical-point factor `bfwDerivFactor`, boundary decay of `bfwPDFReal` as
$x \to 0^+$ and $x \to +\infty$, existence of a global mode on $(0, \infty)$ satisfying the
corrected critical-point equation, and concrete counterexamples to the sign slip in Equation
`\label{mod9}` and the unconditional unimodality claim in Section 3.1.

## Main declarations

* Corrected and compiled critical-point factors and PDF derivative (`bfwDerivFactor`,
  `bfwPaperDerivFactor`, `bfwPDFDerivReal`):
  `Papers.«arxiv-1703.05757».bfwDerivFactor_def`,
  `Papers.«arxiv-1703.05757».bfwPaperDerivFactor_def`,
  `Papers.«arxiv-1703.05757».bfwPDFDerivReal_def`,
  `Papers.«arxiv-1703.05757».bfwPDFDerivReal_of_pos`,
  `Papers.«arxiv-1703.05757».bfwPDFDerivReal_of_nonpos`,
  `Papers.«arxiv-1703.05757».hasDerivAt_bfwPDFReal`,
  `Papers.«arxiv-1703.05757».bfwPDFDerivReal_eq_zero_iff`.
* Boundary decay and global mode existence:
  `Papers.«arxiv-1703.05757».tendsto_bfwPDFReal_nhdsGT_zero`,
  `Papers.«arxiv-1703.05757».tendsto_bfwPDFReal_atTop`,
  `Papers.«arxiv-1703.05757».exists_global_mode_bfwPDFReal`.
* Sign-slip and bimodality counterexamples:
  `Papers.«arxiv-1703.05757».bfwDerivFactor_ne_bfwPaperDerivFactor`,
  `Papers.«arxiv-1703.05757».exists_mode_ne_paper_eq`,
  `Papers.«arxiv-1703.05757».not_unimodal_bfwPDFReal`.

## Source correspondence

Cited from `BFWED.tex` (`arXiv:1703.05757v1`):
* Section 3.1, `\label{mod9}`, lines 244–259 (mode equation $f'(x; \eta) = 0$ and unimodality
  discussion): `bfwDerivFactor`, `bfwPaperDerivFactor`, `bfwPDFDerivReal`, `hasDerivAt_bfwPDFReal`,
  `bfwPDFDerivReal_eq_zero_iff`, `tendsto_bfwPDFReal_nhdsGT_zero`, `tendsto_bfwPDFReal_atTop`,
  `exists_global_mode_bfwPDFReal`, `bfwDerivFactor_ne_bfwPaperDerivFactor`,
  `exists_mode_ne_paper_eq`, `not_unimodal_bfwPDFReal`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_1703_05757

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat Topology

/-! ### Critical-point factors and derivative of `bfwPDFReal` -/

/-- Corrected critical-point factor in $f'_{\mathrm{BFW}}(x; \alpha, \beta, p, q) = 0$ (repairing
the sign in Equation `\label{mod9}`). -/
def bfwDerivFactor (α β p q x : ℝ) : ℝ :=
  -2 * β / x ^ 3 + (α + β / x ^ 2) ^ 2 *
    (1 - Real.exp (fwExponent α β x) *
      (q - (p - 1) / (Real.exp (Real.exp (fwExponent α β x)) - 1)))

/-- Definitional expansion of `bfwDerivFactor`. -/
theorem bfwDerivFactor_def (α β p q x : ℝ) :
    bfwDerivFactor α β p q x =
      -2 * β / x ^ 3 + (α + β / x ^ 2) ^ 2 *
        (1 - Real.exp (fwExponent α β x) *
          (q - (p - 1) / (Real.exp (Real.exp (fwExponent α β x)) - 1))) := by rfl

/-- Critical-point factor as printed in Equation `\label{mod9}` of `arXiv:1703.05757v1` (with `+`
before $(p - 1) / (e^{e^{\alpha x - \beta / x}} - 1)$). -/
def bfwPaperDerivFactor (α β p q x : ℝ) : ℝ :=
  -2 * β / x ^ 3 + (α + β / x ^ 2) ^ 2 *
    (1 - Real.exp (fwExponent α β x) *
      (q + (p - 1) / (Real.exp (Real.exp (fwExponent α β x)) - 1)))

/-- Definitional expansion of `bfwPaperDerivFactor`. -/
theorem bfwPaperDerivFactor_def (α β p q x : ℝ) :
    bfwPaperDerivFactor α β p q x =
      -2 * β / x ^ 3 + (α + β / x ^ 2) ^ 2 *
        (1 - Real.exp (fwExponent α β x) *
          (q + (p - 1) / (Real.exp (Real.exp (fwExponent α β x)) - 1))) := by rfl

/-- Real-valued first derivative of `bfwPDFReal α β p q` on $(0, \infty)$, extended by `0` outside
the valid positive domain. -/
def bfwPDFDerivReal (α β p q x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q ∧ 0 < x then
    (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
      Real.exp (fwExponent α β x) *
      Real.exp (-q * Real.exp (fwExponent α β x)) *
      (1 - Real.exp (-Real.exp (fwExponent α β x))) ^ (p - 1) *
      bfwDerivFactor α β p q x
  else 0

/-- Definitional expansion of `bfwPDFDerivReal`. -/
theorem bfwPDFDerivReal_def (α β p q x : ℝ) :
    bfwPDFDerivReal α β p q x =
      if 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q ∧ 0 < x then
        (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
          Real.exp (fwExponent α β x) *
          Real.exp (-q * Real.exp (fwExponent α β x)) *
          (1 - Real.exp (-Real.exp (fwExponent α β x))) ^ (p - 1) *
          bfwDerivFactor α β p q x
      else 0 := by rfl

@[simp, grind =]
theorem bfwPDFDerivReal_of_pos {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (hx : 0 < x) :
    bfwPDFDerivReal α β p q x =
      (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
        Real.exp (fwExponent α β x) *
        Real.exp (-q * Real.exp (fwExponent α β x)) *
        (1 - Real.exp (-Real.exp (fwExponent α β x))) ^ (p - 1) *
        bfwDerivFactor α β p q x := by
  simp [bfwPDFDerivReal_def, hα, hβ, hp, hq, hx]

@[simp, grind =]
theorem bfwPDFDerivReal_of_nonpos {α β p q x : ℝ} (hx : x ≤ 0) :
    bfwPDFDerivReal α β p q x = 0 := by
  simp [bfwPDFDerivReal_def, not_lt.mpr hx]

/-- Exact derivative of `bfwPDFReal α β p q` on $(0, \infty)$ for $\alpha, \beta, p, q > 0$. -/
theorem hasDerivAt_bfwPDFReal {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (hx : 0 < x) :
    HasDerivAt (bfwPDFReal α β p q) (bfwPDFDerivReal α β p q x) x := by
  let C : ℝ := Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)
  let g : ℝ → ℝ := fun y ↦
    C * (α + β / y ^ 2) * Real.exp (fwExponent α β y) *
      Real.exp (-q * Real.exp (fwExponent α β y)) *
      (1 - Real.exp (-Real.exp (fwExponent α β y))) ^ (p - 1)
  have heq : g =ᶠ[𝓝 x] bfwPDFReal α β p q := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (bfwPDFReal_of_pos hα hβ hp hq hy).symm
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq.symm
  have hx0 : x ≠ 0 := hx.ne'
  let w : ℝ := α + β / x ^ 2
  let u : ℝ := fwExponent α β x
  let z : ℝ := Real.exp u
  have hz_pos : 0 < z := Real.exp_pos u
  have h1m_pos : 0 < 1 - Real.exp (-z) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz_pos))
  have hexpz_sub_pos : 0 < Real.exp z - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hz_pos)
  have hd_inv2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hd_w : HasDerivAt (fun y : ℝ ↦ α + β / y ^ 2) (-2 * β / x ^ 3) x := by
    refine ((hasDerivAt_const x α).add
      ((hasDerivAt_const x β).div hd_inv2 (pow_ne_zero 2 hx0))).congr_deriv ?_
    field_simp [hx0]
    ring
  have hd_Cw : HasDerivAt (fun y : ℝ ↦ C * (α + β / y ^ 2)) (C * (-2 * β / x ^ 3)) x :=
    hd_w.const_mul C
  have hd_u : HasDerivAt (fwExponent α β) w x := hasDerivAt_fwExponent hx0
  have hd_z : HasDerivAt (fun y : ℝ ↦ Real.exp (fwExponent α β y)) (z * w) x :=
    hd_u.exp
  have hd_ez : HasDerivAt (fun y : ℝ ↦ Real.exp (-q * Real.exp (fwExponent α β y)))
      (Real.exp (-q * z) * (-q * (z * w))) x :=
    (hd_z.const_mul (-q)).exp
  have hd_1m : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-Real.exp (fwExponent α β y)))
      (Real.exp (-z) * (z * w)) x := by
    refine ((hasDerivAt_const x (1 : ℝ)).sub hd_z.neg.exp).congr_deriv ?_
    change 0 - Real.exp (-z) * -(z * w) = Real.exp (-z) * (z * w)
    ring
  have hd_rpow : HasDerivAt (fun y ↦ (1 - Real.exp (-Real.exp (fwExponent α β y))) ^ (p - 1))
      ((p - 1) * (1 - Real.exp (-z)) ^ (p - 1 - 1) * (Real.exp (-z) * (z * w))) x := by
    refine (hd_1m.rpow_const (Or.inl h1m_pos.ne')).congr_deriv ?_
    change Real.exp (-z) * (z * w) * (p - 1) * (1 - Real.exp (-z)) ^ (p - 1 - 1) = _
    ring
  have hd_prod := (((hd_Cw.mul hd_z).mul hd_ez).mul hd_rpow)
  refine hd_prod.congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [bfwPDFDerivReal_of_pos hα hβ hp hq hx, bfwDerivFactor_def]
  change ((C * (-2 * β / x ^ 3) * z + C * w * (z * w)) * Real.exp (-q * z) +
      C * w * z * (Real.exp (-q * z) * (-q * (z * w)))) * (1 - Real.exp (-z)) ^ (p - 1) +
      C * w * z * Real.exp (-q * z) *
        ((p - 1) * (1 - Real.exp (-z)) ^ (p - 1 - 1) * (Real.exp (-z) * (z * w))) =
    C * z * Real.exp (-q * z) * (1 - Real.exp (-z)) ^ (p - 1) *
      (-2 * β / x ^ 3 + w ^ 2 * (1 - z * (q - (p - 1) / (Real.exp z - 1))))
  have h1m_eq : 1 - Real.exp (-z) = Real.exp (-z) * (Real.exp z - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hrpow_split : (1 - Real.exp (-z)) ^ (p - 1) =
      (1 - Real.exp (-z)) ^ (p - 1 - 1) * (1 - Real.exp (-z)) := by
    rw [← Real.rpow_add_one h1m_pos.ne', sub_add_cancel]
  have hterm : (p - 1) * (1 - Real.exp (-z)) ^ (p - 1 - 1) * (Real.exp (-z) * (z * w)) =
      (1 - Real.exp (-z)) ^ (p - 1) * ((p - 1) * z * w / (Real.exp z - 1)) := by
    rw [hrpow_split, h1m_eq]
    have hexp_ne : Real.exp z - 1 ≠ 0 := hexpz_sub_pos.ne'
    field_simp [hexp_ne]
  rw [hterm]
  ring

/-- On $(0, \infty)$ with $\alpha, \beta, p, q > 0$, `bfwPDFDerivReal` vanishes if and only if
`bfwDerivFactor` vanishes. -/
theorem bfwPDFDerivReal_eq_zero_iff {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (hx : 0 < x) :
    bfwPDFDerivReal α β p q x = 0 ↔ bfwDerivFactor α β p q x = 0 := by
  rw [bfwPDFDerivReal_of_pos hα hβ hp hq hx, mul_eq_zero]
  have hGp := Real.Gamma_pos_of_pos hp
  have hGq := Real.Gamma_pos_of_pos hq
  have hGpq := Real.Gamma_pos_of_pos (add_pos hp hq)
  have hbase : 0 < 1 - Real.exp (-Real.exp (fwExponent α β x)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos _)))
  have hpref : 0 < (Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
      Real.exp (fwExponent α β x) *
      Real.exp (-q * Real.exp (fwExponent α β x)) *
      (1 - Real.exp (-Real.exp (fwExponent α β x))) ^ (p - 1) := by positivity
  exact or_iff_right hpref.ne'

/-! ### Boundary decay and global mode existence -/

/-- Right-hand boundary decay: as $x \to 0^+$, `bfwPDFReal α β p q x` tends to `0`. -/
theorem tendsto_bfwPDFReal_nhdsGT_zero {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) : Tendsto (bfwPDFReal α β p q) (𝓝[>] 0) (𝓝 0) := by
  let C : ℝ := Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)
  have hGp := Real.Gamma_pos_of_pos hp
  have hGq := Real.Gamma_pos_of_pos hq
  have hGpq := Real.Gamma_pos_of_pos (add_pos hp hq)
  have hC : 0 ≤ C := by positivity
  let c : ℝ := min 1 p
  have hc : 0 < c := lt_min zero_lt_one hp
  let K : ℝ := max 1 ((3 : ℝ) ^ (1 - p))
  have hK : 0 ≤ K := le_max_of_le_left zero_le_one
  have hlim_inv : Tendsto (fun t : ℝ ↦ t ^ (2 : ℝ) * Real.exp (-(c * β) * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (c * β) (mul_pos hc hβ)
  have hlim_comp : Tendsto (fun x : ℝ ↦ (x⁻¹) ^ (2 : ℝ) * Real.exp (-(c * β) * x⁻¹))
      (𝓝[>] 0) (𝓝 0) := hlim_inv.comp tendsto_inv_nhdsGT_zero
  let B : ℝ → ℝ := fun x ↦
    C * (α + β) * K * Real.exp (c * α) * ((x⁻¹) ^ (2 : ℝ) * Real.exp (-(c * β) * x⁻¹))
  have hB_lim : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    simpa [B] using hlim_comp.const_mul (C * (α + β) * K * Real.exp (c * α))
  have hz_zero : Tendsto (fun x : ℝ ↦ Real.exp (fwExponent α β x)) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_fwExponent_nhdsGT_zero hβ)
  have hev_z1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), Real.exp (fwExponent α β x) ≤ 1 :=
    (hz_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hx ↦ hx.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_lim ?_ ?_
  · filter_upwards with x
    exact bfwPDFReal_nonneg α β p q x
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hev_z1] with x ⟨hx0, hx1⟩ hz1
    rw [bfwPDFReal_of_pos hα hβ hp hq hx0]
    let u : ℝ := fwExponent α β x
    let z : ℝ := Real.exp u
    have hz_pos : 0 < z := Real.exp_pos u
    have h1m_pos : 0 < 1 - Real.exp (-z) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz_pos))
    have h1m_le_one : 1 - Real.exp (-z) ≤ 1 := by linarith [Real.exp_pos (-z)]
    have h1m_ge_z3 : z / 3 ≤ 1 - Real.exp (-z) := by
      have hexp_le3 : Real.exp z ≤ 3 :=
        (Real.exp_le_exp.mpr hz1).trans Real.exp_one_lt_three.le
      have hexp_neg_ge : 1 / 3 ≤ Real.exp (-z) := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos z) hexp_le3
      have hexp_sub_ge : z ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
      have h1m_eq : 1 - Real.exp (-z) = Real.exp (-z) * (Real.exp z - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [h1m_eq]
      calc z / 3 = (1 / 3) * z := by ring
        _ ≤ Real.exp (-z) * (Real.exp z - 1) :=
          mul_le_mul hexp_neg_ge hexp_sub_ge hz_pos.le (by positivity)
    have hw_le : α + β / x ^ 2 ≤ (α + β) * (x⁻¹) ^ (2 : ℝ) := by
      have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
      have hx2_le : x ^ 2 ≤ 1 := by nlinarith
      have h1 : 1 ≤ 1 / x ^ 2 := one_le_one_div hx2_pos hx2_le
      have hinv2 : (x⁻¹) ^ (2 : ℝ) = 1 / x ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow, one_div]
      rw [hinv2]
      calc α + β / x ^ 2 = α * 1 + β * (1 / x ^ 2) := by ring
        _ ≤ α * (1 / x ^ 2) + β * (1 / x ^ 2) := by gcongr
        _ = (α + β) * (1 / x ^ 2) := by ring
    have heq_le : Real.exp (-q * z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hrpow_bound : z * (1 - Real.exp (-z)) ^ (p - 1) ≤ K * z ^ c := by
      rcases le_or_gt 1 p with hp1 | hp1
      · have hc_eq : c = 1 := min_eq_left hp1
        rw [hc_eq, Real.rpow_one]
        have hr1 : (1 - Real.exp (-z)) ^ (p - 1) ≤ 1 :=
          Real.rpow_le_one h1m_pos.le h1m_le_one (sub_nonneg.mpr hp1)
        calc z * (1 - Real.exp (-z)) ^ (p - 1) ≤ 1 * z := by nlinarith
          _ ≤ K * z := mul_le_mul_of_nonneg_right (le_max_left _ _) hz_pos.le
      · have hc_eq : c = p := min_eq_right hp1.le
        rw [hc_eq]
        have hrp : (1 - Real.exp (-z)) ^ (p - 1) ≤ (3 : ℝ) ^ (1 - p) * z ^ (p - 1) := by
          calc (1 - Real.exp (-z)) ^ (p - 1)
              ≤ (z / 3) ^ (p - 1) :=
                Real.rpow_le_rpow_of_nonpos (div_pos hz_pos (by norm_num)) h1m_ge_z3 (by linarith)
            _ = z ^ (p - 1) / (3 : ℝ) ^ (p - 1) :=
                Real.div_rpow hz_pos.le (by norm_num) _
            _ = (3 : ℝ) ^ (1 - p) * z ^ (p - 1) := by
                rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num), show -(p - 1) = 1 - p by ring,
                  mul_comm]
        calc z * (1 - Real.exp (-z)) ^ (p - 1)
            ≤ z * ((3 : ℝ) ^ (1 - p) * z ^ (p - 1)) := by gcongr
          _ = (3 : ℝ) ^ (1 - p) * (z * z ^ (p - 1)) := by ring
          _ = (3 : ℝ) ^ (1 - p) * z ^ p := by
              congr 1; rw [← Real.rpow_one_add' hz_pos.le (by linarith)]; ring_nf
          _ ≤ K * z ^ p :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hz_pos.le _)
    have hzc_le : z ^ c ≤ Real.exp (c * α) * Real.exp (-(c * β) * x⁻¹) := by
      have hzc_eq : z ^ c = Real.exp (c * u) := by
        rw [Real.rpow_def_of_pos hz_pos, Real.log_exp, mul_comm]
      rw [hzc_eq, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hu_eq : c * u = c * α * x - c * β * x⁻¹ := by
        simp only [u, fwExponent_def, div_eq_mul_inv]; ring
      rw [hu_eq]
      nlinarith [mul_pos hc hα]
    calc C * (α + β / x ^ 2) * z * Real.exp (-q * z) * (1 - Real.exp (-z)) ^ (p - 1)
        ≤ C * (α + β / x ^ 2) * z * 1 * (1 - Real.exp (-z)) ^ (p - 1) := by gcongr
      _ = C * (α + β / x ^ 2) * (z * (1 - Real.exp (-z)) ^ (p - 1)) := by ring
      _ ≤ C * ((α + β) * (x⁻¹) ^ (2 : ℝ)) * (K * z ^ c) := by gcongr
      _ ≤ C * ((α + β) * (x⁻¹) ^ (2 : ℝ)) *
            (K * (Real.exp (c * α) * Real.exp (-(c * β) * x⁻¹))) := by gcongr
      _ = B x := by simp only [B]; ring

/-- Tail decay: as $x \to +\infty$, `bfwPDFReal α β p q x` tends to `0`. -/
theorem tendsto_bfwPDFReal_atTop {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) : Tendsto (bfwPDFReal α β p q) atTop (𝓝 0) := by
  let C : ℝ := Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)
  have hGp := Real.Gamma_pos_of_pos hp
  have hGq := Real.Gamma_pos_of_pos hq
  have hGpq := Real.Gamma_pos_of_pos (add_pos hp hq)
  have hC : 0 ≤ C := by positivity
  let M : ℝ := max 1 ((1 - Real.exp (-1)) ^ (p - 1))
  have hM : 0 ≤ M := le_max_of_le_left zero_le_one
  have hz_top : Tendsto (fun x : ℝ ↦ Real.exp (fwExponent α β x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_fwExponent_atTop hα)
  have hze_zero : Tendsto (fun z : ℝ ↦ z ^ (1 : ℝ) * Real.exp (-q * z)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 q hq
  have hze_comp : Tendsto (fun x : ℝ ↦ Real.exp (fwExponent α β x) *
      Real.exp (-q * Real.exp (fwExponent α β x))) atTop (𝓝 0) := by
    refine (hze_zero.comp hz_top).congr fun x ↦ ?_
    simp [Real.rpow_one]
  let B : ℝ → ℝ := fun x ↦ C * (α + β) * M *
    (Real.exp (fwExponent α β x) * Real.exp (-q * Real.exp (fwExponent α β x)))
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    simpa [B] using hze_comp.const_mul (C * (α + β) * M)
  have hev_z1 : ∀ᶠ x in atTop, 1 ≤ Real.exp (fwExponent α β x) :=
    hz_top.eventually_ge_atTop 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_lim ?_ ?_
  · filter_upwards with x
    exact bfwPDFReal_nonneg α β p q x
  · filter_upwards [Ici_mem_atTop (1 : ℝ), hev_z1] with x hx1 hz1
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    rw [bfwPDFReal_of_pos hα hβ hp hq hx0]
    let z : ℝ := Real.exp (fwExponent α β x)
    have hz_pos : 0 < z := Real.exp_pos _
    have h1m_pos : 0 < 1 - Real.exp (-z) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz_pos))
    have h1m_le_one : 1 - Real.exp (-z) ≤ 1 := by linarith [Real.exp_pos (-z)]
    have h1m_ge : 1 - Real.exp (-1) ≤ 1 - Real.exp (-z) := by
      have : Real.exp (-z) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have h1m1_pos : 0 < 1 - Real.exp (-1) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hrpow_le : (1 - Real.exp (-z)) ^ (p - 1) ≤ M := by
      rcases le_or_gt 1 p with hp1 | hp1
      · exact (Real.rpow_le_one h1m_pos.le h1m_le_one (sub_nonneg.mpr hp1)).trans
          (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos h1m1_pos h1m_ge (by linarith)).trans
          (le_max_right _ _)
    have hw_le : α + β / x ^ 2 ≤ α + β := by
      have hx1' : 1 ≤ x := hx1
      have hx2_ge : 1 ≤ x ^ 2 := by nlinarith
      have hdiv_le : β / x ^ 2 ≤ β := div_le_self hβ.le hx2_ge
      linarith
    calc C * (α + β / x ^ 2) * z * Real.exp (-q * z) * (1 - Real.exp (-z)) ^ (p - 1)
        ≤ C * (α + β) * z * Real.exp (-q * z) * M := by gcongr
      _ = B x := by simp only [B, z]; ring

/-- Existence of a global mode $x_0 > 0$ of `bfwPDFReal α β p q` on $(0, \infty)$, and stationarity
`bfwDerivFactor α β p q x₀ = 0`, for all $\alpha, \beta, p, q > 0$. -/
theorem exists_global_mode_bfwPDFReal {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) :
    ∃ x₀ > 0, (∀ x > 0, bfwPDFReal α β p q x ≤ bfwPDFReal α β p q x₀) ∧
      bfwDerivFactor α β p q x₀ = 0 := by
  let f := bfwPDFReal α β p q
  have hf1_pos : 0 < f 1 := bfwPDFReal_pos hα hβ hp hq one_pos
  have h0_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < f 1 :=
    (tendsto_bfwPDFReal_nhdsGT_zero hα hβ hp hq).eventually (gt_mem_nhds hf1_pos)
  rw [eventually_nhdsWithin_iff] at h0_ev
  rcases Metric.eventually_nhds_iff.mp h0_ev with ⟨δ, hδ_pos, hδ⟩
  let a : ℝ := min (1 / 2) (δ / 2)
  have ha_pos : 0 < a := lt_min (by norm_num) (half_pos hδ_pos)
  have ha_lt_one : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hf_lt_left : ∀ x, 0 < x → x ≤ a → f x < f 1 := by
    intro x hx0 hxa
    have hxδ : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
      exact (hxa.trans (min_le_right _ _)).trans_lt (half_lt_self hδ_pos)
    exact hδ hxδ hx0
  have htop_ev : ∀ᶠ x in atTop, f x < f 1 :=
    (tendsto_bfwPDFReal_atTop hα hβ hp hq).eventually (gt_mem_nhds hf1_pos)
  rcases Filter.eventually_atTop.mp htop_ev with ⟨B, hB⟩
  let b : ℝ := max 2 B
  have hone_lt_b : 1 < b := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  have hf_lt_right : ∀ x, b ≤ x → f x < f 1 := fun x hxb ↦ hB x ((le_max_right _ _).trans hxb)
  have hab : a ≤ b := ha_lt_one.le.trans hone_lt_b.le
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx ↦ ha_pos.trans_le hx.1
  have hcont : ContinuousOn f (Icc a b) := (continuousOn_bfwPDFReal α β p q).mono hsub
  rcases isCompact_Icc.exists_isMaxOn ⟨1, ha_lt_one.le, hone_lt_b.le⟩ hcont with ⟨x₀, hx₀_mem, hmax⟩
  have hx₀_pos : 0 < x₀ := ha_pos.trans_le hx₀_mem.1
  have hf1_le_x₀ : f 1 ≤ f x₀ := hmax ⟨ha_lt_one.le, hone_lt_b.le⟩
  have hx₀_ne_a : x₀ ≠ a := by
    intro h; subst h; exact (hf_lt_left a ha_pos le_rfl).not_ge hf1_le_x₀
  have hx₀_ne_b : x₀ ≠ b := by
    intro h; subst h; exact (hf_lt_right b le_rfl).not_ge hf1_le_x₀
  have hx₀_Ioo : x₀ ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hx₀_mem.1 hx₀_ne_a.symm, lt_of_le_of_ne hx₀_mem.2 hx₀_ne_b⟩
  have hglob : ∀ x > 0, f x ≤ f x₀ := by
    intro x hx
    rcases le_or_gt x a with hxa | hxa
    · exact (hf_lt_left x hx hxa).le.trans hf1_le_x₀
    · rcases le_or_gt b x with hbx | hbx
      · exact (hf_lt_right x hbx).le.trans hf1_le_x₀
      · exact hmax ⟨hxa.le, hbx.le⟩
  have hloc : IsLocalMax f x₀ := by
    filter_upwards [Ioo_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2] with x hx
    exact hmax ⟨hx.1.le, hx.2.le⟩
  have hderiv_zero : bfwPDFDerivReal α β p q x₀ = 0 :=
    hloc.hasDerivAt_eq_zero (hasDerivAt_bfwPDFReal hα hβ hp hq hx₀_pos)
  exact ⟨x₀, hx₀_pos, hglob, (bfwPDFDerivReal_eq_zero_iff hα hβ hp hq hx₀_pos).mp hderiv_zero⟩

/-! ### Statement-discrepancy witnesses for `\label{mod9}` and unimodality -/

/-- For $\alpha, \beta, p, q, x > 0$ with $p \neq 1$, the true critical-point factor
`bfwDerivFactor` never equals the factor `bfwPaperDerivFactor` printed in Equation `\label{mod9}`.
-/
theorem bfwDerivFactor_ne_bfwPaperDerivFactor {α β p q x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (_hp : 0 < p) (_hq : 0 < q) (hx : 0 < x) (hp1 : p ≠ 1) :
    bfwDerivFactor α β p q x ≠ bfwPaperDerivFactor α β p q x := by
  intro heq
  rw [bfwDerivFactor_def, bfwPaperDerivFactor_def] at heq
  let z : ℝ := Real.exp (fwExponent α β x)
  have hz_pos : 0 < z := Real.exp_pos _
  have hexpz_sub : Real.exp z - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hz_pos)).ne'
  have hw_pos : 0 < α + β / x ^ 2 := fwExponent_deriv_pos hα hβ hx
  have hdiff : 2 * (α + β / x ^ 2) ^ 2 * z * ((p - 1) / (Real.exp z - 1)) = 0 := by
    change -2 * β / x ^ 3 + (α + β / x ^ 2) ^ 2 * (1 - z * (q - (p - 1) / (Real.exp z - 1))) =
      -2 * β / x ^ 3 + (α + β / x ^ 2) ^ 2 * (1 - z * (q + (p - 1) / (Real.exp z - 1))) at heq
    linarith
  have hfac_ne : 2 * (α + β / x ^ 2) ^ 2 * z ≠ 0 := by positivity
  have hdiv_zero : (p - 1) / (Real.exp z - 1) = 0 := (mul_eq_zero.mp hdiff).resolve_left hfac_ne
  rcases div_eq_zero_iff.mp hdiv_zero with hp_sub | hden
  · exact hp1 (sub_eq_zero.mp hp_sub)
  · exact hexpz_sub hden

/-- At $(\alpha, \beta, p, q) = (1, 1, 2, 1)$, there exists a global mode $x_0 > 0$ of `bfwPDFReal`
satisfying `bfwDerivFactor 1 1 2 1 x₀ = 0`, whereas the printed factor
`bfwPaperDerivFactor 1 1 2 1 x₀` is nonzero. -/
theorem exists_mode_ne_paper_eq :
    ∃ x₀ > 0, (∀ x > 0, bfwPDFReal 1 1 2 1 x ≤ bfwPDFReal 1 1 2 1 x₀) ∧
      bfwDerivFactor 1 1 2 1 x₀ = 0 ∧ bfwPaperDerivFactor 1 1 2 1 x₀ ≠ 0 := by
  rcases exists_global_mode_bfwPDFReal one_pos one_pos two_pos one_pos with
    ⟨x₀, hx₀_pos, hglob, hfac⟩
  refine ⟨x₀, hx₀_pos, hglob, hfac, ?_⟩
  intro hpaper
  exact bfwDerivFactor_ne_bfwPaperDerivFactor one_pos one_pos two_pos one_pos hx₀_pos
    (by norm_num) (hfac.trans hpaper.symm)

private lemma exp_bound_37_50 :
    201 / 100 ≤ Real.exp (37 / 50 : ℝ) ∧ Real.exp (37 / 50 : ℝ) ≤ 211 / 100 := by
  constructor
  · have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 37 / 50) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith
  · have h := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 37 / 50) (by norm_num : (37 / 50 : ℝ) ≤ 1)
      (by decide : 0 < 3)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith

private lemma exp_bound_1_4 :
    32 / 25 ≤ Real.exp (1 / 4 : ℝ) ∧ Real.exp (1 / 4 : ℝ) ≤ 129 / 100 := by
  constructor
  · have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith
  · have h := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      (by decide : 0 < 3)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith

private lemma exp_bound_79_100 :
    11 / 5 ≤ Real.exp (79 / 100 : ℝ) ∧ Real.exp (79 / 100 : ℝ) ≤ 221 / 100 := by
  constructor
  · have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 79 / 100) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith
  · have h := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 79 / 100)
      (by norm_num : (79 / 100 : ℝ) ≤ 1) (by decide : 0 < 5)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith

/-- Bimodality of `bfwPDFReal` at $(\alpha, \beta, p, q) = (13 / 100, 2, 1 / 2, 1 / 10)$:
the density satisfies $f(5) < f(2)$ and $f(5) < f(8)$ and admits two distinct positive local maxima
$m_1 \in (0, 5)$ and $m_2 \in (5, \infty)$, refuting the unconditional unimodality claim in
Section 3.1. -/
theorem not_unimodal_bfwPDFReal :
    let f := bfwPDFReal (13 / 100) 2 (1 / 2) (1 / 10)
    f 5 < f 2 ∧ f 5 < f 8 ∧
      ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ m₁ < 5 ∧ 5 < m₂ ∧ IsLocalMax f m₁ ∧ IsLocalMax f m₂ := by
  intro f
  have hα : (0 : ℝ) < 13 / 100 := by norm_num
  have hβ : (0 : ℝ) < 2 := by norm_num
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hq : (0 : ℝ) < 1 / 10 := by norm_num
  let C : ℝ := Real.Gamma (1 / 2 + 1 / 10) / (Real.Gamma (1 / 2) * Real.Gamma (1 / 10))
  have hGp := Real.Gamma_pos_of_pos hp
  have hGq := Real.Gamma_pos_of_pos hq
  have hGpq := Real.Gamma_pos_of_pos (add_pos hp hq)
  have hC_pos : 0 < C := by positivity
  have hf_sq : ∀ {x : ℝ}, 0 < x →
      (f x / C) ^ 2 = (13 / 100 + 2 / x ^ 2) ^ 2 * Real.exp (fwExponent (13 / 100) 2 x) ^ 2 *
        Real.exp (-(1 / 5) * Real.exp (fwExponent (13 / 100) 2 x)) /
        (1 - Real.exp (-Real.exp (fwExponent (13 / 100) 2 x))) := by
    intro x hx
    have hfx : f x = C * (13 / 100 + 2 / x ^ 2) * Real.exp (fwExponent (13 / 100) 2 x) *
        Real.exp (-(1 / 10) * Real.exp (fwExponent (13 / 100) 2 x)) *
        (1 - Real.exp (-Real.exp (fwExponent (13 / 100) 2 x))) ^ (1 / 2 - 1 : ℝ) :=
      bfwPDFReal_of_pos hα hβ hp hq hx
    rw [hfx]
    let z := Real.exp (fwExponent (13 / 100) 2 x)
    have h1m : 0 < 1 - Real.exp (-z) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos _)))
    have hrpow_sq : ((1 - Real.exp (-z)) ^ (1 / 2 - 1 : ℝ)) ^ 2 = (1 - Real.exp (-z))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1m.le]
      norm_num [Real.rpow_neg_one]
    have hexp_sq : Real.exp (-(1 / 10) * z) ^ 2 = Real.exp (-(1 / 5) * z) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hC_ne : C ≠ 0 := hC_pos.ne'
    calc (C * (13 / 100 + 2 / x ^ 2) * z * Real.exp (-(1 / 10) * z) *
            (1 - Real.exp (-z)) ^ (1 / 2 - 1 : ℝ) / C) ^ 2
        = (13 / 100 + 2 / x ^ 2) ^ 2 * z ^ 2 * Real.exp (-(1 / 10) * z) ^ 2 *
            ((1 - Real.exp (-z)) ^ (1 / 2 - 1 : ℝ)) ^ 2 := by
          field_simp [hC_ne]
      _ = (13 / 100 + 2 / x ^ 2) ^ 2 * z ^ 2 * Real.exp (-(1 / 5) * z) /
            (1 - Real.exp (-z)) := by
          rw [hexp_sq, hrpow_sq]; ring
  -- Upper bound on (f 5 / C)^2 < 805 / 10000
  have hf5_sq : (f 5 / C) ^ 2 < 805 / 10000 := by
    rw [hf_sq (by norm_num : (0 : ℝ) < 5)]
    have hu5 : fwExponent (13 / 100) 2 5 = 1 / 4 := by rw [fwExponent_def]; norm_num
    rw [hu5]
    rcases exp_bound_1_4 with ⟨hz_lo, hz_hi⟩
    let z := Real.exp (1 / 4 : ℝ)
    have hz_pos : 0 < z := Real.exp_pos _
    have he_z5 : 1 + (32 / 25 : ℝ) / 5 + ((32 / 25 : ℝ) / 5) ^ 2 / 2 ≤ Real.exp (z / 5) := by
      have h1 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ z / 5) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
      norm_num at h1
      have h2 : (32 / 25 : ℝ) / 5 ≤ z / 5 := by linarith
      nlinarith
    have hexp_neg_z5 : Real.exp (-(1 / 5) * z) ≤ 1 / (1 + (32 / 25 : ℝ) / 5 +
        ((32 / 25 : ℝ) / 5) ^ 2 / 2) := by
      rw [show -(1 / 5) * z = -(z / 5) by ring, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) he_z5
    have he_z : 7 / 2 ≤ Real.exp z := by
      have h1 := Real.sum_le_exp_of_nonneg hz_pos.le 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
      norm_num at h1
      have hz3 : (32 / 25 : ℝ) ^ 3 ≤ z ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hz_lo 3
      have hz4 : (32 / 25 : ℝ) ^ 4 ≤ z ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hz_lo 4
      nlinarith
    have h1m_lo : 5 / 7 ≤ 1 - Real.exp (-z) := by
      rw [Real.exp_neg]
      have hinv : (Real.exp z)⁻¹ ≤ 2 / 7 := by
        rw [inv_eq_one_div]
        exact (one_div_le_one_div_of_le (by norm_num) he_z).trans_eq (by norm_num)
      linarith
    have h1m_inv : (1 - Real.exp (-z))⁻¹ ≤ 7 / 5 := by
      rw [inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by norm_num) h1m_lo).trans_eq (by norm_num)
    have hnum : (13 / 100 + 2 / (5 : ℝ) ^ 2) ^ 2 * z ^ 2 * Real.exp (-(1 / 5) * z) ≤
        (21 / 100) ^ 2 * (129 / 100) ^ 2 *
          (1 / (1 + (32 / 25 : ℝ) / 5 + ((32 / 25 : ℝ) / 5) ^ 2 / 2)) := by
      have ha5 : (13 / 100 + 2 / (5 : ℝ) ^ 2) ^ 2 = (21 / 100 : ℝ) ^ 2 := by norm_num
      rw [ha5]
      have hz2 : z ^ 2 ≤ (129 / 100) ^ 2 := by nlinarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hz2 (by norm_num)) hexp_neg_z5
        (Real.exp_nonneg _) (by norm_num)
    calc (13 / 100 + 2 / (5 : ℝ) ^ 2) ^ 2 * z ^ 2 * Real.exp (-(1 / 5) * z) /
            (1 - Real.exp (-z))
        = (13 / 100 + 2 / (5 : ℝ) ^ 2) ^ 2 * z ^ 2 * Real.exp (-(1 / 5) * z) *
            (1 - Real.exp (-z))⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((21 / 100) ^ 2 * (129 / 100) ^ 2 *
            (1 / (1 + (32 / 25 : ℝ) / 5 + ((32 / 25 : ℝ) / 5) ^ 2 / 2))) * (7 / 5) :=
          mul_le_mul hnum h1m_inv (inv_nonneg.mpr (by linarith)) (by norm_num)
      _ < 805 / 10000 := by norm_num
  -- Lower bound on (f 2 / C)^2 > 16 / 100
  have hf2_sq : 16 / 100 < (f 2 / C) ^ 2 := by
    rw [hf_sq (by norm_num : (0 : ℝ) < 2)]
    have hu2 : fwExponent (13 / 100) 2 2 = -(37 / 50) := by rw [fwExponent_def]; norm_num
    rw [hu2]
    rcases exp_bound_37_50 with ⟨he_lo, he_hi⟩
    let z := Real.exp (-(37 / 50 : ℝ))
    have hz_pos : 0 < z := Real.exp_pos _
    have hz_lo : 100 / 211 ≤ z := by
      rw [show z = (Real.exp (37 / 50 : ℝ))⁻¹ from Real.exp_neg _, inv_eq_one_div]
      exact (by norm_num : (100 / 211 : ℝ) = 1 / (211 / 100)).trans_le
        (one_div_le_one_div_of_le (Real.exp_pos _) he_hi)
    have hz_hi : z ≤ 100 / 201 := by
      rw [show z = (Real.exp (37 / 50 : ℝ))⁻¹ from Real.exp_neg _, inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by norm_num) he_lo).trans_eq (by norm_num)
    have h1m_le_z : 1 - Real.exp (-z) ≤ z := by linarith [Real.add_one_le_exp (-z)]
    have h1m_pos : 0 < 1 - Real.exp (-z) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz_pos))
    have he_z5_hi : Real.exp (z / 5) ≤ 112 / 100 := by
      have h1 := Real.exp_bound' (by positivity : 0 ≤ z / 5) (by linarith : z / 5 ≤ 1)
        (by decide : 0 < 2)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
      norm_num at h1
      nlinarith
    have hexp_neg_z5_lo : 100 / 112 ≤ Real.exp (-(1 / 5) * z) := by
      rw [show -(1 / 5) * z = -(z / 5) by ring, Real.exp_neg, inv_eq_one_div]
      exact (by norm_num : (100 / 112 : ℝ) = 1 / (112 / 100)).trans_le
        (one_div_le_one_div_of_le (Real.exp_pos _) he_z5_hi)
    have hdiv_ge : z ≤ z ^ 2 / (1 - Real.exp (-z)) := by
      rw [le_div_iff₀ h1m_pos]
      nlinarith
    calc (16 / 100 : ℝ) < (63 / 100) ^ 2 * (100 / 211) * (100 / 112) := by norm_num
      _ ≤ (13 / 100 + 2 / (2 : ℝ) ^ 2) ^ 2 * (z ^ 2 / (1 - Real.exp (-z))) *
            Real.exp (-(1 / 5) * z) := by
          have ha2 : (13 / 100 + 2 / (2 : ℝ) ^ 2) ^ 2 = (63 / 100 : ℝ) ^ 2 := by norm_num
          rw [ha2]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hz_lo.trans hdiv_ge) (by norm_num))
            hexp_neg_z5_lo (by norm_num) (by positivity)
      _ = (13 / 100 + 2 / (2 : ℝ) ^ 2) ^ 2 * z ^ 2 * Real.exp (-(1 / 5) * z) /
            (1 - Real.exp (-z)) := by ring
  -- Lower bound on (f 8 / C)^2 > 806 / 10000
  have hf8_sq : 806 / 10000 < (f 8 / C) ^ 2 := by
    rw [hf_sq (by norm_num : (0 : ℝ) < 8)]
    have hu8 : fwExponent (13 / 100) 2 8 = 79 / 100 := by rw [fwExponent_def]; norm_num
    rw [hu8]
    rcases exp_bound_79_100 with ⟨hz_lo, hz_hi⟩
    let z := Real.exp (79 / 100 : ℝ)
    have hz_pos : 0 < z := Real.exp_pos _
    have h1m_pos : 0 < 1 - Real.exp (-z) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz_pos))
    have h1m_le_one : 1 - Real.exp (-z) ≤ 1 := by linarith [Real.exp_pos (-z)]
    have he_z5_hi : Real.exp (z / 5) ≤ 1559 / 1000 := by
      have h1 := Real.exp_bound' (by positivity : 0 ≤ z / 5) (by linarith : z / 5 ≤ 1)
        (by decide : 0 < 3)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
      norm_num at h1
      have h2 : z / 5 ≤ 221 / 500 := by linarith
      nlinarith
    have hexp_neg_z5_lo : 1000 / 1559 ≤ Real.exp (-(1 / 5) * z) := by
      rw [show -(1 / 5) * z = -(z / 5) by ring, Real.exp_neg, inv_eq_one_div]
      exact (by norm_num : (1000 / 1559 : ℝ) = 1 / (1559 / 1000)).trans_le
        (one_div_le_one_div_of_le (Real.exp_pos _) he_z5_hi)
    have hnum_ge : (129 / 800) ^ 2 * (11 / 5) ^ 2 * (1000 / 1559) ≤
        (13 / 100 + 2 / (8 : ℝ) ^ 2) ^ 2 * z ^ 2 * Real.exp (-(1 / 5) * z) := by
      have ha8 : (13 / 100 + 2 / (8 : ℝ) ^ 2) ^ 2 = (129 / 800 : ℝ) ^ 2 := by norm_num
      rw [ha8]
      have hz2 : (11 / 5 : ℝ) ^ 2 ≤ z ^ 2 := by nlinarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hz2 (by norm_num)) hexp_neg_z5_lo
        (by norm_num) (by positivity)
    calc (806 / 10000 : ℝ) < (129 / 800) ^ 2 * (11 / 5) ^ 2 * (1000 / 1559) := by norm_num
      _ ≤ (13 / 100 + 2 / (8 : ℝ) ^ 2) ^ 2 * z ^ 2 * Real.exp (-(1 / 5) * z) / 1 := by
          simpa using hnum_ge
      _ ≤ (13 / 100 + 2 / (8 : ℝ) ^ 2) ^ 2 * z ^ 2 * Real.exp (-(1 / 5) * z) /
            (1 - Real.exp (-z)) :=
          div_le_div_of_nonneg_left (by positivity) h1m_pos h1m_le_one
  have hf5_lt_f2 : f 5 < f 2 := by
    have hsq : (f 5 / C) ^ 2 < (f 2 / C) ^ 2 := by linarith
    have hf5_nn : 0 ≤ f 5 / C := div_nonneg (bfwPDFReal_nonneg _ _ _ _ _) hC_pos.le
    have hf2_nn : 0 ≤ f 2 / C := div_nonneg (bfwPDFReal_nonneg _ _ _ _ _) hC_pos.le
    have hlt : f 5 / C < f 2 / C := by nlinarith
    exact (div_lt_div_iff_of_pos_right hC_pos).mp hlt
  have hf5_lt_f8 : f 5 < f 8 := by
    have hsq : (f 5 / C) ^ 2 < (f 8 / C) ^ 2 := by linarith
    have hf5_nn : 0 ≤ f 5 / C := div_nonneg (bfwPDFReal_nonneg _ _ _ _ _) hC_pos.le
    have hf8_nn : 0 ≤ f 8 / C := div_nonneg (bfwPDFReal_nonneg _ _ _ _ _) hC_pos.le
    have hlt : f 5 / C < f 8 / C := by nlinarith
    exact (div_lt_div_iff_of_pos_right hC_pos).mp hlt
  refine ⟨hf5_lt_f2, hf5_lt_f8, ?_⟩
  -- Left local maximum on (0, 5) using boundary decay at 0⁺
  have hf2_pos : 0 < f 2 := bfwPDFReal_pos hα hβ hp hq two_pos
  have h0_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < f 2 :=
    (tendsto_bfwPDFReal_nhdsGT_zero hα hβ hp hq).eventually (gt_mem_nhds hf2_pos)
  rw [eventually_nhdsWithin_iff] at h0_ev
  rcases Metric.eventually_nhds_iff.mp h0_ev with ⟨δ, hδ_pos, hδ⟩
  let a : ℝ := min 1 (δ / 2)
  have ha_pos : 0 < a := lt_min one_pos (half_pos hδ_pos)
  have ha_lt_two : a < 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hfa_lt_f2 : f a < f 2 := by
    have haδ : dist a 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    exact hδ haδ ha_pos
  have hcont1 : ContinuousOn f (Icc a 5) :=
    (continuousOn_bfwPDFReal _ _ _ _).mono (fun x hx ↦ ha_pos.trans_le hx.1)
  rcases isCompact_Icc.exists_isMaxOn ⟨2, ha_lt_two.le, by norm_num⟩ hcont1 with
    ⟨m₁, hm₁_mem, hm₁_max⟩
  have hf2_le_m₁ : f 2 ≤ f m₁ := hm₁_max ⟨ha_lt_two.le, by norm_num⟩
  have hm₁_ne_a : m₁ ≠ a := fun h ↦ (h ▸ hfa_lt_f2).not_ge hf2_le_m₁
  have hm₁_ne_5 : m₁ ≠ 5 := fun h ↦ (h ▸ hf5_lt_f2).not_ge hf2_le_m₁
  have hm₁_Ioo : m₁ ∈ Ioo a 5 :=
    ⟨lt_of_le_of_ne hm₁_mem.1 hm₁_ne_a.symm, lt_of_le_of_ne hm₁_mem.2 hm₁_ne_5⟩
  have hm₁_loc : IsLocalMax f m₁ := by
    filter_upwards [Ioo_mem_nhds hm₁_Ioo.1 hm₁_Ioo.2] with x hx
    exact hm₁_max ⟨hx.1.le, hx.2.le⟩
  -- Right local maximum on (5, ∞) using boundary decay at +∞
  have hf8_pos : 0 < f 8 := bfwPDFReal_pos hα hβ hp hq (by norm_num)
  have htop_ev : ∀ᶠ x in atTop, f x < f 8 :=
    (tendsto_bfwPDFReal_atTop hα hβ hp hq).eventually (gt_mem_nhds hf8_pos)
  rcases Filter.eventually_atTop.mp htop_ev with ⟨B, hB⟩
  let b : ℝ := max 9 B
  have h8_lt_b : 8 < b := (by norm_num : (8 : ℝ) < 9).trans_le (le_max_left _ _)
  have hfb_lt_f8 : f b < f 8 := hB b (le_max_right _ _)
  have hcont2 : ContinuousOn f (Icc 5 b) :=
    (continuousOn_bfwPDFReal _ _ _ _).mono (fun x hx ↦ (by norm_num : (0 : ℝ) < 5).trans_le hx.1)
  rcases isCompact_Icc.exists_isMaxOn ⟨8, by norm_num, h8_lt_b.le⟩ hcont2 with
    ⟨m₂, hm₂_mem, hm₂_max⟩
  have hf8_le_m₂ : f 8 ≤ f m₂ := hm₂_max ⟨by norm_num, h8_lt_b.le⟩
  have hm₂_ne_5 : m₂ ≠ 5 := fun h ↦ (h ▸ hf5_lt_f8).not_ge hf8_le_m₂
  have hm₂_ne_b : m₂ ≠ b := fun h ↦ (h ▸ hfb_lt_f8).not_ge hf8_le_m₂
  have hm₂_Ioo : m₂ ∈ Ioo 5 b :=
    ⟨lt_of_le_of_ne hm₂_mem.1 hm₂_ne_5.symm, lt_of_le_of_ne hm₂_mem.2 hm₂_ne_b⟩
  have hm₂_loc : IsLocalMax f m₂ := by
    filter_upwards [Ioo_mem_nhds hm₂_Ioo.1 hm₂_Ioo.2] with x hx
    exact hm₂_max ⟨hx.1.le, hx.2.le⟩
  exact ⟨m₁, m₂, ha_pos.trans hm₁_Ioo.1, hm₁_Ioo.2, hm₂_Ioo.1, hm₁_loc, hm₂_loc⟩

end Papers.arxiv_1703_05757
