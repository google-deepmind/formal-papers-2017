module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijin Pan, Cunhua Pan, Zhaohui Yang, Ming
   Chen, "Resource Allocation for D2D Communications Underlaying a NOMA-Based Cellular Network",
   arXiv:1710.05149 (v1), https://arxiv.org/abs/1710.05149. Original paper copyright (c) 2017
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_05149.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concavity of Reduced D2D Rate and Convexity of Perspective Problem $\mathcal{P}3$

Formalization of the convexity analysis in Section III.B of `arXiv:1710.05149v1`:

1. **Parameter positivity & bound nonnegativity**: `gammaWeight_pos`, `dCoeff_pos`, `eCoeff_pos`,
   and `maxD2dPowerBound_nonneg`.
2. **Monotonicity & strict concavity of `reducedD2dRate`**: `reducedD2dRate_zero`,
   `reducedD2dRate_nonneg`, `strictMonoOn_reducedD2dRate`, `monotoneOn_reducedD2dRate`,
   `strictConcaveOn_reducedD2dRate`, and `concaveOn_reducedD2dRate`.
3. **Perspective concavity & convexity of $\mathcal{P}3$**: `perspectiveD2dRate_of_pos`,
   `perspectiveD2dRate_zero_left`, `perspectiveD2dRate_mul_of_nonneg`,
   `concaveOn_perspectiveD2dRate_openCone`, `concaveOn_perspectiveD2dRate_triangle`,
   `convex_p3FeasibleSet`, and `concaveOn_p3Objective`.
4. **Relaxation bridge $\mathcal{P}2 \to \mathcal{P}3$**: `isP3Feasible_of_isP2Feasible` and
   `p3Objective_eq_p2Objective_of_isP2Feasible`.

## Main declarations

- `Papers.arxiv_1710_05149.NomaD2dSystem.gammaWeight_pos`
- `Papers.arxiv_1710_05149.NomaD2dSystem.dCoeff_pos`
- `Papers.arxiv_1710_05149.NomaD2dSystem.eCoeff_pos`
- `Papers.arxiv_1710_05149.NomaD2dSystem.maxD2dPowerBound_nonneg`
- `Papers.arxiv_1710_05149.NomaD2dSystem.reducedD2dRate_zero`
- `Papers.arxiv_1710_05149.NomaD2dSystem.reducedD2dRate_nonneg`
- `Papers.arxiv_1710_05149.NomaD2dSystem.strictMonoOn_reducedD2dRate`
- `Papers.arxiv_1710_05149.NomaD2dSystem.monotoneOn_reducedD2dRate`
- `Papers.arxiv_1710_05149.NomaD2dSystem.strictConcaveOn_reducedD2dRate`
- `Papers.arxiv_1710_05149.NomaD2dSystem.concaveOn_reducedD2dRate`
- `Papers.arxiv_1710_05149.NomaD2dSystem.perspectiveD2dRate_of_pos`
- `Papers.arxiv_1710_05149.NomaD2dSystem.perspectiveD2dRate_zero_left`
- `Papers.arxiv_1710_05149.NomaD2dSystem.concaveOn_perspectiveD2dRate_openCone`
- `Papers.arxiv_1710_05149.NomaD2dSystem.concaveOn_perspectiveD2dRate_triangle`
- `Papers.arxiv_1710_05149.NomaD2dSystem.convex_p3FeasibleSet`
- `Papers.arxiv_1710_05149.NomaD2dSystem.concaveOn_p3Objective`
- `Papers.arxiv_1710_05149.NomaD2dSystem.isP3Feasible_of_isP2Feasible`
- `Papers.arxiv_1710_05149.NomaD2dSystem.p3Objective_eq_p2Objective_of_isP2Feasible`

## Source correspondence

Corresponds to `Final_2017_09_27_NOMA_D2D_Uderlay_RA_Onecolumn.tex`
(`arXiv:1710.05149v1`, Section III.B, lines 270–283):
- Eq. `(24)` (`\label{Rkn}`, lines 253–256) and lines 270–271: strict concavity and monotonicity
  of $R^n_k(q^n_k)$ on $[0, \infty)$.
- Eqs. `(26a)`–`(26c)` (`\label{P3obj}`, lines 275–283):
  perspective concavity of $\alpha^n_k R^n_k(x^n_k / \alpha^n_k)$ on the triangular domain
  $0 \le x^n_k \le \alpha^n_k Q^n_k$, $\alpha^n_k \ge 0$, and convexity of problem $\mathcal{P}3$.

All proofs use standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1710_05149

namespace NomaD2dSystem

variable {N M K : ℕ}

/-! ### 1. Parameter Positivity and Power Upper-Bound Nonnegativity -/

/-- Each cumulative NOMA rate-weight factor `\Gamma^n_j` is strictly positive. -/
theorem gammaWeight_pos (sys : NomaD2dSystem N M K) (n : Fin N) (j : Fin M) :
    0 < sys.gammaWeight n j := by
  rw [sys.gammaWeight_def n j]
  have h1 : (0 : ℝ) < (2 : ℝ) ^
      (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ l < j), sys.minCuRate n l) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (1 : ℝ) < (2 : ℝ) ^ sys.minCuRate n j :=
    Real.one_lt_rpow (by norm_num) (sys.minCuRate_pos n j)
  exact mul_pos h1 (by linarith)

/-- Under positive BS-to-D2D interference gain and positive weighted D2D-to-CU interference,
the reduced rate numerator coefficient `d^n_k` is strictly positive. -/
theorem dCoeff_pos (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hg : 0 < sys.bsToD2dGain n k) (hint : sys.hasD2dToCuInterf n k) :
    0 < sys.dCoeff n k := by
  rw [sys.dCoeff_def n k]
  rw [sys.hasD2dToCuInterf_iff n k] at hint
  exact div_pos (sys.d2dGain_pos n k) (mul_pos hg hint)

/-- Under positive BS-to-D2D interference gain and positive weighted D2D-to-CU interference,
the reduced rate denominator offset `e^n_k` is strictly positive. -/
theorem eCoeff_pos (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hg : 0 < sys.bsToD2dGain n k) (hint : sys.hasD2dToCuInterf n k) :
    0 < sys.eCoeff n k := by
  rw [sys.eCoeff_def n k]
  rw [sys.hasD2dToCuInterf_iff n k] at hint
  have hsum : 0 ≤ ∑ j : Fin M, sys.gammaWeight n j * sys.deltaCoeff n j := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [sys.deltaCoeff_def n j]
    exact mul_nonneg (sys.gammaWeight_pos n j).le
      (div_nonneg sys.noisePower_pos.le (sys.cuGain_pos n j).le)
  have hnum : 0 < sys.bsToD2dGain n k *
      ∑ j : Fin M, sys.gammaWeight n j * sys.deltaCoeff n j + sys.noisePower := by
    have hmul : 0 ≤ sys.bsToD2dGain n k *
        ∑ j : Fin M, sys.gammaWeight n j * sys.deltaCoeff n j :=
      mul_nonneg hg.le hsum
    linarith [sys.noisePower_pos]
  exact div_pos hnum (mul_pos hg hint)

/-- Each active SIC pair bound in `SicBoundSet` is nonnegative because `\Delta^n_{r+1} \le
\Delta^n_r` by SIC decoding gain monotonicity. -/
private lemma sicPairBound_nonneg_of_mem (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K)
    {r : Fin (M - 1)} (hr : r ∈ sys.SicBoundSet n k) :
    0 ≤ sys.sicPairBound n k r := by
  rw [sys.sicBoundSet_def n k, Finset.mem_filter] at hr
  rcases hr with ⟨_, hxi⟩
  rw [sys.sicPairBound_def n k r]
  have hgain : sys.cuGain n ⟨r.1, by omega⟩ ≤ sys.cuGain n ⟨r.1 + 1, by omega⟩ :=
    sys.cuGain_mono n (Fin.mk_le_mk.mpr (Nat.le_succ r.1))
  have hdelta : sys.deltaCoeff n ⟨r.1 + 1, by omega⟩ ≤ sys.deltaCoeff n ⟨r.1, by omega⟩ := by
    rw [sys.deltaCoeff_def, sys.deltaCoeff_def]
    exact div_le_div_of_nonneg_left sys.noisePower_pos.le
      (sys.cuGain_pos n ⟨r.1, by omega⟩) hgain
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hdelta) (sub_nonpos.mpr hxi.le)

/-- The effective per-subchannel D2D transmit power upper bound `Q^n_k` is always nonnegative. -/
theorem maxD2dPowerBound_nonneg (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) :
    0 ≤ sys.maxD2dPowerBound n k := by
  rw [sys.maxD2dPowerBound_def n k]
  split_ifs with hint hne₁ hne₂
  · refine le_min (le_max_left 0 _) ?_
    rw [Finset.le_inf'_iff]
    intro r hr
    exact sys.sicPairBound_nonneg_of_mem n k hr
  · exact le_max_left 0 _
  · refine le_min sys.maxD2dPower_pos.le ?_
    rw [Finset.le_inf'_iff]
    intro r hr
    exact sys.sicPairBound_nonneg_of_mem n k hr
  · exact sys.maxD2dPower_pos.le

/-! ### 2. Monotonicity and Strict Concavity of the Reduced D2D Rate -/

/-- The reduced D2D rate vanishes at zero transmit power: `R^n_k(0) = 0`. -/
theorem reducedD2dRate_zero (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) :
    sys.reducedD2dRate n k 0 = 0 := by
  rw [sys.reducedD2dRate_def n k 0]
  simp

/-- The reduced D2D rate `R^n_k(q)` is nonnegative for `q \ge 0` when `d^n_k \ge 0` and
`e^n_k > 0`. -/
theorem reducedD2dRate_nonneg (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 ≤ sys.dCoeff n k) (he : 0 < sys.eCoeff n k) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ sys.reducedD2dRate n k q := by
  rw [sys.reducedD2dRate_def n k q]
  refine Real.logb_nonneg (by norm_num) ?_
  have hfrac : 0 ≤ sys.dCoeff n k * q / (q + sys.eCoeff n k) :=
    div_nonneg (mul_nonneg hd hq) (by linarith)
  linarith

/-- For `d^n_k > 0` and `e^n_k > 0`, the reduced D2D rate `R^n_k(q)` is strictly increasing on
`[0, \infty)`. -/
theorem strictMonoOn_reducedD2dRate (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) :
    StrictMonoOn (sys.reducedD2dRate n k) (Set.Ici 0) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  rw [Set.mem_Ici] at hq₁ hq₂
  rw [sys.reducedD2dRate_def n k q₁, sys.reducedD2dRate_def n k q₂]
  have hpos₁ : 0 < 1 + sys.dCoeff n k * q₁ / (q₁ + sys.eCoeff n k) := by
    have hfrac : 0 ≤ sys.dCoeff n k * q₁ / (q₁ + sys.eCoeff n k) :=
      div_nonneg (mul_nonneg hd.le hq₁) (by linarith)
    linarith
  have hfrac_lt :
      sys.dCoeff n k * q₁ / (q₁ + sys.eCoeff n k) <
        sys.dCoeff n k * q₂ / (q₂ + sys.eCoeff n k) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have hmul : sys.dCoeff n k * sys.eCoeff n k * q₁ <
        sys.dCoeff n k * sys.eCoeff n k * q₂ :=
      mul_lt_mul_of_pos_left hlt (mul_pos hd he)
    linarith
  exact Real.logb_lt_logb (by norm_num) hpos₁ (by linarith)

/-- For `d^n_k > 0` and `e^n_k > 0`, the reduced D2D rate `R^n_k(q)` is monotone on
`[0, \infty)`. -/
theorem monotoneOn_reducedD2dRate (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) :
    MonotoneOn (sys.reducedD2dRate n k) (Set.Ici 0) :=
  (sys.strictMonoOn_reducedD2dRate hd he).monotoneOn

/-- Derivative of `q \mapsto \log_2(1 + d q / (q + e))` for `d > 0`, `e > 0`, and `q \ge 0`. -/
private lemma hasDerivAt_logb_one_add_rat {d e q : ℝ} (hd : 0 < d) (he : 0 < e) (hq : 0 ≤ q) :
    HasDerivAt (fun t : ℝ ↦ Real.logb 2 (1 + d * t / (t + e)))
      ((d * e) / (Real.log 2 * (q + e) * ((d + 1) * q + e))) q := by
  have hqe : q + e ≠ 0 := by linarith
  have hrat : HasDerivAt (fun t : ℝ ↦ d * t / (t + e)) ((d * e) / (q + e) ^ 2) q := by
    have hnum : HasDerivAt (fun t : ℝ ↦ d * t) d q := by
      simpa using (hasDerivAt_id q).const_mul d
    have hden : HasDerivAt (fun t : ℝ ↦ t + e) 1 q :=
      (hasDerivAt_id q).add_const e
    convert hnum.div hden hqe using 1
    ring
  have harg : HasDerivAt (fun t : ℝ ↦ 1 + d * t / (t + e)) ((d * e) / (q + e) ^ 2) q :=
    hrat.const_add 1
  have harg_val : 1 + d * q / (q + e) = ((d + 1) * q + e) / (q + e) := by
    field_simp [hqe]
    ring
  have harg_ne : 1 + d * q / (q + e) ≠ 0 := by
    rw [harg_val]
    exact div_ne_zero (by positivity) hqe
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + d * t / (t + e)))
      (((d * e) / (q + e) ^ 2) / (1 + d * q / (q + e))) q :=
    harg.log harg_ne
  have hlogb : HasDerivAt (fun t : ℝ ↦ Real.logb 2 (1 + d * t / (t + e)))
      ((((d * e) / (q + e) ^ 2) / (1 + d * q / (q + e))) / Real.log 2) q := by
    simpa [Real.logb] using hlog.div_const (Real.log 2)
  convert hlogb using 1
  rw [harg_val]
  have hdqe : (d + 1) * q + e ≠ 0 := by positivity
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hqe, hdqe, hlog2]

/-- Derivative of `sys.reducedD2dRate n k` at any `q \ge 0` when `d^n_k > 0` and `e^n_k > 0`. -/
private lemma hasDerivAt_reducedD2dRate (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt (sys.reducedD2dRate n k)
      ((sys.dCoeff n k * sys.eCoeff n k) /
        (Real.log 2 * (q + sys.eCoeff n k) * ((sys.dCoeff n k + 1) * q + sys.eCoeff n k))) q := by
  have h := hasDerivAt_logb_one_add_rat hd he hq
  have hfun : (fun t : ℝ ↦ Real.logb 2 (1 + sys.dCoeff n k * t / (t + sys.eCoeff n k))) =
      sys.reducedD2dRate n k := by
    ext t
    rw [sys.reducedD2dRate_def n k t]
  rwa [hfun] at h

/-- For `d^n_k > 0` and `e^n_k > 0`, the reduced D2D rate `R^n_k(q)` is strictly concave on
`[0, \infty)` (Section III.B, line 271). -/
theorem strictConcaveOn_reducedD2dRate (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) :
    StrictConcaveOn ℝ (Set.Ici 0) (sys.reducedD2dRate n k) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) ?_ ?_
  · intro q hq
    exact (sys.hasDerivAt_reducedD2dRate hd he hq).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    intro q₁ hq₁ q₂ hq₂ hlt
    rw [Set.mem_Ioi] at hq₁ hq₂
    rw [(sys.hasDerivAt_reducedD2dRate hd he hq₁.le).deriv,
      (sys.hasDerivAt_reducedD2dRate hd he hq₂.le).deriv]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hden₁ : 0 < Real.log 2 * (q₁ + sys.eCoeff n k) *
        ((sys.dCoeff n k + 1) * q₁ + sys.eCoeff n k) := by positivity
    have hden_lt :
        Real.log 2 * (q₁ + sys.eCoeff n k) * ((sys.dCoeff n k + 1) * q₁ + sys.eCoeff n k) <
          Real.log 2 * (q₂ + sys.eCoeff n k) * ((sys.dCoeff n k + 1) * q₂ + sys.eCoeff n k) := by
      refine mul_lt_mul'' ?_ ?_ (by positivity) (by positivity)
      · exact mul_lt_mul_of_pos_left (by linarith) hlog2
      · have hpos : 0 < sys.dCoeff n k + 1 := by linarith
        linarith [mul_lt_mul_of_pos_left hlt hpos]
    exact div_lt_div_of_pos_left (mul_pos hd he) hden₁ hden_lt

/-- For `d^n_k > 0` and `e^n_k > 0`, the reduced D2D rate `R^n_k(q)` is concave on
`[0, \infty)`. -/
theorem concaveOn_reducedD2dRate (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) :
    ConcaveOn ℝ (Set.Ici 0) (sys.reducedD2dRate n k) :=
  (sys.strictConcaveOn_reducedD2dRate hd he).concaveOn

/-! ### 3. Perspective Concavity and Convexity of Problem $\mathcal{P}3$ -/

/-- For `\alpha > 0`, the perspective rate equals `\alpha R^n_k(x / \alpha)`. -/
theorem perspectiveD2dRate_of_pos (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K)
    {α : ℝ} (hα : 0 < α) (x : ℝ) :
    sys.perspectiveD2dRate n k α x = α * sys.reducedD2dRate n k (x / α) := by
  rw [sys.perspectiveD2dRate_def n k α x, TauCeti.realPerspective_of_pos _ hα]
  simp [smul_eq_mul, inv_mul_eq_div]

/-- At `\alpha = 0`, the perspective rate vanishes: `0 \cdot R^n_k(x / 0) = 0`. -/
theorem perspectiveD2dRate_zero_left (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) (x : ℝ) :
    sys.perspectiveD2dRate n k 0 x = 0 := by
  rw [sys.perspectiveD2dRate_def n k 0 x, TauCeti.realPerspective_zero_right]

/-- For `\alpha \ge 0`, evaluating the perspective rate at `x = \alpha q` recovers
`\alpha R^n_k(q)`. -/
theorem perspectiveD2dRate_mul_of_nonneg (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K)
    {α : ℝ} (hα : 0 ≤ α) (q : ℝ) :
    sys.perspectiveD2dRate n k α (α * q) = α * sys.reducedD2dRate n k q := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simp [sys.perspectiveD2dRate_zero_left]
  · rw [sys.perspectiveD2dRate_of_pos n k hpos, mul_div_cancel_left₀ _ hpos.ne']

/-- Concavity of the perspective D2D rate `(x, \alpha) \mapsto \alpha R^n_k(x / \alpha)` on the
open cone `\{\alpha > 0, x \ge 0\}`, deduced from `TauCeti.convexOn_realPerspective`. -/
theorem concaveOn_perspectiveD2dRate_openCone (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1}
      (fun p ↦ sys.perspectiveD2dRate n k p.2 p.1) := by
  have hconv_neg : ConvexOn ℝ (Set.Ici 0) (fun q ↦ -sys.reducedD2dRate n k q) :=
    neg_convexOn_iff.mpr (sys.concaveOn_reducedD2dRate hd he)
  have hpersp := TauCeti.convexOn_realPerspective hconv_neg
  have hset : {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Set.Ici 0} =
      {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, smul_eq_mul, and_congr_right_iff]
    intro hp2
    exact mul_nonneg_iff_of_pos_left (inv_pos.mpr hp2)
  have hfun : TauCeti.realPerspective (fun q ↦ -sys.reducedD2dRate n k q) =
      -(fun p : ℝ × ℝ ↦ sys.perspectiveD2dRate n k p.2 p.1) := by
    ext p
    simp only [Pi.neg_apply, sys.perspectiveD2dRate_def, TauCeti.realPerspective_def]
    split_ifs <;> ring
  rw [hset, hfun] at hpersp
  exact neg_convexOn_iff.mp hpersp

/-- Boundary case of Jensen's inequality on the triangular perspective region when the first
point has `\alpha_1 = 0` (forcing `(x_1, \alpha_1) = (0, 0)`). -/
private lemma perspectiveD2dRate_triangle_jensen_left_zero (sys : NomaD2dSystem N M K)
    (n : Fin N) (k : Fin K) {p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2 * sys.maxD2dPowerBound n k})
    (hp₂ : p₂ ∈ {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2 * sys.maxD2dPowerBound n k})
    (hp₁_zero : p₁.2 = 0) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    a * sys.perspectiveD2dRate n k p₁.2 p₁.1 + b * sys.perspectiveD2dRate n k p₂.2 p₂.1 ≤
      sys.perspectiveD2dRate n k (a • p₁ + b • p₂).2 (a • p₁ + b • p₂).1 := by
  have hp₁_x : p₁.1 = 0 := by
    have hle : p₁.1 ≤ 0 := by simpa [hp₁_zero] using hp₁.2.2
    linarith [hp₁.2.1]
  have hcomb₁ : (a • p₁ + b • p₂).1 = b * p₂.1 := by
    simp [hp₁_x]
  have hcomb₂ : (a • p₁ + b • p₂).2 = b * p₂.2 := by
    simp [hp₁_zero]
  rw [hp₁_zero, sys.perspectiveD2dRate_zero_left, mul_zero, zero_add, hcomb₁, hcomb₂]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [sys.perspectiveD2dRate_zero_left]
  · rcases eq_or_lt_of_le hp₂.1 with hp₂_zero | hp₂_pos
    · have hp₂_zero' : p₂.2 = 0 := hp₂_zero.symm
      have hp₂_x : p₂.1 = 0 := by
        have hle : p₂.1 ≤ 0 := by simpa [hp₂_zero'] using hp₂.2.2
        linarith [hp₂.2.1]
      rw [hp₂_zero', hp₂_x, mul_zero, sys.perspectiveD2dRate_zero_left, mul_zero]
    · have hprod_pos : 0 < b * p₂.2 := mul_pos hb_pos hp₂_pos
      rw [sys.perspectiveD2dRate_of_pos n k hp₂_pos,
        sys.perspectiveD2dRate_of_pos n k hprod_pos,
        mul_div_mul_left _ _ hb_pos.ne']
      ring_nf
      exact le_rfl

/-- Concavity of the perspective D2D rate `(x, \alpha) \mapsto \alpha R^n_k(x / \alpha)` on the
closed triangular region `\{(x, \alpha) \mid 0 \le \alpha,\ 0 \le x \le \alpha Q^n_k\}`
(Section III.B, line 282). -/
theorem concaveOn_perspectiveD2dRate_triangle (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2 * sys.maxD2dPowerBound n k}
      (fun p ↦ sys.perspectiveD2dRate n k p.2 p.1) := by
  refine ⟨?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp₁ hp₂ ⊢
    refine ⟨add_nonneg (mul_nonneg ha hp₁.1) (mul_nonneg hb hp₂.1),
      add_nonneg (mul_nonneg ha hp₁.2.1) (mul_nonneg hb hp₂.2.1), ?_⟩
    have h1 := mul_le_mul_of_nonneg_left hp₁.2.2 ha
    have h2 := mul_le_mul_of_nonneg_left hp₂.2.2 hb
    linarith
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    rcases eq_or_lt_of_le hp₁.1 with hp₁_zero | hp₁_pos
    · exact sys.perspectiveD2dRate_triangle_jensen_left_zero n k hp₁ hp₂ hp₁_zero.symm a hb
    · rcases eq_or_lt_of_le hp₂.1 with hp₂_zero | hp₂_pos
      · have hsym :=
          sys.perspectiveD2dRate_triangle_jensen_left_zero n k hp₂ hp₁ hp₂_zero.symm b ha
        rwa [add_comm, add_comm (b • p₂)] at hsym
      · have hcone := (sys.concaveOn_perspectiveD2dRate_openCone hd he).2
          ⟨hp₁_pos, hp₁.2.1⟩ ⟨hp₂_pos, hp₂.2.1⟩ ha hb hab
        exact hcone

/-- The feasible set of the relaxed resource allocation problem `\mathcal{P}3`
(Eqs. `(26a)`–`(26c)`) is convex. -/
theorem convex_p3FeasibleSet (sys : NomaD2dSystem N M K) :
    Convex ℝ sys.p3FeasibleSet := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [sys.mem_p3FeasibleSet_iff, sys.isP3Feasible_iff] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨hα₁, hx₁, hpow₁, hasg₁⟩
  rcases hp₂ with ⟨hα₂, hx₂, hpow₂, hasg₂⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k
    simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha (hα₁ n k).1) (mul_nonneg hb (hα₂ n k).1), ?_⟩
    nlinarith [(hα₁ n k).2, (hα₂ n k).2]
  · intro n k
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha (hx₁ n k).1) (mul_nonneg hb (hx₂ n k).1), ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hx₁ n k).2 ha
    have h2 := mul_le_mul_of_nonneg_left (hx₂ n k).2 hb
    linarith
  · intro k
    simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ n, p₁.2 n k + b * ∑ n, p₂.2 n k
        ≤ a * sys.maxD2dPower + b * sys.maxD2dPower :=
          add_le_add (mul_le_mul_of_nonneg_left (hpow₁ k) ha)
            (mul_le_mul_of_nonneg_left (hpow₂ k) hb)
      _ = (a + b) * sys.maxD2dPower := by ring
      _ = sys.maxD2dPower := by rw [hab, one_mul]
  · intro n
    simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ k, p₁.1 n k + b * ∑ k, p₂.1 n k
        ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hasg₁ n) ha)
            (mul_le_mul_of_nonneg_left (hasg₂ n) hb)
      _ = 1 := by linarith

/-- When all BS-to-D2D interference gains and weighted D2D-to-CU interferences are strictly
positive, the objective function of problem `\mathcal{P}3` (Eq. `(26a)`) is concave on its
feasible set (Section III.B, line 282). -/
theorem concaveOn_p3Objective (sys : NomaD2dSystem N M K)
    (hg : ∀ n k, 0 < sys.bsToD2dGain n k) (hint : ∀ n k, sys.hasD2dToCuInterf n k) :
    ConcaveOn ℝ sys.p3FeasibleSet (fun p ↦ sys.p3Objective p.1 p.2) := by
  refine ⟨sys.convex_p3FeasibleSet, ?_⟩
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [sys.mem_p3FeasibleSet_iff, sys.isP3Feasible_iff] at hp₁ hp₂
  rcases hp₁ with ⟨hα₁, hx₁, _, _⟩
  rcases hp₂ with ⟨hα₂, hx₂, _, _⟩
  simp only [sys.p3Objective_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
  have hd := sys.dCoeff_pos (hg n k) (hint n k)
  have he := sys.eCoeff_pos (hg n k) (hint n k)
  have hq₁ : (p₁.2 n k, p₁.1 n k) ∈
      {q : ℝ × ℝ | 0 ≤ q.2 ∧ 0 ≤ q.1 ∧ q.1 ≤ q.2 * sys.maxD2dPowerBound n k} :=
    ⟨(hα₁ n k).1, (hx₁ n k).1, (hx₁ n k).2⟩
  have hq₂ : (p₂.2 n k, p₂.1 n k) ∈
      {q : ℝ × ℝ | 0 ≤ q.2 ∧ 0 ≤ q.1 ∧ q.1 ≤ q.2 * sys.maxD2dPowerBound n k} :=
    ⟨(hα₂ n k).1, (hx₂ n k).1, (hx₂ n k).2⟩
  exact (sys.concaveOn_perspectiveD2dRate_triangle hd he).2 hq₁ hq₂ ha hb hab

/-! ### 4. Relaxation Bridge from $\mathcal{P}2$ to $\mathcal{P}3$ -/

/-- Any feasible solution `(\alpha, q)` of reduced problem `\mathcal{P}2` lifts via
`x^n_k = \alpha^n_k q^n_k` to a feasible solution `(\alpha, x)` of relaxed problem
`\mathcal{P}3`. -/
theorem isP3Feasible_of_isP2Feasible (sys : NomaD2dSystem N M K) {α q : Fin N → Fin K → ℝ}
    (h : sys.IsP2Feasible α q) :
    sys.IsP3Feasible α (fun n k ↦ α n k * q n k) := by
  rw [sys.isP2Feasible_iff] at h
  rcases h with ⟨hassign, hpow, hbnd⟩
  rw [channelAssignCond_iff] at hassign
  rcases hassign with ⟨hbin, hasg⟩
  rw [sys.isP3Feasible_iff]
  refine ⟨?_, ?_, hpow, hasg⟩
  · intro n k
    rcases hbin n k with h0 | h1
    · simp [h0]
    · simp [h1]
  · intro n k
    have hα0 : 0 ≤ α n k := by
      rcases hbin n k with h0 | h1
      · simp [h0]
      · simp [h1]
    exact ⟨mul_nonneg hα0 (hbnd n k).1, mul_le_mul_of_nonneg_left (hbnd n k).2 hα0⟩

/-- On any feasible point `(\alpha, q)` of `\mathcal{P}2`, the `\mathcal{P}3` objective evaluated
at `(\alpha, \alpha \cdot q)` equals the `\mathcal{P}2` objective at `(\alpha, q)`. -/
theorem p3Objective_eq_p2Objective_of_isP2Feasible (sys : NomaD2dSystem N M K)
    {α q : Fin N → Fin K → ℝ} (h : sys.IsP2Feasible α q) :
    sys.p3Objective α (fun n k ↦ α n k * q n k) = sys.p2Objective α q := by
  rw [sys.isP2Feasible_iff] at h
  rcases h with ⟨hassign, _, _⟩
  rw [channelAssignCond_iff] at hassign
  rcases hassign with ⟨hbin, _⟩
  rw [sys.p3Objective_def, sys.p2Objective_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hα0 : 0 ≤ α n k := by
    rcases hbin n k with h0 | h1
    · simp [h0]
    · simp [h1]
  exact sys.perspectiveD2dRate_mul_of_nonneg n k hα0 (q n k)

end NomaD2dSystem

end Papers.arxiv_1710_05149
