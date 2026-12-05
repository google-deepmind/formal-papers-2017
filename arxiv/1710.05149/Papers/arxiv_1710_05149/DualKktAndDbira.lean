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

public import Papers.arxiv_1710_05149.ConvexPerspective

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lagrangian KKT Optimality, Dual Subgradient Convergence, and DBIRA Algorithm

Formalization of Section III.B Lagrangian duality, Karush-Kuhn-Tucker (KKT) closed-form
subproblem solutions, projected dual subgradient convergence, and Algorithm 1 (DBIRA) global
optimality for `arXiv:1710.05149v1`:

1. **Reduced rate derivative & Lagrangian partial derivatives `(27)`–`(28)`**:
   `reducedD2dRateDeriv`, `hasDerivAt_reducedD2dRate_eq`, `reducedD2dRateDeriv_pos`,
   `strictAntiOn_reducedD2dRateDeriv`, `hasDerivAt_p3Lagrangian_auxPower`, and
   `hasDerivAt_p3Lagrangian_alpha`.
2. **KKT conditions `(29)`–`(33)` & closed-form Lagrangian maximization**:
   `reducedD2dRateDeriv_eq_iff_quadratic`, `kktQuadRoot_quadratic_eq`, `kktQuadRoot_gt_neg_div`,
   `reducedD2dRateDeriv_kktQuadRoot`, `optAuxPowerFactor_mem_Icc`,
   `kkt_auxPower_sign_trichotomy`, `optAuxPowerFactor_maximizes_surplus`, `marginalGainH_nonneg`,
   `marginalGainHPaper`, `marginalGainHPaper_eq_marginalGainH_of_lt_bound`,
   `dbiraAssignment_channelAssignCond`, `dbiraAssignment_unique_argmax`, `dualFunction`,
   `dbira_maximizes_partialLagrangian`, and weak duality `p3Objective_le_dualFunction`.
3. **Dual subgradient convergence `(34)` (`[Bertsimas-Weismantel, Proposition 6.3.1]`) & DBIRA
   global optimality (`Algorithm 1`)**:
   `dualFunction_subgradient`, `dualSubgradUpdate_dist_sq_le`, `dualSubgrad_best_gap_le`,
   `dbira_global_optimality_of_complementary_slackness`, and `sampleSystem_dbira_step_witness`.

## Main declarations

- `Papers.arxiv_1710_05149.NomaD2dSystem.reducedD2dRateDeriv`
- `Papers.arxiv_1710_05149.NomaD2dSystem.hasDerivAt_reducedD2dRate_eq`
- `Papers.arxiv_1710_05149.NomaD2dSystem.strictAntiOn_reducedD2dRateDeriv`
- `Papers.arxiv_1710_05149.NomaD2dSystem.hasDerivAt_p3Lagrangian_auxPower`
- `Papers.arxiv_1710_05149.NomaD2dSystem.hasDerivAt_p3Lagrangian_alpha`
- `Papers.arxiv_1710_05149.NomaD2dSystem.reducedD2dRateDeriv_eq_iff_quadratic`
- `Papers.arxiv_1710_05149.NomaD2dSystem.kktQuadRoot_quadratic_eq`
- `Papers.arxiv_1710_05149.NomaD2dSystem.reducedD2dRateDeriv_kktQuadRoot`
- `Papers.arxiv_1710_05149.NomaD2dSystem.optAuxPowerFactor_mem_Icc`
- `Papers.arxiv_1710_05149.NomaD2dSystem.kkt_auxPower_sign_trichotomy`
- `Papers.arxiv_1710_05149.NomaD2dSystem.optAuxPowerFactor_maximizes_surplus`
- `Papers.arxiv_1710_05149.NomaD2dSystem.marginalGainHPaper`
- `Papers.arxiv_1710_05149.NomaD2dSystem.marginalGainHPaper_eq_marginalGainH_of_lt_bound`
- `Papers.arxiv_1710_05149.NomaD2dSystem.dbiraAssignment_channelAssignCond`
- `Papers.arxiv_1710_05149.NomaD2dSystem.dbiraAssignment_unique_argmax`
- `Papers.arxiv_1710_05149.NomaD2dSystem.dualFunction`
- `Papers.arxiv_1710_05149.NomaD2dSystem.dbira_maximizes_partialLagrangian`
- `Papers.arxiv_1710_05149.NomaD2dSystem.p3Objective_le_dualFunction`
- `Papers.arxiv_1710_05149.NomaD2dSystem.dualFunction_subgradient`
- `Papers.arxiv_1710_05149.NomaD2dSystem.dualSubgradUpdate_dist_sq_le`
- `Papers.arxiv_1710_05149.NomaD2dSystem.dualSubgrad_best_gap_le`
- `Papers.arxiv_1710_05149.NomaD2dSystem.dbira_global_optimality_of_complementary_slackness`
- `Papers.arxiv_1710_05149.NomaD2dSystem.sampleSystem_dbira_step_witness`

## Source correspondence

Corresponds to `Final_2017_09_27_NOMA_D2D_Uderlay_RA_Onecolumn.tex`
(`arXiv:1710.05149v1`, Section III.B lines 284–350 and Section IV Algorithm 1 lines 365–380):
- Eqs. `(27)`–`(28)` (lines 285–294): `hasDerivAt_reducedD2dRate_eq`,
  `hasDerivAt_p3Lagrangian_auxPower`, `hasDerivAt_p3Lagrangian_alpha`.
- Eq. `(29)` (`\label{div2}`, lines 300–313): `kkt_auxPower_sign_trichotomy`.
- Eqs. `(30)`–`(31)` (`\label{Qua_Eq}`, lines 315–326):
  `reducedD2dRateDeriv_eq_iff_quadratic`, `kktQuadRoot_quadratic_eq`,
  `reducedD2dRateDeriv_kktQuadRoot`, `optAuxPowerFactor_maximizes_surplus`.
- Eqs. `(32)`–`(33)` (`\label{Opt_bkn}`, lines 327–341):
  `marginalGainHPaper`, `marginalGainHPaper_eq_marginalGainH_of_lt_bound`,
  `dbiraAssignment_channelAssignCond`, `dbiraAssignment_unique_argmax`,
  `dbira_maximizes_partialLagrangian`.
- Eq. `(34)` (`\label{lambda}`, lines 342–349) and `[Bertsimas-Weismantel, Proposition 6.3.1]`:
  `dualFunction_subgradient`, `dualSubgradUpdate_dist_sq_le`, `dualSubgrad_best_gap_le`.
- Algorithm 1 (`\label{alg1}`, lines 365–380):
  `dbira_global_optimality_of_complementary_slackness`, `sampleSystem_dbira_step_witness`.

All proofs use standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1710_05149

namespace NomaD2dSystem

variable {N M K : ℕ}

/-! ### 1. Derivative of Reduced D2D Rate and Lagrangian Partial Derivatives -/

/-- Closed-form derivative of the reduced single-variable D2D rate function. -/
@[expose] def reducedD2dRateDeriv (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K)
    (t : ℝ) : ℝ :=
  (sys.dCoeff n k * sys.eCoeff n k) /
    (Real.log 2 * (t + sys.eCoeff n k) * ((sys.dCoeff n k + 1) * t + sys.eCoeff n k))

/-- Definitional unfolding lemma for `reducedD2dRateDeriv`. -/
theorem reducedD2dRateDeriv_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) (t : ℝ) :
    sys.reducedD2dRateDeriv n k t =
      (sys.dCoeff n k * sys.eCoeff n k) /
        (Real.log 2 * (t + sys.eCoeff n k) *
          ((sys.dCoeff n k + 1) * t + sys.eCoeff n k)) := rfl

private lemma hasDerivAt_logb_one_add_rat_of_pos {d e u : ℝ} (hd : 0 < d) (he : 0 < e)
    (hu1 : 0 < u + e) (hu2 : 0 < (d + 1) * u + e) :
    HasDerivAt (fun t : ℝ ↦ Real.logb 2 (1 + d * t / (t + e)))
      ((d * e) / (Real.log 2 * (u + e) * ((d + 1) * u + e))) u := by
  have hue : u + e ≠ 0 := hu1.ne'
  have hdue : (d + 1) * u + e ≠ 0 := hu2.ne'
  have hrat : HasDerivAt (fun t : ℝ ↦ d * t / (t + e)) ((d * e) / (u + e) ^ 2) u := by
    have hnum : HasDerivAt (fun t : ℝ ↦ d * t) d u := by
      simpa using (hasDerivAt_id u).const_mul d
    have hden : HasDerivAt (fun t : ℝ ↦ t + e) 1 u :=
      (hasDerivAt_id u).add_const e
    convert hnum.div hden hue using 1
    ring
  have harg : HasDerivAt (fun t : ℝ ↦ 1 + d * t / (t + e)) ((d * e) / (u + e) ^ 2) u :=
    hrat.const_add 1
  have harg_val : 1 + d * u / (u + e) = ((d + 1) * u + e) / (u + e) := by
    field_simp [hue]
    ring
  have harg_ne : 1 + d * u / (u + e) ≠ 0 := by
    rw [harg_val]
    exact div_ne_zero hdue hue
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + d * t / (t + e)))
      (((d * e) / (u + e) ^ 2) / (1 + d * u / (u + e))) u :=
    harg.log harg_ne
  have hlogb : HasDerivAt (fun t : ℝ ↦ Real.logb 2 (1 + d * t / (t + e)))
      ((((d * e) / (u + e) ^ 2) / (1 + d * u / (u + e))) / Real.log 2) u := by
    simpa [Real.logb] using hlog.div_const (Real.log 2)
  convert hlogb using 1
  rw [harg_val]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hue, hdue, hlog2]

private lemma hasDerivAt_reducedD2dRate_of_pos (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) {t : ℝ}
    (ht1 : 0 < t + sys.eCoeff n k) (ht2 : 0 < (sys.dCoeff n k + 1) * t + sys.eCoeff n k) :
    HasDerivAt (sys.reducedD2dRate n k) (sys.reducedD2dRateDeriv n k t) t := by
  have h := hasDerivAt_logb_one_add_rat_of_pos hd he ht1 ht2
  have hfun : (fun s : ℝ ↦ Real.logb 2 (1 + sys.dCoeff n k * s / (s + sys.eCoeff n k))) =
      sys.reducedD2dRate n k := by
    ext s
    rw [sys.reducedD2dRate_def n k s]
  rwa [hfun, ← sys.reducedD2dRateDeriv_def n k t] at h

/-- Differentiability of `reducedD2dRate` at any nonnegative power ratio `t`. -/
theorem hasDerivAt_reducedD2dRate_eq (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (sys.reducedD2dRate n k) (sys.reducedD2dRateDeriv n k t) t :=
  sys.hasDerivAt_reducedD2dRate_of_pos hd he (by linarith) (by positivity)

/-- Strict positivity of `reducedD2dRateDeriv` for nonnegative power ratios. -/
theorem reducedD2dRateDeriv_pos (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) {t : ℝ} (ht : 0 ≤ t) :
    0 < sys.reducedD2dRateDeriv n k t := by
  rw [sys.reducedD2dRateDeriv_def n k t]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

private lemma strictAntiOn_reducedD2dRateDeriv_Ioi_neg_div (sys : NomaD2dSystem N M K)
    {n : Fin N} {k : Fin K} (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) :
    StrictAntiOn (sys.reducedD2dRateDeriv n k)
      (Set.Ioi (-(sys.eCoeff n k) / (sys.dCoeff n k + 1))) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [Set.mem_Ioi] at ht₁ ht₂
  rw [sys.reducedD2dRateDeriv_def n k t₁, sys.reducedD2dRateDeriv_def n k t₂]
  have hd1 : 0 < sys.dCoeff n k + 1 := by linarith
  have hlin₁ : 0 < (sys.dCoeff n k + 1) * t₁ + sys.eCoeff n k := by
    have hmul := mul_lt_mul_of_pos_left ht₁ hd1
    rw [mul_div_cancel₀ _ hd1.ne'] at hmul
    linarith
  have hlin₂ : 0 < (sys.dCoeff n k + 1) * t₂ + sys.eCoeff n k := by
    have hmul := mul_lt_mul_of_pos_left ht₂ hd1
    rw [mul_div_cancel₀ _ hd1.ne'] at hmul
    linarith
  have hte₁ : 0 < t₁ + sys.eCoeff n k := by
    have hmul : 0 < (sys.dCoeff n k + 1) * (t₁ + sys.eCoeff n k) := by
      linarith [mul_pos hd he]
    exact pos_of_mul_pos_right hmul hd1.le
  have hte₂ : 0 < t₂ + sys.eCoeff n k := by
    have hmul : 0 < (sys.dCoeff n k + 1) * (t₂ + sys.eCoeff n k) := by
      linarith [mul_pos hd he]
    exact pos_of_mul_pos_right hmul hd1.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden₁ : 0 < Real.log 2 * (t₁ + sys.eCoeff n k) *
      ((sys.dCoeff n k + 1) * t₁ + sys.eCoeff n k) := by positivity
  have hden_lt :
      Real.log 2 * (t₁ + sys.eCoeff n k) * ((sys.dCoeff n k + 1) * t₁ + sys.eCoeff n k) <
        Real.log 2 * (t₂ + sys.eCoeff n k) * ((sys.dCoeff n k + 1) * t₂ + sys.eCoeff n k) := by
    refine mul_lt_mul'' ?_ ?_ (by positivity) (by positivity)
    · exact mul_lt_mul_of_pos_left (by linarith) hlog2
    · linarith [mul_lt_mul_of_pos_left hlt hd1]
  exact div_lt_div_of_pos_left (mul_pos hd he) hden₁ hden_lt

/-- Strict decreasing monotonicity of `reducedD2dRateDeriv` on `[0, \infty)`. -/
theorem strictAntiOn_reducedD2dRateDeriv (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) :
    StrictAntiOn (sys.reducedD2dRateDeriv n k) (Set.Ici 0) := by
  refine (sys.strictAntiOn_reducedD2dRateDeriv_Ioi_neg_div hd he).mono ?_
  intro t ht
  rw [Set.mem_Ici] at ht
  rw [Set.mem_Ioi]
  have hneg : -(sys.eCoeff n k) / (sys.dCoeff n k + 1) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr he) (by linarith)
  linarith

private lemma p3Lagrangian_update_auxPower_sub (sys : NomaD2dSystem N M K)
    (α x : Fin N → Fin K → ℝ) (lam : Fin K → ℝ) (beta : Fin N → ℝ)
    (n : Fin N) (k : Fin K) (t : ℝ) :
    sys.p3Lagrangian α (Function.update x n (Function.update (x n) k t)) lam beta -
        sys.p3Lagrangian α (Function.update x n (Function.update (x n) k 0)) lam beta =
      sys.perspectiveD2dRate n k (α n k) t - sys.perspectiveD2dRate n k (α n k) 0 -
        lam k * t := by
  let xUpd : ℝ → Fin N → Fin K → ℝ :=
    fun s ↦ Function.update x n (Function.update (x n) k s)
  have hobj :
      sys.p3Objective α (xUpd t) - sys.p3Objective α (xUpd 0) =
        sys.perspectiveD2dRate n k (α n k) t - sys.perspectiveD2dRate n k (α n k) 0 := by
    rw [sys.p3Objective_def, sys.p3Objective_def, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k]
    · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single n]
      · simp [xUpd]
      · intro n' _ hn'
        simp [xUpd, hn']
      · intro hn
        exact absurd (Finset.mem_univ n) hn
    · intro k' _ hk'
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun n' _ ↦ ?_
      by_cases hn' : n' = n
      · subst hn'
        simp [xUpd, hk']
      · simp [xUpd, hn']
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hpow :
      (∑ j : Fin K, lam j * (sys.maxD2dPower - ∑ i : Fin N, xUpd t i j)) -
        (∑ j : Fin K, lam j * (sys.maxD2dPower - ∑ i : Fin N, xUpd 0 i j)) =
      -(lam k * t) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · have hinner : (∑ i : Fin N, xUpd t i k) - (∑ i : Fin N, xUpd 0 i k) = t := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single n]
        · simp [xUpd]
        · intro i _ hi
          simp [xUpd, hi]
        · intro hn
          exact absurd (Finset.mem_univ n) hn
      linear_combination -(lam k) * hinner
    · intro j _ hj
      have hinner : (∑ i : Fin N, xUpd t i j) = (∑ i : Fin N, xUpd 0 i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = n
        · subst hi
          simp [xUpd, hj]
        · simp [xUpd, hi]
      rw [hinner, sub_self]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [sys.p3Lagrangian_def, sys.p3Lagrangian_def]
  change (sys.p3Objective α (xUpd t) +
      ∑ j : Fin K, lam j * (sys.maxD2dPower - ∑ i : Fin N, xUpd t i j) +
      ∑ i : Fin N, beta i * (1 - ∑ j : Fin K, α i j)) -
    (sys.p3Objective α (xUpd 0) +
      ∑ j : Fin K, lam j * (sys.maxD2dPower - ∑ i : Fin N, xUpd 0 i j) +
      ∑ i : Fin N, beta i * (1 - ∑ j : Fin K, α i j)) = _
  linarith

/-- Partial derivative of the partial Lagrangian with respect to auxiliary D2D power `x^n_k`. -/
theorem hasDerivAt_p3Lagrangian_auxPower (sys : NomaD2dSystem N M K)
    (α x : Fin N → Fin K → ℝ) (lam : Fin K → ℝ) (beta : Fin N → ℝ)
    {n : Fin N} {k : Fin K} (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k)
    (hα : 0 < α n k) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    HasDerivAt
      (fun t : ℝ ↦ sys.p3Lagrangian α (Function.update x n (Function.update (x n) k t)) lam beta)
      (sys.reducedD2dRateDeriv n k (x₀ / α n k) - lam k) x₀ := by
  have hr : HasDerivAt (sys.reducedD2dRate n k)
      (sys.reducedD2dRateDeriv n k (x₀ / α n k)) (x₀ / α n k) :=
    sys.hasDerivAt_reducedD2dRate_eq hd he (div_nonneg hx₀ hα.le)
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / α n k) ((α n k)⁻¹) x₀ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x₀).mul_const ((α n k)⁻¹)
  have hcomp : HasDerivAt (sys.reducedD2dRate n k ∘ fun t : ℝ ↦ t / α n k)
      (sys.reducedD2dRateDeriv n k (x₀ / α n k) * (α n k)⁻¹) x₀ :=
    HasDerivAt.comp x₀ hr hdiv
  have hpersp : HasDerivAt (fun t : ℝ ↦ sys.perspectiveD2dRate n k (α n k) t)
      (sys.reducedD2dRateDeriv n k (x₀ / α n k)) x₀ := by
    have hmul : HasDerivAt (fun t : ℝ ↦ α n k * sys.reducedD2dRate n k (t / α n k))
        (α n k * (sys.reducedD2dRateDeriv n k (x₀ / α n k) * (α n k)⁻¹)) x₀ :=
      hcomp.const_mul (α n k)
    have hfun : (fun t : ℝ ↦ α n k * sys.reducedD2dRate n k (t / α n k)) =
        fun t : ℝ ↦ sys.perspectiveD2dRate n k (α n k) t := by
      ext t
      rw [sys.perspectiveD2dRate_of_pos n k hα t]
    have hcalc : α n k * (sys.reducedD2dRateDeriv n k (x₀ / α n k) * (α n k)⁻¹) =
        sys.reducedD2dRateDeriv n k (x₀ / α n k) := by
      field_simp [hα.ne']
    rw [hfun, hcalc] at hmul
    exact hmul
  have hlam : HasDerivAt (fun t : ℝ ↦ lam k * t) (lam k) x₀ := by
    simpa using (hasDerivAt_id x₀).const_mul (lam k)
  have hdiff : HasDerivAt
      (fun t : ℝ ↦ sys.perspectiveD2dRate n k (α n k) t -
        sys.perspectiveD2dRate n k (α n k) 0 - lam k * t)
      (sys.reducedD2dRateDeriv n k (x₀ / α n k) - lam k) x₀ :=
    (hpersp.sub_const (sys.perspectiveD2dRate n k (α n k) 0)).sub hlam
  let c₀ := sys.p3Lagrangian α (Function.update x n (Function.update (x n) k 0)) lam beta
  have htot := hdiff.add_const c₀
  have hfun :
      (fun t : ℝ ↦ sys.perspectiveD2dRate n k (α n k) t -
        sys.perspectiveD2dRate n k (α n k) 0 - lam k * t + c₀) =
      fun t : ℝ ↦
        sys.p3Lagrangian α (Function.update x n (Function.update (x n) k t)) lam beta := by
    ext t
    have hsub := sys.p3Lagrangian_update_auxPower_sub α x lam beta n k t
    dsimp [c₀]
    linarith
  rwa [hfun] at htot

private lemma p3Lagrangian_update_alpha_sub (sys : NomaD2dSystem N M K)
    (α x : Fin N → Fin K → ℝ) (lam : Fin K → ℝ) (beta : Fin N → ℝ)
    (n : Fin N) (k : Fin K) (a : ℝ) :
    sys.p3Lagrangian (Function.update α n (Function.update (α n) k a)) x lam beta -
        sys.p3Lagrangian (Function.update α n (Function.update (α n) k 0)) x lam beta =
      sys.perspectiveD2dRate n k a (x n k) - beta n * a := by
  let αUpd : ℝ → Fin N → Fin K → ℝ :=
    fun s ↦ Function.update α n (Function.update (α n) k s)
  have hobj :
      sys.p3Objective (αUpd a) x - sys.p3Objective (αUpd 0) x =
        sys.perspectiveD2dRate n k a (x n k) := by
    rw [sys.p3Objective_def, sys.p3Objective_def, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k]
    · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single n]
      · simp [αUpd, sys.perspectiveD2dRate_zero_left]
      · intro n' _ hn'
        simp [αUpd, hn']
      · intro hn
        exact absurd (Finset.mem_univ n) hn
    · intro k' _ hk'
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun n' _ ↦ ?_
      by_cases hn' : n' = n
      · subst hn'
        simp [αUpd, hk']
      · simp [αUpd, hn']
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hasg :
      (∑ i : Fin N, beta i * (1 - ∑ j : Fin K, αUpd a i j)) -
        (∑ i : Fin N, beta i * (1 - ∑ j : Fin K, αUpd 0 i j)) =
      -(beta n * a) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single n]
    · have hinner : (∑ j : Fin K, αUpd a n j) - (∑ j : Fin K, αUpd 0 n j) = a := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · simp [αUpd]
        · intro j _ hj
          simp [αUpd, hj]
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      linear_combination -(beta n) * hinner
    · intro i _ hi
      have hinner : (∑ j : Fin K, αUpd a i j) = (∑ j : Fin K, αUpd 0 i j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [αUpd, hi]
      rw [hinner, sub_self]
    · intro hn
      exact absurd (Finset.mem_univ n) hn
  rw [sys.p3Lagrangian_def, sys.p3Lagrangian_def]
  change (sys.p3Objective (αUpd a) x +
      ∑ j : Fin K, lam j * (sys.maxD2dPower - ∑ i : Fin N, x i j) +
      ∑ i : Fin N, beta i * (1 - ∑ j : Fin K, αUpd a i j)) -
    (sys.p3Objective (αUpd 0) x +
      ∑ j : Fin K, lam j * (sys.maxD2dPower - ∑ i : Fin N, x i j) +
      ∑ i : Fin N, beta i * (1 - ∑ j : Fin K, αUpd 0 i j)) = _
  linarith

/-- Partial derivative of the partial Lagrangian with respect to subchannel assignment
`\alpha^n_k` at `\alpha_0 > 0`. -/
theorem hasDerivAt_p3Lagrangian_alpha (sys : NomaD2dSystem N M K)
    (α x : Fin N → Fin K → ℝ) (lam : Fin K → ℝ) (beta : Fin N → ℝ)
    {n : Fin N} {k : Fin K} (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k)
    {α₀ : ℝ} (hα₀ : 0 < α₀) (hx : 0 ≤ x n k) :
    HasDerivAt
      (fun a : ℝ ↦ sys.p3Lagrangian (Function.update α n (Function.update (α n) k a)) x lam beta)
      (sys.reducedD2dRate n k (x n k / α₀) -
        (x n k / α₀) * sys.reducedD2dRateDeriv n k (x n k / α₀) - beta n) α₀ := by
  have hr : HasDerivAt (sys.reducedD2dRate n k)
      (sys.reducedD2dRateDeriv n k (x n k / α₀)) (x n k / α₀) :=
    sys.hasDerivAt_reducedD2dRate_eq hd he (div_nonneg hx hα₀.le)
  have hinv : HasDerivAt (fun a : ℝ ↦ x n k / a) (x n k * -(α₀ ^ 2)⁻¹) α₀ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hα₀.ne').const_mul (x n k)
  have hcomp : HasDerivAt (sys.reducedD2dRate n k ∘ fun a : ℝ ↦ x n k / a)
      (sys.reducedD2dRateDeriv n k (x n k / α₀) * (x n k * -(α₀ ^ 2)⁻¹)) α₀ :=
    HasDerivAt.comp α₀ hr hinv
  have hprod : HasDerivAt (fun a : ℝ ↦ a * sys.reducedD2dRate n k (x n k / a))
      (1 * sys.reducedD2dRate n k (x n k / α₀) +
        α₀ * (sys.reducedD2dRateDeriv n k (x n k / α₀) * (x n k * -(α₀ ^ 2)⁻¹))) α₀ :=
    (hasDerivAt_id α₀).mul hcomp
  have hderiv_eq :
      1 * sys.reducedD2dRate n k (x n k / α₀) +
        α₀ * (sys.reducedD2dRateDeriv n k (x n k / α₀) * (x n k * -(α₀ ^ 2)⁻¹)) =
      sys.reducedD2dRate n k (x n k / α₀) -
        (x n k / α₀) * sys.reducedD2dRateDeriv n k (x n k / α₀) := by
    field_simp [hα₀.ne']
    ring
  rw [hderiv_eq] at hprod
  have hpersp : HasDerivAt (fun a : ℝ ↦ sys.perspectiveD2dRate n k a (x n k))
      (sys.reducedD2dRate n k (x n k / α₀) -
        (x n k / α₀) * sys.reducedD2dRateDeriv n k (x n k / α₀)) α₀ := by
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hα₀] with a ha
    rw [sys.perspectiveD2dRate_of_pos n k ha (x n k)]
  have hbeta : HasDerivAt (fun a : ℝ ↦ beta n * a) (beta n) α₀ := by
    simpa using (hasDerivAt_id α₀).const_mul (beta n)
  have hdiff := hpersp.sub hbeta
  let c₀ := sys.p3Lagrangian (Function.update α n (Function.update (α n) k 0)) x lam beta
  have htot := hdiff.add_const c₀
  simp only [Pi.sub_apply] at htot
  have hfun :
      (fun a : ℝ ↦ sys.perspectiveD2dRate n k a (x n k) - beta n * a + c₀) =
      fun a : ℝ ↦
        sys.p3Lagrangian (Function.update α n (Function.update (α n) k a)) x lam beta := by
    ext a
    have hsub := sys.p3Lagrangian_update_alpha_sub α x lam beta n k a
    dsimp [c₀]
    linarith
  rwa [hfun] at htot

/-! ### 2. KKT Conditions and Closed-Form Lagrangian Subproblem Maximization -/

private lemma reducedD2dRateDeriv_eq_iff_quadratic_of_pos (sys : NomaD2dSystem N M K)
    {n : Fin N} {k : Fin K} (_hd : 0 < sys.dCoeff n k) (_he : 0 < sys.eCoeff n k)
    {lam_k t : ℝ} (hlam : 0 < lam_k) (ht1 : 0 < t + sys.eCoeff n k)
    (ht2 : 0 < (sys.dCoeff n k + 1) * t + sys.eCoeff n k) :
    sys.reducedD2dRateDeriv n k t = lam_k ↔
      (sys.dCoeff n k + 1) * t ^ 2 + (sys.dCoeff n k + 2) * sys.eCoeff n k * t +
        (sys.eCoeff n k) ^ 2 - sys.dCoeff n k * sys.eCoeff n k / (lam_k * Real.log 2) = 0 := by
  rw [sys.reducedD2dRateDeriv_def n k t]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < Real.log 2 * (t + sys.eCoeff n k) *
      ((sys.dCoeff n k + 1) * t + sys.eCoeff n k) := by positivity
  have hlamlog : 0 < lam_k * Real.log 2 := by positivity
  rw [div_eq_iff hden.ne']
  constructor
  · intro h
    have hmul : lam_k * Real.log 2 *
        ((t + sys.eCoeff n k) * ((sys.dCoeff n k + 1) * t + sys.eCoeff n k)) =
        sys.dCoeff n k * sys.eCoeff n k := by linarith
    have hdiv := congrArg (fun z : ℝ ↦ z / (lam_k * Real.log 2)) hmul
    rw [mul_div_cancel_left₀ _ hlamlog.ne'] at hdiv
    linarith [show (t + sys.eCoeff n k) * ((sys.dCoeff n k + 1) * t + sys.eCoeff n k) =
      (sys.dCoeff n k + 1) * t ^ 2 + (sys.dCoeff n k + 2) * sys.eCoeff n k * t +
        (sys.eCoeff n k) ^ 2 by ring]
  · intro h
    have hquad : (t + sys.eCoeff n k) * ((sys.dCoeff n k + 1) * t + sys.eCoeff n k) =
        sys.dCoeff n k * sys.eCoeff n k / (lam_k * Real.log 2) := by
      linarith [show (t + sys.eCoeff n k) * ((sys.dCoeff n k + 1) * t + sys.eCoeff n k) =
        (sys.dCoeff n k + 1) * t ^ 2 + (sys.dCoeff n k + 2) * sys.eCoeff n k * t +
          (sys.eCoeff n k) ^ 2 by ring]
    have hmul := congrArg (fun z : ℝ ↦ (lam_k * Real.log 2) * z) hquad
    rw [mul_div_cancel₀ _ hlamlog.ne'] at hmul
    linarith

/-- Equivalence between the KKT stationarity condition `{R^n_k}'(t) = \lambda_k` and the
quadratic equation in `t` for `t \ge 0`. -/
theorem reducedD2dRateDeriv_eq_iff_quadratic (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) {lam_k t : ℝ}
    (hlam : 0 < lam_k) (ht : 0 ≤ t) :
    sys.reducedD2dRateDeriv n k t = lam_k ↔
      (sys.dCoeff n k + 1) * t ^ 2 + (sys.dCoeff n k + 2) * sys.eCoeff n k * t +
        (sys.eCoeff n k) ^ 2 - sys.dCoeff n k * sys.eCoeff n k / (lam_k * Real.log 2) = 0 :=
  sys.reducedD2dRateDeriv_eq_iff_quadratic_of_pos hd he hlam (by linarith) (by positivity)

private lemma kktDiscriminantTrue_gt_sq_local (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K)
    (lam_k : ℝ) (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) (hlam : 0 < lam_k) :
    (sys.dCoeff n k * sys.eCoeff n k) ^ 2 < sys.kktDiscriminantTrue n k lam_k := by
  rw [sys.kktDiscriminantTrue_def]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 < 4 * (sys.dCoeff n k) ^ 2 * sys.eCoeff n k / (lam_k * Real.log 2) := by positivity
  have h2 : 0 < 4 * sys.dCoeff n k * sys.eCoeff n k / (lam_k * Real.log 2) := by positivity
  linarith

/-- The closed-form root `t^n_k(\lambda_k)` satisfies the KKT stationarity quadratic equation. -/
theorem kktQuadRoot_quadratic_eq (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) {lam_k : ℝ} (hlam : 0 < lam_k) :
    (sys.dCoeff n k + 1) * (sys.kktQuadRoot n k lam_k) ^ 2 +
      (sys.dCoeff n k + 2) * sys.eCoeff n k * (sys.kktQuadRoot n k lam_k) +
      (sys.eCoeff n k) ^ 2 - sys.dCoeff n k * sys.eCoeff n k / (lam_k * Real.log 2) = 0 := by
  have hdisc_gt := kktDiscriminantTrue_gt_sq_local sys n k lam_k hd he hlam
  have hdisc_nonneg : 0 ≤ sys.kktDiscriminantTrue n k lam_k := by
    linarith [sq_nonneg (sys.dCoeff n k * sys.eCoeff n k)]
  have hsq : Real.sqrt (sys.kktDiscriminantTrue n k lam_k) ^ 2 =
      sys.kktDiscriminantTrue n k lam_k := Real.sq_sqrt hdisc_nonneg
  have hd1 : sys.dCoeff n k + 1 ≠ 0 := by linarith
  rw [sys.kktQuadRoot_def]
  have hid :
      (sys.dCoeff n k + 1) *
          ((-(sys.dCoeff n k + 2) * sys.eCoeff n k +
            Real.sqrt (sys.kktDiscriminantTrue n k lam_k)) / (2 * (sys.dCoeff n k + 1))) ^ 2 +
        (sys.dCoeff n k + 2) * sys.eCoeff n k *
          ((-(sys.dCoeff n k + 2) * sys.eCoeff n k +
            Real.sqrt (sys.kktDiscriminantTrue n k lam_k)) / (2 * (sys.dCoeff n k + 1))) +
        (sys.eCoeff n k) ^ 2 - sys.dCoeff n k * sys.eCoeff n k / (lam_k * Real.log 2) =
      (Real.sqrt (sys.kktDiscriminantTrue n k lam_k) ^ 2 -
        sys.kktDiscriminantTrue n k lam_k) / (4 * (sys.dCoeff n k + 1)) := by
    rw [sys.kktDiscriminantTrue_def]
    field_simp [hd1]
    ring
  rw [hid, hsq, sub_self, zero_div]

/-- The quadratic root `t^n_k(\lambda_k)` always lies strictly inside the denominator-positivity
domain `(-e^n_k / (d^n_k + 1), \infty)`. -/
theorem kktQuadRoot_gt_neg_div (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) {lam_k : ℝ} (hlam : 0 < lam_k) :
    -(sys.eCoeff n k) / (sys.dCoeff n k + 1) < sys.kktQuadRoot n k lam_k := by
  have hdisc_gt := kktDiscriminantTrue_gt_sq_local sys n k lam_k hd he hlam
  have hde_pos : 0 < sys.dCoeff n k * sys.eCoeff n k := mul_pos hd he
  have hsqrt_gt : sys.dCoeff n k * sys.eCoeff n k <
      Real.sqrt (sys.kktDiscriminantTrue n k lam_k) := by
    rw [← Real.sqrt_sq hde_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_gt
  have hd1 : 0 < sys.dCoeff n k + 1 := by linarith
  rw [sys.kktQuadRoot_def, div_lt_div_iff₀ hd1 (by linarith)]
  nlinarith

/-- At `t = t^n_k(\lambda_k)`, the derivative `{R^n_k}'(t)` equals `\lambda_k`. -/
theorem reducedD2dRateDeriv_kktQuadRoot (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) {lam_k : ℝ} (hlam : 0 < lam_k) :
    sys.reducedD2dRateDeriv n k (sys.kktQuadRoot n k lam_k) = lam_k := by
  have hgt := sys.kktQuadRoot_gt_neg_div hd he hlam
  have hd1 : 0 < sys.dCoeff n k + 1 := by linarith
  have ht2 : 0 < (sys.dCoeff n k + 1) * sys.kktQuadRoot n k lam_k + sys.eCoeff n k := by
    have hmul := mul_lt_mul_of_pos_left hgt hd1
    rw [mul_div_cancel₀ _ hd1.ne'] at hmul
    linarith
  have ht1 : 0 < sys.kktQuadRoot n k lam_k + sys.eCoeff n k := by
    have hmul : 0 < (sys.dCoeff n k + 1) * (sys.kktQuadRoot n k lam_k + sys.eCoeff n k) := by
      linarith [mul_pos hd he]
    exact pos_of_mul_pos_right hmul hd1.le
  exact (sys.reducedD2dRateDeriv_eq_iff_quadratic_of_pos hd he hlam ht1 ht2).mpr
    (sys.kktQuadRoot_quadratic_eq hd he hlam)

/-- The optimal auxiliary power ratio `T^{n*}_k(\lambda_k)` always belongs to `[0, Q^n_k]`. -/
theorem optAuxPowerFactor_mem_Icc (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K)
    (lam_k : ℝ) :
    sys.optAuxPowerFactor n k lam_k ∈ Set.Icc 0 (sys.maxD2dPowerBound n k) := by
  have hQ := sys.maxD2dPowerBound_nonneg n k
  rw [sys.optAuxPowerFactor_def, Set.mem_Icc]
  split_ifs with hlam
  · rw [clipInterval_def]
    exact ⟨le_min (le_max_right _ _) hQ, min_le_right _ _⟩
  · exact ⟨hQ, le_rfl⟩

/-- KKT complementary-slackness sign trichotomy for `T^{n*}_k(\lambda_k) \in [0, Q^n_k]` when
`Q^n_k > 0` and `\lambda_k > 0`. -/
theorem kkt_auxPower_sign_trichotomy (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) {lam_k : ℝ}
    (hlam : 0 < lam_k) (hQ : 0 < sys.maxD2dPowerBound n k) :
    let T := sys.optAuxPowerFactor n k lam_k
    (T = 0 → sys.reducedD2dRateDeriv n k 0 ≤ lam_k) ∧
    (0 < T ∧ T < sys.maxD2dPowerBound n k → sys.reducedD2dRateDeriv n k T = lam_k) ∧
    (T = sys.maxD2dPowerBound n k → lam_k ≤ sys.reducedD2dRateDeriv n k T) := by
  dsimp only
  have hT_eq : sys.optAuxPowerFactor n k lam_k =
      min (max (sys.kktQuadRoot n k lam_k) 0) (sys.maxD2dPowerBound n k) := by
    rw [sys.optAuxPowerFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd hlam h, clipInterval_def]
  have hanti := sys.strictAntiOn_reducedD2dRateDeriv_Ioi_neg_div hd he
  have hroot_mem : sys.kktQuadRoot n k lam_k ∈
      Set.Ioi (-(sys.eCoeff n k) / (sys.dCoeff n k + 1)) :=
    sys.kktQuadRoot_gt_neg_div hd he hlam
  have hneg : -(sys.eCoeff n k) / (sys.dCoeff n k + 1) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr he) (by linarith)
  have hzero_mem : (0 : ℝ) ∈ Set.Ioi (-(sys.eCoeff n k) / (sys.dCoeff n k + 1)) := hneg
  have hQ_mem : sys.maxD2dPowerBound n k ∈
      Set.Ioi (-(sys.eCoeff n k) / (sys.dCoeff n k + 1)) := by
    rw [Set.mem_Ioi]
    linarith
  have hderiv_root := sys.reducedD2dRateDeriv_kktQuadRoot hd he hlam
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    rw [hT_eq] at h0
    have hmax0 : max (sys.kktQuadRoot n k lam_k) 0 = 0 := by
      rcases min_cases (max (sys.kktQuadRoot n k lam_k) 0) (sys.maxD2dPowerBound n k) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
      · linarith
      · linarith
    have hr_le : sys.kktQuadRoot n k lam_k ≤ 0 := max_eq_right_iff.mp hmax0
    calc sys.reducedD2dRateDeriv n k 0
        ≤ sys.reducedD2dRateDeriv n k (sys.kktQuadRoot n k lam_k) :=
          hanti.antitoneOn hroot_mem hzero_mem hr_le
      _ = lam_k := hderiv_root
  · rintro ⟨hpos, hlt⟩
    rw [hT_eq] at hpos hlt ⊢
    have hlt_max : max (sys.kktQuadRoot n k lam_k) 0 < sys.maxD2dPowerBound n k := by
      by_contra hge
      push Not at hge
      rw [min_eq_right hge] at hlt
      exact lt_irrefl _ hlt
    rw [min_eq_left hlt_max.le] at hpos ⊢
    have hr_pos : 0 < sys.kktQuadRoot n k lam_k := by
      by_contra hle
      push Not at hle
      rw [max_eq_right hle] at hpos
      exact lt_irrefl _ hpos
    rw [max_eq_left hr_pos.le]
    exact hderiv_root
  · intro htop
    rw [hT_eq] at htop ⊢
    have hge : sys.maxD2dPowerBound n k ≤ max (sys.kktQuadRoot n k lam_k) 0 := by
      by_contra hlt
      push Not at hlt
      rw [min_eq_left hlt.le] at htop
      linarith
    have hQ_le_r : sys.maxD2dPowerBound n k ≤ sys.kktQuadRoot n k lam_k := by
      rcases le_max_iff.mp hge with h1 | h2
      · exact h1
      · linarith
    rw [htop]
    have hle := hanti.antitoneOn hQ_mem hroot_mem hQ_le_r
    calc lam_k
        = sys.reducedD2dRateDeriv n k (sys.kktQuadRoot n k lam_k) := hderiv_root.symm
      _ ≤ sys.reducedD2dRateDeriv n k (sys.maxD2dPowerBound n k) := hle

private lemma hasDerivAt_surplus (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) (lam_k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ ↦ sys.reducedD2dRate n k s - lam_k * s)
      (sys.reducedD2dRateDeriv n k t - lam_k) t := by
  have h1 := sys.hasDerivAt_reducedD2dRate_eq hd he ht
  have h2 : HasDerivAt (fun s : ℝ ↦ lam_k * s) lam_k t := by
    simpa using (hasDerivAt_id t).const_mul lam_k
  exact h1.sub h2

private lemma surplus_antitoneOn_Icc (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) (lam_k : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (_hab : a ≤ b) (hderiv_a : sys.reducedD2dRateDeriv n k a ≤ lam_k) :
    AntitoneOn (fun s : ℝ ↦ sys.reducedD2dRate n k s - lam_k * s) (Set.Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · intro s hs
    exact (sys.hasDerivAt_surplus hd he lam_k (by linarith [hs.1])).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    exact (sys.hasDerivAt_surplus hd he lam_k
      (by linarith [hs.1])).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    rw [(sys.hasDerivAt_surplus hd he lam_k (by linarith [hs.1])).deriv]
    have hanti := (sys.strictAntiOn_reducedD2dRateDeriv hd he).antitoneOn
    have hle := hanti ha (by linarith [hs.1] : 0 ≤ s) hs.1.le
    linarith

private lemma surplus_monotoneOn_Icc (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) (lam_k : ℝ) {a b : ℝ}
    (_ha : 0 ≤ a) (_hab : a ≤ b) (hderiv_b : lam_k ≤ sys.reducedD2dRateDeriv n k b) :
    MonotoneOn (fun s : ℝ ↦ sys.reducedD2dRate n k s - lam_k * s) (Set.Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
  · intro s hs
    exact (sys.hasDerivAt_surplus hd he lam_k (by linarith [hs.1])).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    exact (sys.hasDerivAt_surplus hd he lam_k
      (by linarith [hs.1])).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    rw [(sys.hasDerivAt_surplus hd he lam_k (by linarith [hs.1])).deriv]
    have hanti := (sys.strictAntiOn_reducedD2dRateDeriv hd he).antitoneOn
    have hle := hanti (by linarith [hs.1] : 0 ≤ s) (by linarith [hs.1, hs.2] : 0 ≤ b) hs.2.le
    linarith

/-- Global maximization of the single-variable Lagrangian surplus `R^n_k(t) - \lambda_k t` over
`t \in [0, Q^n_k]` by `T^{n*}_k(\lambda_k)`. -/
theorem optAuxPowerFactor_maximizes_surplus (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) {lam_k : ℝ} (hlam : 0 ≤ lam_k)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (sys.maxD2dPowerBound n k)) :
    sys.reducedD2dRate n k t - lam_k * t ≤ sys.marginalGainH n k lam_k := by
  rw [sys.marginalGainH_def]
  dsimp only
  set T := sys.optAuxPowerFactor n k lam_k
  set Q := sys.maxD2dPowerBound n k
  have hQ : 0 ≤ Q := sys.maxD2dPowerBound_nonneg n k
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · have hT_eq : T = Q := by
      simp [T, Q, sys.optAuxPowerFactor_def]
    rw [hT_eq]
    simp only [zero_mul, sub_zero]
    exact (sys.monotoneOn_reducedD2dRate hd he) ht.1 hQ ht.2
  · rcases eq_or_lt_of_le hQ with hQ0 | hQ_pos
    · have ht0 : t = 0 := by linarith [ht.1, ht.2]
      have hT0 : T = 0 := by
        have hmem := sys.optAuxPowerFactor_mem_Icc n k lam_k
        linarith [hmem.1, hmem.2]
      rw [ht0, hT0]
    · have htri := sys.kkt_auxPower_sign_trichotomy hd he hlam_pos hQ_pos
      dsimp only at htri
      rcases htri with ⟨h0, hint, htop⟩
      have hT_mem := sys.optAuxPowerFactor_mem_Icc n k lam_k
      rcases eq_or_lt_of_le hT_mem.1 with hT0 | hT_pos
      · have hT0' : T = 0 := hT0.symm
        rw [hT0']
        exact sys.surplus_antitoneOn_Icc hd he lam_k le_rfl hQ (h0 hT0')
          ⟨le_rfl, hQ⟩ ht ht.1
      · rcases eq_or_lt_of_le hT_mem.2 with hTQ | hT_lt
        · have htop' : lam_k ≤ sys.reducedD2dRateDeriv n k Q := by
            have h := htop hTQ
            rwa [hTQ] at h
          have hTQ' : T = Q := hTQ
          rw [hTQ']
          exact sys.surplus_monotoneOn_Icc hd he lam_k le_rfl hQ htop'
            ht ⟨hQ, le_rfl⟩ ht.2
        · have heq := hint ⟨hT_pos, hT_lt⟩
          rcases le_total t T with hle | hge
          · exact sys.surplus_monotoneOn_Icc hd he lam_k le_rfl hT_pos.le heq.ge
              ⟨ht.1, hle⟩ ⟨hT_pos.le, le_rfl⟩ hle
          · exact sys.surplus_antitoneOn_Icc hd he lam_k hT_pos.le hT_mem.2 heq.le
              ⟨le_rfl, hT_lt.le⟩ ⟨hge, ht.2⟩ hge

/-- Nonnegativity of the subchannel marginal Lagrangian surplus `H^n_k(\lambda_k)` for
`\lambda_k \ge 0`. -/
theorem marginalGainH_nonneg (sys : NomaD2dSystem N M K) {n : Fin N} {k : Fin K}
    (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k) {lam_k : ℝ} (hlam : 0 ≤ lam_k) :
    0 ≤ sys.marginalGainH n k lam_k := by
  have hQ := sys.maxD2dPowerBound_nonneg n k
  have h0 := sys.optAuxPowerFactor_maximizes_surplus hd he hlam ⟨le_rfl, hQ⟩
  rw [sys.reducedD2dRate_zero, mul_zero, sub_zero] at h0
  exact h0

/-- Derivative-form marginal Lagrangian surplus `H^n_k = R^n_k(T^{n*}_k) - T^{n*}_k
{R^n_k}'(T^{n*}_k)` from line 334 (following Eq. `(32)`) of `arXiv:1710.05149v1`. -/
@[expose] noncomputable def marginalGainHPaper (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K)
    (lam_k : ℝ) : ℝ :=
  let t := sys.optAuxPowerFactor n k lam_k
  sys.reducedD2dRate n k t - t * sys.reducedD2dRateDeriv n k t

/-- Definitional unfolding lemma for `marginalGainHPaper`. -/
theorem marginalGainHPaper_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) (lam_k : ℝ) :
    sys.marginalGainHPaper n k lam_k =
      let t := sys.optAuxPowerFactor n k lam_k
      sys.reducedD2dRate n k t - t * sys.reducedD2dRateDeriv n k t := rfl

/-- Equality between the derivative-form surplus `marginalGainHPaper` and `marginalGainH` whenever
`T^{n*}_k(\lambda_k) < Q^n_k` and `\lambda_k > 0`. -/
theorem marginalGainHPaper_eq_marginalGainH_of_lt_bound (sys : NomaD2dSystem N M K)
    {n : Fin N} {k : Fin K} (hd : 0 < sys.dCoeff n k) (he : 0 < sys.eCoeff n k)
    {lam_k : ℝ} (hlam : 0 < lam_k)
    (hlt : sys.optAuxPowerFactor n k lam_k < sys.maxD2dPowerBound n k) :
    sys.marginalGainHPaper n k lam_k = sys.marginalGainH n k lam_k := by
  rw [sys.marginalGainHPaper_def, sys.marginalGainH_def]
  dsimp only
  have hT_mem := sys.optAuxPowerFactor_mem_Icc n k lam_k
  have hQ_pos : 0 < sys.maxD2dPowerBound n k := lt_of_le_of_lt hT_mem.1 hlt
  rcases eq_or_lt_of_le hT_mem.1 with h0 | hpos
  · rw [← h0]
    ring
  · have htri := sys.kkt_auxPower_sign_trichotomy hd he hlam hQ_pos
    dsimp only at htri
    rw [htri.2.1 ⟨hpos, hlt⟩]
    ring

private noncomputable def dbiraMaxPair (sys : NomaD2dSystem N M K) (lam : Fin K → ℝ)
    (n : Fin N) (hK : (Finset.univ : Finset (Fin K)).Nonempty) : Fin K :=
  (Finset.univ.exists_max_image (fun j : Fin K ↦ sys.marginalGainH n j (lam j)) hK).choose

private lemma dbiraMaxPair_spec (sys : NomaD2dSystem N M K) (lam : Fin K → ℝ)
    (n : Fin N) (hK : (Finset.univ : Finset (Fin K)).Nonempty) :
    ∀ j : Fin K, sys.marginalGainH n j (lam j) ≤
      sys.marginalGainH n (sys.dbiraMaxPair lam n hK) (lam (sys.dbiraMaxPair lam n hK)) :=
  fun j ↦ (Finset.univ.exists_max_image
    (fun i : Fin K ↦ sys.marginalGainH n i (lam i)) hK).choose_spec.2 j (Finset.mem_univ j)

private lemma dbiraAssignment_eq_ite (sys : NomaD2dSystem N M K) (lam : Fin K → ℝ)
    (n : Fin N) (k : Fin K) (hK : (Finset.univ : Finset (Fin K)).Nonempty) :
    sys.dbiraAssignment lam n k =
      if 0 < sys.marginalGainH n (sys.dbiraMaxPair lam n hK) (lam (sys.dbiraMaxPair lam n hK)) ∧
        k = sys.dbiraMaxPair lam n hK then 1 else 0 := by
  rw [sys.dbiraAssignment_def]
  split
  · rfl
  · exact absurd hK ‹_›

/-- The greedy DBIRA subchannel assignment satisfies binary channel-assignment feasibility. -/
theorem dbiraAssignment_channelAssignCond (sys : NomaD2dSystem N M K) (lam : Fin K → ℝ) :
    ChannelAssignCond N K (sys.dbiraAssignment lam) := by
  classical
  rw [channelAssignCond_iff]
  refine ⟨?_, ?_⟩
  · intro n k
    by_cases hK : (Finset.univ : Finset (Fin K)).Nonempty
    · rw [sys.dbiraAssignment_eq_ite lam n k hK]
      split_ifs <;> simp
    · rw [sys.dbiraAssignment_def, dite_eq_right_iff.mpr fun h ↦ absurd h hK]
      exact Or.inl rfl
  · intro n
    by_cases hK : (Finset.univ : Finset (Fin K)).Nonempty
    · set kMax := sys.dbiraMaxPair lam n hK
      have hterm : ∀ k : Fin K, sys.dbiraAssignment lam n k =
          if 0 < sys.marginalGainH n kMax (lam kMax) then (if k = kMax then 1 else 0) else 0 := by
        intro k
        rw [sys.dbiraAssignment_eq_ite lam n k hK]
        change (if 0 < sys.marginalGainH n kMax (lam kMax) ∧ k = kMax then 1 else 0) = _
        by_cases hpos : 0 < sys.marginalGainH n kMax (lam kMax)
        · by_cases hEq : k = kMax
          · simp [hpos, hEq]
          · simp [hpos, hEq]
        · simp [hpos]
      simp_rw [hterm]
      split_ifs with hpos
      · simp
      · simp
    · have hemp : IsEmpty (Fin K) := not_nonempty_iff.mp (fun h ↦ hK Finset.univ_nonempty)
      simp

/-- Uniqueness of the greedy DBIRA subchannel assignment when pair `k'` strictly maximizes
positive marginal surplus `H^n_k(\lambda_k)` on subchannel `n`. -/
theorem dbiraAssignment_unique_argmax (sys : NomaD2dSystem N M K) (lam : Fin K → ℝ)
    (n : Fin N) {k' : Fin K} (hpos : 0 < sys.marginalGainH n k' (lam k'))
    (hmax : ∀ k : Fin K, k ≠ k' → sys.marginalGainH n k (lam k) < sys.marginalGainH n k' (lam k')) :
    sys.dbiraAssignment lam n k' = 1 ∧ ∀ k : Fin K, k ≠ k' → sys.dbiraAssignment lam n k = 0 := by
  classical
  have hK : (Finset.univ : Finset (Fin K)).Nonempty := ⟨k', Finset.mem_univ k'⟩
  have hspec := sys.dbiraMaxPair_spec lam n hK
  set kMax := sys.dbiraMaxPair lam n hK
  have hkMax_eq : kMax = k' := by
    by_contra hne
    have hlt := hmax kMax hne
    have hle := hspec k'
    linarith
  refine ⟨?_, ?_⟩
  · rw [sys.dbiraAssignment_eq_ite lam n k' hK]
    change (if 0 < sys.marginalGainH n kMax (lam kMax) ∧ k' = kMax then 1 else 0) = 1
    rw [hkMax_eq]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpos, rfl⟩ h
  · intro k hk
    rw [sys.dbiraAssignment_eq_ite lam n k hK]
    change (if 0 < sys.marginalGainH n kMax (lam kMax) ∧ k = kMax then 1 else 0) = 0
    rw [hkMax_eq]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hk

/-- Dual function `g(\lambda)` obtained by maximizing the partial Lagrangian over
`(α, x)` subject to per-subchannel assignment and power-bound constraints. -/
@[expose] noncomputable def dualFunction (sys : NomaD2dSystem N M K) (lam : Fin K → ℝ) : ℝ :=
  let α := sys.dbiraAssignment lam
  let x := fun n k ↦ α n k * sys.optAuxPowerFactor n k (lam k)
  sys.p3Objective α x + ∑ k : Fin K, lam k * (sys.maxD2dPower - ∑ n : Fin N, x n k)

/-- Definitional unfolding lemma for `dualFunction`. -/
theorem dualFunction_def (sys : NomaD2dSystem N M K) (lam : Fin K → ℝ) :
    sys.dualFunction lam =
      let α := sys.dbiraAssignment lam
      let x := fun n k ↦ α n k * sys.optAuxPowerFactor n k (lam k)
      sys.p3Objective α x + ∑ k : Fin K, lam k * (sys.maxD2dPower - ∑ n : Fin N, x n k) := rfl

private lemma dbira_subchannel_surplus_identity (sys : NomaD2dSystem N M K) (lam : Fin K → ℝ)
    (n : Fin N) (k : Fin K) :
    let α := sys.dbiraAssignment lam
    let x := fun i j ↦ α i j * sys.optAuxPowerFactor i j (lam j)
    sys.perspectiveD2dRate n k (α n k) (x n k) - lam k * x n k =
      α n k * sys.marginalGainH n k (lam k) := by
  dsimp only
  have hα0 : 0 ≤ sys.dbiraAssignment lam n k := by
    rcases ((channelAssignCond_iff N K _).mp (sys.dbiraAssignment_channelAssignCond lam)).1 n k with
      h0 | h1 <;> linarith
  rw [sys.perspectiveD2dRate_mul_of_nonneg n k hα0, sys.marginalGainH_def]
  dsimp only
  ring

private lemma dbira_subchannel_maximizes_surplus (sys : NomaD2dSystem N M K)
    (hg : ∀ n k, 0 < sys.bsToD2dGain n k) (hint : ∀ n k, sys.hasD2dToCuInterf n k)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) (n : Fin N)
    {w : Fin K → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hwsum : ∑ k : Fin K, w k ≤ 1) :
    ∑ k : Fin K, w k * sys.marginalGainH n k (lam k) ≤
      ∑ k : Fin K, sys.dbiraAssignment lam n k * sys.marginalGainH n k (lam k) := by
  classical
  by_cases hK : (Finset.univ : Finset (Fin K)).Nonempty
  · have hspec := sys.dbiraMaxPair_spec lam n hK
    set kMax := sys.dbiraMaxPair lam n hK
    have hH_nonneg : 0 ≤ sys.marginalGainH n kMax (lam kMax) :=
      sys.marginalGainH_nonneg (sys.dCoeff_pos (hg n kMax) (hint n kMax))
        (sys.eCoeff_pos (hg n kMax) (hint n kMax)) (hlam kMax)
    have hrhs :
        (∑ k : Fin K, sys.dbiraAssignment lam n k * sys.marginalGainH n k (lam k)) =
          sys.marginalGainH n kMax (lam kMax) := by
      have hterm : ∀ k : Fin K, sys.dbiraAssignment lam n k * sys.marginalGainH n k (lam k) =
          if 0 < sys.marginalGainH n kMax (lam kMax) then
            (if k = kMax then sys.marginalGainH n kMax (lam kMax) else 0)
          else 0 := by
        intro k
        rw [sys.dbiraAssignment_eq_ite lam n k hK]
        change (if 0 < sys.marginalGainH n kMax (lam kMax) ∧ k = kMax then 1 else 0) *
          sys.marginalGainH n k (lam k) = _
        by_cases hpos : 0 < sys.marginalGainH n kMax (lam kMax)
        · by_cases hEq : k = kMax
          · subst hEq
            simp [hpos]
          · simp [hpos, hEq]
        · simp [hpos]
      simp_rw [hterm]
      split_ifs with hpos
      · simp
      · have heq0 : sys.marginalGainH n kMax (lam kMax) = 0 :=
          le_antisymm (not_lt.mp hpos) hH_nonneg
        simp [heq0]
    rw [hrhs]
    calc ∑ k : Fin K, w k * sys.marginalGainH n k (lam k)
        ≤ ∑ k : Fin K, w k * sys.marginalGainH n kMax (lam kMax) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hspec k) (hw0 k)
      _ = (∑ k : Fin K, w k) * sys.marginalGainH n kMax (lam kMax) := by
          rw [← Finset.sum_mul]
      _ ≤ 1 * sys.marginalGainH n kMax (lam kMax) :=
          mul_le_mul_of_nonneg_right hwsum hH_nonneg
      _ = sys.marginalGainH n kMax (lam kMax) := one_mul _
  · have hemp : IsEmpty (Fin K) := not_nonempty_iff.mp (fun h ↦ hK Finset.univ_nonempty)
    simp

/-- Global maximization of the partial Lagrangian over all relaxed assignments and power
allocations by DBIRA's closed-form rule `(31)`–`(33)`. -/
theorem dbira_maximizes_partialLagrangian (sys : NomaD2dSystem N M K)
    (hg : ∀ n k, 0 < sys.bsToD2dGain n k) (hint : ∀ n k, sys.hasD2dToCuInterf n k)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) {α x : Fin N → Fin K → ℝ}
    (hα : ∀ n k, 0 ≤ α n k ∧ α n k ≤ 1)
    (hx : ∀ n k, 0 ≤ x n k ∧ x n k ≤ α n k * sys.maxD2dPowerBound n k)
    (hasg : ∀ n, ∑ k : Fin K, α n k ≤ 1) :
    sys.p3Objective α x + ∑ k : Fin K, lam k * (sys.maxD2dPower - ∑ n : Fin N, x n k) ≤
      sys.dualFunction lam := by
  rw [sys.dualFunction_def]
  dsimp only
  rw [sys.p3Objective_def, sys.p3Objective_def]
  have hdecomp : ∀ (a y : Fin N → Fin K → ℝ),
      (∑ k : Fin K, ∑ n : Fin N, sys.perspectiveD2dRate n k (a n k) (y n k)) +
        ∑ k : Fin K, lam k * (sys.maxD2dPower - ∑ n : Fin N, y n k) =
      (∑ k : Fin K, lam k * sys.maxD2dPower) +
        ∑ n : Fin N, ∑ k : Fin K, (sys.perspectiveD2dRate n k (a n k) (y n k) - lam k * y n k) := by
    intro a y
    have h1 : (∑ k : Fin K, lam k * (sys.maxD2dPower - ∑ n : Fin N, y n k)) =
        (∑ k : Fin K, lam k * sys.maxD2dPower) -
          ∑ k : Fin K, ∑ n : Fin N, lam k * y n k := by
      simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [h1, Finset.sum_comm]
    have h2 : (∑ n : Fin N, ∑ k : Fin K, sys.perspectiveD2dRate n k (a n k) (y n k)) -
        (∑ k : Fin K, ∑ n : Fin N, lam k * y n k) =
        ∑ n : Fin N, ∑ k : Fin K, (sys.perspectiveD2dRate n k (a n k) (y n k) - lam k * y n k) := by
      rw [Finset.sum_comm (f := fun k n ↦ lam k * y n k)]
      simp_rw [← Finset.sum_sub_distrib]
    linarith
  rw [hdecomp α x, hdecomp]
  refine add_le_add le_rfl (Finset.sum_le_sum fun n _ ↦ ?_)
  have hpoint :
      ∑ k : Fin K, (sys.perspectiveD2dRate n k (α n k) (x n k) - lam k * x n k) ≤
        ∑ k : Fin K, α n k * sys.marginalGainH n k (lam k) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases eq_or_lt_of_le (hα n k).1 with hα0 | hα_pos
    · have hle0 : x n k ≤ 0 := by
        have h := (hx n k).2
        rw [← hα0, zero_mul] at h
        exact h
      have hx0 : x n k = 0 := le_antisymm hle0 (hx n k).1
      rw [← hα0, hx0, sys.perspectiveD2dRate_zero_left]
      ring_nf
      exact le_rfl
    · rw [sys.perspectiveD2dRate_of_pos n k hα_pos (x n k)]
      have hdiv_mem : x n k / α n k ∈ Set.Icc 0 (sys.maxD2dPowerBound n k) :=
        ⟨div_nonneg (hx n k).1 hα_pos.le,
          (div_le_iff₀ hα_pos).mpr (by simpa [mul_comm] using (hx n k).2)⟩
      have hsurp := sys.optAuxPowerFactor_maximizes_surplus
        (sys.dCoeff_pos (hg n k) (hint n k)) (sys.eCoeff_pos (hg n k) (hint n k))
        (hlam k) hdiv_mem
      calc α n k * sys.reducedD2dRate n k (x n k / α n k) - lam k * x n k
          = α n k * (sys.reducedD2dRate n k (x n k / α n k) - lam k * (x n k / α n k)) := by
            field_simp [hα_pos.ne']
        _ ≤ α n k * sys.marginalGainH n k (lam k) :=
            mul_le_mul_of_nonneg_left hsurp hα_pos.le
  have hrhs_id :
      (∑ k : Fin K,
        (sys.perspectiveD2dRate n k (sys.dbiraAssignment lam n k)
            (sys.dbiraAssignment lam n k * sys.optAuxPowerFactor n k (lam k)) -
          lam k * (sys.dbiraAssignment lam n k * sys.optAuxPowerFactor n k (lam k)))) =
      ∑ k : Fin K, sys.dbiraAssignment lam n k * sys.marginalGainH n k (lam k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact sys.dbira_subchannel_surplus_identity lam n k
  rw [hrhs_id]
  exact hpoint.trans
    (sys.dbira_subchannel_maximizes_surplus hg hint hlam n (fun k ↦ (hα n k).1) (hasg n))

/-- Weak duality for convex problem `\mathcal{P}3`: for any `\mathcal{P}3`-feasible `(α, x)` and
nonnegative multipliers `\lambda`, `p3Objective α x ≤ dualFunction lam`. -/
theorem p3Objective_le_dualFunction (sys : NomaD2dSystem N M K)
    (hg : ∀ n k, 0 < sys.bsToD2dGain n k) (hint : ∀ n k, sys.hasD2dToCuInterf n k)
    {α x : Fin N → Fin K → ℝ} (hfeas : sys.IsP3Feasible α x)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    sys.p3Objective α x ≤ sys.dualFunction lam := by
  rw [sys.isP3Feasible_iff] at hfeas
  rcases hfeas with ⟨hα, hx, hpow, hasg⟩
  have hmax := sys.dbira_maximizes_partialLagrangian hg hint hlam hα hx hasg
  have hslack : 0 ≤ ∑ k : Fin K, lam k * (sys.maxD2dPower - ∑ n : Fin N, x n k) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    exact mul_nonneg (hlam k) (sub_nonneg.mpr (hpow k))
  linarith

/-! ### 3. Dual Subgradient Convergence and DBIRA Global Optimality -/

/-- Dual subgradient inequality for `dualFunction` showing that `g_k(\lambda) = P^D_{\max} -
\sum_n x^n_k(\lambda)` is a subgradient of the convex dual function `g(\lambda)`. -/
theorem dualFunction_subgradient (sys : NomaD2dSystem N M K)
    (hg : ∀ n k, 0 < sys.bsToD2dGain n k) (hint : ∀ n k, sys.hasD2dToCuInterf n k)
    {lam lam' : Fin K → ℝ} (_hlam : ∀ k, 0 ≤ lam k) (hlam' : ∀ k, 0 ≤ lam' k) :
    let x := fun n k ↦ sys.dbiraAssignment lam n k * sys.optAuxPowerFactor n k (lam k)
    sys.dualFunction lam +
        ∑ k : Fin K, (lam' k - lam k) * (sys.maxD2dPower - ∑ n : Fin N, x n k) ≤
      sys.dualFunction lam' := by
  dsimp only
  let α := sys.dbiraAssignment lam
  let x := fun n k ↦ α n k * sys.optAuxPowerFactor n k (lam k)
  have hassign := (channelAssignCond_iff N K _).mp (sys.dbiraAssignment_channelAssignCond lam)
  have hα : ∀ n k, 0 ≤ α n k ∧ α n k ≤ 1 := by
    intro n k
    rcases hassign.1 n k with h0 | h1
    · simp [α, h0]
    · simp [α, h1]
  have hx : ∀ n k, 0 ≤ x n k ∧ x n k ≤ α n k * sys.maxD2dPowerBound n k := by
    intro n k
    have hT := sys.optAuxPowerFactor_mem_Icc n k (lam k)
    exact ⟨mul_nonneg (hα n k).1 hT.1, mul_le_mul_of_nonneg_left hT.2 (hα n k).1⟩
  have hmax := sys.dbira_maximizes_partialLagrangian hg hint hlam' hα hx hassign.2
  rw [sys.dualFunction_def lam]
  dsimp only
  have hsum :
      (∑ k : Fin K, lam k * (sys.maxD2dPower - ∑ n : Fin N, x n k)) +
        (∑ k : Fin K, (lam' k - lam k) * (sys.maxD2dPower - ∑ n : Fin N, x n k)) =
      ∑ k : Fin K, lam' k * (sys.maxD2dPower - ∑ n : Fin N, x n k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

private lemma proj_nonneg_dist_sq_le {a b : ℝ} (hb : 0 ≤ b) :
    (max 0 a - b) ^ 2 ≤ (a - b) ^ 2 := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_right ha]
  · rw [max_eq_left ha]
    nlinarith

/-- One-step squared-distance contraction inequality for the projected dual subgradient update
(Eq. `(34)`). -/
theorem dualSubgradUpdate_dist_sq_le (sys : NomaD2dSystem N M K)
    (hg : ∀ n k, 0 < sys.bsToD2dGain n k) (hint : ∀ n k, sys.hasD2dToCuInterf n k)
    {lam lamStar : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k) (hlamStar : ∀ k, 0 ≤ lamStar k)
    {θ : ℝ} (hθ : 0 < θ) :
    let x := fun n k ↦ sys.dbiraAssignment lam n k * sys.optAuxPowerFactor n k (lam k)
    let g := fun k ↦ sys.maxD2dPower - ∑ n : Fin N, x n k
    let lamNext := sys.dualSubgradUpdate lam (fun _ ↦ θ) x
    ∑ k : Fin K, (lamNext k - lamStar k) ^ 2 ≤
      ∑ k : Fin K, (lam k - lamStar k) ^ 2 -
        2 * θ * (sys.dualFunction lam - sys.dualFunction lamStar) +
        θ ^ 2 * ∑ k : Fin K, (g k) ^ 2 := by
  dsimp only
  let x := fun n k ↦ sys.dbiraAssignment lam n k * sys.optAuxPowerFactor n k (lam k)
  let g := fun k ↦ sys.maxD2dPower - ∑ n : Fin N, x n k
  have hproj :
      ∑ k : Fin K, (sys.dualSubgradUpdate lam (fun _ ↦ θ) x k - lamStar k) ^ 2 ≤
        ∑ k : Fin K, (lam k - θ * g k - lamStar k) ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [sys.dualSubgradUpdate_def]
    exact proj_nonneg_dist_sq_le (hlamStar k)
  have hexpand :
      ∑ k : Fin K, (lam k - θ * g k - lamStar k) ^ 2 =
        (∑ k : Fin K, (lam k - lamStar k) ^ 2) +
          2 * θ * (∑ k : Fin K, (lamStar k - lam k) * g k) +
          θ ^ 2 * ∑ k : Fin K, (g k) ^ 2 := by
    have hterm : ∀ k : Fin K, (lam k - θ * g k - lamStar k) ^ 2 =
        (lam k - lamStar k) ^ 2 + 2 * θ * ((lamStar k - lam k) * g k) +
          θ ^ 2 * (g k) ^ 2 := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsubg := sys.dualFunction_subgradient hg hint hlam hlamStar
  dsimp only at hsubg
  have hmul := mul_le_mul_of_nonneg_left hsubg (by positivity : 0 ≤ 2 * θ)
  linarith

private lemma dbiraRun_lam_succ (sys : NomaD2dSystem N M K)
    (lam₀ : Fin K → ℝ) (steps : ℕ → Fin K → ℝ) (t : ℕ) :
    (sys.dbiraRun lam₀ steps (t + 1)).lam =
      sys.dualSubgradUpdate (sys.dbiraRun lam₀ steps t).lam (steps t)
        (fun n k ↦ sys.dbiraAssignment (sys.dbiraRun lam₀ steps t).lam n k *
          sys.optAuxPowerFactor n k ((sys.dbiraRun lam₀ steps t).lam k)) := rfl

private lemma dbiraRun_lam_nonneg (sys : NomaD2dSystem N M K)
    {lam₀ : Fin K → ℝ} (hlam₀ : ∀ k, 0 ≤ lam₀ k) (steps : ℕ → Fin K → ℝ) (t : ℕ) (k : Fin K) :
    0 ≤ (sys.dbiraRun lam₀ steps t).lam k := by
  induction t with
  | zero =>
    exact hlam₀ k
  | succ t ih =>
    rw [sys.dbiraRun_lam_succ lam₀ steps t, sys.dualSubgradUpdate_def]
    exact le_max_left 0 _

private lemma dbiraRun_step_contraction (sys : NomaD2dSystem N M K)
    (hg : ∀ n k, 0 < sys.bsToD2dGain n k) (hint : ∀ n k, sys.hasD2dToCuInterf n k)
    {lam₀ lamStar : Fin K → ℝ} (hlam₀ : ∀ k, 0 ≤ lam₀ k) (hlamStar : ∀ k, 0 ≤ lamStar k)
    {θ G_sq : ℝ} (hθ : 0 < θ) (t : ℕ)
    (hGt : ∑ k : Fin K, (sys.maxD2dPower - ∑ n : Fin N,
      sys.dbiraAssignment ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam) n k *
        sys.optAuxPowerFactor n k ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam k)) ^ 2 ≤ G_sq) :
    2 * θ * (sys.dualFunction ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam) -
        sys.dualFunction lamStar) ≤
      (∑ k : Fin K, ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam k - lamStar k) ^ 2) -
        (∑ k : Fin K, ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) (t + 1)).lam k - lamStar k) ^ 2) +
        θ ^ 2 * G_sq := by
  have hcontr := sys.dualSubgradUpdate_dist_sq_le hg hint
    (sys.dbiraRun_lam_nonneg hlam₀ (fun _ _ ↦ θ) t) hlamStar hθ
  dsimp only at hcontr
  rw [← sys.dbiraRun_lam_succ lam₀ (fun _ _ ↦ θ) t] at hcontr
  have hmul : θ ^ 2 * ∑ k : Fin K,
      (sys.maxD2dPower - ∑ n : Fin N,
        sys.dbiraAssignment ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam) n k *
          sys.optAuxPowerFactor n k ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam k)) ^ 2 ≤
      θ ^ 2 * G_sq := mul_le_mul_of_nonneg_left hGt (sq_nonneg θ)
  set A := sys.dualFunction ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam) - sys.dualFunction lamStar
  set B := ∑ k : Fin K, ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam k - lamStar k) ^ 2
  set C := ∑ k : Fin K, ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) (t + 1)).lam k - lamStar k) ^ 2
  set D := θ ^ 2 * ∑ k : Fin K,
    (sys.maxD2dPower - ∑ n : Fin N,
      sys.dbiraAssignment ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam) n k *
        sys.optAuxPowerFactor n k ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam k)) ^ 2
  linarith

/-- Subgradient convergence rate bound (`[Bertsimas-Weismantel, Proposition 6.3.1]`) for `T`
iterations of DBIRA with constant scalar step size `\theta > 0`. -/
theorem dualSubgrad_best_gap_le (sys : NomaD2dSystem N M K)
    (hg : ∀ n k, 0 < sys.bsToD2dGain n k) (hint : ∀ n k, sys.hasD2dToCuInterf n k)
    {lam₀ lamStar : Fin K → ℝ} (hlam₀ : ∀ k, 0 ≤ lam₀ k) (hlamStar : ∀ k, 0 ≤ lamStar k)
    {θ G_sq : ℝ} (hθ : 0 < θ) {T : ℕ} (hT : 0 < T)
    (hG : ∀ t < T,
      let st := sys.dbiraRun lam₀ (fun _ _ ↦ θ) t
      let x := fun n k ↦ sys.dbiraAssignment st.lam n k * sys.optAuxPowerFactor n k (st.lam k)
      ∑ k : Fin K, (sys.maxD2dPower - ∑ n : Fin N, x n k) ^ 2 ≤ G_sq) :
    (∑ t ∈ Finset.range T,
        (sys.dualFunction ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam) - sys.dualFunction lamStar)) /
      (T : ℝ) ≤
      (∑ k : Fin K, (lam₀ k - lamStar k) ^ 2) / (2 * θ * (T : ℝ)) + θ * G_sq / 2 := by
  let dist : ℕ → ℝ := fun t ↦
    ∑ k : Fin K, ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam k - lamStar k) ^ 2
  have hconst : (T : ℝ) * (θ ^ 2 * G_sq) = ∑ _t ∈ Finset.range T, θ ^ 2 * G_sq := by
    simp [nsmul_eq_mul]
  have hsum :
      2 * θ * ∑ t ∈ Finset.range T,
          (sys.dualFunction ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam) -
            sys.dualFunction lamStar) ≤
        (∑ t ∈ Finset.range T, (dist t - dist (t + 1))) + (T : ℝ) * (θ ^ 2 * G_sq) := by
    rw [Finset.mul_sum, hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    exact sys.dbiraRun_step_contraction hg hint hlam₀ hlamStar hθ t (hG t ht)
  have htele : ∑ t ∈ Finset.range T, (dist t - dist (t + 1)) = dist 0 - dist T := by
    have h := Finset.sum_range_sub' dist T
    linarith
  rw [htele] at hsum
  have hdistT_nonneg : 0 ≤ dist T := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hdist0 : dist 0 = ∑ k : Fin K, (lam₀ k - lamStar k) ^ 2 := rfl
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hden_pos : 0 < 2 * θ * (T : ℝ) := by positivity
  have hbound :
      (2 * θ * (T : ℝ)) *
        ((∑ t ∈ Finset.range T,
          (sys.dualFunction ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam) -
            sys.dualFunction lamStar)) / (T : ℝ)) ≤
      (2 * θ * (T : ℝ)) *
        ((∑ k : Fin K, (lam₀ k - lamStar k) ^ 2) / (2 * θ * (T : ℝ)) + θ * G_sq / 2) := by
    have hlhs :
        (2 * θ * (T : ℝ)) *
          ((∑ t ∈ Finset.range T,
            (sys.dualFunction ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam) -
              sys.dualFunction lamStar)) / (T : ℝ)) =
        2 * θ * ∑ t ∈ Finset.range T,
          (sys.dualFunction ((sys.dbiraRun lam₀ (fun _ _ ↦ θ) t).lam) -
            sys.dualFunction lamStar) := by
      field_simp [hT_pos.ne']
    have hrhs :
        (2 * θ * (T : ℝ)) *
          ((∑ k : Fin K, (lam₀ k - lamStar k) ^ 2) / (2 * θ * (T : ℝ)) + θ * G_sq / 2) =
        dist 0 + (T : ℝ) * (θ ^ 2 * G_sq) := by
      rw [hdist0]
      field_simp [hden_pos.ne']
    rw [hlhs, hrhs]
    linarith
  exact le_of_mul_le_mul_left hbound hden_pos

/-- Zero-duality-gap global optimality of DBIRA for both the relaxed problem `\mathcal{P}3` and
the original discrete problem `\mathcal{P}2` whenever primal power feasibility and complementary
slackness hold. -/
theorem dbira_global_optimality_of_complementary_slackness (sys : NomaD2dSystem N M K)
    (hg : ∀ n k, 0 < sys.bsToD2dGain n k) (hint : ∀ n k, sys.hasD2dToCuInterf n k)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (hpow : ∀ k, ∑ n : Fin N,
      sys.dbiraAssignment lam n k * sys.optAuxPowerFactor n k (lam k) ≤ sys.maxD2dPower)
    (hcs : ∀ k, lam k * (sys.maxD2dPower -
      ∑ n : Fin N, sys.dbiraAssignment lam n k * sys.optAuxPowerFactor n k (lam k)) = 0) :
    let α := sys.dbiraAssignment lam
    let x := fun n k ↦ α n k * sys.optAuxPowerFactor n k (lam k)
    sys.IsP3Feasible α x ∧
    (∀ α' x', sys.IsP3Feasible α' x' → sys.p3Objective α' x' ≤ sys.p3Objective α x) ∧
    sys.IsP2Feasible α x ∧
    (∀ α' q', sys.IsP2Feasible α' q' → sys.p2Objective α' q' ≤ sys.p2Objective α x) := by
  dsimp only
  let α := sys.dbiraAssignment lam
  let x := fun n k ↦ α n k * sys.optAuxPowerFactor n k (lam k)
  have hassign := sys.dbiraAssignment_channelAssignCond lam
  have hbin := ((channelAssignCond_iff N K _).mp hassign).1
  have hα01 : ∀ n k, 0 ≤ α n k ∧ α n k ≤ 1 := by
    intro n k
    rcases hbin n k with h0 | h1
    · simp [α, h0]
    · simp [α, h1]
  have hx_bnd : ∀ n k, 0 ≤ x n k ∧ x n k ≤ α n k * sys.maxD2dPowerBound n k := by
    intro n k
    have hT := sys.optAuxPowerFactor_mem_Icc n k (lam k)
    exact ⟨mul_nonneg (hα01 n k).1 hT.1, mul_le_mul_of_nonneg_left hT.2 (hα01 n k).1⟩
  have hP3 : sys.IsP3Feasible α x := by
    rw [sys.isP3Feasible_iff]
    exact ⟨hα01, hx_bnd, hpow, ((channelAssignCond_iff N K _).mp hassign).2⟩
  have hzero_gap : sys.p3Objective α x = sys.dualFunction lam := by
    rw [sys.dualFunction_def]
    dsimp only
    have hsum0 : ∑ k : Fin K, lam k * (sys.maxD2dPower - ∑ n : Fin N, x n k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hcs k
    change sys.p3Objective α x = sys.p3Objective α x + _
    linarith
  have hP3_opt : ∀ α' x', sys.IsP3Feasible α' x' → sys.p3Objective α' x' ≤ sys.p3Objective α x := by
    intro α' x' hfeas'
    rw [hzero_gap]
    exact sys.p3Objective_le_dualFunction hg hint hfeas' hlam
  have hαx_eq : (fun n k ↦ α n k * x n k) = x := by
    ext n k
    rcases hbin n k with h0 | h1
    · simp [α, x, h0]
    · simp [α, x, h1]
  have hP2 : sys.IsP2Feasible α x := by
    rw [sys.isP2Feasible_iff]
    refine ⟨hassign, ?_, ?_⟩
    · intro k
      have hsum_eq : ∑ n : Fin N, α n k * x n k = ∑ n : Fin N, x n k := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        exact congrFun (congrFun hαx_eq n) k
      rw [hsum_eq]
      exact hpow k
    · intro n k
      refine ⟨(hx_bnd n k).1, ?_⟩
      calc x n k ≤ α n k * sys.maxD2dPowerBound n k := (hx_bnd n k).2
        _ ≤ 1 * sys.maxD2dPowerBound n k :=
            mul_le_mul_of_nonneg_right (hα01 n k).2 (sys.maxD2dPowerBound_nonneg n k)
        _ = sys.maxD2dPowerBound n k := one_mul _
  have hP2_opt : ∀ α' q', sys.IsP2Feasible α' q' → sys.p2Objective α' q' ≤ sys.p2Objective α x := by
    intro α' q' hfeas'
    rw [← sys.p3Objective_eq_p2Objective_of_isP2Feasible hfeas',
      ← sys.p3Objective_eq_p2Objective_of_isP2Feasible hP2, hαx_eq]
    exact hP3_opt α' (fun n k ↦ α' n k * q' n k) (sys.isP3Feasible_of_isP2Feasible hfeas')
  exact ⟨hP3, hP3_opt, hP2, hP2_opt⟩

private lemma sampleSystem_bsToD2dGain (n k : Fin 2) :
    NomaD2dSystem.sampleSystem.bsToD2dGain n k = 1 / 2 := rfl

private lemma sampleSystem_d2dToCuGain (n k j : Fin 2) :
    NomaD2dSystem.sampleSystem.d2dToCuGain n k j =
      if k = n then (if j = 0 then 1 / 2 else 1 / 4) else 1 / 8 := rfl

private lemma sampleSystem_cuGain (n j : Fin 2) :
    NomaD2dSystem.sampleSystem.cuGain n j = if j = 0 then 1 else 2 := rfl

/-- Non-vacuity witness verifying that the standing positivity assumptions on BS-to-D2D
interference gains and weighted D2D-to-CU interferences hold on `NomaD2dSystem.sampleSystem`. -/
theorem sampleSystem_dbira_step_witness :
    (∀ n k, 0 < NomaD2dSystem.sampleSystem.bsToD2dGain n k) ∧
      (∀ n k, NomaD2dSystem.sampleSystem.hasD2dToCuInterf n k) := by
  refine ⟨?_, ?_⟩
  · intro n k
    rw [sampleSystem_bsToD2dGain]
    norm_num
  · intro n k
    rw [NomaD2dSystem.hasD2dToCuInterf_iff]
    refine Finset.sum_pos ?_ Finset.univ_nonempty
    intro j _
    refine mul_pos (NomaD2dSystem.sampleSystem.gammaWeight_pos n j) ?_
    rw [NomaD2dSystem.xiCoeff_def, sampleSystem_d2dToCuGain, sampleSystem_cuGain]
    fin_cases n <;> fin_cases k <;> fin_cases j <;> norm_num

end NomaD2dSystem

end Papers.arxiv_1710_05149
