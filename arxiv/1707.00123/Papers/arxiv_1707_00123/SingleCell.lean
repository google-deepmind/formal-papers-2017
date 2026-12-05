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

public import Papers.arxiv_1707_00123.Defs
public import Papers.arxiv_1707_00123.LambertInverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Cell Joint Time Allocation and Power Control (Section III & Appendices A–B)

Complete formalization of Section III, Appendix A, Appendix B, and Theorem 1 of Zhaohui Yang,
Cunhua Pan, Wei Xu, Hao Xu, and Ming Chen, *Joint Time Allocation and Power Control in Multi-Cell
Networks with Load Coupling: Energy Saving and Rate Improvement* (`arXiv:1707.00123v1`).

## Main declarations

- `Papers.arxiv_1707_00123.scCoeffA`, `Papers.arxiv_1707_00123.scCoeffB`,
  `Papers.arxiv_1707_00123.scUHat`, `Papers.arxiv_1707_00123.pmMultiplier`:
  single-cell dual equation `\hat u(λ) = ∑_j b_j / u⁻¹(λ / a_j) = 1` and its unique positive root.
- `Papers.arxiv_1707_00123.pmOptTime`, `Papers.arxiv_1707_00123.pmOptPerspPower`,
  `Papers.arxiv_1707_00123.pmOptPower`, `Papers.arxiv_1707_00123.pmMinPower`:
  closed-form global minimizer and minimal transmit power `P_{\min}(\bar D)` for single-cell sum
  power minimization (`pmOpt_lower_bound`, `pmOptPersp_feasible`, `isFeasibleSingleCellPersp_iff`).
- `Papers.arxiv_1707_00123.rmCandTime`, `Papers.arxiv_1707_00123.rmCandPerspPower`,
  `Papers.arxiv_1707_00123.exists_rmOpt_singleCell`,
  `Papers.arxiv_1707_00123.existsUnique_rmOpt_singleCell`,
  `Papers.arxiv_1707_00123.rmOpt_unique`:
  closed-form unique global maximizer for single-cell sum rate maximization.
- `Papers.arxiv_1707_00123.theorem1_singleCell_optimality`:
  formalization of Theorem 1 characterizing full time-resource usage (`∑_j m_j^* = 1`),
  minimal-rate tightness for sum power minimization, maximal power usage
  (`∑_j \bar p_j^* = P_{\max}`), and best-channel excess-power allocation for sum rate maximization.

## Source correspondence

Anchored to
`Resource_power_TDMA_systems_20170617_version10_final_2.tex`:
- Section III, Theorem 1 (lines 296–304): `theorem1_singleCell_optimality`.
- Appendix A, Eqs. (24)–(31) (`\label{minimalTransmitPowerOpt}`, `\label{eqapp1_3}`,
  `\label{eqapp1_2}`): `scUHat`, `existsUnique_scUHat_eq_one`, `pmOptTime`, `pmOptPerspPower`,
  `pmOptPower`, `pmMinPower`, `pmOpt_lower_bound`, `pmOptPersp_feasible`.
- Appendix B, Eqs. (32)–(53) (`\label{eqapp2_10}`–`\label{eqapp2_16}`): `rmCandTime`,
  `rmCandPerspPower`, `exists_rmOpt_singleCell`, `existsUnique_rmOpt_singleCell`, `rmOpt_unique`.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_1707_00123

section SingleCellOpt

variable {J : Type*} [Fintype J] [Nonempty J]

/-! ### Normalized Coefficients and Dual Equation for Sum Power Minimization (Appendix A) -/

/-- Normalized noise-to-gain coefficient `a_j = σ² / g_j > 0` (Appendix A, Eq. (24)). -/
noncomputable def scCoeffA (sc : SingleCellNetwork J) (j : J) : ℝ :=
  sc.noise / sc.gain j

/-- Definitional unfolding of `scCoeffA`. -/
theorem scCoeffA_def (sc : SingleCellNetwork J) (j : J) :
    scCoeffA sc j = sc.noise / sc.gain j :=
  rfl

/-- Strict positivity of `scCoeffA`. -/
theorem scCoeffA_pos (sc : SingleCellNetwork J) (j : J) : 0 < scCoeffA sc j :=
  div_pos sc.noise_pos (sc.gain_pos j)

/-- Normalized rate-demand coefficient `b_j = (ln 2) D_j / B > 0` (Appendix A, Eq. (24)). -/
noncomputable def scCoeffB (sc : SingleCellNetwork J) (j : J) : ℝ :=
  Real.log 2 * sc.rateDemand j / sc.bandwidth

/-- Definitional unfolding of `scCoeffB`. -/
theorem scCoeffB_def (sc : SingleCellNetwork J) (j : J) :
    scCoeffB sc j = Real.log 2 * sc.rateDemand j / sc.bandwidth :=
  rfl

/-- Strict positivity of `scCoeffB`. -/
theorem scCoeffB_pos (sc : SingleCellNetwork J) (j : J) : 0 < scCoeffB sc j :=
  div_pos (mul_pos (Real.log_pos (by norm_num)) (sc.rateDemand_pos j)) sc.bandwidth_pos

/-- Dual time-sum function `\hat u(λ) = ∑_{j ∈ J} b_j / u⁻¹(λ / a_j)` for `λ > 0`
(Eq. (31), `\label{eqapp1_2}`). -/
noncomputable def scUHat (sc : SingleCellNetwork J) (lam : ℝ) : ℝ :=
  ∑ j : J, scCoeffB sc j / uInv (lam / scCoeffA sc j)

/-- Definitional unfolding of `scUHat`. -/
theorem scUHat_def (sc : SingleCellNetwork J) (lam : ℝ) :
    scUHat sc lam = ∑ j : J, scCoeffB sc j / uInv (lam / scCoeffA sc j) :=
  rfl

/-- Strict positivity of `scUHat sc lam` for `lam > 0`. -/
theorem scUHat_pos (sc : SingleCellNetwork J) {lam : ℝ} (hlam : 0 < lam) :
    0 < scUHat sc lam := by
  rw [scUHat_def]
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  exact div_pos (scCoeffB_pos sc j) (uInv_pos (div_pos hlam (scCoeffA_pos sc j)))

/-- Strict antitonicity of `scUHat sc` on `(0, ∞)`. -/
theorem scUHat_strictAntiOn (sc : SingleCellNetwork J) : StrictAntiOn (scUHat sc) (Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  rw [scUHat_def, scUHat_def]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
  have ha := scCoeffA_pos sc j
  have hb := scCoeffB_pos sc j
  have hdiv : lam₁ / scCoeffA sc j < lam₂ / scCoeffA sc j := div_lt_div_of_pos_right hlt ha
  have hu1_pos : 0 < uInv (lam₁ / scCoeffA sc j) := uInv_pos (div_pos hlam₁ ha)
  have hu_lt : uInv (lam₁ / scCoeffA sc j) < uInv (lam₂ / scCoeffA sc j) :=
    uInv_strictMonoOn (div_pos hlam₁ ha).le (div_pos hlam₂ ha).le hdiv
  exact div_lt_div_of_pos_left hb hu1_pos hu_lt

omit [Fintype J] [Nonempty J] in
private lemma continuousOn_sum_of_mem {s : Finset J} {f : J → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ j ∈ s, ContinuousOn (f j) t) :
    ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 : (fun x ↦ ∑ j ∈ insert a s, f j x) = fun x ↦ f a x + ∑ j ∈ s, f j x := by
      ext x
      exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `scUHat sc` on `(0, ∞)`. -/
theorem scUHat_continuousOn (sc : SingleCellNetwork J) : ContinuousOn (scUHat sc) (Ioi 0) := by
  unfold scUHat
  refine continuousOn_sum_of_mem fun j _ ↦ ?_
  refine continuousOn_const.div ?_ ?_
  · exact uInv_continuousOn.comp (continuousOn_id.div_const _)
      (fun lam hlam ↦ (div_pos hlam (scCoeffA_pos sc j)).le)
  · intro lam hlam
    exact (uInv_pos (div_pos hlam (scCoeffA_pos sc j))).ne'

/-- `scUHat sc lam → +∞` as `lam → 0⁺`. -/
theorem tendsto_scUHat_nhdsWithin_zero (sc : SingleCellNetwork J) :
    Tendsto (scUHat sc) (𝓝[>] 0) atTop := by
  obtain ⟨j₀⟩ : Nonempty J := inferInstance
  have hterm : Tendsto (fun lam ↦ scCoeffB sc j₀ / uInv (lam / scCoeffA sc j₀)) (𝓝[>] 0) atTop := by
    have ha := scCoeffA_pos sc j₀
    have hb := scCoeffB_pos sc j₀
    have hdiv_tendsto : Tendsto (fun lam ↦ lam / scCoeffA sc j₀) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun lam ↦ lam / scCoeffA sc j₀) (𝓝[>] 0) (𝓝 (0 / scCoeffA sc j₀)) :=
          (tendsto_id.div_const _).mono_left nhdsWithin_le_nhds
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with lam hlam
        exact div_pos hlam ha
    have hu_tendsto : Tendsto (fun lam ↦ uInv (lam / scCoeffA sc j₀)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_uInv_nhdsWithin_zero.comp hdiv_tendsto, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact uInv_pos (div_pos hlam ha)
    exact Tendsto.const_mul_atTop hb (tendsto_inv_nhdsGT_zero.comp hu_tendsto)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hterm
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  rw [scUHat_def]
  refine Finset.single_le_sum (f := fun j ↦ scCoeffB sc j / uInv (lam / scCoeffA sc j))
    (fun j _ ↦ ?_) (Finset.mem_univ j₀)
  exact div_nonneg (scCoeffB_pos sc j).le (uInv_nonneg (div_nonneg hlam.le (scCoeffA_pos sc j).le))

/-- `scUHat sc lam → 0` as `lam → +∞`. -/
theorem tendsto_scUHat_atTop (sc : SingleCellNetwork J) :
    Tendsto (scUHat sc) atTop (𝓝 0) := by
  classical
  unfold scUHat
  have hterm : ∀ j : J, Tendsto (fun lam ↦ scCoeffB sc j / uInv (lam / scCoeffA sc j))
      atTop (𝓝 0) := by
    intro j
    have ha := scCoeffA_pos sc j
    have hdiv : Tendsto (fun lam ↦ lam / scCoeffA sc j) atTop atTop :=
      tendsto_id.atTop_mul_const (inv_pos.mpr ha)
    have hu : Tendsto (fun lam ↦ uInv (lam / scCoeffA sc j)) atTop atTop :=
      tendsto_uInv_atTop.comp hdiv
    exact tendsto_const_nhds.div_atTop hu
  suffices h : ∀ s : Finset J,
      Tendsto (fun lam ↦ ∑ j ∈ s, scCoeffB sc j / uInv (lam / scCoeffA sc j)) atTop (𝓝 0) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hterm a).add ih

/-- Existence and uniqueness of the positive Lagrange multiplier `λ^* > 0` satisfying
`\hat u(λ^*) = 1` (Appendix A, Eq. (31)). -/
theorem existsUnique_scUHat_eq_one (sc : SingleCellNetwork J) :
    ∃! lam : ℝ, 0 < lam ∧ scUHat sc lam = 1 := by
  have hzero := Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    ((tendsto_scUHat_nhdsWithin_zero sc).eventually (eventually_gt_atTop (2 : ℝ)))
  obtain ⟨lamLo, hlamLo_pos, hlamLo_gt⟩ := hzero.exists
  have htop := (tendsto_scUHat_atTop sc).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨M, hM⟩ := eventually_atTop.mp htop
  let lamHi := max (lamLo + 1) M
  have hlamLo_lt_Hi : lamLo < lamHi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hlamHi_lt : scUHat sc lamHi < 1 / 2 := hM lamHi (le_max_right _ _)
  have hcont : ContinuousOn (scUHat sc) (Icc lamLo lamHi) :=
    (scUHat_continuousOn sc).mono (fun x hx ↦ lt_of_lt_of_le hlamLo_pos hx.1)
  have hmem : (1 : ℝ) ∈ Icc (scUHat sc lamHi) (scUHat sc lamLo) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc' hlamLo_lt_Hi.le hcont hmem
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlamLo_pos hlam_mem.1
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, ?_⟩
  rintro lam' ⟨hlam'_pos, hlam'_eq⟩
  rcases lt_trichotomy lam' lam with hlt | rfl | hgt
  · have := scUHat_strictAntiOn sc hlam'_pos hlam_pos hlt
    linarith
  · rfl
  · have := scUHat_strictAntiOn sc hlam_pos hlam'_pos hgt
    linarith

/-! ### Closed-Form Single-Cell Sum-Power Minimizer (Appendix A) -/

/-- Unique positive Lagrange multiplier `λ^* > 0` for single-cell sum power minimization. -/
noncomputable def pmMultiplier (sc : SingleCellNetwork J) : ℝ :=
  Classical.choose (existsUnique_scUHat_eq_one sc).exists

/-- `0 < pmMultiplier sc`. -/
theorem pmMultiplier_pos (sc : SingleCellNetwork J) : 0 < pmMultiplier sc :=
  (Classical.choose_spec (existsUnique_scUHat_eq_one sc).exists).1

/-- `scUHat sc (pmMultiplier sc) = 1`. -/
theorem scUHat_pmMultiplier (sc : SingleCellNetwork J) : scUHat sc (pmMultiplier sc) = 1 :=
  (Classical.choose_spec (existsUnique_scUHat_eq_one sc).exists).2

/-- Closed-form optimal time allocation `m_j^* = b_j / u⁻¹(λ^* / a_j)` for single-cell sum
power minimization (Appendix A, Eq. (30)). -/
noncomputable def pmOptTime (sc : SingleCellNetwork J) (j : J) : ℝ :=
  scCoeffB sc j / uInv (pmMultiplier sc / scCoeffA sc j)

/-- Definitional unfolding of `pmOptTime`. -/
theorem pmOptTime_def (sc : SingleCellNetwork J) (j : J) :
    pmOptTime sc j = scCoeffB sc j / uInv (pmMultiplier sc / scCoeffA sc j) :=
  rfl

/-- Strict positivity of `pmOptTime sc j`. -/
theorem pmOptTime_pos (sc : SingleCellNetwork J) (j : J) : 0 < pmOptTime sc j :=
  div_pos (scCoeffB_pos sc j) (uInv_pos (div_pos (pmMultiplier_pos sc) (scCoeffA_pos sc j)))

/-- Full time resource utilization `∑_{j ∈ J} m_j^* = 1` for single-cell sum power
minimization. -/
theorem sum_pmOptTime (sc : SingleCellNetwork J) : ∑ j : J, pmOptTime sc j = 1 := by
  simpa only [pmOptTime, scUHat_def] using scUHat_pmMultiplier sc

/-- Multiplier identity `a_j u(b_j / m_j^*) = λ^*` for `pmOptTime`. -/
theorem coeffA_mul_uFunc_pmOptTime (sc : SingleCellNetwork J) (j : J) :
    scCoeffA sc j * uFunc (scCoeffB sc j / pmOptTime sc j) = pmMultiplier sc := by
  have ha := scCoeffA_pos sc j
  have hb := scCoeffB_pos sc j
  have hu_pos := uInv_pos (div_pos (pmMultiplier_pos sc) ha)
  have hdiv : scCoeffB sc j / pmOptTime sc j = uInv (pmMultiplier sc / scCoeffA sc j) := by
    rw [pmOptTime]
    field_simp [hb.ne', hu_pos.ne']
  rw [hdiv, uFunc_uInv (div_pos (pmMultiplier_pos sc) ha).le]
  exact mul_div_cancel₀ _ ha.ne'

/-- Closed-form optimal perspective power `\bar p_j^* = a_j m_j^* (e^{b_j / m_j^*} - 1)` for
single-cell sum power minimization (Appendix A, Eq. (24)). -/
noncomputable def pmOptPerspPower (sc : SingleCellNetwork J) (j : J) : ℝ :=
  scCoeffA sc j * pmOptTime sc j * (Real.exp (scCoeffB sc j / pmOptTime sc j) - 1)

/-- Definitional unfolding of `pmOptPerspPower`. -/
theorem pmOptPerspPower_def (sc : SingleCellNetwork J) (j : J) :
    pmOptPerspPower sc j =
      scCoeffA sc j * pmOptTime sc j * (Real.exp (scCoeffB sc j / pmOptTime sc j) - 1) :=
  rfl

/-- Strict positivity of `pmOptPerspPower sc j`. -/
theorem pmOptPerspPower_pos (sc : SingleCellNetwork J) (j : J) : 0 < pmOptPerspPower sc j := by
  unfold pmOptPerspPower
  have hexp : 0 < Real.exp (scCoeffB sc j / pmOptTime sc j) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (scCoeffB_pos sc j) (pmOptTime_pos sc j)))
  exact mul_pos (mul_pos (scCoeffA_pos sc j) (pmOptTime_pos sc j)) hexp

/-- Closed-form optimal power spectral density `p_j^* = \bar p_j^* / m_j^*`. -/
noncomputable def pmOptPower (sc : SingleCellNetwork J) (j : J) : ℝ :=
  pmOptPerspPower sc j / pmOptTime sc j

/-- Definitional unfolding of `pmOptPower`. -/
theorem pmOptPower_def (sc : SingleCellNetwork J) (j : J) :
    pmOptPower sc j = pmOptPerspPower sc j / pmOptTime sc j :=
  rfl

/-- Minimal total transmit power `P_{\min}(\bar D) = ∑_{j ∈ J} \bar p_j^*` required to meet all
rate demands `D_j` (Appendix B, line 1285). -/
noncomputable def pmMinPower (sc : SingleCellNetwork J) : ℝ :=
  ∑ j : J, pmOptPerspPower sc j

/-- Definitional unfolding of `pmMinPower`. -/
theorem pmMinPower_def (sc : SingleCellNetwork J) :
    pmMinPower sc = ∑ j : J, pmOptPerspPower sc j :=
  rfl

/-- Strict positivity of `pmMinPower sc`. -/
theorem pmMinPower_pos (sc : SingleCellNetwork J) : 0 < pmMinPower sc :=
  Finset.sum_pos (fun j _ ↦ pmOptPerspPower_pos sc j) Finset.univ_nonempty

/-- Every user achieves its exact minimal rate demand `singleCellPerspRate = D_j` at
`(pmOptTime sc, pmOptPerspPower sc)`. -/
theorem singleCellPerspRate_pmOpt (sc : SingleCellNetwork J) (j : J) :
    singleCellPerspRate sc (pmOptTime sc) (pmOptPerspPower sc) j = sc.rateDemand j := by
  rw [singleCellPerspRate_def, pmOptPerspPower, scCoeffA_def, scCoeffB_def]
  have hm := (pmOptTime_pos sc j).ne'
  have hg := (sc.gain_pos j).ne'
  have hn := sc.noise_pos.ne'
  have hB := sc.bandwidth_pos.ne'
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hratio :
      1 + sc.gain j * ((sc.noise / sc.gain j) * pmOptTime sc j *
        (Real.exp (Real.log 2 * sc.rateDemand j / sc.bandwidth / pmOptTime sc j) - 1)) /
        (sc.noise * pmOptTime sc j) =
      Real.exp (Real.log 2 * sc.rateDemand j / (sc.bandwidth * pmOptTime sc j)) := by
    field_simp [hg, hn, hm, hB]
    ring
  rw [hratio, Real.log_exp]
  field_simp [hB, hm, hl2]

/-- Rate-demand lower bound on average power: if `0 < m_j`, `0 ≤ \bar p_j`, and
`D_j ≤ singleCellPerspRate sc m \bar p j`, then `a_j m_j (e^{b_j / m_j} - 1) ≤ \bar p_j`. -/
theorem perspPower_ge_of_demand_le (sc : SingleCellNetwork J) {m pBar : J → ℝ} {j : J}
    (hm : 0 < m j) (hpBar : 0 ≤ pBar j) (hr : sc.rateDemand j ≤ singleCellPerspRate sc m pBar j) :
    scCoeffA sc j * m j * (Real.exp (scCoeffB sc j / m j) - 1) ≤ pBar j := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB := sc.bandwidth_pos
  have hn := sc.noise_pos
  have hg := sc.gain_pos j
  rw [singleCellPerspRate_def] at hr
  have hlog_ge : scCoeffB sc j / m j ≤ Real.log (1 + sc.gain j * pBar j / (sc.noise * m j)) := by
    rw [scCoeffB_def]
    have h1 : Real.log 2 * sc.rateDemand j ≤
        sc.bandwidth * m j * Real.log (1 + sc.gain j * pBar j / (sc.noise * m j)) := by
      have hmul := mul_le_mul_of_nonneg_left hr hlog2.le
      have hident : Real.log 2 * (sc.bandwidth * m j *
          (Real.log (1 + sc.gain j * pBar j / (sc.noise * m j)) / Real.log 2)) =
          sc.bandwidth * m j * Real.log (1 + sc.gain j * pBar j / (sc.noise * m j)) := by
        field_simp [hlog2.ne']
      linarith
    rw [div_div, div_le_iff₀ (mul_pos hB hm)]
    linarith
  have hexp_ge : Real.exp (scCoeffB sc j / m j) ≤ 1 + sc.gain j * pBar j / (sc.noise * m j) := by
    have hpos : 0 < 1 + sc.gain j * pBar j / (sc.noise * m j) := by positivity
    calc
      Real.exp (scCoeffB sc j / m j)
        ≤ Real.exp (Real.log (1 + sc.gain j * pBar j / (sc.noise * m j))) :=
          Real.exp_le_exp.mpr hlog_ge
      _ = 1 + sc.gain j * pBar j / (sc.noise * m j) := Real.exp_log hpos
  rw [scCoeffA_def]
  have hsub : Real.exp (scCoeffB sc j / m j) - 1 ≤ sc.gain j * pBar j / (sc.noise * m j) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsub (mul_pos (div_pos hn hg) hm).le
  have hident :
      (sc.noise / sc.gain j) * m j * (sc.gain j * pBar j / (sc.noise * m j)) = pBar j := by
    field_simp [hg.ne', hn.ne', hm.ne']
  linarith

/-- Global optimality and uniqueness lower bound for single-cell sum power minimization
(Appendix A): for ANY `(m, \bar p)` satisfying `m ≥ 0`, `\bar p ≥ 0`, rate demands
`D_j ≤ singleCellPerspRate sc m \bar p j`, and `∑_j m_j ≤ 1`,
1. `pmMinPower sc ≤ ∑_j \bar p_j`, and
2. `∑_j \bar p_j = pmMinPower sc ↔ m = pmOptTime sc ∧ \bar p = pmOptPerspPower sc`. -/
theorem pmOpt_lower_bound (sc : SingleCellNetwork J) {m pBar : J → ℝ}
    (hm : ∀ j, 0 ≤ m j) (hpBar : ∀ j, 0 ≤ pBar j)
    (hdemand : ∀ j, sc.rateDemand j ≤ singleCellPerspRate sc m pBar j)
    (htime : ∑ j : J, m j ≤ 1) :
    pmMinPower sc ≤ ∑ j : J, pBar j ∧
      (∑ j : J, pBar j = pmMinPower sc ↔ m = pmOptTime sc ∧ pBar = pmOptPerspPower sc) := by
  have hm_pos : ∀ j, 0 < m j := by
    intro j
    by_contra hle
    have hm0 : m j = 0 := le_antisymm (not_lt.mp hle) (hm j)
    have hr0 := singleCellPerspRate_zero_of_m_zero sc (pBar := pBar) hm0
    linarith [hdemand j, sc.rateDemand_pos j]
  have hpoint : ∀ j,
      pmOptPerspPower sc j - pmMultiplier sc * (m j - pmOptTime sc j) ≤ pBar j := by
    intro j
    have ha := scCoeffA_pos sc j
    have hb := scCoeffB_pos sc j
    have htan := perspExp_tangent_le hb (hm_pos j) (pmOptTime_pos sc j)
    have hmul := mul_le_mul_of_nonneg_left htan ha.le
    have hcoeff := coeffA_mul_uFunc_pmOptTime sc j
    have hp := perspPower_ge_of_demand_le sc (hm_pos j) (hpBar j) (hdemand j)
    have hident :
        scCoeffA sc j * (pmOptTime sc j * (Real.exp (scCoeffB sc j / pmOptTime sc j) - 1) -
          uFunc (scCoeffB sc j / pmOptTime sc j) * (m j - pmOptTime sc j)) =
        pmOptPerspPower sc j - pmMultiplier sc * (m j - pmOptTime sc j) := by
      rw [pmOptPerspPower]
      calc
        scCoeffA sc j * (pmOptTime sc j * (Real.exp (scCoeffB sc j / pmOptTime sc j) - 1) -
            uFunc (scCoeffB sc j / pmOptTime sc j) * (m j - pmOptTime sc j))
          = scCoeffA sc j * pmOptTime sc j * (Real.exp (scCoeffB sc j / pmOptTime sc j) - 1) -
              (scCoeffA sc j * uFunc (scCoeffB sc j / pmOptTime sc j)) *
                (m j - pmOptTime sc j) := by
            ring
        _ = scCoeffA sc j * pmOptTime sc j * (Real.exp (scCoeffB sc j / pmOptTime sc j) - 1) -
              pmMultiplier sc * (m j - pmOptTime sc j) := by rw [hcoeff]
    linarith
  have hsum : pmMinPower sc + pmMultiplier sc * (1 - ∑ j : J, m j) ≤ ∑ j : J, pBar j := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hpoint j)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_pmOptTime sc] at hs
    change pmMinPower sc - pmMultiplier sc * ((∑ j : J, m j) - 1) ≤ ∑ j : J, pBar j at hs
    linarith
  have hslack : 0 ≤ pmMultiplier sc * (1 - ∑ j : J, m j) :=
    mul_nonneg (pmMultiplier_pos sc).le (by linarith)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hslack0 : pmMultiplier sc * (1 - ∑ j : J, m j) = 0 := by linarith
    have hsum_m1 : ∑ j : J, m j = 1 := by
      have h1 : 1 - ∑ j : J, m j = 0 :=
        (mul_eq_zero.mp hslack0).resolve_left (pmMultiplier_pos sc).ne'
      linarith
    have hpoint_eq : ∀ j,
        pmOptPerspPower sc j - pmMultiplier sc * (m j - pmOptTime sc j) = pBar j := by
      intro j
      by_contra hne
      have hlt : pmOptPerspPower sc j - pmMultiplier sc * (m j - pmOptTime sc j) < pBar j :=
        lt_of_le_of_ne (hpoint j) hne
      have hsum_lt :
          ∑ k : J, (pmOptPerspPower sc k - pmMultiplier sc * (m k - pmOptTime sc k)) <
            ∑ k : J, pBar k :=
        Finset.sum_lt_sum (fun k _ ↦ hpoint k) ⟨j, Finset.mem_univ j, hlt⟩
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        sum_pmOptTime sc, hsum_m1] at hsum_lt
      change pmMinPower sc - pmMultiplier sc * (1 - 1) < ∑ k : J, pBar k at hsum_lt
      linarith
    have hm_eq : m = pmOptTime sc := by
      ext j
      by_contra hne
      have ha := scCoeffA_pos sc j
      have hb := scCoeffB_pos sc j
      have htan_lt := perspExp_tangent_lt hb (hm_pos j) (pmOptTime_pos sc j) hne
      have hmul := mul_lt_mul_of_pos_left htan_lt ha
      have hp := perspPower_ge_of_demand_le sc (hm_pos j) (hpBar j) (hdemand j)
      have hcoeff := coeffA_mul_uFunc_pmOptTime sc j
      have hpeq := hpoint_eq j
      rw [pmOptPerspPower] at hpeq
      have hident :
          scCoeffA sc j * (pmOptTime sc j * (Real.exp (scCoeffB sc j / pmOptTime sc j) - 1) -
            uFunc (scCoeffB sc j / pmOptTime sc j) * (m j - pmOptTime sc j)) =
          scCoeffA sc j * pmOptTime sc j * (Real.exp (scCoeffB sc j / pmOptTime sc j) - 1) -
            pmMultiplier sc * (m j - pmOptTime sc j) := by
        calc
          scCoeffA sc j * (pmOptTime sc j * (Real.exp (scCoeffB sc j / pmOptTime sc j) - 1) -
              uFunc (scCoeffB sc j / pmOptTime sc j) * (m j - pmOptTime sc j))
            = scCoeffA sc j * pmOptTime sc j * (Real.exp (scCoeffB sc j / pmOptTime sc j) - 1) -
                (scCoeffA sc j * uFunc (scCoeffB sc j / pmOptTime sc j)) *
                  (m j - pmOptTime sc j) := by
              ring
          _ = scCoeffA sc j * pmOptTime sc j * (Real.exp (scCoeffB sc j / pmOptTime sc j) - 1) -
                pmMultiplier sc * (m j - pmOptTime sc j) := by rw [hcoeff]
      linarith
    refine ⟨hm_eq, ?_⟩
    ext j
    have hpeq := hpoint_eq j
    rw [hm_eq, sub_self, mul_zero, sub_zero] at hpeq
    exact hpeq.symm
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Feasibility of `(pmOptTime sc, pmOptPerspPower sc)` for Problem (8) whenever
`pmMinPower sc ≤ sc.pMax`. -/
theorem pmOptPersp_feasible (sc : SingleCellNetwork J) (hfeas : pmMinPower sc ≤ sc.pMax) :
    IsFeasibleSingleCellPersp sc (pmOptTime sc) (pmOptPerspPower sc) where
  m_nonneg j := (pmOptTime_pos sc j).le
  pBar_nonneg j := (pmOptPerspPower_pos sc j).le
  demand_le j := (singleCellPerspRate_pmOpt sc j).ge
  time_le := (sum_pmOptTime sc).le
  power_le := hfeas

/-- Problem (8) is feasible if and only if `pmMinPower sc ≤ sc.pMax`. -/
theorem isFeasibleSingleCellPersp_iff (sc : SingleCellNetwork J) :
    (∃ m pBar, IsFeasibleSingleCellPersp sc m pBar) ↔ pmMinPower sc ≤ sc.pMax := by
  constructor
  · rintro ⟨m, pBar, h⟩
    have hlb := pmOpt_lower_bound sc h.m_nonneg h.pBar_nonneg h.demand_le h.time_le
    exact le_trans hlb.1 h.power_le
  · intro hle
    exact ⟨pmOptTime sc, pmOptPerspPower sc, pmOptPersp_feasible sc hle⟩

/-! ### Closed-Form Single-Cell Sum-Rate Maximizer (Appendix B) -/

/-- Auxiliary ratio `x_{j₀}(γ) = B g_{j₀} / ((ln 2) σ² γ)` from Appendix B (Eq. (45)). -/
noncomputable def rmBestRatio (sc : SingleCellNetwork J) (j₀ : J) (gamma : ℝ) : ℝ :=
  sc.bandwidth * sc.gain j₀ / (Real.log 2 * sc.noise * gamma)

/-- Auxiliary ratio `x_j(γ) = w⁻¹((g_j / g_{j₀}) w(x_{j₀}(γ)))` for `j ≠ j₀` (Eq. (45)). -/
noncomputable def rmOtherRatio (sc : SingleCellNetwork J) (j₀ : J) (gamma : ℝ) (j : J) : ℝ :=
  wInv ((sc.gain j / sc.gain j₀) * wFunc (rmBestRatio sc j₀ gamma))

/-- Candidate time allocation `(m_j(γ))_{j ∈ J}` for single-cell sum rate maximization
(Eqs. (46) and (50)). -/
noncomputable def rmCandTime (sc : SingleCellNetwork J) [DecidableEq J]
    (j₀ : J) (gamma : ℝ) (j : J) : ℝ :=
  if j = j₀ then
    1 - ∑ k ∈ Finset.univ.erase j₀, scCoeffB sc k / Real.log (rmOtherRatio sc j₀ gamma k)
  else
    scCoeffB sc j / Real.log (rmOtherRatio sc j₀ gamma j)

/-- Candidate perspective power `(\bar p_j(γ))_{j ∈ J}` for single-cell sum rate maximization
(Eqs. (47), (51), and (52)). -/
noncomputable def rmCandPerspPower (sc : SingleCellNetwork J) [DecidableEq J]
    (j₀ : J) (gamma : ℝ) (j : J) : ℝ :=
  if j = j₀ then
    scCoeffA sc j₀ * rmCandTime sc j₀ gamma j₀ * (rmBestRatio sc j₀ gamma - 1)
  else
    scCoeffA sc j * rmCandTime sc j₀ gamma j * (rmOtherRatio sc j₀ gamma j - 1)

/-- Threshold multiplier `γ_{\min} = (B g_{j₀} / ((ln 2) σ²)) exp(-b_{j₀} / m_{j₀}^*)` at which
the sum-rate maximizer coincides with the sum-power minimizer. -/
noncomputable def rmGammaMin (sc : SingleCellNetwork J) (j₀ : J) : ℝ :=
  (sc.bandwidth * sc.gain j₀ / (Real.log 2 * sc.noise)) *
    Real.exp (-scCoeffB sc j₀ / pmOptTime sc j₀)

private lemma rmGammaMin_pos (sc : SingleCellNetwork J) (j₀ : J) : 0 < rmGammaMin sc j₀ := by
  unfold rmGammaMin
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact mul_pos (div_pos (mul_pos sc.bandwidth_pos (sc.gain_pos j₀)) (mul_pos hlog2 sc.noise_pos))
    (Real.exp_pos _)

private lemma rmBestRatio_pos (sc : SingleCellNetwork J) (j₀ : J) {gamma : ℝ} (hgamma : 0 < gamma) :
    0 < rmBestRatio sc j₀ gamma := by
  unfold rmBestRatio
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_pos (mul_pos sc.bandwidth_pos (sc.gain_pos j₀))
    (mul_pos (mul_pos hlog2 sc.noise_pos) hgamma)

private lemma rmBestRatio_gammaMin (sc : SingleCellNetwork J) (j₀ : J) :
    rmBestRatio sc j₀ (rmGammaMin sc j₀) = Real.exp (scCoeffB sc j₀ / pmOptTime sc j₀) := by
  unfold rmBestRatio rmGammaMin
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hB : sc.bandwidth ≠ 0 := sc.bandwidth_pos.ne'
  have hg : sc.gain j₀ ≠ 0 := (sc.gain_pos j₀).ne'
  have hn : sc.noise ≠ 0 := sc.noise_pos.ne'
  have hexp_neg : Real.exp (-scCoeffB sc j₀ / pmOptTime sc j₀) =
      (Real.exp (scCoeffB sc j₀ / pmOptTime sc j₀))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  rw [hexp_neg]
  have hexp_ne : Real.exp (scCoeffB sc j₀ / pmOptTime sc j₀) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hlog2, hB, hg, hn, hexp_ne]

private lemma one_lt_rmBestRatio_of_le_gammaMin (sc : SingleCellNetwork J) (j₀ : J)
    {gamma : ℝ} (hgamma0 : 0 < gamma) (hgamma : gamma ≤ rmGammaMin sc j₀) :
    1 < rmBestRatio sc j₀ gamma := by
  have h1 : rmBestRatio sc j₀ (rmGammaMin sc j₀) ≤ rmBestRatio sc j₀ gamma := by
    unfold rmBestRatio
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_le_div_of_nonneg_left (mul_pos sc.bandwidth_pos (sc.gain_pos j₀)).le
      (mul_pos (mul_pos hlog2 sc.noise_pos) hgamma0)
      (mul_le_mul_of_nonneg_left hgamma (mul_pos hlog2 sc.noise_pos).le)
  rw [rmBestRatio_gammaMin] at h1
  have hgt : 1 < Real.exp (scCoeffB sc j₀ / pmOptTime sc j₀) :=
    Real.one_lt_exp_iff.mpr (div_pos (scCoeffB_pos sc j₀) (pmOptTime_pos sc j₀))
  linarith

private lemma rmOtherRatio_gammaMin (sc : SingleCellNetwork J) (j₀ : J) (j : J) :
    rmOtherRatio sc j₀ (rmGammaMin sc j₀) j = Real.exp (scCoeffB sc j / pmOptTime sc j) := by
  unfold rmOtherRatio
  rw [rmBestRatio_gammaMin, wFunc_exp]
  have hratio : (sc.gain j / sc.gain j₀) * uFunc (scCoeffB sc j₀ / pmOptTime sc j₀) =
      pmMultiplier sc / scCoeffA sc j := by
    have hcoeff0 := coeffA_mul_uFunc_pmOptTime sc j₀
    rw [scCoeffA_def] at hcoeff0 ⊢
    have hn : sc.noise ≠ 0 := sc.noise_pos.ne'
    have hg0 : sc.gain j₀ ≠ 0 := (sc.gain_pos j₀).ne'
    have hgj : sc.gain j ≠ 0 := (sc.gain_pos j).ne'
    have hu_eq : uFunc (scCoeffB sc j₀ / pmOptTime sc j₀) =
        pmMultiplier sc * sc.gain j₀ / sc.noise := by
      field_simp [hn, hg0] at hcoeff0 ⊢
      linarith
    rw [hu_eq]
    field_simp [hn, hg0, hgj]
  rw [hratio, wInv_def]
  have ha := scCoeffA_pos sc j
  have hb := scCoeffB_pos sc j
  have hu_pos := uInv_pos (div_pos (pmMultiplier_pos sc) ha)
  have heq : uInv (pmMultiplier sc / scCoeffA sc j) = scCoeffB sc j / pmOptTime sc j := by
    rw [pmOptTime]
    field_simp [hb.ne', hu_pos.ne']
  rw [heq]

private lemma rmCand_gammaMin_eq_pmOpt (sc : SingleCellNetwork J) [DecidableEq J] (j₀ : J) :
    rmCandTime sc j₀ (rmGammaMin sc j₀) = pmOptTime sc ∧
      rmCandPerspPower sc j₀ (rmGammaMin sc j₀) = pmOptPerspPower sc := by
  have hother_m : ∀ j, j ≠ j₀ → rmCandTime sc j₀ (rmGammaMin sc j₀) j = pmOptTime sc j := by
    intro j hj
    simp only [rmCandTime, hj, ↓reduceIte, rmOtherRatio_gammaMin, Real.log_exp]
    have hb := (scCoeffB_pos sc j).ne'
    have hm := (pmOptTime_pos sc j).ne'
    field_simp [hb, hm]
  have hm0 : rmCandTime sc j₀ (rmGammaMin sc j₀) j₀ = pmOptTime sc j₀ := by
    simp only [rmCandTime, ↓reduceIte]
    have hsum_eq :
        ∑ k ∈ Finset.univ.erase j₀,
            scCoeffB sc k / Real.log (rmOtherRatio sc j₀ (rmGammaMin sc j₀) k) =
          ∑ k ∈ Finset.univ.erase j₀, pmOptTime sc k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
      simpa only [rmCandTime, hk_ne, ↓reduceIte] using hother_m k hk_ne
    rw [hsum_eq]
    have htot := sum_pmOptTime sc
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at htot
    linarith
  have hm_eq : rmCandTime sc j₀ (rmGammaMin sc j₀) = pmOptTime sc := by
    ext j
    by_cases hj : j = j₀
    · subst hj
      exact hm0
    · exact hother_m j hj
  refine ⟨hm_eq, ?_⟩
  ext j
  by_cases hj : j = j₀
  · subst hj
    simp only [rmCandPerspPower, ↓reduceIte, hm_eq, rmBestRatio_gammaMin, pmOptPerspPower]
  · simp only [rmCandPerspPower, hj, ↓reduceIte, hm_eq, rmOtherRatio_gammaMin, pmOptPerspPower]

private lemma rmCandTime_other_le_pmOptTime (sc : SingleCellNetwork J) [DecidableEq J] (j₀ : J)
    {gamma : ℝ} (hgamma0 : 0 < gamma) (hgamma : gamma ≤ rmGammaMin sc j₀)
    {j : J} (hj : j ≠ j₀) :
    0 < rmCandTime sc j₀ gamma j ∧ rmCandTime sc j₀ gamma j ≤ pmOptTime sc j := by
  have hbest_ge : rmBestRatio sc j₀ (rmGammaMin sc j₀) ≤ rmBestRatio sc j₀ gamma := by
    unfold rmBestRatio
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_le_div_of_nonneg_left (mul_pos sc.bandwidth_pos (sc.gain_pos j₀)).le
      (mul_pos (mul_pos hlog2 sc.noise_pos) hgamma0)
      (mul_le_mul_of_nonneg_left hgamma (mul_pos hlog2 sc.noise_pos).le)
  have hbest1 : 1 < rmBestRatio sc j₀ (rmGammaMin sc j₀) := by
    rw [rmBestRatio_gammaMin]
    exact Real.one_lt_exp_iff.mpr (div_pos (scCoeffB_pos sc j₀) (pmOptTime_pos sc j₀))
  have hw_pos : 0 < wFunc (rmBestRatio sc j₀ (rmGammaMin sc j₀)) := wFunc_pos hbest1
  have hw_le : wFunc (rmBestRatio sc j₀ (rmGammaMin sc j₀)) ≤ wFunc (rmBestRatio sc j₀ gamma) := by
    rcases hbest_ge.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (wFunc_strictMonoOn hbest1.le (hbest1.trans hlt).le hlt).le
  have hgratio : 0 < sc.gain j / sc.gain j₀ := div_pos (sc.gain_pos j) (sc.gain_pos j₀)
  have harg1 : 0 < (sc.gain j / sc.gain j₀) * wFunc (rmBestRatio sc j₀ (rmGammaMin sc j₀)) :=
    mul_pos hgratio hw_pos
  have harg_le : (sc.gain j / sc.gain j₀) * wFunc (rmBestRatio sc j₀ (rmGammaMin sc j₀)) ≤
      (sc.gain j / sc.gain j₀) * wFunc (rmBestRatio sc j₀ gamma) :=
    mul_le_mul_of_nonneg_left hw_le hgratio.le
  have hother1 : 1 < rmOtherRatio sc j₀ (rmGammaMin sc j₀) j := one_lt_wInv harg1
  have hother_le : rmOtherRatio sc j₀ (rmGammaMin sc j₀) j ≤ rmOtherRatio sc j₀ gamma j := by
    unfold rmOtherRatio
    rcases harg_le.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (wInv_strictMonoOn harg1.le (harg1.trans hlt).le hlt).le
  have hlog1 : 0 < Real.log (rmOtherRatio sc j₀ (rmGammaMin sc j₀) j) := Real.log_pos hother1
  have hlog_le : Real.log (rmOtherRatio sc j₀ (rmGammaMin sc j₀) j) ≤
      Real.log (rmOtherRatio sc j₀ gamma j) :=
    Real.log_le_log (zero_lt_one.trans hother1) hother_le
  have hb := scCoeffB_pos sc j
  have hpos : 0 < rmCandTime sc j₀ gamma j := by
    simp only [rmCandTime, hj, ↓reduceIte]
    exact div_pos hb (lt_of_lt_of_le hlog1 hlog_le)
  have hle : rmCandTime sc j₀ gamma j ≤ pmOptTime sc j := by
    have h1 : rmCandTime sc j₀ gamma j ≤ rmCandTime sc j₀ (rmGammaMin sc j₀) j := by
      simp only [rmCandTime, hj, ↓reduceIte]
      exact div_le_div_of_nonneg_left hb.le hlog1 hlog_le
    rw [(rmCand_gammaMin_eq_pmOpt sc j₀).1] at h1
    exact h1
  exact ⟨hpos, hle⟩

private lemma pmOptTime_le_rmCandTime_best (sc : SingleCellNetwork J) [DecidableEq J] (j₀ : J)
    {gamma : ℝ} (hgamma0 : 0 < gamma) (hgamma : gamma ≤ rmGammaMin sc j₀) :
    pmOptTime sc j₀ ≤ rmCandTime sc j₀ gamma j₀ := by
  have hsum_le :
      ∑ k ∈ Finset.univ.erase j₀, scCoeffB sc k / Real.log (rmOtherRatio sc j₀ gamma k) ≤
        ∑ k ∈ Finset.univ.erase j₀, pmOptTime sc k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_ne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
    simpa only [rmCandTime, hk_ne, ↓reduceIte] using
      (rmCandTime_other_le_pmOptTime sc j₀ hgamma0 hgamma hk_ne).2
  have htot := sum_pmOptTime sc
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at htot
  simp only [rmCandTime, ↓reduceIte]
  linarith

private lemma log_div_self_lt_of_lt {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    Real.log a - 1 + a⁻¹ < Real.log b - 1 + b⁻¹ := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := ha0.trans hab
  have hinv_pos : 0 < a / b := div_pos ha0 hb0
  have hne : Real.log (a / b) ≠ 0 := (Real.log_neg hinv_pos ((div_lt_one hb0).mpr hab)).ne
  have h1 := Real.add_one_lt_exp hne
  rw [Real.exp_log hinv_pos, Real.log_div ha0.ne' hb0.ne'] at h1
  have hsub : a / b - 1 < b⁻¹ - a⁻¹ := by
    have hpos_num : 0 < (b - a) * (a - 1) :=
      mul_pos (sub_pos.mpr hab) (sub_pos.mpr ha)
    have heq : (b⁻¹ - a⁻¹) - (a / b - 1) = (b - a) * (a - 1) / (a * b) := by
      field_simp [ha0.ne', hb0.ne']
      ring
    have hdiv : 0 < (b - a) * (a - 1) / (a * b) := div_pos hpos_num (mul_pos ha0 hb0)
    linarith
  linarith

private lemma rmCand_feasible_of_sum_eq_pMax (sc : SingleCellNetwork J) [DecidableEq J] (j₀ : J)
    {gamma : ℝ} (hgamma0 : 0 < gamma) (hgamma_lt : gamma < rmGammaMin sc j₀)
    (hsumP : ∑ j : J, rmCandPerspPower sc j₀ gamma j = sc.pMax) :
    IsFeasibleSingleCellPersp sc (rmCandTime sc j₀ gamma) (rmCandPerspPower sc j₀ gamma) ∧
      (∑ j : J, rmCandTime sc j₀ gamma j = 1) ∧
      (∑ j : J, rmCandPerspPower sc j₀ gamma j = sc.pMax) ∧
      (∀ j, j ≠ j₀ →
        singleCellPerspRate sc (rmCandTime sc j₀ gamma) (rmCandPerspPower sc j₀ gamma) j =
          sc.rateDemand j) ∧
      (sc.rateDemand j₀ <
        singleCellPerspRate sc (rmCandTime sc j₀ gamma) (rmCandPerspPower sc j₀ gamma) j₀) := by
  have hbest_gt : rmBestRatio sc j₀ (rmGammaMin sc j₀) < rmBestRatio sc j₀ gamma := by
    unfold rmBestRatio
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_lt_div_of_pos_left (mul_pos sc.bandwidth_pos (sc.gain_pos j₀))
      (mul_pos (mul_pos hlog2 sc.noise_pos) hgamma0)
      (mul_lt_mul_of_pos_left hgamma_lt (mul_pos hlog2 sc.noise_pos))
  have hm_pos : ∀ j, 0 < rmCandTime sc j₀ gamma j := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      exact lt_of_lt_of_le (pmOptTime_pos sc j)
        (pmOptTime_le_rmCandTime_best sc j hgamma0 hgamma_lt.le)
    · exact (rmCandTime_other_le_pmOptTime sc j₀ hgamma0 hgamma_lt.le hj).1
  have hsum_m1 : ∑ j : J, rmCandTime sc j₀ gamma j = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have h1 : rmCandTime sc j₀ gamma j₀ =
        1 - ∑ k ∈ Finset.univ.erase j₀, rmCandTime sc j₀ gamma k := by
      simp only [rmCandTime, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
      simp only [hk_ne, ↓reduceIte]
    linarith
  have hrate_other : ∀ j, j ≠ j₀ →
      singleCellPerspRate sc (rmCandTime sc j₀ gamma) (rmCandPerspPower sc j₀ gamma) j =
        sc.rateDemand j := by
    intro j hj
    have hx0 := one_lt_rmBestRatio_of_le_gammaMin sc j₀ hgamma0 hgamma_lt.le
    have hw0 := wFunc_pos hx0
    have harg_pos : 0 < (sc.gain j / sc.gain j₀) * wFunc (rmBestRatio sc j₀ gamma) :=
      mul_pos (div_pos (sc.gain_pos j) (sc.gain_pos j₀)) hw0
    have hother_gt1 : 1 < rmOtherRatio sc j₀ gamma j := one_lt_wInv harg_pos
    have hlog_pos : 0 < Real.log (rmOtherRatio sc j₀ gamma j) := Real.log_pos hother_gt1
    rw [singleCellPerspRate_def, rmCandPerspPower, rmCandTime]
    simp only [hj, ↓reduceIte]
    rw [scCoeffA_def, scCoeffB_def]
    have hg := (sc.gain_pos j).ne'
    have hn := sc.noise_pos.ne'
    have hB := sc.bandwidth_pos.ne'
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hD := (sc.rateDemand_pos j).ne'
    have hl_ne := hlog_pos.ne'
    have hratio :
        1 + sc.gain j * ((sc.noise / sc.gain j) *
          (Real.log 2 * sc.rateDemand j / sc.bandwidth / Real.log (rmOtherRatio sc j₀ gamma j)) *
          (rmOtherRatio sc j₀ gamma j - 1)) /
          (sc.noise * (Real.log 2 * sc.rateDemand j / sc.bandwidth /
            Real.log (rmOtherRatio sc j₀ gamma j))) =
        rmOtherRatio sc j₀ gamma j := by
      field_simp [hg, hn, hB, hD, hl2, hl_ne]
      ring
    rw [hratio]
    field_simp [hB, hl2, hl_ne]
  have hrate_best : sc.rateDemand j₀ <
      singleCellPerspRate sc (rmCandTime sc j₀ gamma) (rmCandPerspPower sc j₀ gamma) j₀ := by
    rw [singleCellPerspRate_def, rmCandPerspPower]
    simp only [↓reduceIte]
    rw [scCoeffA_def]
    have hm0 := hm_pos j₀
    have hg := (sc.gain_pos j₀).ne'
    have hn := sc.noise_pos.ne'
    have hB := sc.bandwidth_pos
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hratio :
        1 + sc.gain j₀ * ((sc.noise / sc.gain j₀) * rmCandTime sc j₀ gamma j₀ *
          (rmBestRatio sc j₀ gamma - 1)) / (sc.noise * rmCandTime sc j₀ gamma j₀) =
        rmBestRatio sc j₀ gamma := by
      field_simp [hg, hn, hm0.ne']
      ring
    rw [hratio]
    have hlog_gt : scCoeffB sc j₀ / pmOptTime sc j₀ < Real.log (rmBestRatio sc j₀ gamma) := by
      have h1 : Real.log (rmBestRatio sc j₀ (rmGammaMin sc j₀)) <
          Real.log (rmBestRatio sc j₀ gamma) :=
        Real.log_lt_log (rmBestRatio_pos sc j₀ (rmGammaMin_pos sc j₀)) hbest_gt
      rwa [rmBestRatio_gammaMin, Real.log_exp] at h1
    have hm_ge := pmOptTime_le_rmCandTime_best sc j₀ hgamma0 hgamma_lt.le
    have hdiv_le : scCoeffB sc j₀ / rmCandTime sc j₀ gamma j₀ ≤ scCoeffB sc j₀ / pmOptTime sc j₀ :=
      div_le_div_of_nonneg_left (scCoeffB_pos sc j₀).le (pmOptTime_pos sc j₀) hm_ge
    have hlt1 : scCoeffB sc j₀ / rmCandTime sc j₀ gamma j₀ < Real.log (rmBestRatio sc j₀ gamma) :=
      lt_of_le_of_lt hdiv_le hlog_gt
    rw [scCoeffB_def, div_div, div_lt_iff₀ (mul_pos hB hm0)] at hlt1
    have hmul := mul_lt_mul_of_pos_right hlt1 (inv_pos.mpr hlog2)
    have hident1 : Real.log 2 * sc.rateDemand j₀ * (Real.log 2)⁻¹ = sc.rateDemand j₀ := by
      field_simp [hlog2.ne']
    have hident2 : Real.log (rmBestRatio sc j₀ gamma) * (sc.bandwidth * rmCandTime sc j₀ gamma j₀) *
        (Real.log 2)⁻¹ =
        sc.bandwidth * rmCandTime sc j₀ gamma j₀ *
          (Real.log (rmBestRatio sc j₀ gamma) / Real.log 2) := by
      ring
    linarith
  have hpBar_nonneg : ∀ j, 0 ≤ rmCandPerspPower sc j₀ gamma j := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [rmCandPerspPower, ↓reduceIte]
      have hx0 := one_lt_rmBestRatio_of_le_gammaMin sc j hgamma0 hgamma_lt.le
      exact mul_nonneg (mul_nonneg (scCoeffA_pos sc j).le (hm_pos j).le) (by linarith)
    · simp only [rmCandPerspPower, hj, ↓reduceIte]
      have hx0 := one_lt_rmBestRatio_of_le_gammaMin sc j₀ hgamma0 hgamma_lt.le
      have harg_pos : 0 < (sc.gain j / sc.gain j₀) * wFunc (rmBestRatio sc j₀ gamma) :=
        mul_pos (div_pos (sc.gain_pos j) (sc.gain_pos j₀)) (wFunc_pos hx0)
      have hgt1 : 1 < rmOtherRatio sc j₀ gamma j := one_lt_wInv harg_pos
      exact mul_nonneg (mul_nonneg (scCoeffA_pos sc j).le (hm_pos j).le) (by linarith)
  have hfeas_cand :
      IsFeasibleSingleCellPersp sc (rmCandTime sc j₀ gamma) (rmCandPerspPower sc j₀ gamma) := by
    refine ⟨fun j ↦ (hm_pos j).le, hpBar_nonneg, ?_, hsum_m1.le, hsumP.le⟩
    intro j
    by_cases hj : j = j₀
    · subst hj
      exact hrate_best.le
    · exact (hrate_other j hj).ge
  exact ⟨hfeas_cand, hsum_m1, hsumP, hrate_other, hrate_best⟩

private lemma rmCand_global_max_of_feasible (sc : SingleCellNetwork J) [DecidableEq J] (j₀ : J)
    (hbest : ∀ j, j ≠ j₀ → sc.gain j < sc.gain j₀)
    {gamma : ℝ} (hgamma0 : 0 < gamma) (hgamma_lt : gamma < rmGammaMin sc j₀)
    (hsumP : ∑ j : J, rmCandPerspPower sc j₀ gamma j = sc.pMax)
    {m pBar : J → ℝ} (hfeas : IsFeasibleSingleCellPersp sc m pBar) :
    (∑ j : J, singleCellPerspRate sc m pBar j ≤
      ∑ j : J, singleCellPerspRate sc
        (rmCandTime sc j₀ gamma) (rmCandPerspPower sc j₀ gamma) j) ∧
    (∑ j : J, singleCellPerspRate sc m pBar j =
      ∑ j : J, singleCellPerspRate sc
        (rmCandTime sc j₀ gamma) (rmCandPerspPower sc j₀ gamma) j →
      m = rmCandTime sc j₀ gamma ∧ pBar = rmCandPerspPower sc j₀ gamma) := by
  obtain ⟨hfeas_star, hsum_m1, hsum_p, hrate_other, _⟩ :=
    rmCand_feasible_of_sum_eq_pMax sc j₀ hgamma0 hgamma_lt hsumP
  let mStar := rmCandTime sc j₀ gamma
  let pBarStar := rmCandPerspPower sc j₀ gamma
  have hmStar_pos : ∀ j, 0 < mStar j := hfeas_star.m_pos
  have hx0 := one_lt_rmBestRatio_of_le_gammaMin sc j₀ hgamma0 hgamma_lt.le
  have hw0 := wFunc_pos hx0
  let betaStar : ℝ := (sc.noise * gamma / sc.gain j₀) * wFunc (rmBestRatio sc j₀ gamma)
  have hbeta_pos : 0 < betaStar :=
    mul_pos (div_pos (mul_pos sc.noise_pos hgamma0) (sc.gain_pos j₀)) hw0
  let alphaStar : J → ℝ := fun j ↦
    if j = j₀ then 0
    else (Real.log 2 * sc.noise * gamma / (sc.bandwidth * sc.gain j)) *
      rmOtherRatio sc j₀ gamma j - 1
  have halpha_pos : ∀ j, j ≠ j₀ → 0 < alphaStar j := by
    intro j hj
    simp only [alphaStar, hj, ↓reduceIte]
    have hgj_lt : sc.gain j < sc.gain j₀ := hbest j hj
    have hgratio_lt : sc.gain j / sc.gain j₀ < 1 := (div_lt_one (sc.gain_pos j₀)).mpr hgj_lt
    have hgratio_pos : 0 < sc.gain j / sc.gain j₀ := div_pos (sc.gain_pos j) (sc.gain_pos j₀)
    have harg_pos : 0 < (sc.gain j / sc.gain j₀) * wFunc (rmBestRatio sc j₀ gamma) :=
      mul_pos hgratio_pos hw0
    have harg_lt : (sc.gain j / sc.gain j₀) * wFunc (rmBestRatio sc j₀ gamma) <
        wFunc (rmBestRatio sc j₀ gamma) := by nlinarith
    have hxj_gt1 : 1 < rmOtherRatio sc j₀ gamma j := one_lt_wInv harg_pos
    have hxj_lt_x0 : rmOtherRatio sc j₀ gamma j < rmBestRatio sc j₀ gamma := by
      unfold rmOtherRatio
      have h1 := wInv_strictMonoOn harg_pos.le hw0.le harg_lt
      rwa [wInv_wFunc hx0.le] at h1
    have hlog_div_lt := log_div_self_lt_of_lt hxj_gt1 hxj_lt_x0
    have hw_xj : wFunc (rmOtherRatio sc j₀ gamma j) =
        (sc.gain j / sc.gain j₀) * wFunc (rmBestRatio sc j₀ gamma) :=
      wFunc_wInv harg_pos.le
    have hxj0 := (zero_lt_one.trans hxj_gt1).ne'
    have hx00 := (zero_lt_one.trans hx0).ne'
    have hw_div_xj : wFunc (rmOtherRatio sc j₀ gamma j) / rmOtherRatio sc j₀ gamma j =
        Real.log (rmOtherRatio sc j₀ gamma j) - 1 + (rmOtherRatio sc j₀ gamma j)⁻¹ := by
      rw [wFunc_def]
      field_simp [hxj0]
    have hw_div_x0 : wFunc (rmBestRatio sc j₀ gamma) / rmBestRatio sc j₀ gamma =
        Real.log (rmBestRatio sc j₀ gamma) - 1 + (rmBestRatio sc j₀ gamma)⁻¹ := by
      rw [wFunc_def]
      field_simp [hx00]
    rw [← hw_div_xj, ← hw_div_x0, hw_xj] at hlog_div_lt
    have hB := sc.bandwidth_pos.ne'
    have hn := sc.noise_pos.ne'
    have hgj := (sc.gain_pos j).ne'
    have hg0 := (sc.gain_pos j₀).ne'
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hident :
        (Real.log 2 * sc.noise * gamma / (sc.bandwidth * sc.gain j)) *
          rmOtherRatio sc j₀ gamma j =
        (rmOtherRatio sc j₀ gamma j / rmBestRatio sc j₀ gamma) * (sc.gain j₀ / sc.gain j) := by
      unfold rmBestRatio
      field_simp [hB, hn, hgj, hg0, hlog2.ne', hgamma0.ne']
    rw [hident]
    have hcross : (sc.gain j / sc.gain j₀) * wFunc (rmBestRatio sc j₀ gamma) *
        rmBestRatio sc j₀ gamma <
        wFunc (rmBestRatio sc j₀ gamma) * rmOtherRatio sc j₀ gamma j := by
      rw [div_lt_div_iff₀ (zero_lt_one.trans hxj_gt1) (zero_lt_one.trans hx0)] at hlog_div_lt
      linarith
    have hcross2 : sc.gain j * rmBestRatio sc j₀ gamma <
        sc.gain j₀ * rmOtherRatio sc j₀ gamma j := by
      have hmul : wFunc (rmBestRatio sc j₀ gamma) * (sc.gain j * rmBestRatio sc j₀ gamma) <
          wFunc (rmBestRatio sc j₀ gamma) * (sc.gain j₀ * rmOtherRatio sc j₀ gamma j) := by
        have hl : (sc.gain j / sc.gain j₀) * wFunc (rmBestRatio sc j₀ gamma) *
            rmBestRatio sc j₀ gamma * sc.gain j₀ =
            wFunc (rmBestRatio sc j₀ gamma) * (sc.gain j * rmBestRatio sc j₀ gamma) := by
          field_simp [hg0]
        have hr : wFunc (rmBestRatio sc j₀ gamma) * rmOtherRatio sc j₀ gamma j * sc.gain j₀ =
            wFunc (rmBestRatio sc j₀ gamma) * (sc.gain j₀ * rmOtherRatio sc j₀ gamma j) := by
          ring
        have hlt_g0 := mul_lt_mul_of_pos_right hcross (sc.gain_pos j₀)
        linarith
      exact lt_of_mul_lt_mul_left hmul hw0.le
    rw [div_mul_div_comm, sub_pos, one_lt_div (mul_pos (zero_lt_one.trans hx0) (sc.gain_pos j))]
    linarith
  have hpoint_pair : ∀ j,
      ((1 + alphaStar j) * singleCellPerspRate sc m pBar j ≤
        (1 + alphaStar j) * singleCellPerspRate sc mStar pBarStar j +
          betaStar * (m j - mStar j) + gamma * (pBar j - pBarStar j)) ∧
      ((1 + alphaStar j) * singleCellPerspRate sc m pBar j =
        (1 + alphaStar j) * singleCellPerspRate sc mStar pBarStar j +
          betaStar * (m j - mStar j) + gamma * (pBar j - pBarStar j) →
        pBar j / m j = pBarStar j / mStar j) := by
    intro j
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hB := sc.bandwidth_pos
    have hn := sc.noise_pos
    have hg := sc.gain_pos j
    let y := (sc.gain j / sc.noise) * pBar j
    let yStar := (sc.gain j / sc.noise) * pBarStar j
    have hy : 0 ≤ y := mul_nonneg (div_nonneg hg.le hn.le) (hfeas.pBar_nonneg j)
    have hyStar : 0 ≤ yStar := mul_nonneg (div_nonneg hg.le hn.le) (hfeas_star.pBar_nonneg j)
    have htan := perspLog_tangent_le (hfeas.m_pos j) (hmStar_pos j) hy hyStar
    dsimp only at htan
    have hrStar_eq : 1 + yStar / mStar j =
        (sc.bandwidth * sc.gain j * (1 + alphaStar j)) / (Real.log 2 * sc.noise * gamma) := by
      by_cases hj : j = j₀
      · subst hj
        have hydiv : yStar / mStar j =
            (sc.gain j / sc.noise) * (scCoeffA sc j * (rmBestRatio sc j gamma - 1)) := by
          dsimp only [yStar, mStar, pBarStar]
          unfold rmCandPerspPower
          simp only [↓reduceIte]
          have hcancel :
              scCoeffA sc j * rmCandTime sc j gamma j * (rmBestRatio sc j gamma - 1) /
                rmCandTime sc j gamma j =
              scCoeffA sc j * (rmBestRatio sc j gamma - 1) := by
            rw [mul_right_comm]
            exact mul_div_cancel_right₀ _ (hmStar_pos j).ne'
          rw [mul_div_assoc, hcancel]
        rw [hydiv]
        dsimp only [alphaStar]
        simp only [↓reduceIte, scCoeffA_def, add_zero, rmBestRatio]
        field_simp [hg.ne', hn.ne', hB.ne', hlog2.ne', hgamma0.ne']
        ring
      · have hydiv : yStar / mStar j =
            (sc.gain j / sc.noise) * (scCoeffA sc j * (rmOtherRatio sc j₀ gamma j - 1)) := by
          dsimp only [yStar, mStar, pBarStar]
          unfold rmCandPerspPower
          simp only [hj, ↓reduceIte]
          have hcancel :
              scCoeffA sc j * rmCandTime sc j₀ gamma j * (rmOtherRatio sc j₀ gamma j - 1) /
                rmCandTime sc j₀ gamma j =
              scCoeffA sc j * (rmOtherRatio sc j₀ gamma j - 1) := by
            rw [mul_right_comm]
            exact mul_div_cancel_right₀ _ (hmStar_pos j).ne'
          rw [mul_div_assoc, hcancel]
        rw [hydiv]
        dsimp only [alphaStar]
        simp only [hj, ↓reduceIte, scCoeffA_def]
        field_simp [hg.ne', hn.ne', hB.ne', hlog2.ne', hgamma0.ne']
        ring
    have hcoeff_pos : 0 < (1 + alphaStar j) * (sc.bandwidth / Real.log 2) := by
      have ha_nn : 0 ≤ alphaStar j := by
        by_cases hj : j = j₀
        · simp [alphaStar, hj]
        · exact (halpha_pos j hj).le
      exact mul_pos (by linarith) (div_pos hB hlog2)
    have hmul := mul_le_mul_of_nonneg_left htan hcoeff_pos.le
    have hlhs : (1 + alphaStar j) * (sc.bandwidth / Real.log 2) * (m j * Real.log (1 + y / m j)) =
        (1 + alphaStar j) * singleCellPerspRate sc m pBar j := by
      rw [singleCellPerspRate_def]
      dsimp only [y]
      have hdiv_eq : (sc.gain j / sc.noise) * pBar j / m j =
          sc.gain j * pBar j / (sc.noise * m j) := by ring
      rw [hdiv_eq]
      ring
    have hrhs1 : (1 + alphaStar j) * (sc.bandwidth / Real.log 2) *
        (mStar j * Real.log (1 + yStar / mStar j)) =
        (1 + alphaStar j) * singleCellPerspRate sc mStar pBarStar j := by
      rw [singleCellPerspRate_def]
      dsimp only [yStar]
      have hdiv_eq : (sc.gain j / sc.noise) * pBarStar j / mStar j =
          sc.gain j * pBarStar j / (sc.noise * mStar j) := by ring
      rw [hdiv_eq]
      ring
    have hrhs_p : (1 + alphaStar j) * (sc.bandwidth / Real.log 2) *
        ((1 / (1 + yStar / mStar j)) * (y - yStar)) = gamma * (pBar j - pBarStar j) := by
      rw [hrStar_eq]
      dsimp only [y, yStar]
      have ha_ne : 1 + alphaStar j ≠ 0 := by
        by_cases hj : j = j₀
        · simp [alphaStar, hj]
        · linarith [halpha_pos j hj]
      field_simp [ha_ne, hB.ne', hlog2.ne', hg.ne', hn.ne', hgamma0.ne']
    have hrhs_m : (1 + alphaStar j) * (sc.bandwidth / Real.log 2) *
        ((Real.log (1 + yStar / mStar j) - (yStar / mStar j) / (1 + yStar / mStar j)) *
          (m j - mStar j)) = betaStar * (m j - mStar j) := by
      have hlog_minus : Real.log (1 + yStar / mStar j) - (yStar / mStar j) / (1 + yStar / mStar j) =
          Real.log (1 + yStar / mStar j) - 1 + (1 + yStar / mStar j)⁻¹ := by
        have hpos : 1 + yStar / mStar j ≠ 0 := by
          have hyStar_nn : 0 ≤ yStar / mStar j := div_nonneg hyStar (hmStar_pos j).le
          linarith
        field_simp [hpos]
        ring
      rw [hlog_minus, hrStar_eq]
      by_cases hj : j = j₀
      · subst hj
        simp only [alphaStar, ↓reduceIte, add_zero, mul_one]
        have hratio_eq : sc.bandwidth * sc.gain j / (Real.log 2 * sc.noise * gamma) =
            rmBestRatio sc j gamma := rfl
        rw [hratio_eq]
        dsimp only [betaStar]
        rw [wFunc_def]
        have hx_ne := (zero_lt_one.trans hx0).ne'
        unfold rmBestRatio
        field_simp [hB.ne', hlog2.ne', hg.ne', hn.ne', hgamma0.ne', hx_ne]
      · simp only [alphaStar, hj, ↓reduceIte]
        have ha_simp : 1 + ((Real.log 2 * sc.noise * gamma / (sc.bandwidth * sc.gain j)) *
            rmOtherRatio sc j₀ gamma j - 1) =
            (Real.log 2 * sc.noise * gamma / (sc.bandwidth * sc.gain j)) *
              rmOtherRatio sc j₀ gamma j := by ring
        rw [ha_simp]
        have hxj_pos := zero_lt_one.trans (one_lt_wInv (mul_pos (div_pos hg (sc.gain_pos j₀)) hw0))
        have hratio_eq : sc.bandwidth * sc.gain j *
            ((Real.log 2 * sc.noise * gamma / (sc.bandwidth * sc.gain j)) *
              rmOtherRatio sc j₀ gamma j) / (Real.log 2 * sc.noise * gamma) =
            rmOtherRatio sc j₀ gamma j := by
          field_simp [hB.ne', hg.ne', hn.ne', hlog2.ne', hgamma0.ne']
        rw [hratio_eq]
        have hw_eq : wFunc (rmOtherRatio sc j₀ gamma j) =
            (sc.gain j / sc.gain j₀) * wFunc (rmBestRatio sc j₀ gamma) :=
          wFunc_wInv (mul_pos (div_pos hg (sc.gain_pos j₀)) hw0).le
        have hbeta_eq : betaStar =
            (sc.noise * gamma / sc.gain j) * wFunc (rmOtherRatio sc j₀ gamma j) := by
          rw [hw_eq]
          dsimp only [betaStar]
          field_simp [hg.ne', (sc.gain_pos j₀).ne']
        rw [hbeta_eq, wFunc_def]
        field_simp [hB.ne', hg.ne', hn.ne', hlog2.ne', hgamma0.ne', hxj_pos.ne']
        rw [mul_add, mul_one_div_cancel (show rmOtherRatio sc j₀ gamma j ≠ 0 from hxj_pos.ne')]
        ring
    refine ⟨by linarith, fun heq_j ↦ ?_⟩
    by_contra hne_ratio
    have hne_y : y / m j ≠ yStar / mStar j := by
      intro heq_y
      apply hne_ratio
      dsimp only [y, yStar] at heq_y
      have hc_ne : sc.gain j / sc.noise ≠ 0 := (div_pos hg hn).ne'
      have hmul_eq : (sc.gain j / sc.noise) * (pBar j / m j) =
          (sc.gain j / sc.noise) * (pBarStar j / mStar j) := by
        have h1 : (sc.gain j / sc.noise) * pBar j / m j =
            (sc.gain j / sc.noise) * (pBar j / m j) := by ring
        have h2 : (sc.gain j / sc.noise) * pBarStar j / mStar j =
            (sc.gain j / sc.noise) * (pBarStar j / mStar j) := by ring
        linarith
      exact mul_left_cancel₀ hc_ne hmul_eq
    have htan_lt := perspLog_tangent_lt (hfeas.m_pos j) (hmStar_pos j) hy hyStar hne_y
    dsimp only at htan_lt
    have hmul_lt := mul_lt_mul_of_pos_left htan_lt hcoeff_pos
    linarith
  have hsum_all := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ (hpoint_pair j).1)
  have hsum_expand_lhs :
      ∑ j : J, (1 + alphaStar j) * singleCellPerspRate sc m pBar j =
        (∑ j : J, singleCellPerspRate sc m pBar j) +
          ∑ j : J, alphaStar j * singleCellPerspRate sc m pBar j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_expand_rhs :
      ∑ j : J, ((1 + alphaStar j) * singleCellPerspRate sc mStar pBarStar j +
          betaStar * (m j - mStar j) + gamma * (pBar j - pBarStar j)) =
        (∑ j : J, singleCellPerspRate sc mStar pBarStar j) +
          (∑ j : J, alphaStar j * singleCellPerspRate sc mStar pBarStar j) +
          betaStar * ((∑ j : J, m j) - 1) +
          gamma * ((∑ j : J, pBar j) - sc.pMax) := by
    have hmStar_sum : ∑ j : J, mStar j = 1 := hsum_m1
    have hpBarStar_sum : ∑ j : J, pBarStar j = sc.pMax := hsum_p
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hmStar_sum, hpBarStar_sum]
    have h1 : ∑ x : J, (1 + alphaStar x) * singleCellPerspRate sc mStar pBarStar x =
        (∑ x : J, singleCellPerspRate sc mStar pBarStar x) +
          ∑ x : J, alphaStar x * singleCellPerspRate sc mStar pBarStar x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have halpha_term_le : ∀ j ∈ (Finset.univ : Finset J),
      alphaStar j * singleCellPerspRate sc mStar pBarStar j ≤
        alphaStar j * singleCellPerspRate sc m pBar j := by
    intro j _
    by_cases hj : j = j₀
    · simp [alphaStar, hj]
    · rw [hrate_other j hj]
      exact mul_le_mul_of_nonneg_left (hfeas.demand_le j) (halpha_pos j hj).le
  have halpha_comp :
      ∑ j : J, alphaStar j * singleCellPerspRate sc mStar pBarStar j ≤
        ∑ j : J, alphaStar j * singleCellPerspRate sc m pBar j :=
    Finset.sum_le_sum halpha_term_le
  have hbeta_nonpos : betaStar * ((∑ j : J, m j) - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hbeta_pos.le (by linarith [hfeas.time_le])
  have hgamma_nonpos : gamma * ((∑ j : J, pBar j) - sc.pMax) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hgamma0.le (by linarith [hfeas.power_le])
  refine ⟨by linarith, fun heq_sum ↦ ?_⟩
  have hsum_eq :
      ∑ j : J, (1 + alphaStar j) * singleCellPerspRate sc m pBar j =
        ∑ j : J, ((1 + alphaStar j) * singleCellPerspRate sc mStar pBarStar j +
          betaStar * (m j - mStar j) + gamma * (pBar j - pBarStar j)) := by
    linarith
  have halpha_eq :
      ∑ j : J, alphaStar j * singleCellPerspRate sc mStar pBarStar j =
        ∑ j : J, alphaStar j * singleCellPerspRate sc m pBar j := by
    linarith
  have hbeta_zero : betaStar * ((∑ j : J, m j) - 1) = 0 := by linarith
  have hgamma_zero : gamma * ((∑ j : J, pBar j) - sc.pMax) = 0 := by linarith
  have hsum_m_eq : ∑ j : J, m j = 1 := by
    have h0 : (∑ j : J, m j) - 1 = 0 := (mul_eq_zero.mp hbeta_zero).resolve_left hbeta_pos.ne'
    linarith
  have hsum_p_eq : ∑ j : J, pBar j = sc.pMax := by
    have h0 : (∑ j : J, pBar j) - sc.pMax = 0 :=
      (mul_eq_zero.mp hgamma_zero).resolve_left hgamma0.ne'
    linarith
  have hpoint_eq := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ (hpoint_pair j).1)).mp hsum_eq
  have hratio_eq : ∀ j, pBar j / m j = pBarStar j / mStar j :=
    fun j ↦ (hpoint_pair j).2 (hpoint_eq j (Finset.mem_univ j))
  have halpha_term_eq := (Finset.sum_eq_sum_iff_of_le halpha_term_le).mp halpha_eq
  have hm_other_eq : ∀ j, j ≠ j₀ → m j = mStar j := by
    intro j hj
    have hrate_j : singleCellPerspRate sc m pBar j = singleCellPerspRate sc mStar pBarStar j :=
      (mul_left_cancel₀ (halpha_pos j hj).ne' (halpha_term_eq j (Finset.mem_univ j))).symm
    rw [singleCellPerspRate_def, singleCellPerspRate_def] at hrate_j
    have harg_eq : sc.gain j * pBar j / (sc.noise * m j) =
        sc.gain j * pBarStar j / (sc.noise * mStar j) := by
      have h1 : sc.gain j * pBar j / (sc.noise * m j) =
          (sc.gain j / sc.noise) * (pBar j / m j) := by ring
      have h2 : sc.gain j * pBarStar j / (sc.noise * mStar j) =
          (sc.gain j / sc.noise) * (pBarStar j / mStar j) := by ring
      rw [h1, h2, hratio_eq j]
    rw [harg_eq] at hrate_j
    let L := sc.bandwidth *
      (Real.log (1 + sc.gain j * pBarStar j / (sc.noise * mStar j)) / Real.log 2)
    have hL_pos : 0 < L := by
      have hr_pos : 0 < singleCellPerspRate sc mStar pBarStar j := by
        rw [hrate_other j hj]
        exact sc.rateDemand_pos j
      rw [singleCellPerspRate_def] at hr_pos
      have hmL_eq : mStar j * L = sc.bandwidth * mStar j *
          (Real.log (1 + sc.gain j * pBarStar j / (sc.noise * mStar j)) / Real.log 2) := by
        dsimp only [L]
        ring
      exact pos_of_mul_pos_right (by linarith) (hmStar_pos j).le
    have hmul_eq : m j * L = mStar j * L := by
      dsimp only [L]
      linarith
    exact mul_right_cancel₀ hL_pos.ne' hmul_eq
  have hp_other_eq : ∀ j, j ≠ j₀ → pBar j = pBarStar j := by
    intro j hj
    have hrat := hratio_eq j
    rw [hm_other_eq j hj] at hrat
    exact (div_left_inj₀ (hmStar_pos j).ne').mp hrat
  have hm_eq : m = mStar := by
    ext j
    by_cases hj : j = j₀
    · subst hj
      have h1 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ j)
      have h2 := Finset.add_sum_erase Finset.univ mStar (Finset.mem_univ j)
      have hrest : ∑ k ∈ Finset.univ.erase j, m k = ∑ k ∈ Finset.univ.erase j, mStar k :=
        Finset.sum_congr rfl fun k hk ↦ hm_other_eq k (Finset.mem_erase.mp hk).1
      linarith
    · exact hm_other_eq j hj
  have hp_eq : pBar = pBarStar := by
    ext j
    by_cases hj : j = j₀
    · subst hj
      have h1 := Finset.add_sum_erase Finset.univ pBar (Finset.mem_univ j)
      have h2 := Finset.add_sum_erase Finset.univ pBarStar (Finset.mem_univ j)
      have hrest : ∑ k ∈ Finset.univ.erase j, pBar k = ∑ k ∈ Finset.univ.erase j, pBarStar k :=
        Finset.sum_congr rfl fun k hk ↦ hp_other_eq k (Finset.mem_erase.mp hk).1
      linarith
    · exact hp_other_eq j hj
  exact ⟨hm_eq, hp_eq⟩

/-- Existence and strict uniqueness of the globally optimal solution for single-cell sum rate
maximization (Appendix B): when `pmMinPower sc ≤ sc.pMax` and `j₀` has strictly largest channel
gain `g_{j₀} > g_j` (`j ≠ j₀`), there exists a unique feasible maximizer `(m^*, \bar p^*)` of
`∑_j singleCellPerspRate sc m \bar p j`, satisfying `∑_j m_j^* = 1`, `∑_j \bar p_j^* = sc.pMax`,
and `singleCellPerspRate sc m^* \bar p^* j = sc.rateDemand j` for every `j ≠ j₀`. -/
theorem existsUnique_rmOpt_singleCell (sc : SingleCellNetwork J) (hfeas : pmMinPower sc ≤ sc.pMax)
    (j₀ : J) (hbest : ∀ j, j ≠ j₀ → sc.gain j < sc.gain j₀) :
    ∃ mStar pBarStar : J → ℝ,
      IsFeasibleSingleCellPersp sc mStar pBarStar ∧
      (∑ j : J, mStar j = 1) ∧
      (∑ j : J, pBarStar j = sc.pMax) ∧
      (∀ j, j ≠ j₀ → singleCellPerspRate sc mStar pBarStar j = sc.rateDemand j) ∧
      (∀ m pBar, IsFeasibleSingleCellPersp sc m pBar →
        ∑ j : J, singleCellPerspRate sc m pBar j ≤
          ∑ j : J, singleCellPerspRate sc mStar pBarStar j) ∧
      (∀ m pBar, IsFeasibleSingleCellPersp sc m pBar →
        ∑ j : J, singleCellPerspRate sc m pBar j =
          ∑ j : J, singleCellPerspRate sc mStar pBarStar j →
        m = mStar ∧ pBar = pBarStar) := by
  classical
  rcases hfeas.eq_or_lt with heq | hlt
  · refine ⟨pmOptTime sc, pmOptPerspPower sc, pmOptPersp_feasible sc heq.le,
      sum_pmOptTime sc, heq, fun j _ ↦ singleCellPerspRate_pmOpt sc j, ?_, ?_⟩
    · intro m pBar hm_feas
      have hlb :=
        pmOpt_lower_bound sc hm_feas.m_nonneg hm_feas.pBar_nonneg hm_feas.demand_le hm_feas.time_le
      have hp_eq : ∑ j : J, pBar j = pmMinPower sc := le_antisymm (heq ▸ hm_feas.power_le) hlb.1
      obtain ⟨rfl, rfl⟩ := (hlb.2).mp hp_eq
      exact le_rfl
    · intro m pBar hm_feas _
      have hlb :=
        pmOpt_lower_bound sc hm_feas.m_nonneg hm_feas.pBar_nonneg hm_feas.demand_le hm_feas.time_le
      have hp_eq : ∑ j : J, pBar j = pmMinPower sc := le_antisymm (heq ▸ hm_feas.power_le) hlb.1
      exact (hlb.2).mp hp_eq
  · let Ptot : ℝ → ℝ := fun gamma ↦ ∑ j : J, rmCandPerspPower sc j₀ gamma j
    let gMin := rmGammaMin sc j₀
    have hgMin_pos : 0 < gMin := rmGammaMin_pos sc j₀
    have hP_gMin : Ptot gMin = pmMinPower sc := by
      dsimp only [Ptot, gMin]
      rw [(rmCand_gammaMin_eq_pmOpt sc j₀).2, pmMinPower]
    have hP_tendsto : Tendsto Ptot (𝓝[>] 0) atTop := by
      have hm0_pos := pmOptTime_pos sc j₀
      have ha0_pos := scCoeffA_pos sc j₀
      have hterm : Tendsto (fun gamma ↦ scCoeffA sc j₀ * pmOptTime sc j₀ *
          (rmBestRatio sc j₀ gamma - 1)) (𝓝[>] 0) atTop := by
        have hratio : Tendsto (rmBestRatio sc j₀) (𝓝[>] 0) atTop := by
          unfold rmBestRatio
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hden : Tendsto (fun gamma ↦ Real.log 2 * sc.noise * gamma) (𝓝[>] 0) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have h0 : Tendsto (fun gamma ↦ Real.log 2 * sc.noise * gamma) (𝓝[>] 0)
                  (𝓝 (Real.log 2 * sc.noise * 0)) :=
                (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
              simpa using h0
            · filter_upwards [self_mem_nhdsWithin] with gamma hgamma
              exact mul_pos (mul_pos hlog2 sc.noise_pos) hgamma
          exact Tendsto.const_mul_atTop (mul_pos sc.bandwidth_pos (sc.gain_pos j₀))
            (tendsto_inv_nhdsGT_zero.comp hden)
        exact Tendsto.const_mul_atTop (mul_pos ha0_pos hm0_pos)
          (hratio.atTop_add tendsto_const_nhds)
      refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hterm
      filter_upwards [Ioo_mem_nhdsGT hgMin_pos] with gamma hgamma
      dsimp only [Ptot]
      have hle_sum : rmCandPerspPower sc j₀ gamma j₀ ≤
          ∑ j : J, rmCandPerspPower sc j₀ gamma j := by
        refine Finset.single_le_sum (fun j _ ↦ ?_) (Finset.mem_univ j₀)
        by_cases hj : j = j₀
        · subst hj
          simp only [rmCandPerspPower, ↓reduceIte]
          have hm_ge := pmOptTime_le_rmCandTime_best sc j hgamma.1 hgamma.2.le
          have hx0 := one_lt_rmBestRatio_of_le_gammaMin sc j hgamma.1 hgamma.2.le
          exact mul_nonneg (mul_nonneg ha0_pos.le (hm0_pos.le.trans hm_ge)) (by linarith)
        · simp only [rmCandPerspPower, hj, ↓reduceIte]
          have hm_j := (rmCandTime_other_le_pmOptTime sc j₀ hgamma.1 hgamma.2.le hj).1
          have hx0 := one_lt_rmBestRatio_of_le_gammaMin sc j₀ hgamma.1 hgamma.2.le
          have harg_pos : 0 < (sc.gain j / sc.gain j₀) * wFunc (rmBestRatio sc j₀ gamma) :=
            mul_pos (div_pos (sc.gain_pos j) (sc.gain_pos j₀)) (wFunc_pos hx0)
          have hgt1 : 1 < rmOtherRatio sc j₀ gamma j := one_lt_wInv harg_pos
          exact mul_nonneg (mul_nonneg (scCoeffA_pos sc j).le hm_j.le) (by linarith)
      have hbest_ge : scCoeffA sc j₀ * pmOptTime sc j₀ * (rmBestRatio sc j₀ gamma - 1) ≤
          rmCandPerspPower sc j₀ gamma j₀ := by
        simp only [rmCandPerspPower, ↓reduceIte]
        have hm_ge := pmOptTime_le_rmCandTime_best sc j₀ hgamma.1 hgamma.2.le
        have hx0 := one_lt_rmBestRatio_of_le_gammaMin sc j₀ hgamma.1 hgamma.2.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm_ge ha0_pos.le) (by linarith)
      linarith
    have hev := Filter.Eventually.and (Ioo_mem_nhdsGT hgMin_pos)
      (hP_tendsto.eventually (eventually_gt_atTop (sc.pMax + 1)))
    obtain ⟨gLo, hgLo_mem, hgLo_gt⟩ := hev.exists
    have hgLo_pos : 0 < gLo := hgLo_mem.1
    have hgLo_lt_gMin : gLo < gMin := hgLo_mem.2
    have hP_cont : ContinuousOn Ptot (Icc gLo gMin) := by
      dsimp only [Ptot]
      refine continuousOn_sum_of_mem fun j _ ↦ ?_
      have hbest_cont : ContinuousOn (rmBestRatio sc j₀) (Icc gLo gMin) := by
        unfold rmBestRatio
        refine continuousOn_const.div (continuousOn_const.mul continuousOn_id) ?_
        intro x hx
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        exact (mul_pos (mul_pos hlog2 sc.noise_pos) (lt_of_lt_of_le hgLo_pos hx.1)).ne'
      have hw_best_cont : ContinuousOn (fun x ↦ wFunc (rmBestRatio sc j₀ x)) (Icc gLo gMin) := by
        simp_rw [wFunc_def]
        refine ((hbest_cont.mul (ContinuousOn.log hbest_cont ?_)).sub hbest_cont).add
          continuousOn_const
        intro x hx
        exact (rmBestRatio_pos sc j₀ (lt_of_lt_of_le hgLo_pos hx.1)).ne'
      have hother_cont : ∀ k, ContinuousOn (fun x ↦ rmOtherRatio sc j₀ x k) (Icc gLo gMin) := by
        intro k
        unfold rmOtherRatio
        refine wInv_continuousOn.comp (continuousOn_const.mul hw_best_cont) ?_
        intro x hx
        have hx0 := one_lt_rmBestRatio_of_le_gammaMin sc j₀
          (lt_of_lt_of_le hgLo_pos hx.1) hx.2
        exact mul_nonneg (div_nonneg (sc.gain_pos k).le (sc.gain_pos j₀).le) (wFunc_pos hx0).le
      have hlog_other_cont : ∀ k,
          ContinuousOn (fun x ↦ scCoeffB sc k / Real.log (rmOtherRatio sc j₀ x k))
            (Icc gLo gMin) := by
        intro k
        refine continuousOn_const.div (ContinuousOn.log (hother_cont k) ?_) ?_
        · intro x hx
          have hx0 := one_lt_rmBestRatio_of_le_gammaMin sc j₀
            (lt_of_lt_of_le hgLo_pos hx.1) hx.2
          have harg := mul_pos (div_pos (sc.gain_pos k) (sc.gain_pos j₀)) (wFunc_pos hx0)
          exact (zero_lt_one.trans (one_lt_wInv harg)).ne'
        · intro x hx
          have hx0 := one_lt_rmBestRatio_of_le_gammaMin sc j₀
            (lt_of_lt_of_le hgLo_pos hx.1) hx.2
          have harg := mul_pos (div_pos (sc.gain_pos k) (sc.gain_pos j₀)) (wFunc_pos hx0)
          exact (Real.log_pos (one_lt_wInv harg)).ne'
      by_cases hj : j = j₀
      · subst hj
        have hm0_cont : ContinuousOn (fun x ↦ rmCandTime sc j x j) (Icc gLo gMin) := by
          simp only [rmCandTime, ↓reduceIte]
          exact continuousOn_const.sub
            (continuousOn_sum_of_mem fun k _ ↦ hlog_other_cont k)
        simp only [rmCandPerspPower, ↓reduceIte]
        exact (continuousOn_const.mul hm0_cont).mul (hbest_cont.sub continuousOn_const)
      · simp only [rmCandPerspPower, rmCandTime, hj, ↓reduceIte]
        exact (continuousOn_const.mul (hlog_other_cont j)).mul
          ((hother_cont j).sub continuousOn_const)
    have hmem : sc.pMax ∈ Icc (Ptot gMin) (Ptot gLo) := ⟨by linarith, by linarith⟩
    obtain ⟨gammaStar, hgamma_mem, hgamma_eq⟩ :=
      intermediate_value_Icc' hgLo_lt_gMin.le hP_cont hmem
    have hgamma_pos : 0 < gammaStar := lt_of_lt_of_le hgLo_pos hgamma_mem.1
    have hgamma_lt : gammaStar < rmGammaMin sc j₀ := by
      rcases hgamma_mem.2.eq_or_lt with heq | hlt_g
      · rw [heq] at hgamma_eq
        change Ptot gMin = sc.pMax at hgamma_eq
        linarith
      · exact hlt_g
    obtain ⟨hfeas_star, hsum_m1, hsum_p, hrate_other, _⟩ :=
      rmCand_feasible_of_sum_eq_pMax sc j₀ hgamma_pos hgamma_lt hgamma_eq
    refine ⟨rmCandTime sc j₀ gammaStar, rmCandPerspPower sc j₀ gammaStar,
      hfeas_star, hsum_m1, hsum_p, hrate_other, ?_, ?_⟩
    · intro m pBar hm_feas
      exact (rmCand_global_max_of_feasible sc j₀ hbest hgamma_pos hgamma_lt hgamma_eq hm_feas).1
    · intro m pBar hm_feas heq_sum
      exact (rmCand_global_max_of_feasible sc j₀ hbest hgamma_pos hgamma_lt hgamma_eq hm_feas).2
        heq_sum

/-- Existence of a globally optimal solution for single-cell sum rate maximization (Appendix B):
when `pmMinPower sc ≤ sc.pMax` and `j₀` has strictly largest channel gain `g_{j₀} > g_j`
(`j ≠ j₀`), there exists a feasible `(m^*, \bar p^*)` maximizing
`∑_j singleCellPerspRate sc m \bar p j` such that `∑_j m_j^* = 1`, `∑_j \bar p_j^* = sc.pMax`,
and every user `j ≠ j₀` receives minimal rate `sc.rateDemand j` while `j₀` receives all remaining
power. -/
theorem exists_rmOpt_singleCell (sc : SingleCellNetwork J) (hfeas : pmMinPower sc ≤ sc.pMax)
    (j₀ : J) (hbest : ∀ j, j ≠ j₀ → sc.gain j < sc.gain j₀) :
    ∃ mStar pBarStar : J → ℝ,
      IsFeasibleSingleCellPersp sc mStar pBarStar ∧
      (∑ j : J, mStar j = 1) ∧
      (∑ j : J, pBarStar j = sc.pMax) ∧
      (∀ j, j ≠ j₀ → singleCellPerspRate sc mStar pBarStar j = sc.rateDemand j) ∧
      (∀ m pBar, IsFeasibleSingleCellPersp sc m pBar →
        ∑ j : J, singleCellPerspRate sc m pBar j ≤
          ∑ j : J, singleCellPerspRate sc mStar pBarStar j) := by
  obtain ⟨mStar, pBarStar, h1, h2, h3, h4, h5, _⟩ :=
    existsUnique_rmOpt_singleCell sc hfeas j₀ hbest
  exact ⟨mStar, pBarStar, h1, h2, h3, h4, h5⟩

/-- Uniqueness of the global sum-rate maximizer of a single-cell network under Appendix B's
distinct-best-channel condition (`g_{j₀} > g_j` for all `j ≠ j₀`): any two feasible global
maximizers of Problem (8) coincide identically. -/
theorem rmOpt_unique (sc : SingleCellNetwork J) (j₀ : J)
    (hbest : ∀ j, j ≠ j₀ → sc.gain j < sc.gain j₀)
    {m₁ pBar₁ m₂ pBar₂ : J → ℝ}
    (hfeas₁ : IsFeasibleSingleCellPersp sc m₁ pBar₁)
    (hmax₁ : ∀ m pBar, IsFeasibleSingleCellPersp sc m pBar →
      ∑ j : J, singleCellPerspRate sc m pBar j ≤ ∑ j : J, singleCellPerspRate sc m₁ pBar₁ j)
    (hfeas₂ : IsFeasibleSingleCellPersp sc m₂ pBar₂)
    (hmax₂ : ∀ m pBar, IsFeasibleSingleCellPersp sc m pBar →
      ∑ j : J, singleCellPerspRate sc m pBar j ≤ ∑ j : J, singleCellPerspRate sc m₂ pBar₂ j) :
    m₁ = m₂ ∧ pBar₁ = pBar₂ := by
  have hpmin : pmMinPower sc ≤ sc.pMax :=
    (isFeasibleSingleCellPersp_iff sc).mp ⟨m₁, pBar₁, hfeas₁⟩
  obtain ⟨mStar, pBarStar, hfeas_s, _, _, _, hmax_s, huniq⟩ :=
    existsUnique_rmOpt_singleCell sc hpmin j₀ hbest
  have heq₁ : ∑ j : J, singleCellPerspRate sc m₁ pBar₁ j =
      ∑ j : J, singleCellPerspRate sc mStar pBarStar j :=
    le_antisymm (hmax_s m₁ pBar₁ hfeas₁) (hmax₁ mStar pBarStar hfeas_s)
  have heq₂ : ∑ j : J, singleCellPerspRate sc m₂ pBar₂ j =
      ∑ j : J, singleCellPerspRate sc mStar pBarStar j :=
    le_antisymm (hmax_s m₂ pBar₂ hfeas₂) (hmax₂ mStar pBarStar hfeas_s)
  obtain ⟨hm₁, hp₁⟩ := huniq m₁ pBar₁ hfeas₁ heq₁
  obtain ⟨hm₂, hp₂⟩ := huniq m₂ pBar₂ hfeas₂ heq₂
  exact ⟨hm₁.trans hm₂.symm, hp₁.trans hp₂.symm⟩

/-- **Theorem 1** (Section III, lines 296–304): for a feasible single-cell TDMA network with a
unique best-channel user `j₀`:
1. The unique global sum-power minimizer `(m^{PM}, \bar p^{PM})` uses full time resources
   `∑_j m_j^{PM} = 1`, meets every user's minimal rate demand with equality, and achieves minimal
   sum power `pmMinPower sc ≤ sc.pMax`.
2. There exists a global sum-rate maximizer `(m^{RM}, \bar p^{RM})` using full time resources
   `∑_j m_j^{RM} = 1` and maximal total power `∑_j \bar p_j^{RM} = sc.pMax`, allocating minimal
   power to maintain `sc.rateDemand j` for every user `j ≠ j₀` and allocating all remaining power
   to the best-channel user `j₀`. -/
theorem theorem1_singleCell_optimality (sc : SingleCellNetwork J)
    (hfeas : ∃ m pBar, IsFeasibleSingleCellPersp sc m pBar)
    (j₀ : J) (hbest : ∀ j, j ≠ j₀ → sc.gain j < sc.gain j₀) :
    (IsFeasibleSingleCellPersp sc (pmOptTime sc) (pmOptPerspPower sc) ∧
      (∑ j : J, pmOptTime sc j = 1) ∧
      (∀ j, singleCellPerspRate sc (pmOptTime sc) (pmOptPerspPower sc) j = sc.rateDemand j) ∧
      (∀ m pBar, IsFeasibleSingleCellPersp sc m pBar →
        ∑ j : J, pmOptPerspPower sc j ≤ ∑ j : J, pBar j)) ∧
    (∃ mRM pBarRM : J → ℝ,
      IsFeasibleSingleCellPersp sc mRM pBarRM ∧
      (∑ j : J, mRM j = 1) ∧
      (∑ j : J, pBarRM j = sc.pMax) ∧
      (∀ j, j ≠ j₀ → singleCellPerspRate sc mRM pBarRM j = sc.rateDemand j) ∧
      (∀ m pBar, IsFeasibleSingleCellPersp sc m pBar →
        ∑ j : J, singleCellPerspRate sc m pBar j ≤
          ∑ j : J, singleCellPerspRate sc mRM pBarRM j)) := by
  have hpmin_le : pmMinPower sc ≤ sc.pMax := (isFeasibleSingleCellPersp_iff sc).mp hfeas
  refine ⟨⟨pmOptPersp_feasible sc hpmin_le, sum_pmOptTime sc, singleCellPerspRate_pmOpt sc, ?_⟩,
    exists_rmOpt_singleCell sc hpmin_le j₀ hbest⟩
  intro m pBar hm_feas
  simpa only [pmMinPower] using
    (pmOpt_lower_bound sc hm_feas.m_nonneg hm_feas.pBar_nonneg hm_feas.demand_le hm_feas.time_le).1

end SingleCellOpt

end Papers.arxiv_1707_00123
