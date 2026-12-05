module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Wei Xu, Yijin Pan, Cunhua
   Pan, Ming Chen, "Energy Efficient Resource Allocation in Machine-to-Machine Communications
   with Multiple Access and Energy Harvesting for IoT", arXiv:1711.10776 (v1),
   https://arxiv.org/abs/1711.10776, DOI: https://doi.org/10.1109/JIOT.2017.2778766. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_10776.Model
public import Mathlib.Analysis.Convex.Function

import PaperLib.Analysis.Convex.PerspectiveRecession
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# TDMA Resource Allocation, Perspective Convexity, and IPCTA-TDMA Convergence

Formalization of the TDMA energy minimization analysis in Section IV and Appendix F of
Yang–Xu–Pan–Pan–Chen (`arXiv:1711.10776v1`):

1. **Single-user TDMA energy analysis**: `tdmaUserEnergy` and its derivative calculus, strict
   convexity on `(0, ∞)`, monotone decay when `PC = 0`, and unique stationary minimizer `T* > 0`
   with U-shaped monotonicity when `PC > 0`.
2. **Optimal TDMA MTCD conditions**: payload-saturation optimality `isTdmaOptimal_mtcdRate_eq`,
   closed-form power `tdmaMtcdOptPower` / `isTdmaOptimal_mtcdPower_eq`, and `tdmaMtcdOptEnergy`.
3. **Perspective transformation and repaired convexity**: bijection maps `tdmaToPersp` and
   `perspToTdma`, closed active sets `tdmaActiveEHSet`, feasibility and objective equivalence,
   and convexity of the perspective rate, EH, objective, and feasible set under `eh.b ≤ eh.P₀`.
4. **IPCTA-TDMA algorithm and repaired convergence**: `IpctaTdmaState`, `IsIpctaTdmaStep`,
   corrected output `perspToTdma`, monotone descent, lower bound, and objective convergence.

## Main declarations

- `Papers.arxiv_1711_10776.tdmaUserEnergy`
- `Papers.arxiv_1711_10776.strictConvexOn_tdmaUserEnergy`
- `Papers.arxiv_1711_10776.NetworkModel.isTdmaOptimal_mtcdRate_eq`
- `Papers.arxiv_1711_10776.NetworkModel.isTdmaOptimal_mtcdPower_eq`
- `Papers.arxiv_1711_10776.NetworkModel.strictConvexOn_tdmaMtcdOptEnergy`
- `Papers.arxiv_1711_10776.NetworkModel.tdmaMtcdOptTime`
- `Papers.arxiv_1711_10776.NetworkModel.tdmaToPersp`
- `Papers.arxiv_1711_10776.NetworkModel.perspToTdma`
- `Papers.arxiv_1711_10776.NetworkModel.tdmaActiveEHSet`
- `Papers.arxiv_1711_10776.NetworkModel.tdmaStrictEHSet`
- `Papers.arxiv_1711_10776.NetworkModel.IsTdmaPerspFeasible.toTdmaFeasible`
- `Papers.arxiv_1711_10776.NetworkModel.IsTdmaFeasible.toTdmaPerspFeasible`
- `Papers.arxiv_1711_10776.NetworkModel.convexOn_tdmaPerspObj`
- `Papers.arxiv_1711_10776.NetworkModel.convex_tdmaPerspFeasibleSet`
- `Papers.arxiv_1711_10776.NetworkModel.IpctaTdmaState`
- `Papers.arxiv_1711_10776.NetworkModel.IsIpctaTdmaStep`
- `Papers.arxiv_1711_10776.NetworkModel.ipctaTdma_converges`
- `Papers.arxiv_1711_10776.NetworkModel.ipctaTdma_eventually_constant`
- `Papers.arxiv_1711_10776.NetworkModel.tdmaTotalEnergy_lt_tdmaPerspObj_strict_of_eq_P0`

## Source correspondence

- `EE_M2M_NOMA_EH_yzh.tex` (`arXiv:1711.10776v1`), Section IV and Appendix F: Lemma 3 (Eq. (30)),
  Theorem 5 (Eq. (33)), Theorem 6 (problem (34)), Algorithm 2 (`IPCTA-TDMA`), and Theorem 7.

## Formalization Notes

- Display formulas Eqs. (31)–(32) omit the noise factor `\sigma^2` present in Eq. (30);
  `tdmaUserEnergy` is proved for general `c > 0`, covering both.
- Theorem 6 and Appendix F omit the logistic inflection bound `eh.b ≤ eh.P₀` required for
  convexity of `-t * eh.smooth(g * qHat / t)`.
- Algorithm 2 line 6 uses strict inequality `>` instead of closed `≥` (`tdmaActiveEHSet`) and
  line 8 outputs unscaled `pHat` instead of `pHat / tMTCD` (`perspToTdma`).
- Theorem 7 establishes convergence (and finite stabilization) of the scalar objective sequence
  rather than iterate convergence when fixed-set subproblems have non-unique minimizers.
-/

public section

open Filter Set Real
open scoped BigOperators Topology

namespace Papers.arxiv_1711_10776

/-! ### 1. Single-User TDMA Energy Analysis -/

/-- General single-user TDMA energy function `t * (c * (exp (a / t) - 1) + PC)`. -/
noncomputable def tdmaUserEnergy (c PC a t : ℝ) : ℝ :=
  t * (c * (Real.exp (a / t) - 1) + PC)

lemma tdmaUserEnergy_def (c PC a t : ℝ) :
    tdmaUserEnergy c PC a t = t * (c * (Real.exp (a / t) - 1) + PC) := by rfl

private lemma hasDerivAt_tdmaUserEnergy {c PC a t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (tdmaUserEnergy c PC a)
      (c * ((1 - a / t) * Real.exp (a / t) - 1) + PC) t := by
  have hfn : tdmaUserEnergy c PC a =
      fun x ↦ x * (c * (Real.exp (a * x⁻¹) - 1) + PC) := by
    ext x; rw [tdmaUserEnergy_def, div_eq_mul_inv]
  rw [hfn]
  have hinv : HasDerivAt (fun x ↦ a * x⁻¹) (-a / t ^ 2) t := by
    convert (hasDerivAt_inv ht).const_mul a using 1; ring
  have hinner : HasDerivAt (fun x ↦ c * (Real.exp (a * x⁻¹) - 1) + PC)
      (c * (Real.exp (a * t⁻¹) * (-a / t ^ 2))) t := by
    simpa using ((hinv.exp.sub_const 1).const_mul c).add_const PC
  convert (hasDerivAt_id' t).mul hinner using 1
  rw [← div_eq_mul_inv]; field_simp [ht]; ring

/-- First derivative of `tdmaUserEnergy c PC a` at `t ≠ 0`. -/
theorem deriv_tdmaUserEnergy {c PC a t : ℝ} (ht : t ≠ 0) :
    deriv (tdmaUserEnergy c PC a) t = c * ((1 - a / t) * Real.exp (a / t) - 1) + PC :=
  (hasDerivAt_tdmaUserEnergy ht).deriv

private lemma hasDerivAt_deriv_tdmaUserEnergy {c PC a t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (tdmaUserEnergy c PC a)) (c * a ^ 2 / t ^ 3 * Real.exp (a / t)) t := by
  let g : ℝ → ℝ := fun x ↦ c * ((1 - a * x⁻¹) * Real.exp (a * x⁻¹) - 1) + PC
  have hinv : HasDerivAt (fun x ↦ a * x⁻¹) (-a / t ^ 2) t := by
    convert (hasDerivAt_inv ht.ne').const_mul a using 1; ring
  have hlin : HasDerivAt (fun x ↦ 1 - a * x⁻¹) (a / t ^ 2) t := by
    convert (hasDerivAt_const t 1).sub hinv using 1; ring
  have hg : HasDerivAt g (c * a ^ 2 / t ^ 3 * Real.exp (a / t)) t := by
    convert (((hlin.mul hinv.exp).sub_const 1).const_mul c).add_const PC using 1
    rw [← div_eq_mul_inv]; field_simp [ht.ne']; ring
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
  have hx0 : 0 < x := hx
  simp only [g, deriv_tdmaUserEnergy hx0.ne', div_eq_mul_inv]

/-- `tdmaUserEnergy c PC a` is continuous on `(0, ∞)`. -/
theorem continuousOn_tdmaUserEnergy (c PC a : ℝ) :
    ContinuousOn (tdmaUserEnergy c PC a) (Ioi 0) :=
  fun _ ht ↦ (hasDerivAt_tdmaUserEnergy (mem_Ioi.mp ht).ne').continuousAt.continuousWithinAt

/-- `tdmaUserEnergy c PC a` is strictly convex on `(0, ∞)` for `0 < c` and `0 < a`. -/
theorem strictConvexOn_tdmaUserEnergy {c PC a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    StrictConvexOn ℝ (Ioi 0) (tdmaUserEnergy c PC a) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) (continuousOn_tdmaUserEnergy c PC a) ?_
  intro t ht
  have ht0 : 0 < t := ht
  change 0 < deriv (deriv (tdmaUserEnergy c PC a)) t
  rw [(hasDerivAt_deriv_tdmaUserEnergy ht0).deriv]
  positivity

/-- `tdmaUserEnergy c PC a` is convex on `(0, ∞)` for `0 < c` and `0 < a`. -/
theorem convexOn_tdmaUserEnergy {c PC a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ConvexOn ℝ (Ioi 0) (tdmaUserEnergy c PC a) :=
  (strictConvexOn_tdmaUserEnergy hc ha).convexOn

private lemma strictMonoOn_deriv_tdmaUserEnergy {c PC a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    StrictMonoOn (deriv (tdmaUserEnergy c PC a)) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ ht ↦ (hasDerivAt_deriv_tdmaUserEnergy (mem_Ioi.mp ht)).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  have ht0 : 0 < t := ht
  rw [(hasDerivAt_deriv_tdmaUserEnergy ht0).deriv]
  positivity

/-- When `PC = 0`, `tdmaUserEnergy c PC a` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_tdmaUserEnergy_of_PC_zero {c PC a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hPC : PC = 0) : StrictAntiOn (tdmaUserEnergy c PC a) (Ioi 0) := by
  subst hPC
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_tdmaUserEnergy c 0 a)
    fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  rw [deriv_tdmaUserEnergy (mem_Ioi.mp ht).ne', add_zero]
  have hu : 0 < a / t := div_pos ha ht
  have hmul : (-(a / t) + 1) * Real.exp (a / t) < Real.exp (-(a / t)) * Real.exp (a / t) :=
    mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne')) (Real.exp_pos _)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  exact mul_neg_of_pos_of_neg hc (sub_neg.mpr (by linarith))

/-- When `0 < PC`, `deriv (tdmaUserEnergy c PC a)` has a unique zero `T* > 0`. -/
theorem existsUnique_deriv_tdmaUserEnergy_eq_zero {c PC a : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hPC : 0 < PC) :
    ∃! TStar : ℝ, 0 < TStar ∧ deriv (tdmaUserEnergy c PC a) TStar = 0 := by
  let u₁ : ℝ := max 2 (PC / c + 1)
  let u₂ : ℝ := min (1 / 2) (PC / (2 * c))
  have hu₁_pos : 0 < u₁ := by positivity
  have hu₂_pos : 0 < u₂ := lt_min (by norm_num) (div_pos hPC (by positivity))
  have hu₂_lt_u₁ : u₂ < u₁ := by
    linarith [min_le_left (1 / 2) (PC / (2 * c)), le_max_left 2 (PC / c + 1)]
  let t₁ : ℝ := a / u₁
  let t₂ : ℝ := a / u₂
  have ht₁_pos : 0 < t₁ := div_pos ha hu₁_pos
  have ht₁₂ : t₁ ≤ t₂ := div_le_div_of_nonneg_left ha.le hu₂_pos hu₂_lt_u₁.le
  have hderiv_neg : deriv (tdmaUserEnergy c PC a) t₁ < 0 := by
    rw [deriv_tdmaUserEnergy ht₁_pos.ne',
      show a / t₁ = u₁ by dsimp [t₁]; field_simp [ha.ne', hu₁_pos.ne']]
    have h1u : 1 - u₁ < 0 := by linarith [le_max_left (2 : ℝ) (PC / c + 1)]
    have hprod : (1 - u₁) * Real.exp u₁ < (1 - u₁) * 1 :=
      mul_lt_mul_of_neg_left (Real.one_lt_exp_iff.mpr (by linarith)) h1u
    have hpc_lt : PC / c < u₁ := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hcu : PC < c * u₁ := by
      simpa [mul_div_cancel₀ _ hc.ne'] using mul_lt_mul_of_pos_left hpc_lt hc
    nlinarith
  have hderiv_pos : 0 < deriv (tdmaUserEnergy c PC a) t₂ := by
    rw [deriv_tdmaUserEnergy (div_pos ha hu₂_pos).ne',
      show a / t₂ = u₂ by dsimp [t₂]; field_simp [ha.ne', hu₂_pos.ne']]
    have hu₂_half : u₂ ≤ 1 / 2 := min_le_left _ _
    have hprod : (1 - u₂) * (1 + u₂) ≤ (1 - u₂) * Real.exp u₂ :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u₂]) (by linarith)
    have hsq : u₂ ^ 2 < u₂ := by nlinarith
    have h2 : c * u₂ ≤ PC / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le).trans_eq (by field_simp [hc.ne'])
    nlinarith
  have hcont : ContinuousOn (deriv (tdmaUserEnergy c PC a)) (Icc t₁ t₂) := fun _ ht ↦
    (hasDerivAt_deriv_tdmaUserEnergy (lt_of_lt_of_le ht₁_pos ht.1)).continuousAt
      |>.continuousWithinAt
  obtain ⟨TStar, hTStar_mem, hTStar_eq⟩ :=
    intermediate_value_Icc ht₁₂ hcont ⟨hderiv_neg.le, hderiv_pos.le⟩
  have hTStar_pos : 0 < TStar := lt_of_lt_of_le ht₁_pos hTStar_mem.1
  refine ⟨TStar, ⟨hTStar_pos, hTStar_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  have hmono := strictMonoOn_deriv_tdmaUserEnergy (PC := PC) hc ha
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hmono hy_pos hTStar_pos hlt).ne (hy_eq.trans hTStar_eq.symm)
  · exact (hmono hTStar_pos hy_pos hgt).ne (hTStar_eq.trans hy_eq.symm)

/-- To the left of `T* > 0`, `tdmaUserEnergy c PC a` strictly decreases on `(0, T*]`. -/
theorem strictAntiOn_tdmaUserEnergy_Ioc {c PC a TStar : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hT : 0 < TStar) (hderiv : deriv (tdmaUserEnergy c PC a) TStar = 0) :
    StrictAntiOn (tdmaUserEnergy c PC a) (Ioc 0 TStar) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 TStar)
    ((continuousOn_tdmaUserEnergy c PC a).mono fun _ h ↦ h.1) fun t ht ↦ ?_
  rw [interior_Ioc] at ht
  linarith [strictMonoOn_deriv_tdmaUserEnergy (PC := PC) hc ha ht.1 hT ht.2]

/-- To the right of `T* > 0`, `tdmaUserEnergy c PC a` strictly increases on `[T*, ∞)`. -/
theorem strictMonoOn_tdmaUserEnergy_Ici {c PC a TStar : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hT : 0 < TStar) (hderiv : deriv (tdmaUserEnergy c PC a) TStar = 0) :
    StrictMonoOn (tdmaUserEnergy c PC a) (Ici TStar) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici TStar)
    ((continuousOn_tdmaUserEnergy c PC a).mono fun _ h ↦ lt_of_lt_of_le hT h) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  linarith [strictMonoOn_deriv_tdmaUserEnergy (PC := PC) hc ha hT (lt_trans hT ht) ht]

/-- Any positive zero `T*` of `deriv (tdmaUserEnergy c PC a)` minimizes on `(0, ∞)`. -/
theorem isMinOn_tdmaUserEnergy_of_deriv_eq_zero {c PC a TStar : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hT : 0 < TStar) (hderiv : deriv (tdmaUserEnergy c PC a) TStar = 0) :
    IsMinOn (tdmaUserEnergy c PC a) (Ioi 0) TStar := by
  intro t ht
  rcases le_or_gt t TStar with hle | hgt
  · exact (strictAntiOn_tdmaUserEnergy_Ioc hc ha hT hderiv).antitoneOn ⟨ht, hle⟩ ⟨hT, le_rfl⟩ hle
  · exact (strictMonoOn_tdmaUserEnergy_Ici hc ha hT hderiv).monotoneOn
      (le_refl TStar) hgt.le hgt.le

/-! ### 2. Lemma 3 and Optimal TDMA MTCD Power / Energy -/

namespace NetworkModel

/-- Optimal TDMA transmission power `p_{ij}^*(t) = (\sigma^2 / |h_{ij}|^2) (\exp(a_j / t) - 1)`
saturating the payload constraint `tdmaMtcdRate = D_{ij}`. -/
noncomputable def tdmaMtcdOptPower (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (t : ℝ) : ℝ :=
  (net.σSq / net.gainMTCD i j) * (Real.exp (net.rateCoeff i j / t) - 1)

lemma tdmaMtcdOptPower_def (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) (t : ℝ) :
    net.tdmaMtcdOptPower i j t =
      (net.σSq / net.gainMTCD i j) * (Real.exp (net.rateCoeff i j / t) - 1) := by rfl

theorem tdmaMtcdOptPower_pos (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i))
    {t : ℝ} (ht : 0 < t) : 0 < net.tdmaMtcdOptPower i j t := by
  rw [tdmaMtcdOptPower_def]
  exact mul_pos (div_pos net.σSq_pos (net.gainMTCD_pos i j))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (net.rateCoeff_pos i j) ht)))

theorem strictAntiOn_tdmaMtcdOptPower (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    StrictAntiOn (net.tdmaMtcdOptPower i j) (Ioi 0) := by
  intro s hs t _ hst
  rw [tdmaMtcdOptPower_def, tdmaMtcdOptPower_def]
  have hgain : 0 < net.σSq / net.gainMTCD i j := div_pos net.σSq_pos (net.gainMTCD_pos i j)
  have hdiv : net.rateCoeff i j / t < net.rateCoeff i j / s :=
    div_lt_div_of_pos_left (net.rateCoeff_pos i j) hs hst
  gcongr

private lemma tdmaMtcdRate_eq_of_optPower (net : NetworkModel) (x : TdmaPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) (ht : 0 < x.tMTCD i j)
    (hp : x.p i j = net.tdmaMtcdOptPower i j (x.tMTCD i j)) :
    net.tdmaMtcdRate x i j = net.D i j := by
  rw [tdmaMtcdRate_def, hp, tdmaMtcdOptPower_def]
  have harg : 1 + net.gainMTCD i j *
      ((net.σSq / net.gainMTCD i j) * (Real.exp (net.rateCoeff i j / x.tMTCD i j) - 1)) /
      net.σSq = Real.exp (net.rateCoeff i j / x.tMTCD i j) := by
    field_simp [(net.gainMTCD_pos i j).ne', net.σSq_pos.ne']; ring
  rw [harg, Real.logb, Real.log_exp, net.rateCoeff_def]
  field_simp [ht.ne', net.B_pos.ne', (Real.log_pos one_lt_two).ne']

/-- Solving `D_{ij} < tdmaMtcdRate x i j` for `p_{ij}` when `0 < x.tMTCD i j` and `0 ≤ x.p i j`.
-/
theorem tdmaMtcdRate_lt_iff_p_lt (net : NetworkModel) (x : TdmaPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) (ht : 0 < x.tMTCD i j) (hp : 0 ≤ x.p i j) :
    net.D i j < net.tdmaMtcdRate x i j ↔ net.tdmaMtcdOptPower i j (x.tMTCD i j) < x.p i j := by
  rw [tdmaMtcdRate_def, tdmaMtcdOptPower_def, Real.logb]
  have hBt : 0 < net.B * x.tMTCD i j := mul_pos net.B_pos ht
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hg := net.gainMTCD_pos i j
  have hs := net.σSq_pos
  have harg_pos : 0 < 1 + net.gainMTCD i j * x.p i j / net.σSq := by positivity
  rw [← div_lt_iff₀' hBt, lt_div_iff₀ hl2, ← Real.exp_lt_exp, Real.exp_log harg_pos,
    net.rateCoeff_def]
  rw [show net.D i j / (net.B * x.tMTCD i j) * Real.log 2 =
      Real.log 2 * net.D i j / net.B / x.tMTCD i j by ring]
  constructor <;> intro h
  · have h1 : Real.exp (Real.log 2 * net.D i j / net.B / x.tMTCD i j) - 1 <
        net.gainMTCD i j * x.p i j / net.σSq := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (div_pos hs hg)
    rwa [show net.σSq / net.gainMTCD i j * (net.gainMTCD i j * x.p i j / net.σSq) =
        x.p i j by field_simp [hg.ne', hs.ne']] at h2
  · have h1 := mul_lt_mul_of_pos_left h (div_pos hg hs)
    have hs1 : net.gainMTCD i j / net.σSq *
        (net.σSq / net.gainMTCD i j *
          (Real.exp (Real.log 2 * net.D i j / net.B / x.tMTCD i j) - 1)) =
        Real.exp (Real.log 2 * net.D i j / net.B / x.tMTCD i j) - 1 := by
      field_simp [hg.ne', hs.ne']
    rw [hs1, show net.gainMTCD i j / net.σSq * x.p i j =
        net.gainMTCD i j * x.p i j / net.σSq by ring] at h1
    linarith

/-- Closed-form equivalence for `tdmaMtcdRate x i j = D_{ij}` when `0 < tMTCD` and `0 ≤ p`. -/
theorem tdmaMtcdOptPower_eq (net : NetworkModel) (x : TdmaPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) (ht : 0 < x.tMTCD i j) (hp : 0 ≤ x.p i j)
    (hr : net.tdmaMtcdRate x i j = net.D i j) :
    x.p i j = net.tdmaMtcdOptPower i j (x.tMTCD i j) := by
  rw [tdmaMtcdRate_def, Real.logb] at hr
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hg := net.gainMTCD_pos i j
  have hs := net.σSq_pos
  have harg_pos : 0 < 1 + net.gainMTCD i j * x.p i j / net.σSq := by positivity
  have h1 : net.B * x.tMTCD i j * Real.log (1 + net.gainMTCD i j * x.p i j / net.σSq) =
      Real.log 2 * net.D i j := by
    calc net.B * x.tMTCD i j * Real.log (1 + net.gainMTCD i j * x.p i j / net.σSq)
        = (net.B * x.tMTCD i j *
            (Real.log (1 + net.gainMTCD i j * x.p i j / net.σSq) / Real.log 2)) * Real.log 2 := by
          field_simp [hl2]
      _ = net.D i j * Real.log 2 := by rw [hr]
      _ = Real.log 2 * net.D i j := mul_comm _ _
  have hlog : Real.log (1 + net.gainMTCD i j * x.p i j / net.σSq) =
      net.rateCoeff i j / x.tMTCD i j := by
    rw [net.rateCoeff_def]
    calc Real.log (1 + net.gainMTCD i j * x.p i j / net.σSq)
        = (net.B * x.tMTCD i j * Real.log (1 + net.gainMTCD i j * x.p i j / net.σSq)) /
            (net.B * x.tMTCD i j) := by field_simp [net.B_pos.ne', ht.ne']
      _ = (Real.log 2 * net.D i j) / (net.B * x.tMTCD i j) := by rw [h1]
      _ = Real.log 2 * net.D i j / net.B / x.tMTCD i j := by ring
  have hexp : 1 + net.gainMTCD i j * x.p i j / net.σSq =
      Real.exp (net.rateCoeff i j / x.tMTCD i j) := by rw [← hlog, Real.exp_log harg_pos]
  rw [tdmaMtcdOptPower_def]
  have hsub : net.gainMTCD i j * x.p i j / net.σSq =
      Real.exp (net.rateCoeff i j / x.tMTCD i j) - 1 := by linarith
  field_simp [hg.ne', hs.ne'] at hsub ⊢; linarith

/-- At any globally optimal TDMA plan, every MTCD transmits at its exact minimum payload
`tdmaMtcdRate x i j = D_{ij}`. -/
theorem isTdmaOptimal_mtcdRate_eq {net : NetworkModel} {x : TdmaPlan net}
    (hx : net.IsTdmaOptimal x) (i : net.MTCG) (j : Fin (net.m i)) :
    net.tdmaMtcdRate x i j = net.D i j := by
  classical
  have hfeas := hx.1
  by_contra hne
  have hlt : net.D i j < net.tdmaMtcdRate x i j := lt_of_le_of_ne (hfeas.1 i j) (Ne.symm hne)
  have ht_pos : 0 < x.tMTCD i j := hfeas.tMTCD_pos i j
  have hp_bnd := hfeas.2.2.2.2.1 i j
  let p' : ℝ := net.tdmaMtcdOptPower i j (x.tMTCD i j)
  have hp'_pos : 0 < p' := net.tdmaMtcdOptPower_pos i j ht_pos
  have hp'_lt : p' < x.p i j := (net.tdmaMtcdRate_lt_iff_p_lt x i j ht_pos hp_bnd.1).mp hlt
  let y : TdmaPlan net :=
    { p := fun i' j' ↦ if (⟨i', j'⟩ : net.MTCD) = ⟨i, j⟩ then p' else x.p i' j'
      q := x.q
      tMTCD := x.tMTCD
      tMTCG := x.tMTCG }
  have hy_p_eq : y.p i j = p' := by simp [y]
  have hy_rate_ij : net.tdmaMtcdRate y i j = net.D i j :=
    tdmaMtcdRate_eq_of_optPower net y i j ht_pos hy_p_eq
  have hy_p_le : ∀ i' j', y.p i' j' ≤ x.p i' j' := fun i' j' ↦ by
    dsimp only [y]; split_ifs with h
    · obtain ⟨hi, hj⟩ := Sigma.ext_iff.mp h; dsimp at hi hj; subst hi; obtain rfl := eq_of_heq hj
      exact hp'_lt.le
    · exact le_rfl
  have hy_feas : net.IsTdmaFeasible y := by
    rw [isTdmaFeasible_iff]
    refine ⟨?_, hfeas.2.1, ?_, hfeas.2.2.2.1, ?_, hfeas.2.2.2.2.2.1,
      hfeas.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2⟩
    · intro i' j'
      by_cases h : (⟨i', j'⟩ : net.MTCD) = ⟨i, j⟩
      · obtain ⟨hi, hj⟩ := Sigma.ext_iff.mp h
        dsimp at hi hj; subst hi; obtain rfl := eq_of_heq hj
        exact hy_rate_ij.ge
      · have hp_ne : y.p i' j' = x.p i' j' := by dsimp only [y]; split_ifs; rfl
        have hr : net.tdmaMtcdRate y i' j' = net.tdmaMtcdRate x i' j' := by
          rw [tdmaMtcdRate_def, tdmaMtcdRate_def, hp_ne]
        rw [hr]; exact hfeas.1 i' j'
    · intro i' j'
      have hH : net.tdmaHarvestedEnergy y i' j' = net.tdmaHarvestedEnergy x i' j' := by
        simp [tdmaHarvestedEnergy_def, y]
      rw [hH]
      refine le_trans ?_ (hfeas.2.2.1 i' j')
      simp only [tdmaMtcdEnergy_def]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_right (hy_p_le i' j') net.η_pos.le) le_rfl)
        (hfeas.2.2.2.2.2.2.1 i' j')
    · intro i' j'
      dsimp only [y]; split_ifs with h
      · obtain ⟨hi, hj⟩ := Sigma.ext_iff.mp h
        dsimp at hi hj; subst hi; obtain rfl := eq_of_heq hj
        exact ⟨hp'_pos.le, hp'_lt.le.trans hp_bnd.2⟩
      · exact hfeas.2.2.2.2.1 i' j'
  have hE_le : ∀ i' j', net.tdmaMtcdEnergy y i' j' ≤ net.tdmaMtcdEnergy x i' j' := fun i' j' ↦ by
    simp only [tdmaMtcdEnergy_def]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right (hy_p_le i' j') net.η_pos.le) le_rfl)
      (hfeas.2.2.2.2.2.2.1 i' j')
  have hE_lt : net.tdmaMtcdEnergy y i j < net.tdmaMtcdEnergy x i j := by
    simp only [tdmaMtcdEnergy_def, hy_p_eq]
    have hdiv := div_lt_div_of_pos_right hp'_lt net.η_pos
    exact mul_lt_mul_of_pos_left (by linarith) ht_pos
  have hsum_j : ∑ j', net.tdmaMtcdEnergy y i j' < ∑ j', net.tdmaMtcdEnergy x i j' :=
    Finset.sum_lt_sum (fun j' _ ↦ hE_le i j') ⟨j, Finset.mem_univ j, hE_lt⟩
  have hsum_i : ∑ i', ∑ j', net.tdmaMtcdEnergy y i' j' <
      ∑ i', ∑ j', net.tdmaMtcdEnergy x i' j' :=
    Finset.sum_lt_sum (fun i' _ ↦ Finset.sum_le_sum fun j' _ ↦ hE_le i' j')
      ⟨i, Finset.mem_univ i, hsum_j⟩
  have htot_lt : net.tdmaTotalEnergy y < net.tdmaTotalEnergy x := by
    rw [tdmaTotalEnergy_def, tdmaTotalEnergy_def]; simp only [y]; linarith
  exact not_lt_of_ge (hx.2 y hy_feas) htot_lt

/-- At any globally optimal TDMA plan, every MTCD transmits with the closed-form power
`tdmaMtcdOptPower i j (x.tMTCD i j)`. -/
theorem isTdmaOptimal_mtcdPower_eq {net : NetworkModel} {x : TdmaPlan net}
    (hx : net.IsTdmaOptimal x) (i : net.MTCG) (j : Fin (net.m i)) :
    x.p i j = net.tdmaMtcdOptPower i j (x.tMTCD i j) :=
  net.tdmaMtcdOptPower_eq x i j (hx.1.tMTCD_pos i j) (hx.1.2.2.2.2.1 i j).1
    (isTdmaOptimal_mtcdRate_eq hx i j)

/-- Optimal TDMA energy `E_{ij}(t_j) = t_j * (p_{ij}^*(t_j) / \eta + P^C)` of MTCD `(i, j)`
as a function of transmission duration `t_j`. -/
noncomputable def tdmaMtcdOptEnergy (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (t : ℝ) : ℝ :=
  t * (net.tdmaMtcdOptPower i j t / net.η + net.PC)

lemma tdmaMtcdOptEnergy_def (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) (t : ℝ) :
    net.tdmaMtcdOptEnergy i j t = t * (net.tdmaMtcdOptPower i j t / net.η + net.PC) := by rfl

theorem tdmaMtcdOptEnergy_eq_tdmaUserEnergy (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (t : ℝ) :
    net.tdmaMtcdOptEnergy i j t =
      tdmaUserEnergy (net.σSq / (net.gainMTCD i j * net.η)) net.PC (net.rateCoeff i j) t := by
  rw [tdmaMtcdOptEnergy_def, tdmaMtcdOptPower_def, tdmaUserEnergy_def]; congr 2; ring

private lemma tdmaMtcdOptEnergy_fun_eq (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    net.tdmaMtcdOptEnergy i j =
      tdmaUserEnergy (net.σSq / (net.gainMTCD i j * net.η)) net.PC (net.rateCoeff i j) :=
  funext (net.tdmaMtcdOptEnergy_eq_tdmaUserEnergy i j)

theorem tdmaMtcdOptEnergy_unscaled_eq_tdmaUserEnergy (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (t : ℝ) :
    t / (net.gainMTCD i j * net.η) * ((2 : ℝ) ^ (net.D i j / (net.B * t)) - 1) + t * net.PC =
      tdmaUserEnergy (1 / (net.gainMTCD i j * net.η)) net.PC (net.rateCoeff i j) t := by
  rw [tdmaUserEnergy_def, Real.rpow_def_of_pos zero_lt_two, net.rateCoeff_def]
  rw [show Real.log 2 * (net.D i j / (net.B * t)) =
      Real.log 2 * net.D i j / net.B / t by ring]
  ring

/-- Optimal single-user TDMA energy `tdmaMtcdOptEnergy net i j` is strictly convex on
`(0, ∞)`. -/
theorem strictConvexOn_tdmaMtcdOptEnergy (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) : StrictConvexOn ℝ (Ioi 0) (net.tdmaMtcdOptEnergy i j) := by
  rw [net.tdmaMtcdOptEnergy_fun_eq i j]
  exact strictConvexOn_tdmaUserEnergy
    (div_pos net.σSq_pos (mul_pos (net.gainMTCD_pos i j) net.η_pos)) (net.rateCoeff_pos i j)

/-- Optimal single-user TDMA energy `tdmaMtcdOptEnergy net i j` is convex on `(0, ∞)`. -/
theorem convexOn_tdmaMtcdOptEnergy (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    ConvexOn ℝ (Ioi 0) (net.tdmaMtcdOptEnergy i j) :=
  (net.strictConvexOn_tdmaMtcdOptEnergy i j).convexOn

/-- When `PC = 0`, `tdmaMtcdOptEnergy net i j` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_tdmaMtcdOptEnergy_of_PC_zero (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (hPC : net.PC = 0) :
    StrictAntiOn (net.tdmaMtcdOptEnergy i j) (Ioi 0) := by
  rw [net.tdmaMtcdOptEnergy_fun_eq i j]
  exact strictAntiOn_tdmaUserEnergy_of_PC_zero
    (div_pos net.σSq_pos (mul_pos (net.gainMTCD_pos i j) net.η_pos)) (net.rateCoeff_pos i j) hPC

/-- When `0 < PC`, `deriv (net.tdmaMtcdOptEnergy i j)` has a unique positive zero `T* > 0`. -/
theorem existsUnique_deriv_tdmaMtcdOptEnergy_eq_zero (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (hPC : 0 < net.PC) :
    ∃! TStar : ℝ, 0 < TStar ∧ deriv (net.tdmaMtcdOptEnergy i j) TStar = 0 := by
  rw [net.tdmaMtcdOptEnergy_fun_eq i j]
  exact existsUnique_deriv_tdmaUserEnergy_eq_zero
    (div_pos net.σSq_pos (mul_pos (net.gainMTCD_pos i j) net.η_pos)) (net.rateCoeff_pos i j) hPC

/-- Optimal single-MTCD TDMA transmission duration `T_{ij}^*` (`0` when `net.PC = 0`). -/
noncomputable def tdmaMtcdOptTime (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) : ℝ :=
  if h : 0 < net.PC then
    Classical.choose (net.existsUnique_deriv_tdmaMtcdOptEnergy_eq_zero i j h).exists
  else 0

lemma tdmaMtcdOptTime_def (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    net.tdmaMtcdOptTime i j =
      if h : 0 < net.PC then
        Classical.choose (net.existsUnique_deriv_tdmaMtcdOptEnergy_eq_zero i j h).exists
      else 0 := by rfl

/-- Positivity `0 < tdmaMtcdOptTime i j` when `0 < net.PC`. -/
theorem tdmaMtcdOptTime_pos (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i))
    (hPC : 0 < net.PC) : 0 < net.tdmaMtcdOptTime i j := by
  rw [tdmaMtcdOptTime_def]; split_ifs
  exact (Classical.choose_spec
    (net.existsUnique_deriv_tdmaMtcdOptEnergy_eq_zero i j hPC).exists).1

/-- Stationary-point equation `deriv (tdmaMtcdOptEnergy i j) (tdmaMtcdOptTime i j) = 0`. -/
theorem deriv_tdmaMtcdOptEnergy_optTime (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i))
    (hPC : 0 < net.PC) :
    deriv (net.tdmaMtcdOptEnergy i j) (net.tdmaMtcdOptTime i j) = 0 := by
  rw [tdmaMtcdOptTime_def]; split_ifs
  exact (Classical.choose_spec
    (net.existsUnique_deriv_tdmaMtcdOptEnergy_eq_zero i j hPC).exists).2

/-- Uniqueness characterization of `tdmaMtcdOptTime i j` among positive slot durations. -/
theorem deriv_tdmaMtcdOptEnergy_eq_zero_iff (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (hPC : 0 < net.PC) {t : ℝ} (ht : 0 < t) :
    deriv (net.tdmaMtcdOptEnergy i j) t = 0 ↔ t = net.tdmaMtcdOptTime i j :=
  ⟨fun hd ↦ (net.existsUnique_deriv_tdmaMtcdOptEnergy_eq_zero i j hPC).unique ⟨ht, hd⟩
    ⟨net.tdmaMtcdOptTime_pos i j hPC, net.deriv_tdmaMtcdOptEnergy_optTime i j hPC⟩,
   fun h ↦ h ▸ net.deriv_tdmaMtcdOptEnergy_optTime i j hPC⟩

/-- `tdmaMtcdOptEnergy net i j` strictly decreases on `(0, T*]` when
`deriv (net.tdmaMtcdOptEnergy i j) T* = 0` (`0 < T*`). -/
theorem strictAntiOn_tdmaMtcdOptEnergy_Ioc (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) {TStar : ℝ} (hT : 0 < TStar)
    (hderiv : deriv (net.tdmaMtcdOptEnergy i j) TStar = 0) :
    StrictAntiOn (net.tdmaMtcdOptEnergy i j) (Ioc 0 TStar) := by
  rw [net.tdmaMtcdOptEnergy_fun_eq i j] at hderiv ⊢
  exact strictAntiOn_tdmaUserEnergy_Ioc
    (div_pos net.σSq_pos (mul_pos (net.gainMTCD_pos i j) net.η_pos))
    (net.rateCoeff_pos i j) hT hderiv

/-- `tdmaMtcdOptEnergy net i j` strictly increases on `[T*, ∞)` when
`deriv (net.tdmaMtcdOptEnergy i j) T* = 0` (`0 < T*`). -/
theorem strictMonoOn_tdmaMtcdOptEnergy_Ici (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) {TStar : ℝ} (hT : 0 < TStar)
    (hderiv : deriv (net.tdmaMtcdOptEnergy i j) TStar = 0) :
    StrictMonoOn (net.tdmaMtcdOptEnergy i j) (Ici TStar) := by
  rw [net.tdmaMtcdOptEnergy_fun_eq i j] at hderiv ⊢
  exact strictMonoOn_tdmaUserEnergy_Ici
    (div_pos net.σSq_pos (mul_pos (net.gainMTCD_pos i j) net.η_pos))
    (net.rateCoeff_pos i j) hT hderiv

/-- When `0 < net.PC`, `tdmaMtcdOptEnergy net i j` strictly decreases on
`(0, tdmaMtcdOptTime net i j]`. -/
theorem strictAntiOn_tdmaMtcdOptEnergy_optTime_Ioc (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (hPC : 0 < net.PC) :
    StrictAntiOn (net.tdmaMtcdOptEnergy i j) (Ioc 0 (net.tdmaMtcdOptTime i j)) :=
  net.strictAntiOn_tdmaMtcdOptEnergy_Ioc i j (net.tdmaMtcdOptTime_pos i j hPC)
    (net.deriv_tdmaMtcdOptEnergy_optTime i j hPC)

/-- When `0 < net.PC`, `tdmaMtcdOptEnergy net i j` strictly increases on
`[tdmaMtcdOptTime net i j, ∞)`. -/
theorem strictMonoOn_tdmaMtcdOptEnergy_optTime_Ici (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (hPC : 0 < net.PC) :
    StrictMonoOn (net.tdmaMtcdOptEnergy i j) (Ici (net.tdmaMtcdOptTime i j)) :=
  net.strictMonoOn_tdmaMtcdOptEnergy_Ici i j (net.tdmaMtcdOptTime_pos i j hPC)
    (net.deriv_tdmaMtcdOptEnergy_optTime i j hPC)

end NetworkModel

/-! ### 3. Theorem 6: Perspective Transformation Equivalence and Repaired Convexity -/

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (I : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ I, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | insert a I ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a I, f i x) = f a + fun x ↦ ∑ i ∈ I, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Joint convexity of the negated TDMA rate perspective `-(B * t * log₂(1 + g * x / (σ² * t)))`
on `{ p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2 }` for `0 < B`, `0 ≤ g`, and `0 < σSq`. -/
theorem convexOn_tdmaPerspRate {B g σSq : ℝ} (hB : 0 < B) (hg : 0 ≤ g) (hσ : 0 < σSq) :
    ConvexOn ℝ { p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2 }
      (fun p ↦ -(B * p.2 * Real.logb 2 (1 + g * p.1 / (σSq * p.2)))) := by
  have hneg_log : ConvexOn ℝ (Ioi (0 : ℝ)) (fun y ↦ -Real.log y) :=
    strictConcaveOn_log_Ioi.concaveOn.neg
  let A : ℝ →ᵃ[ℝ] ℝ := (LinearMap.mul ℝ ℝ (g / σSq)).toAffineMap + AffineMap.const ℝ ℝ 1
  have hA : ∀ u : ℝ, A u = g / σSq * u + 1 := fun u ↦ by simp [A]
  have hcomp : ConvexOn ℝ (A ⁻¹' Ioi 0) (fun u ↦ -Real.log (g / σSq * u + 1)) := by
    convert hneg_log.comp_affineMap A using 1
    ext u; simp [hA]
  have hsub : Ici (0 : ℝ) ⊆ A ⁻¹' Ioi 0 := fun u hu ↦ by
    have hu0 : 0 ≤ u := hu
    rw [mem_preimage, mem_Ioi, hA]
    positivity
  have hf1 : ConvexOn ℝ (Ici (0 : ℝ)) (fun u ↦ -Real.log (1 + g * u / σSq)) := by
    convert hcomp.subset hsub (convex_Ici 0) using 1
    ext u; ring_nf
  have hf : ConvexOn ℝ (Ici (0 : ℝ)) (fun u ↦ -(B * Real.logb 2 (1 + g * u / σSq))) := by
    convert hf1.smul (div_nonneg hB.le (Real.log_pos one_lt_two).le) using 1
    ext u; simp only [smul_eq_mul, Real.logb]; ring
  have hpersp := TauCeti.convexOn_realPerspective hf
  have hdom : { p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2 } =
      { p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Ici (0 : ℝ) } := by
    ext p
    simp only [mem_ofPred_eq, smul_eq_mul, mem_Ici]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, mul_nonneg (inv_pos.mpr h2).le h1⟩, fun ⟨h2, hm⟩ ↦ ⟨?_, h2⟩⟩
    simpa [← mul_assoc, mul_inv_cancel₀ h2.ne'] using mul_le_mul_of_nonneg_left hm h2.le
  rw [← hdom] at hpersp
  refine ⟨hpersp.1, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hcomb := hpersp.1 hp₁ hp₂ ha hb hab
  have hineq := hpersp.2 hp₁ hp₂ ha hb hab
  rw [TauCeti.realPerspective_of_pos _ hcomb.2, TauCeti.realPerspective_of_pos _ hp₁.2,
    TauCeti.realPerspective_of_pos _ hp₂.2] at hineq
  have hrew : ∀ p : ℝ × ℝ, 0 < p.2 →
      p.2 * -(B * Real.logb 2 (1 + g * (p.2⁻¹ • p.1) / σSq)) =
        -(B * p.2 * Real.logb 2 (1 + g * p.1 / (σSq * p.2))) := fun p hp ↦ by
    simp only [smul_eq_mul]
    rw [show g * (p.2⁻¹ * p.1) / σSq = g * p.1 / (σSq * p.2) by field_simp [hp.ne']]
    ring
  rwa [hrew _ hcomb.2, hrew _ hp₁.2, hrew _ hp₂.2] at hineq

/-- Joint convexity of the negated EH perspective `-(t * eh.smooth (g * x / t))` on the active
harvesting cone `{ p : ℝ × ℝ | 0 < p.2 ∧ eh.P₀ * p.2 ≤ g * p.1 }` when `eh.b ≤ eh.P₀`. -/
theorem convexOn_tdmaPerspEHNeg (eh : EHParams) (hbP : eh.b ≤ eh.P₀) {g : ℝ} :
    ConvexOn ℝ { p : ℝ × ℝ | 0 < p.2 ∧ eh.P₀ * p.2 ≤ g * p.1 }
      (fun p ↦ -(p.2 * eh.smooth (g * p.1 / p.2))) := by
  have hpersp := TauCeti.convexOn_realPerspective
    (eh.convexOn_neg_smooth_Ici_b.comp_linearMap (LinearMap.mul ℝ ℝ g))
  have hdom_sub : { p : ℝ × ℝ | 0 < p.2 ∧ eh.P₀ * p.2 ≤ g * p.1 } ⊆
      { p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ (LinearMap.mul ℝ ℝ g) ⁻¹' Ici eh.b } := by
    intro p ⟨hp2, hP⟩
    refine ⟨hp2, ?_⟩
    simp only [mem_preimage, LinearMap.mul_apply', smul_eq_mul, mem_Ici]
    rw [show g * (p.2⁻¹ * p.1) = g * p.1 / p.2 by ring, le_div_iff₀ hp2]
    exact (mul_le_mul_of_nonneg_right hbP hp2.le).trans hP
  have hconv_set : Convex ℝ { p : ℝ × ℝ | 0 < p.2 ∧ eh.P₀ * p.2 ≤ g * p.1 } := by
    intro p₁ ⟨hp₁2, hp₁P⟩ p₂ ⟨hp₂2, hp₂P⟩ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
      smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul, one_mul]; exact ⟨hp₂2, hp₂P⟩
    · exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha' hp₁2) (mul_nonneg hb hp₂2.le), by nlinarith⟩
  have hpersp_sub := hpersp.subset hdom_sub hconv_set
  refine ⟨hconv_set, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hcomb := hconv_set hp₁ hp₂ ha hb hab
  have hineq := hpersp_sub.2 hp₁ hp₂ ha hb hab
  rw [TauCeti.realPerspective_of_pos _ hcomb.1, TauCeti.realPerspective_of_pos _ hp₁.1,
    TauCeti.realPerspective_of_pos _ hp₂.1] at hineq
  simp only [Function.comp_def, LinearMap.mul_apply'] at hineq
  have hrew : ∀ p : ℝ × ℝ,
      p.2 * -(eh.smooth (g * (p.2⁻¹ • p.1))) = -(p.2 * eh.smooth (g * p.1 / p.2)) := fun p ↦ by
    simp only [smul_eq_mul, show g * (p.2⁻¹ * p.1) = g * p.1 / p.2 by ring]; ring
  rwa [hrew _, hrew _, hrew _] at hineq

namespace NetworkModel

/-- Perspective change of variables `(p, q, tMTCD, tMTCG) ↦ (t * p, t * q, tMTCD, tMTCG)`. -/
noncomputable def tdmaToPersp {net : NetworkModel} (x : TdmaPlan net) : TdmaPerspPlan net where
  pHat i j := x.tMTCD i j * x.p i j
  qHat i := x.tMTCG i * x.q i
  tMTCD := x.tMTCD
  tMTCG := x.tMTCG

@[simp] lemma tdmaToPersp_pHat {net : NetworkModel} (x : TdmaPlan net) (i : net.MTCG)
    (j : Fin (net.m i)) : (tdmaToPersp x).pHat i j = x.tMTCD i j * x.p i j := by rfl
@[simp] lemma tdmaToPersp_qHat {net : NetworkModel} (x : TdmaPlan net) (i : net.MTCG) :
    (tdmaToPersp x).qHat i = x.tMTCG i * x.q i := by rfl
@[simp] lemma tdmaToPersp_tMTCD {net : NetworkModel} (x : TdmaPlan net) :
    (tdmaToPersp x).tMTCD = x.tMTCD := by rfl
@[simp] lemma tdmaToPersp_tMTCG {net : NetworkModel} (x : TdmaPlan net) :
    (tdmaToPersp x).tMTCG = x.tMTCG := by rfl

/-- Inverse perspective change of variables `(pHat, qHat, tMTCD, tMTCG) ↦ (pHat / t, qHat / t,
tMTCD, tMTCG)`. -/
noncomputable def perspToTdma {net : NetworkModel} (y : TdmaPerspPlan net) : TdmaPlan net where
  p i j := y.pHat i j / y.tMTCD i j
  q i := y.qHat i / y.tMTCG i
  tMTCD := y.tMTCD
  tMTCG := y.tMTCG

@[simp] lemma perspToTdma_p {net : NetworkModel} (y : TdmaPerspPlan net) (i : net.MTCG)
    (j : Fin (net.m i)) : (perspToTdma y).p i j = y.pHat i j / y.tMTCD i j := by rfl
@[simp] lemma perspToTdma_q {net : NetworkModel} (y : TdmaPerspPlan net) (i : net.MTCG) :
    (perspToTdma y).q i = y.qHat i / y.tMTCG i := by rfl
@[simp] lemma perspToTdma_tMTCD {net : NetworkModel} (y : TdmaPerspPlan net) :
    (perspToTdma y).tMTCD = y.tMTCD := by rfl
@[simp] lemma perspToTdma_tMTCG {net : NetworkModel} (y : TdmaPerspPlan net) :
    (perspToTdma y).tMTCG = y.tMTCG := by rfl

theorem perspToTdma_tdmaToPersp {net : NetworkModel} {x : TdmaPlan net}
    (ht₁ : ∀ i j, x.tMTCD i j ≠ 0) (ht₂ : ∀ i, x.tMTCG i ≠ 0) :
    perspToTdma (tdmaToPersp x) = x := by
  ext i j
  · exact mul_div_cancel_left₀ (x.p i j) (ht₁ i j)
  · exact mul_div_cancel_left₀ (x.q i) (ht₂ i)
  · rfl
  · rfl

theorem tdmaToPersp_perspToTdma {net : NetworkModel} {y : TdmaPerspPlan net}
    (ht₁ : ∀ i j, y.tMTCD i j ≠ 0) (ht₂ : ∀ i, y.tMTCG i ≠ 0) :
    tdmaToPersp (perspToTdma y) = y := by
  ext i j
  · exact mul_div_cancel₀ (y.pHat i j) (ht₁ i j)
  · exact mul_div_cancel₀ (y.qHat i) (ht₂ i)
  · rfl
  · rfl

/-- Closed effective-harvesting active set `S_{ij} = { n | P₀ * t_{M+n} ≤ |h_{nj}|^2 qHat_n }`
associated to `(qHat, tMTCG)`. -/
noncomputable def tdmaActiveEHSet (net : NetworkModel)
    (qHat tMTCG : net.MTCG → ℝ) (d : net.MTCD) : Finset net.MTCG :=
  @Finset.filter net.MTCG (fun n ↦ net.eh.P₀ * tMTCG n ≤ net.gainCross n d * qHat n)
    (Classical.decPred _) Finset.univ

lemma tdmaActiveEHSet_def (net : NetworkModel) (qHat tMTCG : net.MTCG → ℝ) (d : net.MTCD) :
    net.tdmaActiveEHSet qHat tMTCG d =
      @Finset.filter net.MTCG (fun n ↦ net.eh.P₀ * tMTCG n ≤ net.gainCross n d * qHat n)
        (Classical.decPred _) Finset.univ := by rfl

@[simp]
theorem mem_tdmaActiveEHSet_iff (net : NetworkModel) (qHat tMTCG : net.MTCG → ℝ)
    (d : net.MTCD) (n : net.MTCG) :
    n ∈ net.tdmaActiveEHSet qHat tMTCG d ↔ net.eh.P₀ * tMTCG n ≤ net.gainCross n d * qHat n := by
  simp [tdmaActiveEHSet_def]

/-- Strict effective-harvesting active set `S_{ij} = { n | P₀ * t_{M+n} < |h_{nj}|^2 qHat_n }`
associated to `(qHat, tMTCG)`. -/
noncomputable def tdmaStrictEHSet (net : NetworkModel)
    (qHat tMTCG : net.MTCG → ℝ) (d : net.MTCD) : Finset net.MTCG :=
  @Finset.filter net.MTCG (fun n ↦ net.eh.P₀ * tMTCG n < net.gainCross n d * qHat n)
    (Classical.decPred _) Finset.univ

lemma tdmaStrictEHSet_def (net : NetworkModel) (qHat tMTCG : net.MTCG → ℝ) (d : net.MTCD) :
    net.tdmaStrictEHSet qHat tMTCG d =
      @Finset.filter net.MTCG (fun n ↦ net.eh.P₀ * tMTCG n < net.gainCross n d * qHat n)
        (Classical.decPred _) Finset.univ := by rfl

@[simp]
theorem mem_tdmaStrictEHSet_iff (net : NetworkModel) (qHat tMTCG : net.MTCG → ℝ)
    (d : net.MTCD) (n : net.MTCG) :
    n ∈ net.tdmaStrictEHSet qHat tMTCG d ↔ net.eh.P₀ * tMTCG n < net.gainCross n d * qHat n := by
  simp [tdmaStrictEHSet_def]

/-- Every strictly active harvesting MTCG slot belongs to `tdmaActiveEHSet`. -/
theorem tdmaStrictEHSet_subset_tdmaActiveEHSet (net : NetworkModel)
    (qHat tMTCG : net.MTCG → ℝ) (d : net.MTCD) :
    net.tdmaStrictEHSet qHat tMTCG d ⊆ net.tdmaActiveEHSet qHat tMTCG d := fun n hn ↦
  (net.mem_tdmaActiveEHSet_iff qHat tMTCG d n).mpr
    ((net.mem_tdmaStrictEHSet_iff qHat tMTCG d n).mp hn).le

private lemma tdmaMtcdRate_perspToTdma (net : NetworkModel) (y : TdmaPerspPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) :
    net.tdmaMtcdRate (perspToTdma y) i j =
      net.B * y.tMTCD i j *
        Real.logb 2 (1 + net.gainMTCD i j * y.pHat i j / (net.σSq * y.tMTCD i j)) := by
  rw [tdmaMtcdRate_def, perspToTdma_tMTCD, perspToTdma_p]; congr 3; ring

private lemma tdmaMtcgRate_perspToTdma (net : NetworkModel) (y : TdmaPerspPlan net)
    (i : net.MTCG) :
    net.tdmaMtcgRate (perspToTdma y) i =
      net.B * y.tMTCG i *
        Real.logb 2 (1 + net.gainBS i.1 i.2 * y.qHat i / (net.σSq * y.tMTCG i)) := by
  rw [tdmaMtcgRate_def, perspToTdma_tMTCG, perspToTdma_q]; congr 3; ring

private lemma tdmaMtcdEnergy_perspToTdma (net : NetworkModel) (y : TdmaPerspPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) (ht : y.tMTCD i j ≠ 0) :
    net.tdmaMtcdEnergy (perspToTdma y) i j = y.pHat i j / net.η + y.tMTCD i j * net.PC := by
  rw [tdmaMtcdEnergy_def, perspToTdma_tMTCD, perspToTdma_p]; field_simp [ht]

private lemma tdmaHarvestedEnergy_perspToTdma_ge (net : NetworkModel)
    (S : net.MTCD → Finset net.MTCG) (y : TdmaPerspPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) (ht : ∀ n, 0 < y.tMTCG n)
    (hS : ∀ n ∈ S ⟨i, j⟩, net.eh.P₀ * y.tMTCG n ≤ net.gainCross n ⟨i, j⟩ * y.qHat n) :
    ∑ n ∈ S ⟨i, j⟩, y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n) ≤
      net.tdmaHarvestedEnergy (perspToTdma y) i j := by
  rw [tdmaHarvestedEnergy_def]
  simp_rw [perspToTdma_tMTCG, perspToTdma_q, ← mul_div_assoc]
  have hsub : ∑ n ∈ S ⟨i, j⟩,
        y.tMTCG n * net.eh.output (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n) ≤
      ∑ n : net.MTCG,
        y.tMTCG n * net.eh.output (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (S ⟨i, j⟩))
      fun n _ _ ↦ mul_nonneg (ht n).le (net.eh.output_nonneg _)
  refine le_trans (Finset.sum_le_sum fun n hn ↦ ?_) hsub
  rw [net.eh.output_of_le ((le_div_iff₀ (ht n)).mpr (hS n hn))]

private lemma tdmaHarvestedEnergy_perspToTdma_eq_of_sep (net : NetworkModel)
    (S : net.MTCD → Finset net.MTCG) (y : TdmaPerspPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) (ht : ∀ n, 0 < y.tMTCG n)
    (hS_in : ∀ n ∈ S ⟨i, j⟩, net.eh.P₀ * y.tMTCG n ≤ net.gainCross n ⟨i, j⟩ * y.qHat n)
    (hS_out : ∀ n ∉ S ⟨i, j⟩, net.gainCross n ⟨i, j⟩ * y.qHat n < net.eh.P₀ * y.tMTCG n) :
    net.tdmaHarvestedEnergy (perspToTdma y) i j =
      ∑ n ∈ S ⟨i, j⟩,
        y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n) := by
  classical
  rw [tdmaHarvestedEnergy_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n ↦ n ∈ S ⟨i, j⟩)]
  simp_rw [perspToTdma_tMTCG, perspToTdma_q, ← mul_div_assoc]
  have hzero : ∑ n ∈ Finset.univ.filter (fun n ↦ n ∉ S ⟨i, j⟩),
      y.tMTCG n * net.eh.output (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    rw [net.eh.output_of_lt ((div_lt_iff₀ (ht n)).mpr (hS_out n hn)), mul_zero]
  rw [hzero, add_zero, show Finset.univ.filter (fun n ↦ n ∈ S ⟨i, j⟩) = S ⟨i, j⟩ by ext; simp]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [net.eh.output_of_le ((le_div_iff₀ (ht n)).mpr (hS_in n hn))]

/-- Any feasible perspective TDMA plan projects via `perspToTdma` to a feasible TDMA plan. -/
theorem IsTdmaPerspFeasible.toTdmaFeasible {net : NetworkModel}
    {S : net.MTCD → Finset net.MTCG} {y : TdmaPerspPlan net}
    (hy : net.IsTdmaPerspFeasible S y) :
    net.IsTdmaFeasible (perspToTdma y) := by
  rw [isTdmaFeasible_iff]
  refine ⟨?_, ?_, ?_, hy.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [tdmaMtcdRate_perspToTdma]; exact hy.1 i j
  · intro i; rw [tdmaMtcgRate_perspToTdma]; exact hy.2.1 i
  · intro i j
    rw [tdmaMtcdEnergy_perspToTdma net y i j (hy.2.2.2.2.2.2.2.1 i j).ne']
    exact (hy.2.2.1 i j).trans
      (tdmaHarvestedEnergy_perspToTdma_ge net S y i j hy.2.2.2.2.2.2.2.2 (hy.2.2.2.1 i j))
  · intro i j
    have ht := hy.2.2.2.2.2.2.2.1 i j
    exact ⟨div_nonneg (hy.2.2.2.2.2.1 i j).1 ht.le, (div_le_iff₀ ht).mpr (hy.2.2.2.2.2.1 i j).2⟩
  · intro i
    have ht := hy.2.2.2.2.2.2.2.2 i
    exact ⟨div_nonneg (hy.2.2.2.2.2.2.1 i).1 ht.le,
      (div_le_iff₀ ht).mpr (hy.2.2.2.2.2.2.1 i).2⟩
  · exact fun i j ↦ (hy.2.2.2.2.2.2.2.1 i j).le
  · exact fun i ↦ (hy.2.2.2.2.2.2.2.2 i).le

private lemma sum_mtcdEnergy_perspToTdma (net : NetworkModel) (y : TdmaPerspPlan net)
    (ht₁ : ∀ i j, y.tMTCD i j ≠ 0) :
    ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.tdmaMtcdEnergy (perspToTdma y) i j =
      ∑ i : net.MTCG, ∑ j : Fin (net.m i), (y.pHat i j / net.η + y.tMTCD i j * net.PC) :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    tdmaMtcdEnergy_perspToTdma net y i j (ht₁ i j)

private lemma sum_mtcgEnergy_perspToTdma (net : NetworkModel) (y : TdmaPerspPlan net)
    (ht₂ : ∀ i, y.tMTCG i ≠ 0) :
    ∑ i : net.MTCG, (perspToTdma y).tMTCG i * ((perspToTdma y).q i / net.ξ + net.QC) =
      ∑ i : net.MTCG, (y.qHat i / net.ξ + y.tMTCG i * net.QC) :=
  Finset.sum_congr rfl fun i _ ↦ by
    simp only [perspToTdma_tMTCG, perspToTdma_q]; field_simp [ht₂ i]

/-- For any feasible perspective TDMA plan `y`, the TDMA total energy of `perspToTdma y` is at
most the fixed-`S` perspective objective `tdmaPerspObj S y`. -/
theorem tdmaTotalEnergy_perspToTdma_le {net : NetworkModel}
    {S : net.MTCD → Finset net.MTCG} {y : TdmaPerspPlan net}
    (hy : net.IsTdmaPerspFeasible S y) :
    net.tdmaTotalEnergy (perspToTdma y) ≤ net.tdmaPerspObj S y := by
  rw [tdmaTotalEnergy_def, tdmaPerspObj_def,
    sum_mtcdEnergy_perspToTdma net y (fun i j ↦ (hy.2.2.2.2.2.2.2.1 i j).ne'),
    sum_mtcgEnergy_perspToTdma net y (fun i ↦ (hy.2.2.2.2.2.2.2.2 i).ne')]
  have h3 : ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ n ∈ S ⟨i, j⟩,
        y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n) ≤
      ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ n : net.MTCG,
        (perspToTdma y).tMTCG n *
          net.eh.output (net.gainCross n ⟨i, j⟩ * (perspToTdma y).q n) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      simpa only [tdmaHarvestedEnergy_def] using
        tdmaHarvestedEnergy_perspToTdma_ge net S y i j hy.2.2.2.2.2.2.2.2 (hy.2.2.2.1 i j)
  linarith

/-- When `S = tdmaActiveEHSet y.qHat y.tMTCG` and all time slots are positive,
`tdmaTotalEnergy (perspToTdma y)` equals `tdmaPerspObj S y`. -/
theorem tdmaTotalEnergy_perspToTdma_eq {net : NetworkModel} (y : TdmaPerspPlan net)
    (ht₁ : ∀ i j, y.tMTCD i j ≠ 0) (ht₂ : ∀ i, 0 < y.tMTCG i) :
    net.tdmaTotalEnergy (perspToTdma y) =
      net.tdmaPerspObj (net.tdmaActiveEHSet y.qHat y.tMTCG) y := by
  rw [tdmaTotalEnergy_def, tdmaPerspObj_def, sum_mtcdEnergy_perspToTdma net y ht₁,
    sum_mtcgEnergy_perspToTdma net y (fun i ↦ (ht₂ i).ne')]
  have h3 : ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ n : net.MTCG,
        (perspToTdma y).tMTCG n *
          net.eh.output (net.gainCross n ⟨i, j⟩ * (perspToTdma y).q n) =
      ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ n ∈ net.tdmaActiveEHSet y.qHat y.tMTCG ⟨i, j⟩,
        y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simpa only [tdmaHarvestedEnergy_def] using
        tdmaHarvestedEnergy_perspToTdma_eq_of_sep net (net.tdmaActiveEHSet y.qHat y.tMTCG) y i j
          ht₂ (fun n hn ↦ (mem_tdmaActiveEHSet_iff net y.qHat y.tMTCG ⟨i, j⟩ n).mp hn)
          (fun n hn ↦ lt_of_not_ge <|
            (mem_tdmaActiveEHSet_iff net y.qHat y.tMTCG ⟨i, j⟩ n).not.mp hn)
  rw [h3]

/-- Every TDMA-feasible plan `x` maps via `tdmaToPersp` to a feasible point of the perspective
problem on `tdmaActiveEHSet`. -/
theorem IsTdmaFeasible.toTdmaPerspFeasible {net : NetworkModel} {x : TdmaPlan net}
    (hx : net.IsTdmaFeasible x) :
    net.IsTdmaPerspFeasible
      (net.tdmaActiveEHSet (tdmaToPersp x).qHat (tdmaToPersp x).tMTCG) (tdmaToPersp x) := by
  have ht₁ := hx.tMTCD_pos
  have ht₂ := hx.tMTCG_pos
  have hback := perspToTdma_tdmaToPersp (fun i j ↦ (ht₁ i j).ne') (fun i ↦ (ht₂ i).ne')
  rw [isTdmaPerspFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, hx.2.2.2.1, ?_, ?_, ht₁, ht₂⟩
  · intro i j; rw [← tdmaMtcdRate_perspToTdma, hback]; exact hx.1 i j
  · intro i; rw [← tdmaMtcgRate_perspToTdma, hback]; exact hx.2.1 i
  · intro i j
    have he := hx.2.2.1 i j
    rw [← hback, tdmaMtcdEnergy_perspToTdma net (tdmaToPersp x) i j (ht₁ i j).ne'] at he
    have hH := tdmaHarvestedEnergy_perspToTdma_eq_of_sep net
      (net.tdmaActiveEHSet (tdmaToPersp x).qHat (tdmaToPersp x).tMTCG) (tdmaToPersp x) i j ht₂
      (fun n hn ↦ (mem_tdmaActiveEHSet_iff net _ _ ⟨i, j⟩ n).mp hn)
      (fun n hn ↦ lt_of_not_ge <| (mem_tdmaActiveEHSet_iff net _ _ ⟨i, j⟩ n).not.mp hn)
    linarith
  · intro i j n hn; exact (mem_tdmaActiveEHSet_iff net _ _ ⟨i, j⟩ n).mp hn
  · intro i j
    exact ⟨mul_nonneg (ht₁ i j).le (hx.2.2.2.2.1 i j).1, by
      rw [tdmaToPersp_pHat, tdmaToPersp_tMTCD, mul_comm (net.Pmax i j)]
      exact mul_le_mul_of_nonneg_left (hx.2.2.2.2.1 i j).2 (ht₁ i j).le⟩
  · intro i
    exact ⟨mul_nonneg (ht₂ i).le (hx.2.2.2.2.2.1 i).1, by
      rw [tdmaToPersp_qHat, tdmaToPersp_tMTCG, mul_comm (net.Qmax i)]
      exact mul_le_mul_of_nonneg_left (hx.2.2.2.2.2.1 i).2 (ht₂ i).le⟩

/-- When `x` has positive time slots, `tdmaPerspObj` on `tdmaActiveEHSet` at `tdmaToPersp x`
equals `tdmaTotalEnergy x`. -/
theorem tdmaPerspObj_tdmaToPersp_eq {net : NetworkModel} {x : TdmaPlan net}
    (ht₁ : ∀ i j, x.tMTCD i j ≠ 0) (ht₂ : ∀ i, 0 < x.tMTCG i) :
    net.tdmaPerspObj
        (net.tdmaActiveEHSet (tdmaToPersp x).qHat (tdmaToPersp x).tMTCG) (tdmaToPersp x) =
      net.tdmaTotalEnergy x := by
  have heq := tdmaTotalEnergy_perspToTdma_eq (tdmaToPersp x) ht₁ ht₂
  rw [perspToTdma_tdmaToPersp ht₁ (fun i ↦ (ht₂ i).ne')] at heq
  exact heq.symm

/-- Any TDMA optimal plan maps via `tdmaToPersp` to a global minimizer of the fixed-set
perspective problem over `tdmaActiveEHSet`. -/
theorem IsTdmaOptimal.toTdmaPersp_isMinOn {net : NetworkModel} {x : TdmaPlan net}
    (hx : net.IsTdmaOptimal x) :
    ∀ z, net.IsTdmaPerspFeasible
        (net.tdmaActiveEHSet (tdmaToPersp x).qHat (tdmaToPersp x).tMTCG) z →
      net.tdmaPerspObj
          (net.tdmaActiveEHSet (tdmaToPersp x).qHat (tdmaToPersp x).tMTCG) (tdmaToPersp x) ≤
        net.tdmaPerspObj
          (net.tdmaActiveEHSet (tdmaToPersp x).qHat (tdmaToPersp x).tMTCG) z := by
  intro z hz
  rw [tdmaPerspObj_tdmaToPersp_eq (fun i j ↦ (hx.1.tMTCD_pos i j).ne') hx.1.tMTCG_pos]
  exact (hx.2 (perspToTdma z) hz.toTdmaFeasible).trans (tdmaTotalEnergy_perspToTdma_le hz)

/-- Any global minimizer of `tdmaPerspObj (tdmaActiveEHSet z.qHat z.tMTCG) z` over
active-set-feasible perspective plans projects via `perspToTdma` to a global TDMA optimum. -/
theorem isTdmaOptimal_of_tdmaPersp_active_isMin {net : NetworkModel} {y : TdmaPerspPlan net}
    (hy : net.IsTdmaPerspFeasible (net.tdmaActiveEHSet y.qHat y.tMTCG) y)
    (hmin : ∀ z, net.IsTdmaPerspFeasible (net.tdmaActiveEHSet z.qHat z.tMTCG) z →
      net.tdmaPerspObj (net.tdmaActiveEHSet y.qHat y.tMTCG) y ≤
        net.tdmaPerspObj (net.tdmaActiveEHSet z.qHat z.tMTCG) z) :
    net.IsTdmaOptimal (perspToTdma y) :=
  ⟨hy.toTdmaFeasible, fun x hx ↦
    (tdmaTotalEnergy_perspToTdma_le hy).trans
      ((hmin (tdmaToPersp x) hx.toTdmaPerspFeasible).trans_eq
        (tdmaPerspObj_tdmaToPersp_eq (fun i j ↦ (hx.tMTCD_pos i j).ne') hx.tMTCG_pos))⟩

/-- Replacing any feasible `S` by `tdmaActiveEHSet y.qHat y.tMTCG` preserves feasibility and
cannot increase the perspective objective. -/
theorem IsTdmaPerspFeasible.to_tdmaActiveEHSet {net : NetworkModel}
    {S : net.MTCD → Finset net.MTCG} {y : TdmaPerspPlan net}
    (hy : net.IsTdmaPerspFeasible S y) :
    net.IsTdmaPerspFeasible (net.tdmaActiveEHSet y.qHat y.tMTCG) y ∧
      net.tdmaPerspObj (net.tdmaActiveEHSet y.qHat y.tMTCG) y ≤ net.tdmaPerspObj S y := by
  have hsum_le : ∀ i j,
      ∑ n ∈ S ⟨i, j⟩,
        y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n) ≤
      ∑ n ∈ net.tdmaActiveEHSet y.qHat y.tMTCG ⟨i, j⟩,
        y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n) := by
    intro i j
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ (mem_tdmaActiveEHSet_iff net y.qHat y.tMTCG ⟨i, j⟩ n).mpr (hy.2.2.2.1 i j n hn))
      fun n hn _ ↦ ?_
    have ht := hy.2.2.2.2.2.2.2.2 n
    have hpos : 0 < net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n :=
      lt_of_lt_of_le net.eh.P₀_pos
        ((le_div_iff₀ ht).mpr ((mem_tdmaActiveEHSet_iff net y.qHat y.tMTCG ⟨i, j⟩ n).mp hn))
    exact mul_nonneg ht.le (net.eh.smooth_pos_of_pos hpos).le
  refine ⟨?_, ?_⟩
  · rw [isTdmaPerspFeasible_iff]
    exact ⟨hy.1, hy.2.1, fun i j ↦ (hy.2.2.1 i j).trans (hsum_le i j),
      fun i j n hn ↦ (mem_tdmaActiveEHSet_iff net y.qHat y.tMTCG ⟨i, j⟩ n).mp hn,
      hy.2.2.2.2.1, hy.2.2.2.2.2.1, hy.2.2.2.2.2.2.1, hy.2.2.2.2.2.2.2.1, hy.2.2.2.2.2.2.2.2⟩
  · rw [tdmaPerspObj_def, tdmaPerspObj_def]
    have htot :
        ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ n ∈ S ⟨i, j⟩,
          y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n) ≤
        ∑ i : net.MTCG, ∑ j : Fin (net.m i),
          ∑ n ∈ net.tdmaActiveEHSet y.qHat y.tMTCG ⟨i, j⟩,
          y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hsum_le i j
    linarith

/-- Product vector representation of `TdmaPerspPlan net` equipping it with Mathlib's
`AddCommGroup` and `Module ℝ` structure without extra global instances. -/
abbrev TdmaPerspVec (net : NetworkModel) : Type :=
  ((i : net.MTCG) → Fin (net.m i) → ℝ) × (net.MTCG → ℝ) ×
    ((i : net.MTCG) → Fin (net.m i) → ℝ) × (net.MTCG → ℝ)

/-- Canonical bijection between `TdmaPerspPlan net` and `TdmaPerspVec net`. -/
def tdmaPerspEquiv (net : NetworkModel) : TdmaPerspPlan net ≃ TdmaPerspVec net where
  toFun y := (y.pHat, y.qHat, y.tMTCD, y.tMTCG)
  invFun v := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma tdmaPerspEquiv_apply (net : NetworkModel) (y : TdmaPerspPlan net) :
    tdmaPerspEquiv net y = (y.pHat, y.qHat, y.tMTCD, y.tMTCG) := by rfl

@[simp] lemma tdmaPerspEquiv_symm_apply (net : NetworkModel) (v : TdmaPerspVec net) :
    (tdmaPerspEquiv net).symm v = ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩ := by rfl

/-- Perspective domain `{ v | 0 < tMTCD ∧ 0 < tMTCG ∧ P₀ * tMTCG ≤ gainCross * qHat }` on
which `tdmaPerspObj S` is convex when `net.eh.b ≤ net.eh.P₀`. -/
def tdmaPerspDomain (net : NetworkModel) (S : net.MTCD → Finset net.MTCG) :
    Set (TdmaPerspVec net) :=
  { v | (∀ i j, 0 < v.2.2.1 i j) ∧ (∀ i, 0 < v.2.2.2 i) ∧
    (∀ i j, ∀ n ∈ S ⟨i, j⟩, net.eh.P₀ * v.2.2.2 n ≤ net.gainCross n ⟨i, j⟩ * v.2.1 n) }

lemma tdmaPerspDomain_def (net : NetworkModel) (S : net.MTCD → Finset net.MTCG) :
    net.tdmaPerspDomain S =
      { v : TdmaPerspVec net | (∀ i j, 0 < v.2.2.1 i j) ∧ (∀ i, 0 < v.2.2.2 i) ∧
        (∀ i j, ∀ n ∈ S ⟨i, j⟩,
          net.eh.P₀ * v.2.2.2 n ≤ net.gainCross n ⟨i, j⟩ * v.2.1 n) } := by rfl

/-- Vector-space feasible set of the fixed-`S` perspective TDMA problem in `TdmaPerspVec net`.
-/
def tdmaPerspFeasibleSet (net : NetworkModel) (S : net.MTCD → Finset net.MTCG) :
    Set (TdmaPerspVec net) :=
  { v | net.IsTdmaPerspFeasible S ((tdmaPerspEquiv net).symm v) }

@[simp]
lemma mem_tdmaPerspFeasibleSet_iff (net : NetworkModel) (S : net.MTCD → Finset net.MTCG)
    (v : TdmaPerspVec net) :
    v ∈ net.tdmaPerspFeasibleSet S ↔ net.IsTdmaPerspFeasible S ((tdmaPerspEquiv net).symm v) :=
  Iff.rfl

theorem tdmaPerspFeasibleSet_subset_domain (net : NetworkModel)
    (S : net.MTCD → Finset net.MTCG) :
    net.tdmaPerspFeasibleSet S ⊆ net.tdmaPerspDomain S := fun _ hv ↦
  ⟨hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2, hv.2.2.2.1⟩

theorem convex_tdmaPerspDomain (net : NetworkModel) (S : net.MTCD → Finset net.MTCG) :
    Convex ℝ (net.tdmaPerspDomain S) := by
  intro v₁ ⟨ht₁1, ht₁2, hP₁⟩ v₂ ⟨ht₂1, ht₂2, hP₂⟩ a b ha hb hab
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j n hn ↦ ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; simp [hab, ht₂1 i j]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (ht₁1 i j)) (mul_nonneg hb (ht₂1 i j).le)
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; simp [hab, ht₂2 i]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (ht₁2 i)) (mul_nonneg hb (ht₂2 i).le)
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    nlinarith [hP₁ i j n hn, hP₂ i j n hn]

private lemma convexOn_tdmaPerspEHNeg_sum (net : NetworkModel) (hbP : net.eh.b ≤ net.eh.P₀)
    (S : net.MTCD → Finset net.MTCG) (i : net.MTCG) (j : Fin (net.m i)) :
    ConvexOn ℝ (net.tdmaPerspDomain S)
      (fun v ↦ -∑ n ∈ S ⟨i, j⟩,
        v.2.2.2 n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * v.2.1 n / v.2.2.2 n)) := by
  have hsum_neg : (fun v : TdmaPerspVec net ↦ -∑ n ∈ S ⟨i, j⟩,
        v.2.2.2 n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * v.2.1 n / v.2.2.2 n)) =
      fun v ↦ ∑ n ∈ S ⟨i, j⟩,
        -(v.2.2.2 n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * v.2.1 n / v.2.2.2 n)) := by
    ext v; rw [Finset.sum_neg_distrib]
  rw [hsum_neg]
  refine convexOn_finset_sum (net.convex_tdmaPerspDomain S) (S ⟨i, j⟩) _ fun n hn ↦ ?_
  let L : TdmaPerspVec net →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun v ↦ (v.2.1 n, v.2.2.2 n)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hEH := convexOn_tdmaPerspEHNeg net.eh hbP (g := net.gainCross n ⟨i, j⟩)
  exact (hEH.comp_linearMap L).subset (fun v hv ↦ ⟨hv.2.1 n, hv.2.2 i j n hn⟩)
    (net.convex_tdmaPerspDomain S)

/-- When `net.eh.b ≤ net.eh.P₀`, the fixed-`S` perspective objective `tdmaPerspObj S` is convex
on `tdmaPerspDomain S`. -/
theorem convexOn_tdmaPerspObj (net : NetworkModel) (hbP : net.eh.b ≤ net.eh.P₀)
    (S : net.MTCD → Finset net.MTCG) :
    ConvexOn ℝ (net.tdmaPerspDomain S)
      (fun v ↦ net.tdmaPerspObj S ((tdmaPerspEquiv net).symm v)) := by
  let Llin : TdmaPerspVec net →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦
        (∑ i : net.MTCG, ∑ j : Fin (net.m i), (v.1 i j / net.η + v.2.2.1 i j * net.PC)) +
        (∑ i : net.MTCG, (v.2.1 i / net.ξ + v.2.2.2 i * net.QC))
      map_add' := fun u v ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_div, add_mul,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 : ∀ i j, c * v.1 i j / net.η + c * v.2.2.1 i j * net.PC =
            c * (v.1 i j / net.η + v.2.2.1 i j * net.PC) := fun _ _ ↦ by ring
        have h2 : ∀ i, c * v.2.1 i / net.ξ + c * v.2.2.2 i * net.QC =
            c * (v.2.1 i / net.ξ + v.2.2.2 i * net.QC) := fun _ ↦ by ring
        simp_rw [h1, h2, ← Finset.mul_sum, ← mul_add] }
  have hobj_eq : (fun v : TdmaPerspVec net ↦ net.tdmaPerspObj S ((tdmaPerspEquiv net).symm v)) =
      (fun v ↦ Llin v) + fun v ↦ ∑ i : net.MTCG, ∑ j : Fin (net.m i), -∑ n ∈ S ⟨i, j⟩,
        v.2.2.2 n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * v.2.1 n / v.2.2.2 n) := by
    ext v; simp [tdmaPerspObj_def, sub_eq_add_neg, Finset.sum_neg_distrib, Llin]
  rw [hobj_eq]
  have hlin : ConvexOn ℝ (net.tdmaPerspDomain S) (fun v ↦ Llin v) :=
    Llin.convexOn (net.convex_tdmaPerspDomain S)
  refine hlin.add (convexOn_finset_sum (net.convex_tdmaPerspDomain S) Finset.univ _ fun i _ ↦ ?_)
  exact convexOn_finset_sum (net.convex_tdmaPerspDomain S) Finset.univ _ fun j _ ↦
    convexOn_tdmaPerspEHNeg_sum net hbP S i j

/-- When `net.eh.b ≤ net.eh.P₀`, the feasible set `tdmaPerspFeasibleSet S` of the fixed-`S`
perspective TDMA problem is convex. -/
theorem convex_tdmaPerspFeasibleSet (net : NetworkModel) (hbP : net.eh.b ≤ net.eh.P₀)
    (S : net.MTCD → Finset net.MTCG) :
    Convex ℝ (net.tdmaPerspFeasibleSet S) := by
  let S_mtcdRate : Set (TdmaPerspVec net) := ⋂ i : net.MTCG, ⋂ j : Fin (net.m i),
    { v | 0 ≤ v.1 i j ∧ 0 < v.2.2.1 i j ∧ net.D i j ≤ net.B * v.2.2.1 i j *
      Real.logb 2 (1 + net.gainMTCD i j * v.1 i j / (net.σSq * v.2.2.1 i j)) }
  let S_mtcgRate : Set (TdmaPerspVec net) := ⋂ i : net.MTCG,
    { v | 0 ≤ v.2.1 i ∧ 0 < v.2.2.2 i ∧ net.mtcgPayload i ≤ net.B * v.2.2.2 i *
      Real.logb 2 (1 + net.gainBS i.1 i.2 * v.2.1 i / (net.σSq * v.2.2.2 i)) }
  let S_ehCaus : Set (TdmaPerspVec net) := ⋂ i : net.MTCG, ⋂ j : Fin (net.m i),
    { v | v ∈ net.tdmaPerspDomain S ∧ v.1 i j / net.η + v.2.2.1 i j * net.PC ≤
      ∑ n ∈ S ⟨i, j⟩, v.2.2.2 n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * v.2.1 n / v.2.2.2 n) }
  let S_time : Set (TdmaPerspVec net) :=
    { v | (∑ i : net.MTCG, ∑ j : Fin (net.m i), v.2.2.1 i j) +
      (∑ i : net.MTCG, v.2.2.2 i) ≤ net.T }
  let S_pBox : Set (TdmaPerspVec net) := ⋂ i : net.MTCG, ⋂ j : Fin (net.m i),
    { v | 0 ≤ v.1 i j ∧ v.1 i j ≤ net.Pmax i j * v.2.2.1 i j }
  let S_qBox : Set (TdmaPerspVec net) := ⋂ i : net.MTCG,
    { v | 0 ≤ v.2.1 i ∧ v.2.1 i ≤ net.Qmax i * v.2.2.2 i }
  have hS_eq : net.tdmaPerspFeasibleSet S =
      net.tdmaPerspDomain S ∩ S_mtcdRate ∩ S_mtcgRate ∩ S_ehCaus ∩ S_time ∩ S_pBox ∩ S_qBox := by
    ext v
    simp only [mem_tdmaPerspFeasibleSet_iff, isTdmaPerspFeasible_iff, tdmaPerspEquiv_symm_apply,
      mem_inter_iff, mem_iInter, mem_ofPred_eq, S_mtcdRate, S_mtcgRate, S_ehCaus, S_time, S_pBox,
      S_qBox]
    refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦
        ⟨⟨⟨⟨⟨⟨⟨h8, h9, h4⟩, fun i j ↦ ⟨(h6 i j).1, h8 i j, h1 i j⟩⟩,
          fun i ↦ ⟨(h7 i).1, h9 i, h2 i⟩⟩, fun i j ↦ ⟨⟨h8, h9, h4⟩, h3 i j⟩⟩, h5⟩, h6⟩, h7⟩,
      fun ⟨⟨⟨⟨⟨⟨hdom, h1⟩, h2⟩, h3⟩, h5⟩, h6⟩, h7⟩ ↦
        ⟨fun i j ↦ (h1 i j).2.2, fun i ↦ (h2 i).2.2, fun i j ↦ (h3 i j).2,
          hdom.2.2, h5, h6, h7, hdom.1, hdom.2.1⟩⟩
  have hconv_dom := net.convex_tdmaPerspDomain S
  have hconv_mtcd : Convex ℝ S_mtcdRate := convex_iInter fun i ↦ convex_iInter fun j ↦ by
    let L : TdmaPerspVec net →ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun v ↦ (v.1 i j, v.2.2.1 i j)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hR := convexOn_tdmaPerspRate net.B_pos (net.gainMTCD_pos i j).le net.σSq_pos
    convert (hR.comp_linearMap L).convex_le (-net.D i j) using 1
    ext v; simp only [mem_ofPred_eq, mem_preimage, Function.comp_def, neg_le_neg_iff, L,
      LinearMap.coe_mk, AddHom.coe_mk]; tauto
  have hconv_mtcg : Convex ℝ S_mtcgRate := convex_iInter fun i ↦ by
    let L : TdmaPerspVec net →ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun v ↦ (v.2.1 i, v.2.2.2 i)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hR := convexOn_tdmaPerspRate net.B_pos (net.gainBS_pos i.1 i.2).le net.σSq_pos
    convert (hR.comp_linearMap L).convex_le (-net.mtcgPayload i) using 1
    ext v; simp only [mem_ofPred_eq, mem_preimage, Function.comp_def, neg_le_neg_iff, L,
      LinearMap.coe_mk, AddHom.coe_mk]; tauto
  have hconv_eh : Convex ℝ S_ehCaus := convex_iInter fun i ↦ convex_iInter fun j ↦ by
    let L₁ : TdmaPerspVec net →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v.1 i j / net.η + v.2.2.1 i j * net.PC
        map_add' := fun u v ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
        map_smul' := fun c v ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    convert ((L₁.convexOn hconv_dom).add (convexOn_tdmaPerspEHNeg_sum net hbP S i j)).convex_le
      0 using 1
    ext v; simp only [mem_ofPred_eq, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ← sub_eq_add_neg, sub_nonpos, L₁]
  have hconv_time : Convex ℝ S_time := by
    let Lt : TdmaPerspVec net →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ (∑ i : net.MTCG, ∑ j : Fin (net.m i), v.2.2.1 i j) +
          ∑ i : net.MTCG, v.2.2.2 i
        map_add' := fun u v ↦ by
          simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib]; ring
        map_smul' := fun c v ↦ by
          simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            ← Finset.mul_sum, mul_add] }
    convert (Lt.convexOn convex_univ).convex_le net.T using 1
    ext v; simp [S_time, Lt]
  have hconv_pBox : Convex ℝ S_pBox := convex_iInter fun i ↦ convex_iInter fun j ↦ by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv₁ hv₂ ⊢
    exact ⟨add_nonneg (mul_nonneg ha hv₁.1) (mul_nonneg hb hv₂.1), by nlinarith [hv₁.2, hv₂.2]⟩
  have hconv_qBox : Convex ℝ S_qBox := convex_iInter fun i ↦ by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv₁ hv₂ ⊢
    exact ⟨add_nonneg (mul_nonneg ha hv₁.1) (mul_nonneg hb hv₂.1), by nlinarith [hv₁.2, hv₂.2]⟩
  rw [hS_eq]
  exact (((((hconv_dom.inter hconv_mtcd).inter hconv_mtcg).inter hconv_eh).inter hconv_time).inter
    hconv_pBox).inter hconv_qBox

/-- When `net.eh.b ≤ net.eh.P₀`, the perspective objective is convex on
`tdmaPerspFeasibleSet S`. -/
theorem convexOn_tdmaPerspObj_feasibleSet (net : NetworkModel) (hbP : net.eh.b ≤ net.eh.P₀)
    (S : net.MTCD → Finset net.MTCG) :
    ConvexOn ℝ (net.tdmaPerspFeasibleSet S)
      (fun v ↦ net.tdmaPerspObj S ((tdmaPerspEquiv net).symm v)) :=
  (net.convexOn_tdmaPerspObj hbP S).subset (net.tdmaPerspFeasibleSet_subset_domain S)
    (net.convex_tdmaPerspFeasibleSet hbP S)

/-! ### 4. Algorithm 2 (IPCTA-TDMA) and Repaired Theorem 7 -/

/-- Iteration state `(S^{(v)}, (pHat^{(v)}, qHat^{(v)}, t^{(v)}))` of `IPCTA-TDMA`. -/
@[ext]
structure IpctaTdmaState (net : NetworkModel) where
  /-- Current active energy-harvesting MTCG sets `S_{ij}^{(v)}`. -/
  activeSet : net.MTCD → Finset net.MTCG
  /-- Current perspective power-and-time plan `(pHat^{(v)}, qHat^{(v)}, t^{(v)})`. -/
  plan : TdmaPerspPlan net

/-- Repaired TDMA plan extracted from an IPCTA-TDMA state via `perspToTdma`
(`p^* = pHat / tMTCD`, `q^* = qHat / tMTCG`). -/
noncomputable def IpctaTdmaState.outputPlan {net : NetworkModel}
    (st : IpctaTdmaState net) : TdmaPlan net :=
  perspToTdma st.plan

lemma IpctaTdmaState.outputPlan_def {net : NetworkModel} (st : IpctaTdmaState net) :
    st.outputPlan = perspToTdma st.plan := by rfl

/-- Perspective subproblem objective value `U_{Obj}^{(v)}` at state `st`. -/
noncomputable def IpctaTdmaState.perspObj {net : NetworkModel}
    (st : IpctaTdmaState net) : ℝ :=
  net.tdmaPerspObj st.activeSet st.plan

lemma IpctaTdmaState.perspObj_def {net : NetworkModel} (st : IpctaTdmaState net) :
    st.perspObj = net.tdmaPerspObj st.activeSet st.plan := by rfl

/-- Actual TDMA total energy `tdmaTotalEnergy st.outputPlan` at state `st`. -/
noncomputable def IpctaTdmaState.totalEnergy {net : NetworkModel}
    (st : IpctaTdmaState net) : ℝ :=
  net.tdmaTotalEnergy st.outputPlan

lemma IpctaTdmaState.totalEnergy_def {net : NetworkModel} (st : IpctaTdmaState net) :
    st.totalEnergy = net.tdmaTotalEnergy st.outputPlan := by rfl

/-- One iteration transition `prev ↦ next` of `IPCTA-TDMA`: update `next.activeSet` using the
closed sensitivity threshold `tdmaActiveEHSet prev.plan.qHat prev.plan.tMTCG`, and choose
`next.plan` minimizing `tdmaPerspObj next.activeSet` over `IsTdmaPerspFeasible next.activeSet`. -/
def IsIpctaTdmaStep (net : NetworkModel) (prev next : IpctaTdmaState net) : Prop :=
  next.activeSet = net.tdmaActiveEHSet prev.plan.qHat prev.plan.tMTCG ∧
  net.IsTdmaPerspFeasible next.activeSet next.plan ∧
  ∀ z, net.IsTdmaPerspFeasible next.activeSet z →
    net.tdmaPerspObj next.activeSet next.plan ≤ net.tdmaPerspObj next.activeSet z

lemma isIpctaTdmaStep_def (net : NetworkModel) (prev next : IpctaTdmaState net) :
    net.IsIpctaTdmaStep prev next =
      (next.activeSet = net.tdmaActiveEHSet prev.plan.qHat prev.plan.tMTCG ∧
        net.IsTdmaPerspFeasible next.activeSet next.plan ∧
        ∀ z, net.IsTdmaPerspFeasible next.activeSet z →
          net.tdmaPerspObj next.activeSet next.plan ≤ net.tdmaPerspObj next.activeSet z) := by rfl

@[simp]
lemma isIpctaTdmaStep_iff (net : NetworkModel) (prev next : IpctaTdmaState net) :
    net.IsIpctaTdmaStep prev next ↔
      next.activeSet = net.tdmaActiveEHSet prev.plan.qHat prev.plan.tMTCG ∧
      net.IsTdmaPerspFeasible next.activeSet next.plan ∧
      ∀ z, net.IsTdmaPerspFeasible next.activeSet z →
        net.tdmaPerspObj next.activeSet next.plan ≤ net.tdmaPerspObj next.activeSet z :=
  Iff.rfl

/-- Explicit box bounds on every feasible perspective plan `(pHat, qHat, tMTCD, tMTCG)`. -/
theorem IsTdmaPerspFeasible.bdd_vars {net : NetworkModel}
    {S : net.MTCD → Finset net.MTCG} {y : TdmaPerspPlan net}
    (hy : net.IsTdmaPerspFeasible S y) :
    (∀ i j, 0 < y.tMTCD i j ∧ y.tMTCD i j ≤ net.T) ∧
    (∀ i, 0 < y.tMTCG i ∧ y.tMTCG i ≤ net.T) ∧
    (∀ i j, 0 ≤ y.pHat i j ∧ y.pHat i j ≤ net.Pmax i j * net.T) ∧
    (∀ i, 0 ≤ y.qHat i ∧ y.qHat i ≤ net.Qmax i * net.T) := by
  have htMTCD_nonneg : ∀ i j, 0 ≤ y.tMTCD i j := fun i j ↦ (hy.2.2.2.2.2.2.2.1 i j).le
  have htMTCG_nonneg : ∀ i, 0 ≤ y.tMTCG i := fun i ↦ (hy.2.2.2.2.2.2.2.2 i).le
  have hsum_mtcd_nonneg : 0 ≤ ∑ i : net.MTCG, ∑ j : Fin (net.m i), y.tMTCD i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ htMTCD_nonneg i j
  have hsum_mtcg_nonneg : 0 ≤ ∑ i : net.MTCG, y.tMTCG i :=
    Finset.sum_nonneg fun i _ ↦ htMTCG_nonneg i
  have htime := hy.2.2.2.2.1
  have htMTCD_le : ∀ i j, y.tMTCD i j ≤ net.T := fun i j ↦ by
    have h1 := Finset.single_le_sum (fun j' _ ↦ htMTCD_nonneg i j') (Finset.mem_univ j)
    have h2 : ∑ j' : Fin (net.m i), y.tMTCD i j' ≤
        ∑ i' : net.MTCG, ∑ j' : Fin (net.m i'), y.tMTCD i' j' :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin (net.m i'), y.tMTCD i' j')
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ htMTCD_nonneg i' j') (Finset.mem_univ i)
    linarith
  have htMTCG_le : ∀ i, y.tMTCG i ≤ net.T := fun i ↦ by
    have h1 := Finset.single_le_sum (fun i' _ ↦ htMTCG_nonneg i') (Finset.mem_univ i)
    linarith
  refine ⟨fun i j ↦ ⟨hy.2.2.2.2.2.2.2.1 i j, htMTCD_le i j⟩,
    fun i ↦ ⟨hy.2.2.2.2.2.2.2.2 i, htMTCG_le i⟩,
    fun i j ↦ ⟨(hy.2.2.2.2.2.1 i j).1, (hy.2.2.2.2.2.1 i j).2.trans
      (mul_le_mul_of_nonneg_left (htMTCD_le i j) (net.Pmax_pos i j).le)⟩,
    fun i ↦ ⟨(hy.2.2.2.2.2.2.1 i).1, (hy.2.2.2.2.2.2.1 i).2.trans
      (mul_le_mul_of_nonneg_left (htMTCG_le i) (net.Qmax_pos i).le)⟩⟩

/-- Explicit lower bound `-(∑ i, m i) * M * T ≤ tdmaTotalEnergy x` on any feasible TDMA plan,
holding unconditionally without assuming energy conservation. -/
theorem tdmaTotalEnergy_lowerBound {net : NetworkModel} {x : TdmaPlan net}
    (hx : net.IsTdmaFeasible x) :
    -(∑ i : net.MTCG, (net.m i : ℝ)) * net.eh.M * net.T ≤ net.tdmaTotalEnergy x := by
  rw [tdmaTotalEnergy_def]
  have h1 : 0 ≤ ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.tdmaMtcdEnergy x i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      rw [tdmaMtcdEnergy_def]
      exact mul_nonneg (hx.2.2.2.2.2.2.1 i j)
        (add_nonneg (div_nonneg (hx.2.2.2.2.1 i j).1 net.η_pos.le) net.PC_nonneg)
  have h2 : 0 ≤ ∑ i : net.MTCG, x.tMTCG i * (x.q i / net.ξ + net.QC) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx.2.2.2.2.2.2.2 i)
      (add_nonneg (div_nonneg (hx.2.2.2.2.2.1 i).1 net.ξ_pos.le) net.QC_nonneg)
  have htMTCD_nonneg : 0 ≤ ∑ i : net.MTCG, ∑ j : Fin (net.m i), x.tMTCD i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hx.2.2.2.2.2.2.1 i j
  have htMTCG_sum_le : ∑ i : net.MTCG, x.tMTCG i ≤ net.T := by linarith [hx.2.2.2.1]
  have hEH_row : ∀ i : net.MTCG, ∀ j : Fin (net.m i),
      ∑ n : net.MTCG, x.tMTCG n * net.eh.output (net.gainCross n ⟨i, j⟩ * x.q n) ≤
        net.eh.M * net.T := by
    intro i j
    calc ∑ n : net.MTCG, x.tMTCG n * net.eh.output (net.gainCross n ⟨i, j⟩ * x.q n)
        ≤ ∑ n : net.MTCG, x.tMTCG n * net.eh.M := Finset.sum_le_sum fun n _ ↦
          mul_le_mul_of_nonneg_left (net.eh.output_lt_M _).le (hx.2.2.2.2.2.2.2 n)
      _ = (∑ n : net.MTCG, x.tMTCG n) * net.eh.M := (Finset.sum_mul _ _ _).symm
      _ ≤ net.T * net.eh.M := mul_le_mul_of_nonneg_right htMTCG_sum_le net.eh.M_pos.le
      _ = net.eh.M * net.T := mul_comm _ _
  have hEH_tot : ∑ i : net.MTCG, ∑ j : Fin (net.m i),
        ∑ n : net.MTCG, x.tMTCG n * net.eh.output (net.gainCross n ⟨i, j⟩ * x.q n) ≤
      (∑ i : net.MTCG, (net.m i : ℝ)) * net.eh.M * net.T := by
    calc ∑ i : net.MTCG, ∑ j : Fin (net.m i),
          ∑ n : net.MTCG, x.tMTCG n * net.eh.output (net.gainCross n ⟨i, j⟩ * x.q n)
        ≤ ∑ i : net.MTCG, ∑ _j : Fin (net.m i), (net.eh.M * net.T) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hEH_row i j
      _ = ∑ i : net.MTCG, (net.m i : ℝ) * (net.eh.M * net.T) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (∑ i : net.MTCG, (net.m i : ℝ)) * net.eh.M * net.T := by
          rw [← Finset.sum_mul, mul_assoc]
  linarith

/-- One step of `IPCTA-TDMA` gives `next.perspObj ≤ prev.totalEnergy ≤ prev.perspObj`. -/
theorem isIpctaTdmaStep_perspObj_le {net : NetworkModel} {prev next : IpctaTdmaState net}
    (hprev : net.IsTdmaPerspFeasible prev.activeSet prev.plan)
    (hstep : net.IsIpctaTdmaStep prev next) :
    next.perspObj ≤ prev.totalEnergy ∧ prev.totalEnergy ≤ prev.perspObj := by
  have hmin := hstep.2.2 prev.plan (hstep.1 ▸ hprev.to_tdmaActiveEHSet.1)
  have heq : prev.totalEnergy =
      net.tdmaPerspObj (net.tdmaActiveEHSet prev.plan.qHat prev.plan.tMTCG) prev.plan :=
    tdmaTotalEnergy_perspToTdma_eq prev.plan (fun i j ↦ (hprev.2.2.2.2.2.2.2.1 i j).ne')
      hprev.2.2.2.2.2.2.2.2
  refine ⟨?_, tdmaTotalEnergy_perspToTdma_le hprev⟩
  rw [IpctaTdmaState.perspObj_def, heq, ← hstep.1]
  exact hmin

/-- One step of `IPCTA-TDMA` gives `next.totalEnergy ≤ next.perspObj` and
`next.totalEnergy ≤ prev.totalEnergy`. -/
theorem isIpctaTdmaStep_totalEnergy_le {net : NetworkModel} {prev next : IpctaTdmaState net}
    (hprev : net.IsTdmaPerspFeasible prev.activeSet prev.plan)
    (hstep : net.IsIpctaTdmaStep prev next) :
    next.totalEnergy ≤ next.perspObj ∧ next.totalEnergy ≤ prev.totalEnergy :=
  ⟨tdmaTotalEnergy_perspToTdma_le hstep.2.1,
    (tdmaTotalEnergy_perspToTdma_le hstep.2.1).trans (isIpctaTdmaStep_perspObj_le hprev hstep).1⟩

/-- Every state in an `IPCTA-TDMA` run remains feasible for its fixed-set perspective problem. -/
theorem ipctaTdma_feasible {net : NetworkModel} {st : ℕ → IpctaTdmaState net}
    (h0 : net.IsTdmaPerspFeasible (st 0).activeSet (st 0).plan)
    (hstep : ∀ v, net.IsIpctaTdmaStep (st v) (st (v + 1))) :
    ∀ v, net.IsTdmaPerspFeasible (st v).activeSet (st v).plan
  | 0 => h0
  | k + 1 => (hstep k).2.1

/-- Along any feasible `IPCTA-TDMA` trajectory, both `totalEnergy` and `perspObj` are
antitone. -/
theorem ipctaTdma_antitone {net : NetworkModel} {st : ℕ → IpctaTdmaState net}
    (h0 : net.IsTdmaPerspFeasible (st 0).activeSet (st 0).plan)
    (hstep : ∀ v, net.IsIpctaTdmaStep (st v) (st (v + 1))) :
    Antitone (fun v ↦ (st v).totalEnergy) ∧ Antitone (fun v ↦ (st v).perspObj) := by
  have hfeas := ipctaTdma_feasible h0 hstep
  refine ⟨antitone_nat_of_succ_le fun v ↦ (isIpctaTdmaStep_totalEnergy_le (hfeas v) (hstep v)).2,
    antitone_nat_of_succ_le fun v ↦ ?_⟩
  have h := isIpctaTdmaStep_perspObj_le (hfeas v) (hstep v)
  exact h.1.trans h.2

/-- Along any feasible `IPCTA-TDMA` trajectory, both `totalEnergy` and `perspObj` are bounded
below by `-(∑ i, m i) * M * T`. -/
theorem ipctaTdma_bddBelow {net : NetworkModel} {st : ℕ → IpctaTdmaState net}
    (h0 : net.IsTdmaPerspFeasible (st 0).activeSet (st 0).plan)
    (hstep : ∀ v, net.IsIpctaTdmaStep (st v) (st (v + 1))) :
    BddBelow (range fun v ↦ (st v).totalEnergy) ∧ BddBelow (range fun v ↦ (st v).perspObj) := by
  have hfeas := ipctaTdma_feasible h0 hstep
  refine ⟨⟨-(∑ i : net.MTCG, (net.m i : ℝ)) * net.eh.M * net.T, ?_⟩,
    ⟨-(∑ i : net.MTCG, (net.m i : ℝ)) * net.eh.M * net.T, ?_⟩⟩
  · rintro _ ⟨v, rfl⟩; exact tdmaTotalEnergy_lowerBound (hfeas v).toTdmaFeasible
  · rintro _ ⟨v, rfl⟩
    exact (tdmaTotalEnergy_lowerBound (hfeas v).toTdmaFeasible).trans
      (tdmaTotalEnergy_perspToTdma_le (hfeas v))

/-- Along any feasible `IPCTA-TDMA` trajectory, both `totalEnergy` and `perspObj` converge to
a common limit `U_lim`. -/
theorem ipctaTdma_converges {net : NetworkModel} {st : ℕ → IpctaTdmaState net}
    (h0 : net.IsTdmaPerspFeasible (st 0).activeSet (st 0).plan)
    (hstep : ∀ v, net.IsIpctaTdmaStep (st v) (st (v + 1))) :
    ∃ U_lim : ℝ,
      Tendsto (fun v ↦ (st v).totalEnergy) atTop (𝓝 U_lim) ∧
      Tendsto (fun v ↦ (st v).perspObj) atTop (𝓝 U_lim) := by
  have hfeas := ipctaTdma_feasible h0 hstep
  have hanti := ipctaTdma_antitone h0 hstep
  have hbdd := ipctaTdma_bddBelow h0 hstep
  let L₁ : ℝ := ⨅ v, (st v).totalEnergy
  let L₂ : ℝ := ⨅ v, (st v).perspObj
  have ht₁ := tendsto_atTop_ciInf hanti.1 hbdd.1
  have ht₂ := tendsto_atTop_ciInf hanti.2 hbdd.2
  have ht₂_shift := ht₂.comp (tendsto_add_atTop_nat 1)
  have hle₁₂ : L₁ ≤ L₂ := le_of_tendsto_of_tendsto ht₁ ht₂
    (Eventually.of_forall fun v ↦ tdmaTotalEnergy_perspToTdma_le (hfeas v))
  have hle₂₁ : L₂ ≤ L₁ := le_of_tendsto_of_tendsto ht₂_shift ht₁
    (Eventually.of_forall fun v ↦ (isIpctaTdmaStep_perspObj_le (hfeas v) (hstep v)).1)
  exact ⟨L₁, ht₁, (le_antisymm hle₁₂ hle₂₁) ▸ ht₂⟩

/-- Because the active-set family `net.MTCD → Finset net.MTCG` is finite, the objective values
along any feasible `IPCTA-TDMA` run stabilize in finitely many iterations. -/
theorem ipctaTdma_eventually_constant {net : NetworkModel} {st : ℕ → IpctaTdmaState net}
    (h0 : net.IsTdmaPerspFeasible (st 0).activeSet (st 0).plan)
    (hstep : ∀ v, net.IsIpctaTdmaStep (st v) (st (v + 1))) :
    ∃ U_lim : ℝ, ∃ v₀ : ℕ, ∀ v ≥ v₀,
      (st v).totalEnergy = U_lim ∧ (st v).perspObj = U_lim := by
  classical
  have hfeas := ipctaTdma_feasible h0 hstep
  have hanti := ipctaTdma_antitone h0 hstep
  let f : ℕ → (net.MTCD → Finset net.MTCG) := fun v ↦ (st (v + 1)).activeSet
  obtain ⟨SStar, hS_inf_inst⟩ := Finite.exists_infinite_fiber f
  have hS_inf : (f ⁻¹' {SStar}).Infinite := Set.infinite_coe_iff.mp hS_inf_inst
  obtain ⟨v₁, hv₁⟩ := hS_inf.nonempty
  have h_same : ∀ u w, f u = SStar → f w = SStar →
      (st (u + 1)).perspObj ≤ (st (w + 1)).perspObj := fun u w hu hw ↦ by
    have heq : (st (u + 1)).activeSet = (st (w + 1)).activeSet := hu.trans hw.symm
    have hfw : net.IsTdmaPerspFeasible (st (u + 1)).activeSet (st (w + 1)).plan := by
      rw [heq]; exact (hstep w).2.1
    have hmin := (hstep u).2.2 (st (w + 1)).plan hfw
    rwa [IpctaTdmaState.perspObj_def, IpctaTdmaState.perspObj_def, ← heq]
  refine ⟨(st (v₁ + 1)).perspObj, v₁ + 1, fun v hv ↦ ?_⟩
  have hpersp_eq : ∀ w ≥ v₁ + 1, (st w).perspObj = (st (v₁ + 1)).perspObj := fun w hw ↦ by
    obtain ⟨v₃, hv₃, hwlt⟩ := hS_inf.exists_gt w
    have hobj₃ : (st (v₃ + 1)).perspObj = (st (v₁ + 1)).perspObj :=
      le_antisymm (h_same v₃ v₁ hv₃ hv₁) (h_same v₁ v₃ hv₁ hv₃)
    exact le_antisymm (hanti.2 hw) (hobj₃ ▸ hanti.2 (Nat.le_succ_of_le hwlt.le))
  have hp1 := hpersp_eq v hv
  have hp2 := hpersp_eq (v + 1) (Nat.le_succ_of_le hv)
  have hstep_v := isIpctaTdmaStep_perspObj_le (hfeas v) (hstep v)
  exact ⟨by linarith, hp1⟩

/-- When some MTCG slot achieves exact sensitivity threshold `P₀ * tMTCG n₀ = gainCross * qHat n₀`,
`tdmaStrictEHSet` omits positive harvested energy so its perspective objective strictly exceeds
`tdmaTotalEnergy (perspToTdma y)`. -/
theorem tdmaTotalEnergy_lt_tdmaPerspObj_strict_of_eq_P0 {net : NetworkModel}
    (y : TdmaPerspPlan net) (ht₁ : ∀ i j, y.tMTCD i j ≠ 0) (ht₂ : ∀ n, 0 < y.tMTCG n)
    (i₀ : net.MTCG) (j₀ : Fin (net.m i₀)) (n₀ : net.MTCG)
    (heq : net.gainCross n₀ ⟨i₀, j₀⟩ * y.qHat n₀ = net.eh.P₀ * y.tMTCG n₀) :
    net.tdmaTotalEnergy (perspToTdma y) <
      net.tdmaPerspObj (net.tdmaStrictEHSet y.qHat y.tMTCG) y := by
  rw [net.tdmaTotalEnergy_perspToTdma_eq y ht₁ ht₂, tdmaPerspObj_def, tdmaPerspObj_def]
  refine sub_lt_sub_left ?_ _
  have hnonneg : ∀ i j, ∀ n ∈ net.tdmaActiveEHSet y.qHat y.tMTCG ⟨i, j⟩,
      0 ≤ y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n) :=
    fun i j n hn ↦ mul_nonneg (ht₂ n).le (net.eh.smooth_nonneg_of_nonneg
      (net.eh.P₀_pos.le.trans
        ((le_div_iff₀ (ht₂ n)).mpr ((net.mem_tdmaActiveEHSet_iff y.qHat y.tMTCG _ n).mp hn))))
  have hsum_le : ∀ i j,
      ∑ n ∈ net.tdmaStrictEHSet y.qHat y.tMTCG ⟨i, j⟩,
        y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n) ≤
      ∑ n ∈ net.tdmaActiveEHSet y.qHat y.tMTCG ⟨i, j⟩,
        y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n) := fun i j ↦
    Finset.sum_le_sum_of_subset_of_nonneg
      (net.tdmaStrictEHSet_subset_tdmaActiveEHSet y.qHat y.tMTCG _)
      fun n hn _ ↦ hnonneg i j n hn
  have hrf_eq : net.gainCross n₀ ⟨i₀, j₀⟩ * y.qHat n₀ / y.tMTCG n₀ = net.eh.P₀ := by
    rw [heq, mul_div_cancel_right₀ _ (ht₂ n₀).ne']
  exact Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hsum_le i j)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_lt_sum (fun j _ ↦ hsum_le i₀ j)
      ⟨j₀, Finset.mem_univ j₀, Finset.sum_lt_sum_of_subset
        (net.tdmaStrictEHSet_subset_tdmaActiveEHSet y.qHat y.tMTCG _)
        ((net.mem_tdmaActiveEHSet_iff y.qHat y.tMTCG _ n₀).mpr heq.symm.le)
        (by rw [net.mem_tdmaStrictEHSet_iff, heq]; exact lt_irrefl _)
        (mul_pos (ht₂ n₀) (net.eh.smooth_pos_of_pos (hrf_eq ▸ net.eh.P₀_pos)))
        fun n hn _ ↦ hnonneg i₀ j₀ n hn⟩⟩

end NetworkModel

end Papers.arxiv_1711_10776
