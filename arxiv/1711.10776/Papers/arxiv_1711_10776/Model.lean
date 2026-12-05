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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Fin.Tuple.Basic
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# System and Non-Linear Energy Harvesting Model for M2M NOMA and TDMA Networks

Core definitions for the uplink machine-to-machine (M2M) cellular network with non-linear energy
harvesting (EH) under NOMA and TDMA access strategies:

1. **Non-linear EH model**: `EHParams`, `ehSmooth`, and `ehOutput`, together with positivity,
   monotonicity, second-derivative analysis, and exact convexity on `[0, b]` vs. concavity on
   `[b, ∞)`.
2. **M2M network parameters**: `NetworkModel` indexing `K` MTCG clusters (`Fin K`), `c k` MTCGs
   per cluster (`MTCG`), `m i` MTCDs per MTCG (`MTCD`), complex channel realizations `hMTCD`,
   `hBS`, `hCross`, noise variance `σSq`, bandwidth `B`, PA efficiencies `η` and `ξ`, circuit
   powers `PC` and `QC`, payloads `D`, power budgets `Pmax` and `Qmax`, and deadline `T`.
3. **NOMA strategy model**: NOMA achievable throughputs `nomaMtcdRate`, `nomaMtcgRate`, harvested
   energy `nomaHarvestedEnergy`, consumed energy `nomaMtcdEnergy`, phase energy `nomaPhaseEnergy`,
   total energy `nomaTotalEnergy`, feasibility `IsNomaFeasible`, optimality `IsNomaOptimal`,
   energy conservation `HasNomaEnergyConservation`, and fixed-set reformulation `nomaFixedObj` /
   `IsNomaFixedFeasible`.
4. **TDMA strategy model**: TDMA achievable throughputs `tdmaMtcdRate`, `tdmaMtcgRate`, harvested
   energy `tdmaHarvestedEnergy`, consumed energy `tdmaMtcdEnergy`, total energy `tdmaTotalEnergy`,
   feasibility `IsTdmaFeasible`, optimality `IsTdmaOptimal`, and perspective-transformed problem
   `tdmaPerspObj` / `IsTdmaPerspFeasible`.
5. **Nonlinear programming bridge**: `nomaToNonlinearProgram` and `tdmaToNonlinearProgram`
   linking the paper's NOMA and TDMA formulations to `Optimization.NonlinearProgram`.

## Main declarations

- `Papers.arxiv_1711_10776.EHParams`
- `Papers.arxiv_1711_10776.EHParams.smooth`
- `Papers.arxiv_1711_10776.EHParams.output`
- `Papers.arxiv_1711_10776.EHParams.convexOn_neg_smooth_Ici_b`
- `Papers.arxiv_1711_10776.EHParams.strictConvexOn_smooth_Iic_b`
- `Papers.arxiv_1711_10776.NetworkModel`
- `Papers.arxiv_1711_10776.NetworkModel.NomaPlan`
- `Papers.arxiv_1711_10776.NetworkModel.IsNomaFeasible`
- `Papers.arxiv_1711_10776.NetworkModel.IsNomaOptimal`
- `Papers.arxiv_1711_10776.NetworkModel.HasNomaEnergyConservation`
- `Papers.arxiv_1711_10776.NetworkModel.IsNomaFixedFeasible`
- `Papers.arxiv_1711_10776.NetworkModel.TdmaPlan`
- `Papers.arxiv_1711_10776.NetworkModel.IsTdmaFeasible`
- `Papers.arxiv_1711_10776.NetworkModel.IsTdmaOptimal`
- `Papers.arxiv_1711_10776.NetworkModel.TdmaPerspPlan`
- `Papers.arxiv_1711_10776.NetworkModel.IsTdmaPerspFeasible`
- `Papers.arxiv_1711_10776.NetworkModel.nomaToNonlinearProgram`
- `Papers.arxiv_1711_10776.NetworkModel.tdmaToNonlinearProgram`

## Source correspondence

- `EE_M2M_NOMA_EH_yzh.tex` (`arXiv:1711.10776v1`): Section II (Eqs. (1)–(18)),
  Section III (problems (19), (27)), and Section IV (problems (29), (34)).

## Formalization Notes

- In Eq. (4), `t_{N+i}` is a subscript typo for cluster time `t_{N+k}` (`i ∈ \mathcal I_k`).
- In constraint (27b), `t_{N+1}` is a subscript typo for `t_{N+k}`.
- In constraints (29e) and (34f), `\sum_{i=1}^{N+1} t_i ≤ T` is a summation-limit typo for
  `\sum_{i=1}^{M+N} t_i ≤ T` (matching Eq. (12)).
-/

@[expose] public section

open Filter Set Real
open scoped BigOperators

namespace Papers.arxiv_1711_10776

/-! ### 1. Non-Linear Energy Harvesting Function -/

/-- Parameters `(M, a, b, P₀)` of the non-linear radio-frequency energy harvesting circuit model. -/
@[ext]
structure EHParams where
  /-- Saturation harvested power `M > 0`. -/
  M : ℝ
  /-- Circuit steepness parameter `a > 0`. -/
  a : ℝ
  /-- Inflection parameter `b > 0` (`2b` in the logistic shift). -/
  b : ℝ
  /-- Receiver sensitivity threshold `P₀ > 0`. -/
  P₀ : ℝ
  M_pos : 0 < M
  a_pos : 0 < a
  b_pos : 0 < b
  P₀_pos : 0 < P₀

namespace EHParams

/-- Smooth logistic radio-frequency energy harvesting power curve `ū(x)`. -/
noncomputable def smooth (eh : EHParams) (x : ℝ) : ℝ :=
  eh.M * (1 + Real.exp (eh.a * eh.b)) /
      (Real.exp (eh.a * eh.b) + Real.exp (-eh.a * (x - 2 * eh.b))) -
    eh.M / Real.exp (eh.a * eh.b)

lemma smooth_def (eh : EHParams) (x : ℝ) :
    eh.smooth x =
      eh.M * (1 + Real.exp (eh.a * eh.b)) /
          (Real.exp (eh.a * eh.b) + Real.exp (-eh.a * (x - 2 * eh.b))) -
        eh.M / Real.exp (eh.a * eh.b) := rfl

/-- Equivalent normalized form `M * (1 + e^{ab}) * e^{-ab} * (1 + e^{-a(x-b)})⁻¹ - M e^{-ab}`. -/
theorem smooth_eq_scaled (eh : EHParams) (x : ℝ) :
    eh.smooth x =
      eh.M * Real.exp (-eh.a * eh.b) *
        ((1 + Real.exp (eh.a * eh.b)) / (1 + Real.exp (-eh.a * (x - eh.b))) - 1) := by
  have hexp : Real.exp (eh.a * eh.b) ≠ 0 := Real.exp_ne_zero _
  have hden : Real.exp (eh.a * eh.b) + Real.exp (-eh.a * (x - 2 * eh.b)) =
      Real.exp (eh.a * eh.b) * (1 + Real.exp (-eh.a * (x - eh.b))) := by
    rw [mul_add, mul_one, ← Real.exp_add]
    congr 2; ring
  have h1 : Real.exp (-eh.a * eh.b) = (Real.exp (eh.a * eh.b))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [smooth_def, hden, h1]
  have hpos : 0 < 1 + Real.exp (-eh.a * (x - eh.b)) := by positivity
  field_simp [hexp, hpos.ne']

@[simp]
theorem smooth_zero (eh : EHParams) : eh.smooth 0 = 0 := by
  rw [smooth_eq_scaled]
  have h : -eh.a * (0 - eh.b) = eh.a * eh.b := by ring
  rw [h, div_self (by positivity), sub_self, mul_zero]

/-- Derivative of `eh.smooth` at `x`: strictly positive everywhere. -/
theorem hasDerivAt_smooth (eh : EHParams) (x : ℝ) :
    HasDerivAt eh.smooth
      (eh.M * eh.a * (1 + Real.exp (eh.a * eh.b)) * Real.exp (-eh.a * (x - eh.b)) /
        (Real.exp (eh.a * eh.b) * (1 + Real.exp (-eh.a * (x - eh.b))) ^ 2)) x := by
  have hfn : eh.smooth = fun y ↦
      eh.M * Real.exp (-eh.a * eh.b) *
        ((1 + Real.exp (eh.a * eh.b)) * (1 + Real.exp (-eh.a * (y - eh.b)))⁻¹ - 1) := by
    ext y; rw [eh.smooth_eq_scaled, div_eq_mul_inv]
  rw [hfn]
  have hexp : HasDerivAt (fun y ↦ 1 + Real.exp (-eh.a * (y - eh.b)))
      (-eh.a * Real.exp (-eh.a * (x - eh.b))) x := by
    have hlin : HasDerivAt (fun y ↦ -eh.a * (y - eh.b)) (-eh.a) x := by
      simpa using ((hasDerivAt_id x).sub_const eh.b).const_mul (-eh.a)
    simpa [mul_comm] using (hlin.exp).const_add 1
  have hden : 1 + Real.exp (-eh.a * (x - eh.b)) ≠ 0 := by positivity
  have hinv := hexp.inv hden
  have htotal := (((hinv.const_mul (1 + Real.exp (eh.a * eh.b))).sub_const 1).const_mul
    (eh.M * Real.exp (-eh.a * eh.b)))
  convert htotal using 1
  have hexp_ab : Real.exp (-eh.a * eh.b) = (Real.exp (eh.a * eh.b))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hexp_ab]
  field_simp [Real.exp_ne_zero (eh.a * eh.b), hden]

/-- Second derivative of `eh.smooth`: strictly positive for `x < b`, zero at `x = b`,
and strictly negative for `x > b` (showing the inflection point at `x = b`). -/
theorem hasDerivAt_deriv_smooth (eh : EHParams) (x : ℝ) :
    HasDerivAt (deriv eh.smooth)
      (eh.M * eh.a ^ 2 * (1 + Real.exp (eh.a * eh.b)) * Real.exp (-eh.a * (x - eh.b)) *
          (Real.exp (-eh.a * (x - eh.b)) - 1) /
        (Real.exp (eh.a * eh.b) * (1 + Real.exp (-eh.a * (x - eh.b))) ^ 3)) x := by
  have hderiv : deriv eh.smooth = fun y ↦
      eh.M * eh.a * (1 + Real.exp (eh.a * eh.b)) / Real.exp (eh.a * eh.b) *
        (Real.exp (-eh.a * (y - eh.b)) / (1 + Real.exp (-eh.a * (y - eh.b))) ^ 2) := by
    ext y
    rw [(eh.hasDerivAt_smooth y).deriv]
    have h1 : 0 < Real.exp (eh.a * eh.b) := Real.exp_pos _
    have h2 : 0 < (1 + Real.exp (-eh.a * (y - eh.b))) ^ 2 := by positivity
    field_simp [h1.ne', h2.ne']
  rw [hderiv]
  have hnum : HasDerivAt (fun y ↦ Real.exp (-eh.a * (y - eh.b)))
      (-eh.a * Real.exp (-eh.a * (x - eh.b))) x := by
    have hlin : HasDerivAt (fun y ↦ -eh.a * (y - eh.b)) (-eh.a) x := by
      simpa using ((hasDerivAt_id x).sub_const eh.b).const_mul (-eh.a)
    simpa [mul_comm] using hlin.exp
  have hden : HasDerivAt (fun y ↦ (1 + Real.exp (-eh.a * (y - eh.b))) ^ 2)
      (2 * (1 + Real.exp (-eh.a * (x - eh.b))) ^ 1 *
        (-eh.a * Real.exp (-eh.a * (x - eh.b)))) x :=
    (hnum.const_add 1).pow 2
  have hne : (1 + Real.exp (-eh.a * (x - eh.b))) ^ 2 ≠ 0 := by positivity
  have hq := (hnum.div hden hne).const_mul
    (eh.M * eh.a * (1 + Real.exp (eh.a * eh.b)) / Real.exp (eh.a * eh.b))
  convert hq using 1
  have h1 : 0 < Real.exp (eh.a * eh.b) := Real.exp_pos _
  have h2 : 0 < 1 + Real.exp (-eh.a * (x - eh.b)) := by positivity
  field_simp [h1.ne', h2.ne']
  ring

theorem strictMono_smooth (eh : EHParams) : StrictMono eh.smooth := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(eh.hasDerivAt_smooth x).deriv]
  have hM := eh.M_pos
  have ha := eh.a_pos
  positivity

theorem smooth_pos_of_pos (eh : EHParams) {x : ℝ} (hx : 0 < x) : 0 < eh.smooth x := by
  simpa using eh.strictMono_smooth hx

theorem smooth_nonneg_of_nonneg (eh : EHParams) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ eh.smooth x := by
  simpa using eh.strictMono_smooth.monotone hx

theorem smooth_lt_M (eh : EHParams) (x : ℝ) : eh.smooth x < eh.M := by
  rw [eh.smooth_eq_scaled]
  have h1 : 0 < 1 + Real.exp (-eh.a * (x - eh.b)) := by positivity
  have h2 : 1 < 1 + Real.exp (-eh.a * (x - eh.b)) := lt_add_of_pos_right 1 (Real.exp_pos _)
  have hdiv : (1 + Real.exp (eh.a * eh.b)) / (1 + Real.exp (-eh.a * (x - eh.b))) - 1 <
      Real.exp (eh.a * eh.b) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h1]
    nlinarith [Real.exp_pos (eh.a * eh.b)]
  have hmul : eh.M * Real.exp (-eh.a * eh.b) *
      ((1 + Real.exp (eh.a * eh.b)) / (1 + Real.exp (-eh.a * (x - eh.b))) - 1) <
      eh.M * Real.exp (-eh.a * eh.b) * Real.exp (eh.a * eh.b) :=
    mul_lt_mul_of_pos_left hdiv (mul_pos eh.M_pos (Real.exp_pos _))
  refine hmul.trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  simp

/-- `-eh.smooth` is convex on `[b, ∞)` (where `eh.smooth` is concave). -/
theorem convexOn_neg_smooth_Ici_b (eh : EHParams) :
    ConvexOn ℝ (Ici eh.b) (fun x ↦ -eh.smooth x) := by
  have hdiff : ∀ x, DifferentiableAt ℝ eh.smooth x :=
    fun x ↦ (eh.hasDerivAt_smooth x).differentiableAt
  have hdiff2 : ∀ x, DifferentiableAt ℝ (deriv eh.smooth) x :=
    fun x ↦ (eh.hasDerivAt_deriv_smooth x).differentiableAt
  have hneg : ConcaveOn ℝ (Ici eh.b) eh.smooth := by
    refine concaveOn_of_deriv2_nonpos' (convex_Ici eh.b)
      (fun x _ ↦ (hdiff x).differentiableWithinAt)
      (fun x _ ↦ (hdiff2 x).differentiableWithinAt) fun x hx ↦ ?_
    change deriv (deriv eh.smooth) x ≤ 0
    rw [(eh.hasDerivAt_deriv_smooth x).deriv]
    have hle : Real.exp (-eh.a * (x - eh.b)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [eh.a_pos, show eh.b ≤ x from hx]
    have hM := eh.M_pos
    have ha := eh.a_pos
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)
  exact neg_convexOn_iff.mpr hneg

/-- `eh.smooth` is strictly convex on `(-∞, b]`, so `-eh.smooth` fails convexity there. -/
theorem strictConvexOn_smooth_Iic_b (eh : EHParams) :
    StrictConvexOn ℝ (Iic eh.b) eh.smooth := by
  have hcont : ContinuousOn eh.smooth (Iic eh.b) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (eh.hasDerivAt_smooth x).continuousAt).continuousOn
  refine strictConvexOn_of_deriv2_pos (convex_Iic eh.b) hcont fun x hx ↦ ?_
  rw [interior_Iic] at hx
  change 0 < deriv (deriv eh.smooth) x
  rw [(eh.hasDerivAt_deriv_smooth x).deriv]
  have hgt : 1 < Real.exp (-eh.a * (x - eh.b)) := by
    rw [Real.one_lt_exp_iff]
    nlinarith [eh.a_pos, show x < eh.b from hx]
  have hM := eh.M_pos
  have ha := eh.a_pos
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr hgt)) (by positivity)

/-- Piece-wise non-linear energy harvesting power `u(x)` with sensitivity threshold `P₀`. -/
noncomputable def output (eh : EHParams) (x : ℝ) : ℝ :=
  if eh.P₀ ≤ x then eh.smooth x else 0

lemma output_def (eh : EHParams) (x : ℝ) :
    eh.output x = if eh.P₀ ≤ x then eh.smooth x else 0 := rfl

@[simp]
theorem output_of_le (eh : EHParams) {x : ℝ} (hx : eh.P₀ ≤ x) :
    eh.output x = eh.smooth x := by
  rw [output_def]; split_ifs; rfl

@[simp]
theorem output_of_lt (eh : EHParams) {x : ℝ} (hx : x < eh.P₀) :
    eh.output x = 0 := by
  rw [output_def]; split_ifs with h
  · exact False.elim (not_le_of_gt hx h)
  · rfl

theorem output_nonneg (eh : EHParams) (x : ℝ) : 0 ≤ eh.output x := by
  by_cases hx : eh.P₀ ≤ x
  · rw [eh.output_of_le hx]
    exact eh.smooth_nonneg_of_nonneg (eh.P₀_pos.le.trans hx)
  · rw [eh.output_of_lt (lt_of_not_ge hx)]

theorem output_lt_M (eh : EHParams) (x : ℝ) : eh.output x < eh.M := by
  by_cases hx : eh.P₀ ≤ x
  · rw [eh.output_of_le hx]; exact eh.smooth_lt_M x
  · rw [eh.output_of_lt (lt_of_not_ge hx)]; exact eh.M_pos

theorem output_pos_iff (eh : EHParams) (x : ℝ) : 0 < eh.output x ↔ eh.P₀ ≤ x := by
  constructor
  · intro h
    by_contra hlt
    rw [eh.output_of_lt (lt_of_not_ge hlt)] at h
    exact lt_irrefl 0 h
  · intro hx
    rw [eh.output_of_le hx]
    exact eh.smooth_pos_of_pos (eh.P₀_pos.trans_le hx)

theorem monotone_output (eh : EHParams) : Monotone eh.output := by
  intro x y hxy
  by_cases hx : eh.P₀ ≤ x
  · rw [eh.output_of_le hx, eh.output_of_le (hx.trans hxy)]
    exact eh.strictMono_smooth.monotone hxy
  · rw [eh.output_of_lt (lt_of_not_ge hx)]
    exact eh.output_nonneg y

end EHParams

/-! ### 2. Network Model and Shared Parameters -/

/-- Network topology, channels, power-circuit budgets, and payloads for the uplink M2M
network with `K` MTCG clusters, `c k` MTCGs in cluster `k`, and `m i` MTCDs served by MTCG `i`. -/
@[ext]
structure NetworkModel where
  /-- Number of MTCG clusters `K ≥ 1`. -/
  K : ℕ
  K_pos : 0 < K
  /-- Number of MTCGs `|I_k| ≥ 1` in each cluster `k`. -/
  c : Fin K → ℕ
  c_pos : ∀ k, 0 < c k
  /-- Number of MTCDs `|J_i| ≥ 1` served by each MTCG `i`. -/
  m : ((k : Fin K) × Fin (c k)) → ℕ
  m_pos : ∀ i, 0 < m i
  /-- Available transmission bandwidth `B > 0`. -/
  B : ℝ
  B_pos : 0 < B
  /-- Additive Gaussian noise variance `σ² > 0`. -/
  σSq : ℝ
  σSq_pos : 0 < σSq
  /-- MTCD power amplifier efficiency `η ∈ (0, 1]`. -/
  η : ℝ
  η_pos : 0 < η
  η_le_one : η ≤ 1
  /-- MTCG power amplifier efficiency `ξ ∈ (0, 1]`. -/
  ξ : ℝ
  ξ_pos : 0 < ξ
  ξ_le_one : ξ ≤ 1
  /-- Circuit power consumption `P^C ≥ 0` of each MTCD. -/
  PC : ℝ
  PC_nonneg : 0 ≤ PC
  /-- Circuit power consumption `Q^C ≥ 0` of each MTCG. -/
  QC : ℝ
  QC_nonneg : 0 ≤ QC
  /-- Non-linear energy harvesting circuit parameters. -/
  eh : EHParams
  /-- Complex uplink channels `h_{ij}` between MTCD `(i, j)` and its serving MTCG `i`. -/
  hMTCD : (i : (k : Fin K) × Fin (c k)) → Fin (m i) → ℂ
  hMTCD_ne : ∀ i j, hMTCD i j ≠ 0
  /-- SIC decoding order within each group: `|h_{i,0}|² ≥ |h_{i,1}|² ≥ ...`. -/
  hMTCD_antitone : ∀ i, Antitone (fun j ↦ ‖hMTCD i j‖ ^ 2)
  /-- Complex uplink channels `h_i` between MTCG `(k, r)` and the BS. -/
  hBS : (k : Fin K) → Fin (c k) → ℂ
  hBS_ne : ∀ k r, hBS k r ≠ 0
  /-- SIC decoding order within each cluster: `|h_{k,0}|² ≥ |h_{k,1}|² ≥ ...`. -/
  hBS_antitone : ∀ k, Antitone (fun r ↦ ‖hBS k r‖ ^ 2)
  /-- Complex reciprocal channels `h_{nj}` from MTCG `n` to MTCD `j`. -/
  hCross : ((k : Fin K) × Fin (c k)) →
    ((i : (k : Fin K) × Fin (c k)) × Fin (m i)) → ℂ
  /-- Channel reciprocity on served links. -/
  hCross_self : ∀ i j, hCross i ⟨i, j⟩ = hMTCD i j
  /-- Minimal payload `D_j > 0` required by each MTCD. -/
  D : (i : (k : Fin K) × Fin (c k)) → Fin (m i) → ℝ
  D_pos : ∀ i j, 0 < D i j
  /-- Maximal transmit power `P_j > 0` of each MTCD. -/
  Pmax : (i : (k : Fin K) × Fin (c k)) → Fin (m i) → ℝ
  Pmax_pos : ∀ i j, 0 < Pmax i j
  /-- Maximal transmit power `Q_i > 0` of each MTCG. -/
  Qmax : ((k : Fin K) × Fin (c k)) → ℝ
  Qmax_pos : ∀ i, 0 < Qmax i
  /-- Total transmission time budget `T > 0`. -/
  T : ℝ
  T_pos : 0 < T

namespace NetworkModel

/-- Type of MTCG indices `(k, r)` across all `K` clusters. -/
abbrev MTCG (net : NetworkModel) : Type := (k : Fin net.K) × Fin (net.c k)

/-- Type of MTCD indices `(i, j)` across all MTCGs `i`. -/
abbrev MTCD (net : NetworkModel) : Type := (i : net.MTCG) × Fin (net.m i)

instance instNonemptyFinK (net : NetworkModel) : Nonempty (Fin net.K) :=
  ⟨⟨0, net.K_pos⟩⟩

instance instNonemptyFinC (net : NetworkModel) (k : Fin net.K) : Nonempty (Fin (net.c k)) :=
  ⟨⟨0, net.c_pos k⟩⟩

instance instNonemptyMTCG (net : NetworkModel) : Nonempty net.MTCG :=
  ⟨⟨⟨0, net.K_pos⟩, ⟨0, net.c_pos ⟨0, net.K_pos⟩⟩⟩⟩

instance instNonemptyFinM (net : NetworkModel) (i : net.MTCG) : Nonempty (Fin (net.m i)) :=
  ⟨⟨0, net.m_pos i⟩⟩

instance instNonemptyMTCD (net : NetworkModel) : Nonempty net.MTCD :=
  let i0 : net.MTCG := Classical.arbitrary net.MTCG
  ⟨⟨i0, ⟨0, net.m_pos i0⟩⟩⟩

/-- Squared channel power gain `|h_{ij}|² > 0` of MTCD `(i, j)` to its serving MTCG `i`. -/
noncomputable def gainMTCD (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) : ℝ :=
  ‖net.hMTCD i j‖ ^ 2

lemma gainMTCD_def (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    net.gainMTCD i j = ‖net.hMTCD i j‖ ^ 2 := rfl

theorem gainMTCD_pos (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    0 < net.gainMTCD i j := by
  rw [gainMTCD_def]
  exact sq_pos_of_pos (norm_pos_iff.mpr (net.hMTCD_ne i j))

/-- Squared channel power gain `|h_i|² > 0` of MTCG `(k, r)` to the BS. -/
noncomputable def gainBS (net : NetworkModel) (k : Fin net.K) (r : Fin (net.c k)) : ℝ :=
  ‖net.hBS k r‖ ^ 2

lemma gainBS_def (net : NetworkModel) (k : Fin net.K) (r : Fin (net.c k)) :
    net.gainBS k r = ‖net.hBS k r‖ ^ 2 := rfl

theorem gainBS_pos (net : NetworkModel) (k : Fin net.K) (r : Fin (net.c k)) :
    0 < net.gainBS k r := by
  rw [gainBS_def]
  exact sq_pos_of_pos (norm_pos_iff.mpr (net.hBS_ne k r))

/-- Squared cross-channel gain `|h_{nj}|² ≥ 0` between MTCG `n` and MTCD `j`. -/
noncomputable def gainCross (net : NetworkModel) (n : net.MTCG) (d : net.MTCD) : ℝ :=
  ‖net.hCross n d‖ ^ 2

lemma gainCross_def (net : NetworkModel) (n : net.MTCG) (d : net.MTCD) :
    net.gainCross n d = ‖net.hCross n d‖ ^ 2 := rfl

theorem gainCross_nonneg (net : NetworkModel) (n : net.MTCG) (d : net.MTCD) :
    0 ≤ net.gainCross n d := sq_nonneg _

/-- Natural-log payload coefficient `a_j = (ln 2) * D_j / B > 0` of MTCD `(i, j)`. -/
noncomputable def rateCoeff (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) : ℝ :=
  Real.log 2 * net.D i j / net.B

lemma rateCoeff_def (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    net.rateCoeff i j = Real.log 2 * net.D i j / net.B := rfl

theorem rateCoeff_pos (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    0 < net.rateCoeff i j := by
  rw [rateCoeff_def]
  exact div_pos (mul_pos (Real.log_pos one_lt_two) (net.D_pos i j)) net.B_pos

/-- Cumulative tail-interference exponent `b_{jl} = ∑_{s = j+1}^{l-1} a_s` between MTCDs
`(i, j)` and `(i, l)`. -/
noncomputable def tailRateCoeff (net : NetworkModel) (i : net.MTCG)
    (j l : Fin (net.m i)) : ℝ :=
  ∑ s ∈ Finset.Ioo j l, net.rateCoeff i s

lemma tailRateCoeff_def (net : NetworkModel) (i : net.MTCG) (j l : Fin (net.m i)) :
    net.tailRateCoeff i j l = ∑ s ∈ Finset.Ioo j l, net.rateCoeff i s := rfl

theorem tailRateCoeff_nonneg (net : NetworkModel) (i : net.MTCG) (j l : Fin (net.m i)) :
    0 ≤ net.tailRateCoeff i j l := by
  rw [tailRateCoeff_def]
  exact Finset.sum_nonneg fun s _ ↦ (net.rateCoeff_pos i s).le

/-- Total payload required by MTCG `i`'s served MTCDs. -/
noncomputable def mtcgPayload (net : NetworkModel) (i : net.MTCG) : ℝ :=
  ∑ j : Fin (net.m i), net.D i j

lemma mtcgPayload_def (net : NetworkModel) (i : net.MTCG) :
    net.mtcgPayload i = ∑ j : Fin (net.m i), net.D i j := by rfl

theorem mtcgPayload_pos (net : NetworkModel) (i : net.MTCG) : 0 < net.mtcgPayload i := by
  rw [mtcgPayload_def]
  exact Finset.sum_pos (fun j _ ↦ net.D_pos i j) Finset.univ_nonempty

/-! ### 3. NOMA Decision Variables, Rates, Energies, and Problems -/

/-- Decision variables `(p, q, tMTCD, tMTCG)` for the NOMA resource-allocation problem. -/
@[ext]
structure NomaPlan (net : NetworkModel) where
  /-- MTCD transmit powers `p_j`. -/
  p : (i : net.MTCG) → Fin (net.m i) → ℝ
  /-- MTCG transmit powers `q_i`. -/
  q : net.MTCG → ℝ
  /-- Phase durations `t_1, ..., t_N` for MTCD-to-MTCG uplink NOMA. -/
  tMTCD : net.MTCG → ℝ
  /-- Phase durations `t_{N+1}, ..., t_{N+K}` for MTCG-to-BS NOMA and EH. -/
  tMTCG : Fin net.K → ℝ

/-- Interference power seen by MTCD `(i, j)` under NOMA SIC decoding:
`∑_{l > j} |h_{il}|² p_l + σ²`. -/
noncomputable def nomaMtcdInterf (net : NetworkModel)
    (p : (i : net.MTCG) → Fin (net.m i) → ℝ) (i : net.MTCG) (j : Fin (net.m i)) : ℝ :=
  ∑ l ∈ Finset.Ioi j, net.gainMTCD i l * p i l + net.σSq

lemma nomaMtcdInterf_def (net : NetworkModel)
    (p : (i : net.MTCG) → Fin (net.m i) → ℝ) (i : net.MTCG) (j : Fin (net.m i)) :
    net.nomaMtcdInterf p i j = ∑ l ∈ Finset.Ioi j, net.gainMTCD i l * p i l + net.σSq := by rfl

theorem nomaMtcdInterf_pos (net : NetworkModel)
    {p : (i : net.MTCG) → Fin (net.m i) → ℝ} (hp : ∀ i l, 0 ≤ p i l)
    (i : net.MTCG) (j : Fin (net.m i)) : 0 < net.nomaMtcdInterf p i j := by
  rw [nomaMtcdInterf_def]
  have hsum : 0 ≤ ∑ l ∈ Finset.Ioi j, net.gainMTCD i l * p i l :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (net.gainMTCD_pos i l).le (hp i l)
  linarith [net.σSq_pos]

/-- Achievable NOMA throughput `r_{ij}` of MTCD `(i, j)` under SIC decoding. -/
noncomputable def nomaMtcdRate (net : NetworkModel) (x : NomaPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) : ℝ :=
  net.B * x.tMTCD i *
    Real.logb 2 (1 + net.gainMTCD i j * x.p i j / net.nomaMtcdInterf x.p i j)

lemma nomaMtcdRate_def (net : NetworkModel) (x : NomaPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) :
    net.nomaMtcdRate x i j =
      net.B * x.tMTCD i *
        Real.logb 2 (1 + net.gainMTCD i j * x.p i j / net.nomaMtcdInterf x.p i j) := by rfl

/-- Interference power seen by MTCG `(k, r)` at the BS under NOMA SIC decoding:
`∑_{s > r} |h_{k,s}|² q_{k,s} + σ²`. -/
noncomputable def nomaMtcgInterf (net : NetworkModel) (q : net.MTCG → ℝ)
    (k : Fin net.K) (r : Fin (net.c k)) : ℝ :=
  ∑ s ∈ Finset.Ioi r, net.gainBS k s * q ⟨k, s⟩ + net.σSq

lemma nomaMtcgInterf_def (net : NetworkModel) (q : net.MTCG → ℝ)
    (k : Fin net.K) (r : Fin (net.c k)) :
    net.nomaMtcgInterf q k r = ∑ s ∈ Finset.Ioi r, net.gainBS k s * q ⟨k, s⟩ + net.σSq := by rfl

theorem nomaMtcgInterf_pos (net : NetworkModel) {q : net.MTCG → ℝ}
    (hq : ∀ i, 0 ≤ q i) (k : Fin net.K) (r : Fin (net.c k)) :
    0 < net.nomaMtcgInterf q k r := by
  rw [nomaMtcgInterf_def]
  have hsum : 0 ≤ ∑ s ∈ Finset.Ioi r, net.gainBS k s * q ⟨k, s⟩ :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (net.gainBS_pos k s).le (hq ⟨k, s⟩)
  linarith [net.σSq_pos]

/-- Achievable NOMA throughput `r_i` of MTCG `(k, r)` at the base station over cluster
duration `tMTCG k`. -/
noncomputable def nomaMtcgRate (net : NetworkModel) (x : NomaPlan net)
    (k : Fin net.K) (r : Fin (net.c k)) : ℝ :=
  net.B * x.tMTCG k *
    Real.logb 2 (1 + net.gainBS k r * x.q ⟨k, r⟩ / net.nomaMtcgInterf x.q k r)

lemma nomaMtcgRate_def (net : NetworkModel) (x : NomaPlan net)
    (k : Fin net.K) (r : Fin (net.c k)) :
    net.nomaMtcgRate x k r =
      net.B * x.tMTCG k *
        Real.logb 2 (1 + net.gainBS k r * x.q ⟨k, r⟩ / net.nomaMtcgInterf x.q k r) := by rfl

/-- Radio-frequency input power received by MTCD `(i, j)` during cluster `k` transmission. -/
noncomputable def nomaReceivedRF (net : NetworkModel) (q : net.MTCG → ℝ)
    (k : Fin net.K) (i : net.MTCG) (j : Fin (net.m i)) : ℝ :=
  ∑ r : Fin (net.c k), net.gainCross ⟨k, r⟩ ⟨i, j⟩ * q ⟨k, r⟩

lemma nomaReceivedRF_def (net : NetworkModel) (q : net.MTCG → ℝ)
    (k : Fin net.K) (i : net.MTCG) (j : Fin (net.m i)) :
    net.nomaReceivedRF q k i j =
      ∑ r : Fin (net.c k), net.gainCross ⟨k, r⟩ ⟨i, j⟩ * q ⟨k, r⟩ := by rfl

theorem nomaReceivedRF_nonneg (net : NetworkModel) {q : net.MTCG → ℝ}
    (hq : ∀ i, 0 ≤ q i) (k : Fin net.K) (i : net.MTCG) (j : Fin (net.m i)) :
    0 ≤ net.nomaReceivedRF q k i j := by
  rw [nomaReceivedRF_def]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (net.gainCross_nonneg _ _) (hq _)

/-- Total radio-frequency energy `E_{ij}^H` harvested by MTCD `(i, j)` across all clusters. -/
noncomputable def nomaHarvestedEnergy (net : NetworkModel) (x : NomaPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) : ℝ :=
  ∑ k : Fin net.K, x.tMTCG k * net.eh.output (net.nomaReceivedRF x.q k i j)

lemma nomaHarvestedEnergy_def (net : NetworkModel) (x : NomaPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) :
    net.nomaHarvestedEnergy x i j =
      ∑ k : Fin net.K, x.tMTCG k * net.eh.output (net.nomaReceivedRF x.q k i j) := by rfl

/-- Total circuit and amplifier energy `E_{ij}` consumed by MTCD `(i, j)` during phase `i`. -/
noncomputable def nomaMtcdEnergy (net : NetworkModel) (x : NomaPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) : ℝ :=
  x.tMTCD i * (x.p i j / net.η + net.PC)

lemma nomaMtcdEnergy_def (net : NetworkModel) (x : NomaPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) :
    net.nomaMtcdEnergy x i j = x.tMTCD i * (x.p i j / net.η + net.PC) := by rfl

/-- Net system energy `E_{N+k}` consumed during the NOMA transmission and harvesting phase of
cluster `k`. -/
noncomputable def nomaClusterEnergy (net : NetworkModel) (x : NomaPlan net) (k : Fin net.K) : ℝ :=
  ∑ r : Fin (net.c k), x.tMTCG k * (x.q ⟨k, r⟩ / net.ξ + net.QC) -
    ∑ i : net.MTCG, ∑ j : Fin (net.m i),
      x.tMTCG k * net.eh.output (net.nomaReceivedRF x.q k i j)

lemma nomaClusterEnergy_def (net : NetworkModel) (x : NomaPlan net) (k : Fin net.K) :
    net.nomaClusterEnergy x k =
      ∑ r : Fin (net.c k), x.tMTCG k * (x.q ⟨k, r⟩ / net.ξ + net.QC) -
        ∑ i : net.MTCG, ∑ j : Fin (net.m i),
          x.tMTCG k * net.eh.output (net.nomaReceivedRF x.q k i j) := by rfl

/-- Total NOMA network energy consumption `E_{Tot}` across all MTCDs and MTCG clusters. -/
noncomputable def nomaTotalEnergy (net : NetworkModel) (x : NomaPlan net) : ℝ :=
  (∑ i : net.MTCG, ∑ j : Fin (net.m i), net.nomaMtcdEnergy x i j) +
    ∑ k : Fin net.K, net.nomaClusterEnergy x k

lemma nomaTotalEnergy_def (net : NetworkModel) (x : NomaPlan net) :
    net.nomaTotalEnergy x =
      (∑ i : net.MTCG, ∑ j : Fin (net.m i), net.nomaMtcdEnergy x i j) +
        ∑ k : Fin net.K, net.nomaClusterEnergy x k := by rfl

/-- Wireless propagation energy-conservation law across all clusters: whenever `q` is
non-negative and nonzero in cluster `k`, total radiated RF power strictly exceeds total harvested
RF power across all MTCDs. -/
def HasNomaEnergyConservation (net : NetworkModel) : Prop :=
  ∀ (k : Fin net.K) (q : net.MTCG → ℝ),
    (∀ i, 0 ≤ q i) → (∃ r : Fin (net.c k), 0 < q ⟨k, r⟩) →
    ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.eh.output (net.nomaReceivedRF q k i j) <
      ∑ r : Fin (net.c k), q ⟨k, r⟩

lemma hasNomaEnergyConservation_def (net : NetworkModel) :
    net.HasNomaEnergyConservation =
      (∀ (k : Fin net.K) (q : net.MTCG → ℝ),
        (∀ i, 0 ≤ q i) → (∃ r : Fin (net.c k), 0 < q ⟨k, r⟩) →
        ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.eh.output (net.nomaReceivedRF q k i j) <
          ∑ r : Fin (net.c k), q ⟨k, r⟩) := by rfl

/-- Feasibility predicate for the NOMA energy-minimization problem. -/
def IsNomaFeasible (net : NetworkModel) (x : NomaPlan net) : Prop :=
  (∀ i j, net.D i j ≤ net.nomaMtcdRate x i j) ∧
  (∀ k r, net.mtcgPayload ⟨k, r⟩ ≤ net.nomaMtcgRate x k r) ∧
  (∀ i j, net.nomaMtcdEnergy x i j ≤ net.nomaHarvestedEnergy x i j) ∧
  ((∑ i : net.MTCG, x.tMTCD i) + (∑ k : Fin net.K, x.tMTCG k) ≤ net.T) ∧
  (∀ i j, 0 ≤ x.p i j ∧ x.p i j ≤ net.Pmax i j) ∧
  (∀ i, 0 ≤ x.q i ∧ x.q i ≤ net.Qmax i) ∧
  (∀ i, 0 ≤ x.tMTCD i) ∧
  (∀ k, 0 ≤ x.tMTCG k)

lemma isNomaFeasible_def (net : NetworkModel) (x : NomaPlan net) :
    net.IsNomaFeasible x =
      ((∀ i j, net.D i j ≤ net.nomaMtcdRate x i j) ∧
       (∀ k r, net.mtcgPayload ⟨k, r⟩ ≤ net.nomaMtcgRate x k r) ∧
       (∀ i j, net.nomaMtcdEnergy x i j ≤ net.nomaHarvestedEnergy x i j) ∧
       ((∑ i : net.MTCG, x.tMTCD i) + (∑ k : Fin net.K, x.tMTCG k) ≤ net.T) ∧
       (∀ i j, 0 ≤ x.p i j ∧ x.p i j ≤ net.Pmax i j) ∧
       (∀ i, 0 ≤ x.q i ∧ x.q i ≤ net.Qmax i) ∧
       (∀ i, 0 ≤ x.tMTCD i) ∧
       (∀ k, 0 ≤ x.tMTCG k)) := by rfl

@[simp]
lemma isNomaFeasible_iff (net : NetworkModel) (x : NomaPlan net) :
    net.IsNomaFeasible x ↔
      (∀ i j, net.D i j ≤ net.nomaMtcdRate x i j) ∧
      (∀ k r, net.mtcgPayload ⟨k, r⟩ ≤ net.nomaMtcgRate x k r) ∧
      (∀ i j, net.nomaMtcdEnergy x i j ≤ net.nomaHarvestedEnergy x i j) ∧
      ((∑ i : net.MTCG, x.tMTCD i) + (∑ k : Fin net.K, x.tMTCG k) ≤ net.T) ∧
      (∀ i j, 0 ≤ x.p i j ∧ x.p i j ≤ net.Pmax i j) ∧
      (∀ i, 0 ≤ x.q i ∧ x.q i ≤ net.Qmax i) ∧
      (∀ i, 0 ≤ x.tMTCD i) ∧
      (∀ k, 0 ≤ x.tMTCG k) := Iff.rfl

/-- Global optimality predicate for the NOMA energy-minimization problem. -/
def IsNomaOptimal (net : NetworkModel) (x : NomaPlan net) : Prop :=
  net.IsNomaFeasible x ∧ ∀ y, net.IsNomaFeasible y → net.nomaTotalEnergy x ≤ net.nomaTotalEnergy y

lemma isNomaOptimal_def (net : NetworkModel) (x : NomaPlan net) :
    net.IsNomaOptimal x =
      (net.IsNomaFeasible x ∧
        ∀ y, net.IsNomaFeasible y → net.nomaTotalEnergy x ≤ net.nomaTotalEnergy y) := by rfl

@[simp]
lemma isNomaOptimal_iff (net : NetworkModel) (x : NomaPlan net) :
    net.IsNomaOptimal x ↔
      net.IsNomaFeasible x ∧
        ∀ y, net.IsNomaFeasible y → net.nomaTotalEnergy x ≤ net.nomaTotalEnergy y := Iff.rfl

/-- Any NOMA-feasible plan has strictly positive transmission times `0 < tMTCD i` and
`0 < tMTCG k` (since all payloads `D_j > 0`). -/
theorem IsNomaFeasible.tMTCD_pos {net : NetworkModel} {x : NomaPlan net}
    (hx : net.IsNomaFeasible x) (i : net.MTCG) : 0 < x.tMTCD i := by
  have j0 : Fin (net.m i) := ⟨0, net.m_pos i⟩
  have hr := (net.D_pos i j0).trans_le (hx.1 i j0)
  rw [nomaMtcdRate_def] at hr
  have hlog_nonneg : 0 ≤ Real.logb 2
      (1 + net.gainMTCD i j0 * x.p i j0 / net.nomaMtcdInterf x.p i j0) := by
    apply Real.logb_nonneg one_lt_two
    have hnum : 0 ≤ net.gainMTCD i j0 * x.p i j0 :=
      mul_nonneg (net.gainMTCD_pos i j0).le (hx.2.2.2.2.1 i j0).1
    have hden := net.nomaMtcdInterf_pos (fun a b ↦ (hx.2.2.2.2.1 a b).1) i j0
    linarith [div_nonneg hnum hden.le]
  by_contra hle
  have hnonpos : net.B * x.tMTCD i *
      Real.logb 2 (1 + net.gainMTCD i j0 * x.p i j0 / net.nomaMtcdInterf x.p i j0) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos net.B_pos.le (not_lt.mp hle)) hlog_nonneg
  linarith

theorem IsNomaFeasible.tMTCG_pos {net : NetworkModel} {x : NomaPlan net}
    (hx : net.IsNomaFeasible x) (k : Fin net.K) : 0 < x.tMTCG k := by
  have r0 : Fin (net.c k) := ⟨0, net.c_pos k⟩
  have hr := (net.mtcgPayload_pos ⟨k, r0⟩).trans_le (hx.2.1 k r0)
  rw [nomaMtcgRate_def] at hr
  have hlog_nonneg : 0 ≤ Real.logb 2
      (1 + net.gainBS k r0 * x.q ⟨k, r0⟩ / net.nomaMtcgInterf x.q k r0) := by
    apply Real.logb_nonneg one_lt_two
    have hnum : 0 ≤ net.gainBS k r0 * x.q ⟨k, r0⟩ :=
      mul_nonneg (net.gainBS_pos k r0).le (hx.2.2.2.2.2.1 ⟨k, r0⟩).1
    have hden := net.nomaMtcgInterf_pos (fun a ↦ (hx.2.2.2.2.2.1 a).1) k r0
    linarith [div_nonneg hnum hden.le]
  by_contra hle
  have hnonpos : net.B * x.tMTCG k *
      Real.logb 2 (1 + net.gainBS k r0 * x.q ⟨k, r0⟩ / net.nomaMtcgInterf x.q k r0) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos net.B_pos.le (not_lt.mp hle)) hlog_nonneg
  linarith

theorem IsNomaFeasible.q_pos {net : NetworkModel} {x : NomaPlan net}
    (hx : net.IsNomaFeasible x) (k : Fin net.K) (r : Fin (net.c k)) : 0 < x.q ⟨k, r⟩ := by
  have hr := (net.mtcgPayload_pos ⟨k, r⟩).trans_le (hx.2.1 k r)
  rw [nomaMtcgRate_def] at hr
  have ht := hx.tMTCG_pos k
  have harg : 0 < 1 + net.gainBS k r * x.q ⟨k, r⟩ / net.nomaMtcgInterf x.q k r := by
    have hnum : 0 ≤ net.gainBS k r * x.q ⟨k, r⟩ :=
      mul_nonneg (net.gainBS_pos k r).le (hx.2.2.2.2.2.1 ⟨k, r⟩).1
    have hden := net.nomaMtcgInterf_pos (fun a ↦ (hx.2.2.2.2.2.1 a).1) k r
    linarith [div_nonneg hnum hden.le]
  have hlog : 0 < Real.logb 2
      (1 + net.gainBS k r * x.q ⟨k, r⟩ / net.nomaMtcgInterf x.q k r) := by
    by_contra hle
    have h1 : net.B * x.tMTCG k *
        Real.logb 2 (1 + net.gainBS k r * x.q ⟨k, r⟩ / net.nomaMtcgInterf x.q k r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos net.B_pos ht).le (not_lt.mp hle)
    linarith
  rw [Real.logb_pos_iff one_lt_two harg] at hlog
  have hdiv : 0 < net.gainBS k r * x.q ⟨k, r⟩ / net.nomaMtcgInterf x.q k r := by linarith
  have hden := net.nomaMtcgInterf_pos (fun a ↦ (hx.2.2.2.2.2.1 a).1) k r
  have hmul : 0 < net.gainBS k r * x.q ⟨k, r⟩ := (div_pos_iff_of_pos_right hden).mp hdiv
  exact (mul_pos_iff_of_pos_left (net.gainBS_pos k r)).mp hmul

/-- Closed-form NOMA transmit power of MTCD `(i, j)` achieving exact payload `D_{ij}` at slot
duration `t`. -/
noncomputable def nomaMtcdOptPower (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (t : ℝ) : ℝ :=
  ∑ l ∈ Finset.Ioi j,
      (net.σSq / net.gainMTCD i j) *
        (Real.exp (net.rateCoeff i l / t) - 1) *
        (Real.exp (net.rateCoeff i j / t) - 1) *
        Real.exp (net.tailRateCoeff i j l / t) +
    (net.σSq / net.gainMTCD i j) * (Real.exp (net.rateCoeff i j / t) - 1)

lemma nomaMtcdOptPower_def (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) (t : ℝ) :
    net.nomaMtcdOptPower i j t =
      ∑ l ∈ Finset.Ioi j,
          (net.σSq / net.gainMTCD i j) *
            (Real.exp (net.rateCoeff i l / t) - 1) *
            (Real.exp (net.rateCoeff i j / t) - 1) *
            Real.exp (net.tailRateCoeff i j l / t) +
        (net.σSq / net.gainMTCD i j) * (Real.exp (net.rateCoeff i j / t) - 1) := by rfl

/-- Reduced energy consumption `E_{ij}(t_i)` of MTCD `(i, j)` at its payload-saturating NOMA
transmit power. -/
noncomputable def nomaMtcdOptEnergy (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (t : ℝ) : ℝ :=
  t * (net.nomaMtcdOptPower i j t / net.η + net.PC)

lemma nomaMtcdOptEnergy_def (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) (t : ℝ) :
    net.nomaMtcdOptEnergy i j t = t * (net.nomaMtcdOptPower i j t / net.η + net.PC) := by rfl

/-- Group energy `E_i(t_i) = ∑_{j ∈ J_i} E_{ij}(t_i)` consumed by all MTCDs served by MTCG `i`. -/
noncomputable def nomaGroupOptEnergy (net : NetworkModel) (i : net.MTCG) (t : ℝ) : ℝ :=
  ∑ j : Fin (net.m i), net.nomaMtcdOptEnergy i j t

lemma nomaGroupOptEnergy_def (net : NetworkModel) (i : net.MTCG) (t : ℝ) :
    net.nomaGroupOptEnergy i t = ∑ j : Fin (net.m i), net.nomaMtcdOptEnergy i j t := by rfl

/-- Reduced NOMA objective function for fixed effective energy-harvesting cluster sets `S`. -/
noncomputable def nomaFixedObj (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    (q : net.MTCG → ℝ) (tMTCD : net.MTCG → ℝ) (tMTCG : Fin net.K → ℝ) : ℝ :=
  (∑ i : net.MTCG, net.nomaGroupOptEnergy i (tMTCD i)) +
    (∑ k : Fin net.K, ∑ r : Fin (net.c k), tMTCG k * (q ⟨k, r⟩ / net.ξ + net.QC)) -
    ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ k ∈ S ⟨i, j⟩,
      tMTCG k * net.eh.smooth (net.nomaReceivedRF q k i j)

lemma nomaFixedObj_def (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    (q : net.MTCG → ℝ) (tMTCD : net.MTCG → ℝ) (tMTCG : Fin net.K → ℝ) :
    net.nomaFixedObj S q tMTCD tMTCG =
      (∑ i : net.MTCG, net.nomaGroupOptEnergy i (tMTCD i)) +
        (∑ k : Fin net.K, ∑ r : Fin (net.c k), tMTCG k * (q ⟨k, r⟩ / net.ξ + net.QC)) -
        ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ k ∈ S ⟨i, j⟩,
          tMTCG k * net.eh.smooth (net.nomaReceivedRF q k i j) := by rfl

/-- Feasibility predicate for `(q, tMTCD, tMTCG)` in the fixed-set NOMA reformulation with
cluster duration `tMTCG k` and strictly positive time slots. -/
def IsNomaFixedFeasible (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    (q : net.MTCG → ℝ) (tMTCD : net.MTCG → ℝ) (tMTCG : Fin net.K → ℝ) : Prop :=
  (∀ k r, ((2 : ℝ) ^ (net.mtcgPayload ⟨k, r⟩ / (net.B * tMTCG k)) - 1) *
      net.nomaMtcgInterf q k r ≤ net.gainBS k r * q ⟨k, r⟩) ∧
  (∀ i j, net.nomaMtcdOptEnergy i j (tMTCD i) ≤
    ∑ k ∈ S ⟨i, j⟩, tMTCG k * net.eh.smooth (net.nomaReceivedRF q k i j)) ∧
  (∀ i j, ∀ k ∈ S ⟨i, j⟩, net.eh.P₀ ≤ net.nomaReceivedRF q k i j) ∧
  ((∑ i : net.MTCG, tMTCD i) + (∑ k : Fin net.K, tMTCG k) ≤ net.T) ∧
  (∀ i j, net.nomaMtcdOptPower i j (tMTCD i) ≤ net.Pmax i j) ∧
  (∀ i, 0 ≤ q i ∧ q i ≤ net.Qmax i) ∧
  (∀ i, 0 < tMTCD i) ∧
  (∀ k, 0 < tMTCG k)

lemma isNomaFixedFeasible_def (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    (q : net.MTCG → ℝ) (tMTCD : net.MTCG → ℝ) (tMTCG : Fin net.K → ℝ) :
    net.IsNomaFixedFeasible S q tMTCD tMTCG =
      ((∀ k r, ((2 : ℝ) ^ (net.mtcgPayload ⟨k, r⟩ / (net.B * tMTCG k)) - 1) *
          net.nomaMtcgInterf q k r ≤ net.gainBS k r * q ⟨k, r⟩) ∧
       (∀ i j, net.nomaMtcdOptEnergy i j (tMTCD i) ≤
         ∑ k ∈ S ⟨i, j⟩, tMTCG k * net.eh.smooth (net.nomaReceivedRF q k i j)) ∧
       (∀ i j, ∀ k ∈ S ⟨i, j⟩, net.eh.P₀ ≤ net.nomaReceivedRF q k i j) ∧
       ((∑ i : net.MTCG, tMTCD i) + (∑ k : Fin net.K, tMTCG k) ≤ net.T) ∧
       (∀ i j, net.nomaMtcdOptPower i j (tMTCD i) ≤ net.Pmax i j) ∧
       (∀ i, 0 ≤ q i ∧ q i ≤ net.Qmax i) ∧
       (∀ i, 0 < tMTCD i) ∧
       (∀ k, 0 < tMTCG k)) := by rfl

@[simp]
lemma isNomaFixedFeasible_iff (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    (q : net.MTCG → ℝ) (tMTCD : net.MTCG → ℝ) (tMTCG : Fin net.K → ℝ) :
    net.IsNomaFixedFeasible S q tMTCD tMTCG ↔
      (∀ k r, ((2 : ℝ) ^ (net.mtcgPayload ⟨k, r⟩ / (net.B * tMTCG k)) - 1) *
          net.nomaMtcgInterf q k r ≤ net.gainBS k r * q ⟨k, r⟩) ∧
      (∀ i j, net.nomaMtcdOptEnergy i j (tMTCD i) ≤
        ∑ k ∈ S ⟨i, j⟩, tMTCG k * net.eh.smooth (net.nomaReceivedRF q k i j)) ∧
      (∀ i j, ∀ k ∈ S ⟨i, j⟩, net.eh.P₀ ≤ net.nomaReceivedRF q k i j) ∧
      ((∑ i : net.MTCG, tMTCD i) + (∑ k : Fin net.K, tMTCG k) ≤ net.T) ∧
      (∀ i j, net.nomaMtcdOptPower i j (tMTCD i) ≤ net.Pmax i j) ∧
      (∀ i, 0 ≤ q i ∧ q i ≤ net.Qmax i) ∧
      (∀ i, 0 < tMTCD i) ∧
      (∀ k, 0 < tMTCG k) := Iff.rfl

/-! ### 4. TDMA Decision Variables, Rates, Energies, and Problems -/

/-- Decision variables `(p, q, tMTCD, tMTCG)` for the TDMA resource-allocation problem. -/
@[ext]
structure TdmaPlan (net : NetworkModel) where
  /-- MTCD transmit powers `p_j`. -/
  p : (i : net.MTCG) → Fin (net.m i) → ℝ
  /-- MTCG transmit powers `q_i`. -/
  q : net.MTCG → ℝ
  /-- Individual MTCD transmission durations `t_1, ..., t_M`. -/
  tMTCD : (i : net.MTCG) → Fin (net.m i) → ℝ
  /-- Individual MTCG transmission durations `t_{M+1}, ..., t_{M+N}`. -/
  tMTCG : net.MTCG → ℝ

/-- Achievable TDMA throughput `r_{ij}` of MTCD `(i, j)` over dedicated slot `tMTCD i j`. -/
noncomputable def tdmaMtcdRate (net : NetworkModel) (x : TdmaPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) : ℝ :=
  net.B * x.tMTCD i j * Real.logb 2 (1 + net.gainMTCD i j * x.p i j / net.σSq)

lemma tdmaMtcdRate_def (net : NetworkModel) (x : TdmaPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) :
    net.tdmaMtcdRate x i j =
      net.B * x.tMTCD i j * Real.logb 2 (1 + net.gainMTCD i j * x.p i j / net.σSq) := by rfl

/-- Achievable TDMA throughput `r_i` of MTCG `i` at the base station over slot `tMTCG i`. -/
noncomputable def tdmaMtcgRate (net : NetworkModel) (x : TdmaPlan net) (i : net.MTCG) : ℝ :=
  net.B * x.tMTCG i * Real.logb 2 (1 + net.gainBS i.1 i.2 * x.q i / net.σSq)

lemma tdmaMtcgRate_def (net : NetworkModel) (x : TdmaPlan net) (i : net.MTCG) :
    net.tdmaMtcgRate x i =
      net.B * x.tMTCG i * Real.logb 2 (1 + net.gainBS i.1 i.2 * x.q i / net.σSq) := by rfl

/-- Total radio-frequency energy `E_{ij}^H` harvested by MTCD `(i, j)` across all MTCG TDMA
slots. -/
noncomputable def tdmaHarvestedEnergy (net : NetworkModel) (x : TdmaPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) : ℝ :=
  ∑ n : net.MTCG, x.tMTCG n * net.eh.output (net.gainCross n ⟨i, j⟩ * x.q n)

lemma tdmaHarvestedEnergy_def (net : NetworkModel) (x : TdmaPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) :
    net.tdmaHarvestedEnergy x i j =
      ∑ n : net.MTCG, x.tMTCG n * net.eh.output (net.gainCross n ⟨i, j⟩ * x.q n) := by rfl

/-- Total circuit and amplifier energy `E_{ij}` consumed by MTCD `(i, j)` during its TDMA
slot. -/
noncomputable def tdmaMtcdEnergy (net : NetworkModel) (x : TdmaPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) : ℝ :=
  x.tMTCD i j * (x.p i j / net.η + net.PC)

lemma tdmaMtcdEnergy_def (net : NetworkModel) (x : TdmaPlan net)
    (i : net.MTCG) (j : Fin (net.m i)) :
    net.tdmaMtcdEnergy x i j = x.tMTCD i j * (x.p i j / net.η + net.PC) := by rfl

/-- Total TDMA network energy consumption `E_{Tot}` across all MTCDs and MTCGs. -/
noncomputable def tdmaTotalEnergy (net : NetworkModel) (x : TdmaPlan net) : ℝ :=
  (∑ i : net.MTCG, ∑ j : Fin (net.m i), net.tdmaMtcdEnergy x i j) +
    (∑ i : net.MTCG, x.tMTCG i * (x.q i / net.ξ + net.QC)) -
    ∑ i : net.MTCG, ∑ j : Fin (net.m i),
      ∑ n : net.MTCG, x.tMTCG n * net.eh.output (net.gainCross n ⟨i, j⟩ * x.q n)

lemma tdmaTotalEnergy_def (net : NetworkModel) (x : TdmaPlan net) :
    net.tdmaTotalEnergy x =
      (∑ i : net.MTCG, ∑ j : Fin (net.m i), net.tdmaMtcdEnergy x i j) +
        (∑ i : net.MTCG, x.tMTCG i * (x.q i / net.ξ + net.QC)) -
        ∑ i : net.MTCG, ∑ j : Fin (net.m i),
          ∑ n : net.MTCG, x.tMTCG n * net.eh.output (net.gainCross n ⟨i, j⟩ * x.q n) := by rfl

/-- Feasibility predicate for the TDMA energy-minimization problem with total time budget `T`
across all MTCD and MTCG slots. -/
def IsTdmaFeasible (net : NetworkModel) (x : TdmaPlan net) : Prop :=
  (∀ i j, net.D i j ≤ net.tdmaMtcdRate x i j) ∧
  (∀ i, net.mtcgPayload i ≤ net.tdmaMtcgRate x i) ∧
  (∀ i j, net.tdmaMtcdEnergy x i j ≤ net.tdmaHarvestedEnergy x i j) ∧
  ((∑ i : net.MTCG, ∑ j : Fin (net.m i), x.tMTCD i j) + (∑ i : net.MTCG, x.tMTCG i) ≤ net.T) ∧
  (∀ i j, 0 ≤ x.p i j ∧ x.p i j ≤ net.Pmax i j) ∧
  (∀ i, 0 ≤ x.q i ∧ x.q i ≤ net.Qmax i) ∧
  (∀ i j, 0 ≤ x.tMTCD i j) ∧
  (∀ i, 0 ≤ x.tMTCG i)

lemma isTdmaFeasible_def (net : NetworkModel) (x : TdmaPlan net) :
    net.IsTdmaFeasible x =
      ((∀ i j, net.D i j ≤ net.tdmaMtcdRate x i j) ∧
       (∀ i, net.mtcgPayload i ≤ net.tdmaMtcgRate x i) ∧
       (∀ i j, net.tdmaMtcdEnergy x i j ≤ net.tdmaHarvestedEnergy x i j) ∧
       ((∑ i : net.MTCG, ∑ j : Fin (net.m i), x.tMTCD i j) +
         (∑ i : net.MTCG, x.tMTCG i) ≤ net.T) ∧
       (∀ i j, 0 ≤ x.p i j ∧ x.p i j ≤ net.Pmax i j) ∧
       (∀ i, 0 ≤ x.q i ∧ x.q i ≤ net.Qmax i) ∧
       (∀ i j, 0 ≤ x.tMTCD i j) ∧
       (∀ i, 0 ≤ x.tMTCG i)) := by rfl

@[simp]
lemma isTdmaFeasible_iff (net : NetworkModel) (x : TdmaPlan net) :
    net.IsTdmaFeasible x ↔
      (∀ i j, net.D i j ≤ net.tdmaMtcdRate x i j) ∧
      (∀ i, net.mtcgPayload i ≤ net.tdmaMtcgRate x i) ∧
      (∀ i j, net.tdmaMtcdEnergy x i j ≤ net.tdmaHarvestedEnergy x i j) ∧
      ((∑ i : net.MTCG, ∑ j : Fin (net.m i), x.tMTCD i j) +
        (∑ i : net.MTCG, x.tMTCG i) ≤ net.T) ∧
      (∀ i j, 0 ≤ x.p i j ∧ x.p i j ≤ net.Pmax i j) ∧
      (∀ i, 0 ≤ x.q i ∧ x.q i ≤ net.Qmax i) ∧
      (∀ i j, 0 ≤ x.tMTCD i j) ∧
      (∀ i, 0 ≤ x.tMTCG i) := Iff.rfl

/-- Global optimality predicate for the TDMA energy-minimization problem. -/
def IsTdmaOptimal (net : NetworkModel) (x : TdmaPlan net) : Prop :=
  net.IsTdmaFeasible x ∧ ∀ y, net.IsTdmaFeasible y → net.tdmaTotalEnergy x ≤ net.tdmaTotalEnergy y

lemma isTdmaOptimal_def (net : NetworkModel) (x : TdmaPlan net) :
    net.IsTdmaOptimal x =
      (net.IsTdmaFeasible x ∧
        ∀ y, net.IsTdmaFeasible y → net.tdmaTotalEnergy x ≤ net.tdmaTotalEnergy y) := by rfl

@[simp]
lemma isTdmaOptimal_iff (net : NetworkModel) (x : TdmaPlan net) :
    net.IsTdmaOptimal x ↔
      net.IsTdmaFeasible x ∧
        ∀ y, net.IsTdmaFeasible y → net.tdmaTotalEnergy x ≤ net.tdmaTotalEnergy y := Iff.rfl

theorem IsTdmaFeasible.tMTCD_pos {net : NetworkModel} {x : TdmaPlan net}
    (hx : net.IsTdmaFeasible x) (i : net.MTCG) (j : Fin (net.m i)) : 0 < x.tMTCD i j := by
  have hr := (net.D_pos i j).trans_le (hx.1 i j)
  rw [tdmaMtcdRate_def] at hr
  have hlog_nonneg : 0 ≤ Real.logb 2 (1 + net.gainMTCD i j * x.p i j / net.σSq) := by
    apply Real.logb_nonneg one_lt_two
    have hnum : 0 ≤ net.gainMTCD i j * x.p i j :=
      mul_nonneg (net.gainMTCD_pos i j).le (hx.2.2.2.2.1 i j).1
    linarith [div_nonneg hnum net.σSq_pos.le]
  by_contra hle
  have hnonpos : net.B * x.tMTCD i j *
      Real.logb 2 (1 + net.gainMTCD i j * x.p i j / net.σSq) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos net.B_pos.le (not_lt.mp hle)) hlog_nonneg
  linarith

theorem IsTdmaFeasible.tMTCG_pos {net : NetworkModel} {x : TdmaPlan net}
    (hx : net.IsTdmaFeasible x) (i : net.MTCG) : 0 < x.tMTCG i := by
  have hr := (net.mtcgPayload_pos i).trans_le (hx.2.1 i)
  rw [tdmaMtcgRate_def] at hr
  have hlog_nonneg : 0 ≤ Real.logb 2 (1 + net.gainBS i.1 i.2 * x.q i / net.σSq) := by
    apply Real.logb_nonneg one_lt_two
    have hnum : 0 ≤ net.gainBS i.1 i.2 * x.q i :=
      mul_nonneg (net.gainBS_pos i.1 i.2).le (hx.2.2.2.2.2.1 i).1
    linarith [div_nonneg hnum net.σSq_pos.le]
  by_contra hle
  have hnonpos : net.B * x.tMTCG i *
      Real.logb 2 (1 + net.gainBS i.1 i.2 * x.q i / net.σSq) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos net.B_pos.le (not_lt.mp hle)) hlog_nonneg
  linarith

/-- Perspective-transformed energy and time variables `(pHat, qHat, tMTCD, tMTCG)` for TDMA
resource allocation. -/
@[ext]
structure TdmaPerspPlan (net : NetworkModel) where
  /-- Scaled MTCD transmit energy `p_hat_j = t_j * p_j`. -/
  pHat : (i : net.MTCG) → Fin (net.m i) → ℝ
  /-- Scaled MTCG transmit energy `q_hat_i = t_{M+i} * q_i`. -/
  qHat : net.MTCG → ℝ
  /-- Individual MTCD transmission durations `t_1, ..., t_M`. -/
  tMTCD : (i : net.MTCG) → Fin (net.m i) → ℝ
  /-- Individual MTCG transmission durations `t_{M+1}, ..., t_{M+N}`. -/
  tMTCG : net.MTCG → ℝ

/-- Perspective-transformed TDMA objective function for fixed effective energy-harvesting sets
`S`. -/
noncomputable def tdmaPerspObj (net : NetworkModel) (S : net.MTCD → Finset net.MTCG)
    (y : TdmaPerspPlan net) : ℝ :=
  (∑ i : net.MTCG, ∑ j : Fin (net.m i), (y.pHat i j / net.η + y.tMTCD i j * net.PC)) +
    (∑ i : net.MTCG, (y.qHat i / net.ξ + y.tMTCG i * net.QC)) -
    ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ n ∈ S ⟨i, j⟩,
      y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n)

lemma tdmaPerspObj_def (net : NetworkModel) (S : net.MTCD → Finset net.MTCG)
    (y : TdmaPerspPlan net) :
    net.tdmaPerspObj S y =
      (∑ i : net.MTCG, ∑ j : Fin (net.m i), (y.pHat i j / net.η + y.tMTCD i j * net.PC)) +
        (∑ i : net.MTCG, (y.qHat i / net.ξ + y.tMTCG i * net.QC)) -
        ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ n ∈ S ⟨i, j⟩,
          y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n) := by rfl

/-- Feasibility predicate for the perspective-transformed TDMA problem with fixed sets `S` and
strictly positive time slots. -/
def IsTdmaPerspFeasible (net : NetworkModel) (S : net.MTCD → Finset net.MTCG)
    (y : TdmaPerspPlan net) : Prop :=
  (∀ i j, net.D i j ≤
    net.B * y.tMTCD i j *
      Real.logb 2 (1 + net.gainMTCD i j * y.pHat i j / (net.σSq * y.tMTCD i j))) ∧
  (∀ i, net.mtcgPayload i ≤
    net.B * y.tMTCG i *
      Real.logb 2 (1 + net.gainBS i.1 i.2 * y.qHat i / (net.σSq * y.tMTCG i))) ∧
  (∀ i j, y.pHat i j / net.η + y.tMTCD i j * net.PC ≤
    ∑ n ∈ S ⟨i, j⟩, y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n)) ∧
  (∀ i j, ∀ n ∈ S ⟨i, j⟩, net.eh.P₀ * y.tMTCG n ≤ net.gainCross n ⟨i, j⟩ * y.qHat n) ∧
  ((∑ i : net.MTCG, ∑ j : Fin (net.m i), y.tMTCD i j) + (∑ i : net.MTCG, y.tMTCG i) ≤ net.T) ∧
  (∀ i j, 0 ≤ y.pHat i j ∧ y.pHat i j ≤ net.Pmax i j * y.tMTCD i j) ∧
  (∀ i, 0 ≤ y.qHat i ∧ y.qHat i ≤ net.Qmax i * y.tMTCG i) ∧
  (∀ i j, 0 < y.tMTCD i j) ∧
  (∀ i, 0 < y.tMTCG i)

lemma isTdmaPerspFeasible_def (net : NetworkModel) (S : net.MTCD → Finset net.MTCG)
    (y : TdmaPerspPlan net) :
    net.IsTdmaPerspFeasible S y =
      ((∀ i j, net.D i j ≤
          net.B * y.tMTCD i j *
            Real.logb 2 (1 + net.gainMTCD i j * y.pHat i j / (net.σSq * y.tMTCD i j))) ∧
       (∀ i, net.mtcgPayload i ≤
          net.B * y.tMTCG i *
            Real.logb 2 (1 + net.gainBS i.1 i.2 * y.qHat i / (net.σSq * y.tMTCG i))) ∧
       (∀ i j, y.pHat i j / net.η + y.tMTCD i j * net.PC ≤
          ∑ n ∈ S ⟨i, j⟩,
            y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n)) ∧
       (∀ i j, ∀ n ∈ S ⟨i, j⟩, net.eh.P₀ * y.tMTCG n ≤ net.gainCross n ⟨i, j⟩ * y.qHat n) ∧
       ((∑ i : net.MTCG, ∑ j : Fin (net.m i), y.tMTCD i j) +
         (∑ i : net.MTCG, y.tMTCG i) ≤ net.T) ∧
       (∀ i j, 0 ≤ y.pHat i j ∧ y.pHat i j ≤ net.Pmax i j * y.tMTCD i j) ∧
       (∀ i, 0 ≤ y.qHat i ∧ y.qHat i ≤ net.Qmax i * y.tMTCG i) ∧
       (∀ i j, 0 < y.tMTCD i j) ∧
       (∀ i, 0 < y.tMTCG i)) := by rfl

@[simp]
lemma isTdmaPerspFeasible_iff (net : NetworkModel) (S : net.MTCD → Finset net.MTCG)
    (y : TdmaPerspPlan net) :
    net.IsTdmaPerspFeasible S y ↔
      (∀ i j, net.D i j ≤
          net.B * y.tMTCD i j *
            Real.logb 2 (1 + net.gainMTCD i j * y.pHat i j / (net.σSq * y.tMTCD i j))) ∧
      (∀ i, net.mtcgPayload i ≤
          net.B * y.tMTCG i *
            Real.logb 2 (1 + net.gainBS i.1 i.2 * y.qHat i / (net.σSq * y.tMTCG i))) ∧
      (∀ i j, y.pHat i j / net.η + y.tMTCD i j * net.PC ≤
          ∑ n ∈ S ⟨i, j⟩,
            y.tMTCG n * net.eh.smooth (net.gainCross n ⟨i, j⟩ * y.qHat n / y.tMTCG n)) ∧
      (∀ i j, ∀ n ∈ S ⟨i, j⟩, net.eh.P₀ * y.tMTCG n ≤ net.gainCross n ⟨i, j⟩ * y.qHat n) ∧
      ((∑ i : net.MTCG, ∑ j : Fin (net.m i), y.tMTCD i j) +
        (∑ i : net.MTCG, y.tMTCG i) ≤ net.T) ∧
      (∀ i j, 0 ≤ y.pHat i j ∧ y.pHat i j ≤ net.Pmax i j * y.tMTCD i j) ∧
      (∀ i, 0 ≤ y.qHat i ∧ y.qHat i ≤ net.Qmax i * y.tMTCG i) ∧
      (∀ i j, 0 < y.tMTCD i j) ∧
      (∀ i, 0 < y.tMTCG i) := Iff.rfl

/-! ### 5. Bridge to `Optimization.NonlinearProgram` -/

/-- Canonical embedding of `NomaPlan net` into `Optimization.NonlinearProgram` inequality slots
(`0 ≤ ineqCon j x`). -/
noncomputable def nomaToNonlinearProgram (net : NetworkModel) :
    Optimization.NonlinearProgram (NomaPlan net) Empty
      (net.MTCD ⊕ net.MTCG ⊕ net.MTCD ⊕ Unit ⊕ net.MTCD ⊕ net.MTCD ⊕ net.MTCG ⊕ net.MTCG ⊕
        net.MTCG ⊕ Fin net.K) where
  obj x := net.nomaTotalEnergy x
  eqCon := Empty.elim
  ineqCon j x := match j with
    | .inl d => net.nomaMtcdRate x d.1 d.2 - net.D d.1 d.2
    | .inr (.inl i) => net.nomaMtcgRate x i.1 i.2 - net.mtcgPayload i
    | .inr (.inr (.inl d)) => net.nomaHarvestedEnergy x d.1 d.2 - net.nomaMtcdEnergy x d.1 d.2
    | .inr (.inr (.inr (.inl _))) =>
        net.T - ((∑ i : net.MTCG, x.tMTCD i) + (∑ k : Fin net.K, x.tMTCG k))
    | .inr (.inr (.inr (.inr (.inl d)))) => x.p d.1 d.2
    | .inr (.inr (.inr (.inr (.inr (.inl d))))) => net.Pmax d.1 d.2 - x.p d.1 d.2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) => x.q i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))) => net.Qmax i - x.q i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))) => x.tMTCD i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))))) => x.tMTCG k

lemma nomaToNonlinearProgram_isFeasible_iff (net : NetworkModel) (x : NomaPlan net) :
    (net.nomaToNonlinearProgram).IsFeasible x ↔ net.IsNomaFeasible x := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, nomaToNonlinearProgram,
    isNomaFeasible_iff, Sum.forall, sub_nonneg, Sigma.forall, IsEmpty.forall_iff, true_and,
    forall_const, forall_and]
  tauto

/-- Canonical embedding of `TdmaPlan net` into `Optimization.NonlinearProgram` inequality slots
(`0 ≤ ineqCon j x`). -/
noncomputable def tdmaToNonlinearProgram (net : NetworkModel) :
    Optimization.NonlinearProgram (TdmaPlan net) Empty
      (net.MTCD ⊕ net.MTCG ⊕ net.MTCD ⊕ Unit ⊕ net.MTCD ⊕ net.MTCD ⊕ net.MTCG ⊕ net.MTCG ⊕
        net.MTCD ⊕ net.MTCG) where
  obj x := net.tdmaTotalEnergy x
  eqCon := Empty.elim
  ineqCon j x := match j with
    | .inl d => net.tdmaMtcdRate x d.1 d.2 - net.D d.1 d.2
    | .inr (.inl i) => net.tdmaMtcgRate x i - net.mtcgPayload i
    | .inr (.inr (.inl d)) => net.tdmaHarvestedEnergy x d.1 d.2 - net.tdmaMtcdEnergy x d.1 d.2
    | .inr (.inr (.inr (.inl _))) =>
        net.T - ((∑ i : net.MTCG, ∑ j : Fin (net.m i), x.tMTCD i j) +
          (∑ i : net.MTCG, x.tMTCG i))
    | .inr (.inr (.inr (.inr (.inl d)))) => x.p d.1 d.2
    | .inr (.inr (.inr (.inr (.inr (.inl d))))) => net.Pmax d.1 d.2 - x.p d.1 d.2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) => x.q i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))) => net.Qmax i - x.q i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl d)))))))) => x.tMTCD d.1 d.2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))) => x.tMTCG i

lemma tdmaToNonlinearProgram_isFeasible_iff (net : NetworkModel) (x : TdmaPlan net) :
    (net.tdmaToNonlinearProgram).IsFeasible x ↔ net.IsTdmaFeasible x := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, tdmaToNonlinearProgram,
    isTdmaFeasible_iff, Sum.forall, sub_nonneg, Sigma.forall, IsEmpty.forall_iff, true_and,
    forall_const, forall_and]
  tauto

end NetworkModel

end Papers.arxiv_1711_10776
