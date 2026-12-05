module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Wei Xu, Jianfeng Shi, Hao Xu,
   Ming Chen, "Association and Load Optimization with User Priorities in Load-Coupled
   Heterogeneous Networks", arXiv:1710.06587 (v1), https://arxiv.org/abs/1710.06587. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_06587.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Optimization.NonlinearProgramming.QuadraticTransform
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Inner-Cell Unequal Power Allocation (ICUPA): Perspective Concavity and KKT Uniqueness

Formalizes Section IV and Appendix E of Zhaohui Yang, Wei Xu, Jianfeng Shi, Hao Xu, and
Ming Chen, *Association and Load Optimization with User Priorities in Load-Coupled Heterogeneous
Networks* (`arXiv:1710.06587v1`).

## Main declarations

* `cellInterference`, `cellInterference_pos`, `cellSinr`, `sinr_eq_cellSinr`: per-user
  interference $I_{ij}$, SINR $\eta_{ij}$, and equivalence with `Model.sinr` for an active
  full-load BS $i \in \mathcal{A}$ (`FurEq2`, `Furmax1`).
* `IsCellPowerFeasible`, `IsCellPerspectiveFeasible`, `cellOriginalObj`, `cellPerspectiveRate`,
  `cellPerspectiveObj`: original per-cell power-allocation problem (`Furmax1`) and perspective-
  transformed problem (`Furmax2`) under $q_{ij} = y_{ij} p_{ij}$.
* `isCellPowerFeasible_iff_perspective`, `isCellPerspectiveFeasible_iff_power`,
  `cellOriginalObj_eq_affine_cellPerspectiveObj`: exact equivalence of feasible sets and positive
  affine equivalence between base-2 and natural-log objectives.
* `concaveOn_cellPerspectiveRate`, `concaveOn_cellPerspectiveObj`: joint concavity of
  $\bar g(y_{ij}, q_{ij})$ and the ICUPA objective (`Furmax2`a) via
  `Optimization.concaveOn_perspectiveLogRate`.
* `icupaLagrangian`, `hasDerivAt_icupaLagrangian_y`, `hasDerivAt_icupaLagrangian_q`,
  `icupaBarF`, `strictAntiOn_icupaBarF`, `icupaBarF_mem_Ioo`: Lagrangian $\mathcal{L}_3$
  (`FurAeq6`), its partial derivatives, auxiliary ratio $\bar f(x) = x / ((1 + x)\ln(1 + x))$
  (`FurKKT2`), its negative derivative, strict antitonicity on $(0, \infty)$, and range $(0, 1)$.
* `IsIcupaKKT`, `isIcupaKKT_iff_feasible_and_hasDerivAt_zero`, `icupa_kkt_multipliers_pos`,
  `icupa_kkt_power_eq`: KKT characterization via vanishing partial derivatives, positivity of
  multipliers $\psi_i, \phi_i > 0$, and closed-form power $q_{ij} = (\omega_j - \psi_i y_{ij}) /
  \phi_i$ (`FurKKT1`–`FurKKT4`).
* `icupaRootFn`, `strictAntiOn_icupaRootFn`, `existsUnique_icupaRootFn_zero`,
  `icupa_kkt_unique_solution`: strict antitonicity, unique root $\hat h_{ij}(\psi_i, \phi_i) \in
  (0, \omega_j / \psi_i)$, and uniqueness of the KKT solution (`FurKKT4_2`–`FurKKT4_5`).
* `icupaDualPsiStep`, `icupaDualPsiStep_eq_self`, `icupaDualPsiStep_eq_self_of_kkt`,
  `icupaDualPhiStep`, `icupaDualPhiStep_eq_self`, `icupaDualPhiStep_eq_self_of_kkt`: projected
  dual gradient updates and their KKT fixed-point properties (`FurKKT10`–`FurKKT11`).
* `exists_isIcupaKKT`: explicit symmetric two-user non-vacuity witness on `Fin 2`.

## Source correspondence

* Section IV (`FurEq1`, `FurEq2`, `Furmax1`, `Furmax2`, `FurAeq6`):
  `HetAssociationLong_arxiv_final.tex`, lines 548–626.
* Appendix E (`FurKKT1`, `FurKKT2`, `FurKKT3`, `FurKKT4`, `FurKKT4_2`, `FurKKT4_3`,
  `FurKKT4_3_1`, `FurKKT4_5`, `FurKKT4_6`, `FurKKT10`, `FurKKT11`):
  `HetAssociationLong_arxiv_final.tex`, lines 1213–1285.

## Formalization Notes

None (the summation index in `(Furmax1c)`, `(Furmax2c)`, `(FurAeq6)`, and `(FurKKT11)` is
written $i \in \mathcal{J}_i$ in the source TeX as a harmless typographical slip for
$j \in \mathcal{J}_i$, matching `(FurEq1)` and `(Furmax1b)`).
-/

namespace Papers.arxiv_1710_06587

public section

/-! ### Per-Cell Interference, SINR, and Perspective Reformulation (`FurEq1`–`Furmax2`) -/

/-- Interference-plus-noise denominator `I_{ij} = ∑_{k ∈ A \ {i}} p*_k g_{kj} + σ²` experienced
by user `j` associated with full-load BS `i ∈ A` (`Furmax1`, line 585). -/
noncomputable def cellInterference {ι κ : Type*} [DecidableEq ι]
    (params : HetNetParams ι κ) (activeSet : Finset ι) (pStar : ι → ℝ)
    (i : ι) (j : κ) : ℝ :=
  (∑ k ∈ activeSet.erase i, pStar k * params.gain k j) + params.noisePower

theorem cellInterference_def {ι κ : Type*} [DecidableEq ι]
    (params : HetNetParams ι κ) (activeSet : Finset ι) (pStar : ι → ℝ)
    (i : ι) (j : κ) :
    cellInterference params activeSet pStar i j =
      (∑ k ∈ activeSet.erase i, pStar k * params.gain k j) + params.noisePower := by
  delta cellInterference
  rfl

/-- `cellInterference` is strictly positive whenever `0 ≤ pStar k` for all `k ∈ activeSet`. -/
lemma cellInterference_pos {ι κ : Type*} [DecidableEq ι]
    (params : HetNetParams ι κ) (activeSet : Finset ι) {pStar : ι → ℝ}
    (hp : ∀ k ∈ activeSet, 0 ≤ pStar k) (i : ι) (j : κ) :
    0 < cellInterference params activeSet pStar i j := by
  rw [cellInterference_def]
  have hsum : 0 ≤ ∑ k ∈ activeSet.erase i, pStar k * params.gain k j := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    exact mul_nonneg (hp k (Finset.mem_of_mem_erase hk)) (le_of_lt (params.gain_pos k j))
  linarith [params.noisePower_pos]

/-- Per-user SINR `η_{ij} = p_{ij} g_{ij} / I_{ij}` in the inner-cell unequal power allocation
model (`FurEq2`, line 568). -/
noncomputable def cellSinr {ι κ : Type*} [DecidableEq ι]
    (params : HetNetParams ι κ) (activeSet : Finset ι) (pStar : ι → ℝ)
    (p_ij : ℝ) (i : ι) (j : κ) : ℝ :=
  p_ij * params.gain i j / cellInterference params activeSet pStar i j

theorem cellSinr_def {ι κ : Type*} [DecidableEq ι]
    (params : HetNetParams ι κ) (activeSet : Finset ι) (pStar : ι → ℝ)
    (p_ij : ℝ) (i : ι) (j : κ) :
    cellSinr params activeSet pStar p_ij i j =
      p_ij * params.gain i j / cellInterference params activeSet pStar i j := by
  delta cellSinr
  rfl

/-- Under full-load active set `activeSet = {k | dStar k = 1}` and zero power for inactive BSs,
the network SINR `sinr params dStar pAll i j` reduces to the per-cell SINR
`cellSinr params activeSet pStar p_ij i j` (`FurEq2`, lines 568–570). -/
theorem sinr_eq_cellSinr {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (params : HetNetParams ι κ) (activeSet : Finset ι)
    {i : ι} (hi : i ∈ activeSet)
    {dStar pAll pStar : ι → ℝ} {p_ij : ℝ}
    (hd_on : ∀ k ∈ activeSet, dStar k = 1)
    (hd_off : ∀ k ∉ activeSet, dStar k = 0)
    (hp_on : ∀ k ∈ activeSet.erase i, pAll k = pStar k)
    (hp_i : pAll i = p_ij) (j : κ) :
    sinr params dStar pAll i j = cellSinr params activeSet pStar p_ij i j := by
  rw [sinr_def, cellSinr_def, cellInterference_def, hp_i]
  have hfull :
      (∑ k ∈ Finset.univ, dStar k * pAll k * params.gain k j) =
        ∑ k ∈ activeSet, dStar k * pAll k * params.gain k j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ activeSet) fun k _ hknot ↦ ?_
    rw [hd_off k hknot, zero_mul, zero_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase activeSet _ hi] at hfull
  have herase :
      (∑ k ∈ Finset.univ.erase i, dStar k * pAll k * params.gain k j) =
        ∑ k ∈ activeSet.erase i, pStar k * params.gain k j := by
    rw [add_left_cancel hfull]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hd_on k (Finset.mem_of_mem_erase hk), hp_on k hk, one_mul]
  rw [herase]

/-- Feasibility predicate for the original per-cell power allocation problem (`Furmax1`b–d). -/
def IsCellPowerFeasible {γ : Type*} [Fintype γ] (pBudget : ℝ) (y p : γ → ℝ) : Prop :=
  (∀ j, 0 ≤ y j ∧ 0 ≤ p j) ∧ (∑ j, y j = 1) ∧ (∑ j, y j * p j = pBudget)

theorem isCellPowerFeasible_def {γ : Type*} [Fintype γ] (pBudget : ℝ) (y p : γ → ℝ) :
    IsCellPowerFeasible pBudget y p =
      ((∀ j, 0 ≤ y j ∧ 0 ≤ p j) ∧ (∑ j, y j = 1) ∧ (∑ j, y j * p j = pBudget)) := by
  delta IsCellPowerFeasible
  rfl

/-- Feasibility predicate for the perspective-transformed per-cell problem (`Furmax2`b–d). -/
def IsCellPerspectiveFeasible {γ : Type*} [Fintype γ] (pBudget : ℝ) (y q : γ → ℝ) : Prop :=
  (∀ j, 0 ≤ y j ∧ 0 ≤ q j) ∧ (∑ j, y j = 1) ∧ (∑ j, q j = pBudget)

theorem isCellPerspectiveFeasible_def {γ : Type*} [Fintype γ] (pBudget : ℝ) (y q : γ → ℝ) :
    IsCellPerspectiveFeasible pBudget y q =
      ((∀ j, 0 ≤ y j ∧ 0 ≤ q j) ∧ (∑ j, y j = 1) ∧ (∑ j, q j = pBudget)) := by
  delta IsCellPerspectiveFeasible
  rfl

/-- Original base-2 logarithmic utility objective of a single full-load cell (`Furmax1`a). -/
noncomputable def cellOriginalObj {γ : Type*} [Fintype γ]
    (K B : ℝ) (ω g I y p : γ → ℝ) : ℝ :=
  ∑ j, ω j * Real.logb 2 (K * B * y j * Real.logb 2 (1 + p j * g j / I j))

theorem cellOriginalObj_def {γ : Type*} [Fintype γ]
    (K B : ℝ) (ω g I y p : γ → ℝ) :
    cellOriginalObj K B ω g I y p =
      ∑ j, ω j * Real.logb 2 (K * B * y j * Real.logb 2 (1 + p j * g j / I j)) := by
  delta cellOriginalObj
  rfl

/-- Perspective rate function `ḡ(y, q) = y * ln(1 + q * g / (I * y))` (`Furmax2`, line 606). -/
noncomputable def cellPerspectiveRate (g I y q : ℝ) : ℝ :=
  y * Real.log (1 + q * g / (I * y))

theorem cellPerspectiveRate_def (g I y q : ℝ) :
    cellPerspectiveRate g I y q = y * Real.log (1 + q * g / (I * y)) := by
  delta cellPerspectiveRate
  rfl

/-- `cellPerspectiveRate` is strictly positive when `g, I, y, q > 0`. -/
lemma cellPerspectiveRate_pos {g I y q : ℝ} (hg : 0 < g) (hI : 0 < I) (hy : 0 < y) (hq : 0 < q) :
    0 < cellPerspectiveRate g I y q := by
  rw [cellPerspectiveRate_def]
  have hterm : 0 < q * g / (I * y) := by positivity
  exact mul_pos hy (Real.log_pos (by linarith))

/-- Natural-logarithm perspective objective of a single full-load cell (`Furmax2`a). -/
noncomputable def cellPerspectiveObj {γ : Type*} [Fintype γ]
    (ω g I y q : γ → ℝ) : ℝ :=
  ∑ j, ω j * Real.log (cellPerspectiveRate (g j) (I j) (y j) (q j))

theorem cellPerspectiveObj_def {γ : Type*} [Fintype γ]
    (ω g I y q : γ → ℝ) :
    cellPerspectiveObj ω g I y q =
      ∑ j, ω j * Real.log (cellPerspectiveRate (g j) (I j) (y j) (q j)) := by
  delta cellPerspectiveObj
  rfl

/-- Under strictly positive resource allocations `y j > 0`, feasibility in `(y, p)` (`Furmax1`b–d)
is equivalent to feasibility in `(y, q)` with `q j = y j * p j` (`Furmax2`b–d). -/
theorem isCellPowerFeasible_iff_perspective {γ : Type*} [Fintype γ]
    {pBudget : ℝ} {y p : γ → ℝ} (hy : ∀ j, 0 < y j) :
    IsCellPowerFeasible pBudget y p ↔
      IsCellPerspectiveFeasible pBudget y (fun j ↦ y j * p j) := by
  rw [isCellPowerFeasible_def, isCellPerspectiveFeasible_def]
  refine and_congr_left' (forall_congr' fun j ↦ and_congr_right' ?_)
  exact ⟨fun hp ↦ mul_nonneg (le_of_lt (hy j)) hp,
    fun hqp ↦ nonneg_of_mul_nonneg_right hqp (hy j)⟩

/-- Inverse change of variables `p j = q j / y j` between `(y, q)` and `(y, p)` for `y j > 0`. -/
theorem isCellPerspectiveFeasible_iff_power {γ : Type*} [Fintype γ]
    {pBudget : ℝ} {y q : γ → ℝ} (hy : ∀ j, 0 < y j) :
    IsCellPerspectiveFeasible pBudget y q ↔
      IsCellPowerFeasible pBudget y (fun j ↦ q j / y j) := by
  rw [isCellPerspectiveFeasible_def, isCellPowerFeasible_def]
  have hmul : ∀ j, y j * (q j / y j) = q j := fun j ↦ mul_div_cancel₀ _ (ne_of_gt (hy j))
  simp only [hmul]
  refine and_congr_left' (forall_congr' fun j ↦ and_congr_right' ?_)
  exact ⟨fun hq ↦ div_nonneg hq (le_of_lt (hy j)),
    fun hdiv ↦ (div_nonneg_iff.mp hdiv).elim (fun h ↦ h.1) (fun h ↦ by linarith [hy j])⟩

/-- Positive affine equivalence between the base-2 objective `cellOriginalObj` (`Furmax1`a) and
the natural-log perspective objective `cellPerspectiveObj` (`Furmax2`a) under `q j = y j * p j`. -/
theorem cellOriginalObj_eq_affine_cellPerspectiveObj {γ : Type*} [Fintype γ]
    {K B : ℝ} (hK : 0 < K) (hB : 0 < B) {ω g I y p : γ → ℝ}
    (hg : ∀ j, 0 < g j) (hI : ∀ j, 0 < I j) (hy : ∀ j, 0 < y j) (hp : ∀ j, 0 < p j) :
    cellOriginalObj K B ω g I y p =
      (cellPerspectiveObj ω g I y (fun j ↦ y j * p j) +
        (∑ j, ω j) * Real.log (K * B / Real.log 2)) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hconst : 0 < K * B / Real.log 2 := by positivity
  rw [cellOriginalObj_def, cellPerspectiveObj_def, Finset.sum_mul, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hyj : y j ≠ 0 := ne_of_gt (hy j)
  have hIj : I j ≠ 0 := ne_of_gt (hI j)
  have hsinr : p j * g j / I j = (y j * p j) * g j / (I j * y j) := by
    field_simp
  have hrate_pos : 0 < cellPerspectiveRate (g j) (I j) (y j) (y j * p j) :=
    cellPerspectiveRate_pos (hg j) (hI j) (hy j) (mul_pos (hy j) (hp j))
  have harg :
      K * B * y j * Real.logb 2 (1 + p j * g j / I j) =
        (K * B / Real.log 2) * cellPerspectiveRate (g j) (I j) (y j) (y j * p j) := by
    rw [hsinr, Real.logb, cellPerspectiveRate_def]
    ring
  rw [Real.logb, harg, Real.log_mul (ne_of_gt hconst) (ne_of_gt hrate_pos)]
  ring

/-! ### Joint Concavity of Perspective Rate and ICUPA Objective (`Furmax2`a, lines 604–610) -/

private lemma cellPerspectiveRate_eq_mul_perspectiveLogRate
    {g I y q : ℝ} (hy : y ≠ 0) :
    cellPerspectiveRate g I y q = Real.log 2 * Optimization.perspectiveLogRate (g / I) y q := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [cellPerspectiveRate_def, Optimization.perspectiveLogRate_apply, Real.logb]
  have harg : 1 + q * g / (I * y) = 1 + g / I * q / y := by
    field_simp
  rw [harg]
  field_simp

/-- Joint concavity of `(y, q) ↦ cellPerspectiveRate g I y q` on `{(y, q) | 0 < y ∧ 0 ≤ q}`
(`Furmax2`, line 607), derived from `Optimization.concaveOn_perspectiveLogRate`. -/
theorem concaveOn_cellPerspectiveRate {g I : ℝ} (hg : 0 < g) (hI : 0 < I) :
    ConcaveOn ℝ {q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2} (fun q ↦ cellPerspectiveRate g I q.1 q.2) := by
  have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  have hbase := Optimization.concaveOn_perspectiveLogRate (div_nonneg (le_of_lt hg) (le_of_lt hI))
  refine ⟨hbase.1, ?_⟩
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  have hcomb := hbase.1 hq₁ hq₂ ha hb hab
  dsimp only
  rw [cellPerspectiveRate_eq_mul_perspectiveLogRate (ne_of_gt hq₁.1),
    cellPerspectiveRate_eq_mul_perspectiveLogRate (ne_of_gt hq₂.1),
    cellPerspectiveRate_eq_mul_perspectiveLogRate (ne_of_gt hcomb.1)]
  have hineq := hbase.2 hq₁ hq₂ ha hb hab
  simp only [smul_eq_mul] at hineq ⊢
  nlinarith

/-- Joint concavity of `(y, q) ↦ cellPerspectiveObj ω g I y q` on
`{(y, q) | ∀ j, 0 < y j ∧ 0 < q j}` (`Furmax2`a, lines 608–610) as a nonnegative weighted sum of
concave nondecreasing `Real.log` composed with concave positive `cellPerspectiveRate`. -/
theorem concaveOn_cellPerspectiveObj {γ : Type*} [Fintype γ]
    {ω g I : γ → ℝ} (hω : ∀ j, 0 < ω j) (hg : ∀ j, 0 < g j) (hI : ∀ j, 0 < I j) :
    ConcaveOn ℝ {yq : (γ → ℝ) × (γ → ℝ) | ∀ j, 0 < yq.1 j ∧ 0 < yq.2 j}
      (fun yq ↦ cellPerspectiveObj ω g I yq.1 yq.2) := by
  have hconv : Convex ℝ {yq : (γ → ℝ) × (γ → ℝ) | ∀ j, 0 < yq.1 j ∧ 0 < yq.2 j} := by
    intro yq₁ hyq₁ yq₂ hyq₂ a b ha hb hab j
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      rw [hab, zero_smul, one_smul, zero_add]
      exact hyq₂ j
    · exact ⟨by change 0 < a * yq₁.1 j + b * yq₂.1 j; nlinarith [(hyq₁ j).1, (hyq₂ j).1],
        by change 0 < a * yq₁.2 j + b * yq₂.2 j; nlinarith [(hyq₁ j).2, (hyq₂ j).2]⟩
  refine ⟨hconv, ?_⟩
  intro yq₁ hyq₁ yq₂ hyq₂ a b ha hb hab
  simp only [cellPerspectiveObj_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set r₁ := cellPerspectiveRate (g j) (I j) (yq₁.1 j) (yq₁.2 j)
  set r₂ := cellPerspectiveRate (g j) (I j) (yq₂.1 j) (yq₂.2 j)
  set r₁₂ := cellPerspectiveRate (g j) (I j) ((a • yq₁ + b • yq₂).1 j) ((a • yq₁ + b • yq₂).2 j)
  have hr₁ : 0 < r₁ := cellPerspectiveRate_pos (hg j) (hI j) (hyq₁ j).1 (hyq₁ j).2
  have hr₂ : 0 < r₂ := cellPerspectiveRate_pos (hg j) (hI j) (hyq₂ j).1 (hyq₂ j).2
  have hr_comb_pos : 0 < a * r₁ + b * r₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      rw [hab]
      simpa using hr₂
    · nlinarith
  have hrate_conc : a * r₁ + b * r₂ ≤ r₁₂ := by
    have hq₁ : (yq₁.1 j, yq₁.2 j) ∈ {q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2} :=
      ⟨(hyq₁ j).1, le_of_lt (hyq₁ j).2⟩
    have hq₂ : (yq₂.1 j, yq₂.2 j) ∈ {q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2} :=
      ⟨(hyq₂ j).1, le_of_lt (hyq₂ j).2⟩
    have h := (concaveOn_cellPerspectiveRate (hg j) (hI j)).2 hq₁ hq₂ ha hb hab
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at h
    exact h
  have hlog_conc := strictConcaveOn_log_Ioi.concaveOn.2 hr₁ hr₂ ha hb hab
  simp only [smul_eq_mul] at hlog_conc
  have hlog_mono : Real.log (a * r₁ + b * r₂) ≤ Real.log r₁₂ :=
    Real.log_le_log hr_comb_pos hrate_conc
  have hstep : a * Real.log r₁ + b * Real.log r₂ ≤ Real.log r₁₂ := le_trans hlog_conc hlog_mono
  have hmul : ω j * (a * Real.log r₁ + b * Real.log r₂) ≤ ω j * Real.log r₁₂ :=
    mul_le_mul_of_nonneg_left hstep (le_of_lt (hω j))
  linarith

/-! ### Lagrangian, Auxiliary Function `f̄`, and KKT Conditions (`FurAeq6`, `FurKKT1`–`FurKKT4`) -/

/-- Lagrange function `L₃(y_i, q_i, ψ_i, φ_i)` for the convex ICUPA subproblem (`FurAeq6`). -/
noncomputable def icupaLagrangian {γ : Type*} [Fintype γ]
    (ω g I : γ → ℝ) (pBudget : ℝ) (y q : γ → ℝ) (ψ φ : ℝ) : ℝ :=
  cellPerspectiveObj ω g I y q - ψ * ((∑ j, y j) - 1) - φ * ((∑ j, q j) - pBudget)

theorem icupaLagrangian_def {γ : Type*} [Fintype γ]
    (ω g I : γ → ℝ) (pBudget : ℝ) (y q : γ → ℝ) (ψ φ : ℝ) :
    icupaLagrangian ω g I pBudget y q ψ φ =
      cellPerspectiveObj ω g I y q - ψ * ((∑ j, y j) - 1) - φ * ((∑ j, q j) - pBudget) := by
  delta icupaLagrangian
  rfl

/-- Auxiliary function `f̄(x) = x / ((1 + x) ln(1 + x))` for `x > 0` (`FurKKT2`, line 1234). -/
noncomputable def icupaBarF (x : ℝ) : ℝ :=
  x / ((1 + x) * Real.log (1 + x))

theorem icupaBarF_def (x : ℝ) :
    icupaBarF x = x / ((1 + x) * Real.log (1 + x)) := by
  delta icupaBarF
  rfl

/-- Derivative `f̄'(x) = (ln(1 + x) - x) / ((1 + x)² ln²(1 + x))` for `x > 0` (`FurKKT2`). -/
theorem hasDerivAt_icupaBarF {x : ℝ} (hx : 0 < x) :
    HasDerivAt icupaBarF
      ((Real.log (1 + x) - x) / ((1 + x) ^ 2 * (Real.log (1 + x)) ^ 2)) x := by
  have h1x : 0 < 1 + x := by linarith
  have hlog : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  have hd1 : HasDerivAt (fun t ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  have hdlog : HasDerivAt (fun t ↦ Real.log (1 + t)) ((1 + x)⁻¹ * 1) x :=
    (Real.hasDerivAt_log (ne_of_gt h1x)).comp x hd1
  have hdden : HasDerivAt (fun t ↦ (1 + t) * Real.log (1 + t))
      (1 * Real.log (1 + x) + (1 + x) * ((1 + x)⁻¹ * 1)) x :=
    hd1.mul hdlog
  have hquot : HasDerivAt (fun t ↦ t / ((1 + t) * Real.log (1 + t)))
      ((1 * ((1 + x) * Real.log (1 + x)) -
        x * (1 * Real.log (1 + x) + (1 + x) * ((1 + x)⁻¹ * 1))) /
        ((1 + x) * Real.log (1 + x)) ^ 2) x :=
    (hasDerivAt_id x).div hdden (mul_ne_zero (ne_of_gt h1x) (ne_of_gt hlog))
  rw [show icupaBarF = fun t ↦ t / ((1 + t) * Real.log (1 + t)) from funext icupaBarF_def]
  convert hquot using 1
  have h1x_ne : 1 + x ≠ 0 := ne_of_gt h1x
  have hlog_ne : Real.log (1 + x) ≠ 0 := ne_of_gt hlog
  field_simp
  ring

/-- `icupaBarF` is strictly decreasing on `(0, ∞)` (`FurKKT2`, line 1239). -/
theorem strictAntiOn_icupaBarF : StrictAntiOn icupaBarF (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    have hx' : 0 < x := hx
    exact (hasDerivAt_icupaBarF hx').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : 0 < x := hx
    have h1x : 0 < 1 + x := by linarith
    have hlog : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
    rw [(hasDerivAt_icupaBarF hx').deriv]
    refine div_neg_of_neg_of_pos ?_ (mul_pos (sq_pos_of_pos h1x) (sq_pos_of_pos hlog))
    have hlt := Real.log_lt_sub_one_of_pos h1x (by linarith)
    linarith

/-- For every `x > 0`, `icupaBarF x ∈ (0, 1)` (`FurKKT2`, lines 1240 & 1247). -/
theorem icupaBarF_mem_Ioo {x : ℝ} (hx : 0 < x) : icupaBarF x ∈ Set.Ioo 0 1 := by
  have h1x : 0 < 1 + x := by linarith
  have hlog : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  rw [Set.mem_Ioo, icupaBarF_def]
  refine ⟨div_pos hx (mul_pos h1x hlog), ?_⟩
  rw [div_lt_one (mul_pos h1x hlog)]
  let F : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - t
  have hF_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (1 * Real.log (1 + t) + (1 + t) * ((1 + t)⁻¹ * 1) - 1) t := by
    intro t ht
    have ht' : 0 < t := ht
    have hd1 : HasDerivAt (fun s ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hdlog : HasDerivAt (fun s ↦ Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log (by linarith)).comp t hd1
    exact (hd1.mul hdlog).sub (hasDerivAt_id t)
  have hF_cont : ContinuousOn F (Set.Ici 0) := by
    intro t ht
    have ht' : 0 ≤ t := ht
    have hd1 : HasDerivAt (fun s ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hdlog : HasDerivAt (fun s ↦ Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log (by linarith)).comp t hd1
    exact ((hd1.mul hdlog).sub (hasDerivAt_id t)).continuousAt.continuousWithinAt
  have hF_mono : StrictMonoOn F (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hF_cont ?_
    intro t ht
    rw [interior_Ici] at ht
    have ht' : 0 < t := ht
    rw [(hF_deriv t ht').deriv]
    have h1t_ne : 1 + t ≠ 0 := by linarith
    have hsimp : 1 * Real.log (1 + t) + (1 + t) * ((1 + t)⁻¹ * 1) - 1 = Real.log (1 + t) := by
      field_simp
      ring
    rw [hsimp]
    exact Real.log_pos (by linarith)
  have hF0_lt := hF_mono (le_refl 0) (le_of_lt hx) hx
  have hF0 : F 0 = 0 := by simp [F]
  dsimp [F] at hF0_lt
  linarith

/-- KKT optimality conditions for the convex ICUPA problem (`FurKKT1`a–b together with positive
interior primal feasibility `0 < y j`, `0 < q j`). -/
def IsIcupaKKT {γ : Type*} [Fintype γ]
    (ω g I : γ → ℝ) (pBudget : ℝ) (y q : γ → ℝ) (ψ φ : ℝ) : Prop :=
  (∀ j, 0 < y j ∧ 0 < q j) ∧
  (∑ j, y j = 1) ∧
  (∑ j, q j = pBudget) ∧
  (∀ j, ω j / y j -
    ω j * q j * g j /
      (I j * y j ^ 2 * (1 + q j * g j / (I j * y j)) *
        Real.log (1 + q j * g j / (I j * y j))) - ψ = 0) ∧
  (∀ j, ω j * g j /
    (I j * y j * (1 + q j * g j / (I j * y j)) *
      Real.log (1 + q j * g j / (I j * y j))) - φ = 0)

theorem isIcupaKKT_def {γ : Type*} [Fintype γ]
    (ω g I : γ → ℝ) (pBudget : ℝ) (y q : γ → ℝ) (ψ φ : ℝ) :
    IsIcupaKKT ω g I pBudget y q ψ φ =
      ((∀ j, 0 < y j ∧ 0 < q j) ∧
       (∑ j, y j = 1) ∧
       (∑ j, q j = pBudget) ∧
       (∀ j, ω j / y j -
         ω j * q j * g j /
           (I j * y j ^ 2 * (1 + q j * g j / (I j * y j)) *
             Real.log (1 + q j * g j / (I j * y j))) - ψ = 0) ∧
       (∀ j, ω j * g j /
         (I j * y j * (1 + q j * g j / (I j * y j)) *
           Real.log (1 + q j * g j / (I j * y j))) - φ = 0)) := by
  delta IsIcupaKKT
  rfl

/-- Any KKT point satisfies `IsCellPerspectiveFeasible`. -/
lemma isIcupaKKT_feasible {γ : Type*} [Fintype γ]
    {ω g I : γ → ℝ} {pBudget : ℝ} {y q : γ → ℝ} {ψ φ : ℝ}
    (hkkt : IsIcupaKKT ω g I pBudget y q ψ φ) :
    IsCellPerspectiveFeasible pBudget y q := by
  rw [isIcupaKKT_def] at hkkt
  rcases hkkt with ⟨hpos, hy1, hq1, _, _⟩
  exact ⟨fun j ↦ ⟨le_of_lt (hpos j).1, le_of_lt (hpos j).2⟩, hy1, hq1⟩

/-- Partial derivative of the ICUPA Lagrangian `icupaLagrangian` with respect to resource share
`y j₀` at an interior point (`FurAeq6`, `FurKKT1`a). -/
theorem hasDerivAt_icupaLagrangian_y {γ : Type*} [Fintype γ] [DecidableEq γ]
    {ω g I : γ → ℝ} {pBudget : ℝ} {y q : γ → ℝ} {ψ φ : ℝ} {j₀ : γ}
    (hω : 0 < ω j₀) (hg : 0 < g j₀) (hI : 0 < I j₀) (hy : 0 < y j₀) (hq : 0 < q j₀) :
    HasDerivAt (fun t : ℝ ↦ icupaLagrangian ω g I pBudget (Function.update y j₀ t) q ψ φ)
      (ω j₀ / y j₀ -
        ω j₀ * q j₀ * g j₀ /
          (I j₀ * y j₀ ^ 2 * (1 + q j₀ * g j₀ / (I j₀ * y j₀)) *
            Real.log (1 + q j₀ * g j₀ / (I j₀ * y j₀))) - ψ) (y j₀) := by
  let restObj : ℝ :=
    ∑ j ∈ Finset.univ.erase j₀, ω j * Real.log (cellPerspectiveRate (g j) (I j) (y j) (q j))
  let restY : ℝ := ∑ j ∈ Finset.univ.erase j₀, y j
  let C : ℝ := restObj - ψ * (restY - 1) - φ * ((∑ j, q j) - pBudget)
  have hω_ne : ω j₀ ≠ 0 := ne_of_gt hω
  have hfn :
      (fun t : ℝ ↦ icupaLagrangian ω g I pBudget (Function.update y j₀ t) q ψ φ) =
        fun t : ℝ ↦
          ω j₀ * (Real.log (cellPerspectiveRate (g j₀) (I j₀) t (q j₀)) -
            (ψ / ω j₀) * t) + C := by
    ext t
    rw [icupaLagrangian_def, cellPerspectiveObj_def]
    have hsumObj :
        (∑ j, ω j *
          Real.log (cellPerspectiveRate (g j) (I j) (Function.update y j₀ t j) (q j))) =
          ω j₀ * Real.log (cellPerspectiveRate (g j₀) (I j₀) t (q j₀)) + restObj := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hsumY : (∑ j, Function.update y j₀ t j) = t + restY := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hsumObj, hsumY]
    dsimp only [C]
    field_simp
    ring
  rw [hfn]
  have hx : 0 < q j₀ * g j₀ / (I j₀ * y j₀) := by positivity
  have h1x : 0 < 1 + q j₀ * g j₀ / (I j₀ * y j₀) := by linarith
  have hlog : 0 < Real.log (1 + q j₀ * g j₀ / (I j₀ * y j₀)) := Real.log_pos (by linarith)
  have hrate_pos : 0 < cellPerspectiveRate (g j₀) (I j₀) (y j₀) (q j₀) :=
    cellPerspectiveRate_pos hg hI hy hq
  have hden : HasDerivAt (fun t : ℝ ↦ I j₀ * t) (I j₀ * 1) (y j₀) :=
    (hasDerivAt_id (y j₀)).const_mul (I j₀)
  have hquot :
      HasDerivAt (fun t : ℝ ↦ q j₀ * g j₀ / (I j₀ * t))
        ((0 * (I j₀ * y j₀) - q j₀ * g j₀ * (I j₀ * 1)) / (I j₀ * y j₀) ^ 2) (y j₀) :=
    (hasDerivAt_const (y j₀) (q j₀ * g j₀)).div hden (by positivity)
  have harg :
      HasDerivAt (fun t : ℝ ↦ 1 + q j₀ * g j₀ / (I j₀ * t))
        ((0 * (I j₀ * y j₀) - q j₀ * g j₀ * (I j₀ * 1)) / (I j₀ * y j₀) ^ 2) (y j₀) :=
    hquot.const_add 1
  have hlog_arg := (Real.hasDerivAt_log (ne_of_gt h1x)).comp (y j₀) harg
  have hrate :
      HasDerivAt (fun t : ℝ ↦ cellPerspectiveRate (g j₀) (I j₀) t (q j₀))
        (1 * Real.log (1 + q j₀ * g j₀ / (I j₀ * y j₀)) +
          y j₀ * ((1 + q j₀ * g j₀ / (I j₀ * y j₀))⁻¹ *
            ((0 * (I j₀ * y j₀) - q j₀ * g j₀ * (I j₀ * 1)) / (I j₀ * y j₀) ^ 2)))
        (y j₀) := by
    rw [show (fun t : ℝ ↦ cellPerspectiveRate (g j₀) (I j₀) t (q j₀)) =
      fun t : ℝ ↦ t * Real.log (1 + q j₀ * g j₀ / (I j₀ * t))
      from funext fun t ↦ cellPerspectiveRate_def (g j₀) (I j₀) t (q j₀)]
    exact (hasDerivAt_id (y j₀)).mul hlog_arg
  have hlog_rate := (Real.hasDerivAt_log (ne_of_gt hrate_pos)).comp (y j₀) hrate
  have hpsi : HasDerivAt (fun t : ℝ ↦ (ψ / ω j₀) * t) ((ψ / ω j₀) * 1) (y j₀) :=
    (hasDerivAt_id (y j₀)).const_mul (ψ / ω j₀)
  have htot :
      HasDerivAt
        (fun t : ℝ ↦
          ω j₀ * (Real.log (cellPerspectiveRate (g j₀) (I j₀) t (q j₀)) -
            (ψ / ω j₀) * t) + C)
        (ω j₀ * ((cellPerspectiveRate (g j₀) (I j₀) (y j₀) (q j₀))⁻¹ *
          (1 * Real.log (1 + q j₀ * g j₀ / (I j₀ * y j₀)) +
            y j₀ * ((1 + q j₀ * g j₀ / (I j₀ * y j₀))⁻¹ *
              ((0 * (I j₀ * y j₀) - q j₀ * g j₀ * (I j₀ * 1)) / (I j₀ * y j₀) ^ 2))) -
          (ψ / ω j₀) * 1))
        (y j₀) :=
    ((hlog_rate.sub hpsi).const_mul (ω j₀)).add_const C
  convert htot using 1
  rw [cellPerspectiveRate_def]
  have hy_ne : y j₀ ≠ 0 := ne_of_gt hy
  have hI_ne : I j₀ ≠ 0 := ne_of_gt hI
  have h1x_ne : 1 + q j₀ * g j₀ / (I j₀ * y j₀) ≠ 0 := ne_of_gt h1x
  set L := Real.log (1 + q j₀ * g j₀ / (I j₀ * y j₀))
  have hL : L ≠ 0 := ne_of_gt hlog
  field_simp
  ring

/-- Partial derivative of the ICUPA Lagrangian `icupaLagrangian` with respect to auxiliary power
`q j₀` at an interior point (`FurAeq6`, `FurKKT1`b). -/
theorem hasDerivAt_icupaLagrangian_q {γ : Type*} [Fintype γ] [DecidableEq γ]
    {ω g I : γ → ℝ} {pBudget : ℝ} {y q : γ → ℝ} {ψ φ : ℝ} {j₀ : γ}
    (hω : 0 < ω j₀) (hg : 0 < g j₀) (hI : 0 < I j₀) (hy : 0 < y j₀) (hq : 0 < q j₀) :
    HasDerivAt (fun t : ℝ ↦ icupaLagrangian ω g I pBudget y (Function.update q j₀ t) ψ φ)
      (ω j₀ * g j₀ /
        (I j₀ * y j₀ * (1 + q j₀ * g j₀ / (I j₀ * y j₀)) *
          Real.log (1 + q j₀ * g j₀ / (I j₀ * y j₀))) - φ) (q j₀) := by
  let restObj : ℝ :=
    ∑ j ∈ Finset.univ.erase j₀, ω j * Real.log (cellPerspectiveRate (g j) (I j) (y j) (q j))
  let restQ : ℝ := ∑ j ∈ Finset.univ.erase j₀, q j
  let C : ℝ := restObj - ψ * ((∑ j, y j) - 1) - φ * (restQ - pBudget)
  have hω_ne : ω j₀ ≠ 0 := ne_of_gt hω
  have hfn :
      (fun t : ℝ ↦ icupaLagrangian ω g I pBudget y (Function.update q j₀ t) ψ φ) =
        fun t : ℝ ↦
          ω j₀ * (Real.log (cellPerspectiveRate (g j₀) (I j₀) (y j₀) t) -
            (φ / ω j₀) * t) + C := by
    ext t
    rw [icupaLagrangian_def, cellPerspectiveObj_def]
    have hsumObj :
        (∑ j, ω j *
          Real.log (cellPerspectiveRate (g j) (I j) (y j) (Function.update q j₀ t j))) =
          ω j₀ * Real.log (cellPerspectiveRate (g j₀) (I j₀) (y j₀) t) + restObj := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hsumQ : (∑ j, Function.update q j₀ t j) = t + restQ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hsumObj, hsumQ]
    dsimp only [C]
    field_simp
    ring
  rw [hfn]
  have hx : 0 < q j₀ * g j₀ / (I j₀ * y j₀) := by positivity
  have h1x : 0 < 1 + q j₀ * g j₀ / (I j₀ * y j₀) := by linarith
  have hlog : 0 < Real.log (1 + q j₀ * g j₀ / (I j₀ * y j₀)) := Real.log_pos (by linarith)
  have hrate_pos : 0 < cellPerspectiveRate (g j₀) (I j₀) (y j₀) (q j₀) :=
    cellPerspectiveRate_pos hg hI hy hq
  have harg :
      HasDerivAt (fun t : ℝ ↦ 1 + t * g j₀ / (I j₀ * y j₀))
        (1 * g j₀ / (I j₀ * y j₀)) (q j₀) :=
    (((hasDerivAt_id (q j₀)).mul_const (g j₀)).div_const (I j₀ * y j₀)).const_add 1
  have hlog_arg := (Real.hasDerivAt_log (ne_of_gt h1x)).comp (q j₀) harg
  have hrate :
      HasDerivAt (fun t : ℝ ↦ cellPerspectiveRate (g j₀) (I j₀) (y j₀) t)
        (y j₀ * ((1 + q j₀ * g j₀ / (I j₀ * y j₀))⁻¹ * (1 * g j₀ / (I j₀ * y j₀))))
        (q j₀) := by
    rw [show (fun t : ℝ ↦ cellPerspectiveRate (g j₀) (I j₀) (y j₀) t) =
      fun t : ℝ ↦ y j₀ * Real.log (1 + t * g j₀ / (I j₀ * y j₀))
      from funext fun t ↦ cellPerspectiveRate_def (g j₀) (I j₀) (y j₀) t]
    exact hlog_arg.const_mul (y j₀)
  have hlog_rate := (Real.hasDerivAt_log (ne_of_gt hrate_pos)).comp (q j₀) hrate
  have hphi : HasDerivAt (fun t : ℝ ↦ (φ / ω j₀) * t) ((φ / ω j₀) * 1) (q j₀) :=
    (hasDerivAt_id (q j₀)).const_mul (φ / ω j₀)
  have htot :
      HasDerivAt
        (fun t : ℝ ↦
          ω j₀ * (Real.log (cellPerspectiveRate (g j₀) (I j₀) (y j₀) t) -
            (φ / ω j₀) * t) + C)
        (ω j₀ * ((cellPerspectiveRate (g j₀) (I j₀) (y j₀) (q j₀))⁻¹ *
          (y j₀ * ((1 + q j₀ * g j₀ / (I j₀ * y j₀))⁻¹ * (1 * g j₀ / (I j₀ * y j₀)))) -
          (φ / ω j₀) * 1))
        (q j₀) :=
    ((hlog_rate.sub hphi).const_mul (ω j₀)).add_const C
  convert htot using 1
  rw [cellPerspectiveRate_def]
  have hy_ne : y j₀ ≠ 0 := ne_of_gt hy
  have hI_ne : I j₀ ≠ 0 := ne_of_gt hI
  have h1x_ne : 1 + q j₀ * g j₀ / (I j₀ * y j₀) ≠ 0 := ne_of_gt h1x
  set L := Real.log (1 + q j₀ * g j₀ / (I j₀ * y j₀))
  have hL : L ≠ 0 := ne_of_gt hlog
  field_simp

/-- Positive-domain characterization of `IsIcupaKKT`: `(y, q)` satisfies `IsIcupaKKT` if and only
if it is strictly positive and `IsCellPerspectiveFeasible`, and both partial derivatives of
`icupaLagrangian` vanish at `(y, q)` (`FurKKT1`). -/
theorem isIcupaKKT_iff_feasible_and_hasDerivAt_zero {γ : Type*} [Fintype γ] [DecidableEq γ]
    {ω g I : γ → ℝ} {pBudget : ℝ} {y q : γ → ℝ} {ψ φ : ℝ}
    (hω : ∀ j, 0 < ω j) (hg : ∀ j, 0 < g j) (hI : ∀ j, 0 < I j) :
    IsIcupaKKT ω g I pBudget y q ψ φ ↔
      IsCellPerspectiveFeasible pBudget y q ∧
      (∀ j, 0 < y j ∧ 0 < q j) ∧
      (∀ j, HasDerivAt
        (fun t : ℝ ↦ icupaLagrangian ω g I pBudget (Function.update y j t) q ψ φ) 0 (y j)) ∧
      (∀ j, HasDerivAt
        (fun t : ℝ ↦ icupaLagrangian ω g I pBudget y (Function.update q j t) ψ φ) 0 (q j)) := by
  constructor
  · intro hkkt
    have hfeas := isIcupaKKT_feasible hkkt
    rw [isIcupaKKT_def] at hkkt
    rcases hkkt with ⟨hpos, _, _, hstatY, hstatQ⟩
    refine ⟨hfeas, hpos, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hdy := hasDerivAt_icupaLagrangian_y (pBudget := pBudget) (ψ := ψ) (φ := φ)
        (hω j) (hg j) (hI j) (hpos j).1 (hpos j).2
      rwa [hstatY j] at hdy
    · have hdq := hasDerivAt_icupaLagrangian_q (pBudget := pBudget) (ψ := ψ) (φ := φ)
        (hω j) (hg j) (hI j) (hpos j).1 (hpos j).2
      rwa [hstatQ j] at hdq
  · rintro ⟨hfeas, hpos, hdy, hdq⟩
    rw [isCellPerspectiveFeasible_def] at hfeas
    rcases hfeas with ⟨_, hy1, hq1⟩
    rw [isIcupaKKT_def]
    refine ⟨hpos, hy1, hq1, fun j ↦ ?_, fun j ↦ ?_⟩
    · exact (hasDerivAt_icupaLagrangian_y (pBudget := pBudget) (ψ := ψ) (φ := φ)
        (hω j) (hg j) (hI j) (hpos j).1 (hpos j).2).unique (hdy j)
    · exact (hasDerivAt_icupaLagrangian_q (pBudget := pBudget) (ψ := ψ) (φ := φ)
        (hω j) (hg j) (hI j) (hpos j).1 (hpos j).2).unique (hdq j)

/-- Rewrite of the `y_{ij}` KKT stationarity equation (`FurKKT1`a) in terms of `icupaBarF`
(`FurKKT2`, line 1232). -/
lemma icupa_kkt_eq_barF_y {γ : Type*} [Fintype γ]
    {ω g I : γ → ℝ} {pBudget : ℝ} {y q : γ → ℝ} {ψ φ : ℝ}
    (hω : ∀ j, 0 < ω j) (hg : ∀ j, 0 < g j) (hI : ∀ j, 0 < I j)
    (hkkt : IsIcupaKKT ω g I pBudget y q ψ φ) (j : γ) :
    1 - ψ * y j / ω j = icupaBarF (q j * g j / (I j * y j)) := by
  rw [isIcupaKKT_def] at hkkt
  rcases hkkt with ⟨hpos, _, _, hstatY, _⟩
  have hyj : 0 < y j := (hpos j).1
  have hqj : 0 < q j := (hpos j).2
  have hgj : 0 < g j := hg j
  have hIj : 0 < I j := hI j
  have hxj : 0 < q j * g j / (I j * y j) := by positivity
  have h1x : 0 < 1 + q j * g j / (I j * y j) := by linarith
  have hlog : 0 < Real.log (1 + q j * g j / (I j * y j)) := Real.log_pos (by linarith)
  have h_eq := hstatY j
  rw [icupaBarF_def]
  have hyj_ne : y j ≠ 0 := ne_of_gt hyj
  have hωj_ne : ω j ≠ 0 := ne_of_gt (hω j)
  have hIj_ne : I j ≠ 0 := ne_of_gt hIj
  have h1x_ne : 1 + q j * g j / (I j * y j) ≠ 0 := ne_of_gt h1x
  have hlog_ne : Real.log (1 + q j * g j / (I j * y j)) ≠ 0 := ne_of_gt hlog
  have hscaled := congrArg (fun t ↦ t * (y j / ω j)) h_eq
  rw [zero_mul] at hscaled
  have hsimp :
      (ω j / y j -
        ω j * q j * g j /
          (I j * y j ^ 2 * (1 + q j * g j / (I j * y j)) *
            Real.log (1 + q j * g j / (I j * y j))) - ψ) * (y j / ω j) =
      1 - ψ * y j / ω j -
        q j * g j / (I j * y j) /
          ((1 + q j * g j / (I j * y j)) * Real.log (1 + q j * g j / (I j * y j))) := by
    field_simp
    ring
  rw [hsimp] at hscaled
  linarith

/-- Rewrite of the `q_{ij}` KKT stationarity equation (`FurKKT1`b) in terms of `icupaBarF`
(`FurKKT3`, line 1245). -/
lemma icupa_kkt_eq_barF_q {γ : Type*} [Fintype γ]
    {ω g I : γ → ℝ} {pBudget : ℝ} {y q : γ → ℝ} {ψ φ : ℝ}
    (hω : ∀ j, 0 < ω j) (hg : ∀ j, 0 < g j) (hI : ∀ j, 0 < I j)
    (hkkt : IsIcupaKKT ω g I pBudget y q ψ φ) (j : γ) :
    φ * q j / ω j = icupaBarF (q j * g j / (I j * y j)) := by
  rw [isIcupaKKT_def] at hkkt
  rcases hkkt with ⟨hpos, _, _, _, hstatQ⟩
  have hyj : 0 < y j := (hpos j).1
  have hqj : 0 < q j := (hpos j).2
  have hgj : 0 < g j := hg j
  have hIj : 0 < I j := hI j
  have hxj : 0 < q j * g j / (I j * y j) := by positivity
  have h1x : 0 < 1 + q j * g j / (I j * y j) := by linarith
  have hlog : 0 < Real.log (1 + q j * g j / (I j * y j)) := Real.log_pos (by linarith)
  have h_eq := hstatQ j
  rw [icupaBarF_def]
  have hyj_ne : y j ≠ 0 := ne_of_gt hyj
  have hωj_ne : ω j ≠ 0 := ne_of_gt (hω j)
  have hIj_ne : I j ≠ 0 := ne_of_gt hIj
  have h1x_ne : 1 + q j * g j / (I j * y j) ≠ 0 := ne_of_gt h1x
  have hlog_ne : Real.log (1 + q j * g j / (I j * y j)) ≠ 0 := ne_of_gt hlog
  have hscaled := congrArg (fun t ↦ t * (q j / ω j)) h_eq
  rw [zero_mul] at hscaled
  have hsimp :
      (ω j * g j /
        (I j * y j * (1 + q j * g j / (I j * y j)) *
          Real.log (1 + q j * g j / (I j * y j))) - φ) * (q j / ω j) =
      q j * g j / (I j * y j) /
        ((1 + q j * g j / (I j * y j)) * Real.log (1 + q j * g j / (I j * y j))) -
        φ * q j / ω j := by
    field_simp
  rw [hsimp] at hscaled
  linarith

/-- Both KKT multipliers `ψ` and `φ` are strictly positive at any interior KKT point
(`FurKKT2`–`FurKKT3`, lines 1242 & 1247). -/
theorem icupa_kkt_multipliers_pos {γ : Type*} [Fintype γ] [Nonempty γ]
    {ω g I : γ → ℝ} {pBudget : ℝ} {y q : γ → ℝ} {ψ φ : ℝ}
    (hω : ∀ j, 0 < ω j) (hg : ∀ j, 0 < g j) (hI : ∀ j, 0 < I j)
    (hkkt : IsIcupaKKT ω g I pBudget y q ψ φ) :
    0 < ψ ∧ 0 < φ := by
  rcases ‹Nonempty γ› with ⟨j₀⟩
  have hpos := hkkt.1 j₀
  have hxj : 0 < q j₀ * g j₀ / (I j₀ * y j₀) := by
    have := hpos.1; have := hpos.2; have := hg j₀; have := hI j₀
    positivity
  have hmem := icupaBarF_mem_Ioo hxj
  have hy_eq := icupa_kkt_eq_barF_y hω hg hI hkkt j₀
  have hq_eq := icupa_kkt_eq_barF_q hω hg hI hkkt j₀
  have hψ_prod : 0 < ψ * y j₀ / ω j₀ := by linarith [hmem.2]
  have hφ_prod : 0 < φ * q j₀ / ω j₀ := by linarith [hmem.1]
  have hψ : 0 < ψ := by
    have h1 := mul_pos hψ_prod (hω j₀)
    rw [div_mul_cancel₀ _ (ne_of_gt (hω j₀))] at h1
    exact pos_of_mul_pos_left h1 (le_of_lt hpos.1)
  have hφ : 0 < φ := by
    have h1 := mul_pos hφ_prod (hω j₀)
    rw [div_mul_cancel₀ _ (ne_of_gt (hω j₀))] at h1
    exact pos_of_mul_pos_left h1 (le_of_lt hpos.2)
  exact ⟨hψ, hφ⟩

/-- Closed-form KKT power relation `q j = (ω j - ψ * y j) / φ` (`FurKKT4`, line 1250), implying
`y j ∈ (0, ω j / ψ)`. -/
theorem icupa_kkt_power_eq {γ : Type*} [Fintype γ] [Nonempty γ]
    {ω g I : γ → ℝ} {pBudget : ℝ} {y q : γ → ℝ} {ψ φ : ℝ}
    (hω : ∀ j, 0 < ω j) (hg : ∀ j, 0 < g j) (hI : ∀ j, 0 < I j)
    (hkkt : IsIcupaKKT ω g I pBudget y q ψ φ) (j : γ) :
    q j = (ω j - ψ * y j) / φ ∧ y j ∈ Set.Ioo 0 (ω j / ψ) := by
  rcases icupa_kkt_multipliers_pos hω hg hI hkkt with ⟨hψ, hφ⟩
  have hy_eq := icupa_kkt_eq_barF_y hω hg hI hkkt j
  have hq_eq := icupa_kkt_eq_barF_q hω hg hI hkkt j
  have hcomb : 1 - ψ * y j / ω j = φ * q j / ω j := by linarith
  have hωj_ne : ω j ≠ 0 := ne_of_gt (hω j)
  have hφ_ne : φ ≠ 0 := ne_of_gt hφ
  have hmul_ω := congrArg (fun t ↦ t * ω j) hcomb
  have hlin : ω j - ψ * y j = φ * q j := by
    have h1 : (1 - ψ * y j / ω j) * ω j = ω j - ψ * y j := by field_simp
    have h2 : φ * q j / ω j * ω j = φ * q j := by field_simp
    linarith
  have hq_formula : q j = (ω j - ψ * y j) / φ := by
    rw [eq_div_iff hφ_ne]
    linarith [mul_comm (q j) φ]
  have hqj_pos : 0 < q j := (hkkt.1 j).2
  have hnum_pos : 0 < ω j - ψ * y j := by
    rw [hq_formula, div_pos_iff_of_pos_right hφ] at hqj_pos
    exact hqj_pos
  have hy_lt : y j < ω j / ψ := by
    rw [lt_div_iff₀ hψ]
    linarith [mul_comm (y j) ψ]
  exact ⟨hq_formula, ⟨(hkkt.1 j).1, hy_lt⟩⟩

/-! ### Bisection Root Uniqueness and Dual Gradient Updates (`FurKKT4_2`–`FurKKT11`) -/

/-- Bisection root function `h_{ij}(y, ψ, φ)` whose zero characterizes the optimal allocation
`y_{ij} = ĥ_{ij}(ψ_i, φ_i)` (`FurKKT4_3`, line 1258). -/
noncomputable def icupaRootFn (ω g I ψ φ y : ℝ) : ℝ :=
  1 - ψ * y / ω - icupaBarF (ω * g / (I * y * φ) - ψ * g / (I * φ))

theorem icupaRootFn_def (ω g I ψ φ y : ℝ) :
    icupaRootFn ω g I ψ φ y =
      1 - ψ * y / ω - icupaBarF (ω * g / (I * y * φ) - ψ * g / (I * φ)) := by
  delta icupaRootFn
  rfl

/-- At any KKT point, each user allocation `y j` is a zero of `icupaRootFn` (`FurKKT4_2`). -/
theorem icupaRootFn_eq_zero_of_isIcupaKKT {γ : Type*} [Fintype γ] [Nonempty γ]
    {ω g I : γ → ℝ} {pBudget : ℝ} {y q : γ → ℝ} {ψ φ : ℝ}
    (hω : ∀ j, 0 < ω j) (hg : ∀ j, 0 < g j) (hI : ∀ j, 0 < I j)
    (hkkt : IsIcupaKKT ω g I pBudget y q ψ φ) (j : γ) :
    icupaRootFn (ω j) (g j) (I j) ψ φ (y j) = 0 := by
  rcases icupa_kkt_multipliers_pos hω hg hI hkkt with ⟨_, hφ⟩
  rcases icupa_kkt_power_eq hω hg hI hkkt j with ⟨hq_eq, _⟩
  have hy_eq := icupa_kkt_eq_barF_y hω hg hI hkkt j
  rw [icupaRootFn_def]
  have hyj_ne : y j ≠ 0 := ne_of_gt (hkkt.1 j).1
  have hIj_ne : I j ≠ 0 := ne_of_gt (hI j)
  have hφ_ne : φ ≠ 0 := ne_of_gt hφ
  have harg : ω j * g j / (I j * y j * φ) - ψ * g j / (I j * φ) = q j * g j / (I j * y j) := by
    rw [hq_eq]
    field_simp
  rw [harg]
  linarith

private lemma icupaRootFn_arg_pos {ω g I ψ φ y : ℝ}
    (hg : 0 < g) (hI : 0 < I) (hψ : 0 < ψ) (hφ : 0 < φ)
    (hy : y ∈ Set.Ioo 0 (ω / ψ)) :
    0 < ω * g / (I * y * φ) - ψ * g / (I * φ) := by
  have hy0 : 0 < y := hy.1
  have hyω : ψ * y < ω := by
    have := (lt_div_iff₀ hψ).mp hy.2
    linarith [mul_comm y ψ]
  have hrew :
      ω * g / (I * y * φ) - ψ * g / (I * φ) = (ω - ψ * y) * g / (I * y * φ) := by
    have hy_ne : y ≠ 0 := ne_of_gt hy0
    have hI_ne : I ≠ 0 := ne_of_gt hI
    have hφ_ne : φ ≠ 0 := ne_of_gt hφ
    field_simp
  rw [hrew]
  exact div_pos (mul_pos (by linarith) hg) (by positivity)

/-- `y ↦ icupaRootFn ω g I ψ φ y` is strictly decreasing on `(0, ω / ψ)` (`FurKKT4_3_1`,
line 1260). -/
theorem strictAntiOn_icupaRootFn {ω g I ψ φ : ℝ}
    (hω : 0 < ω) (hg : 0 < g) (hI : 0 < I) (hψ : 0 < ψ) (hφ : 0 < φ) :
    StrictAntiOn (icupaRootFn ω g I ψ φ) (Set.Ioo 0 (ω / ψ)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have harg₁ := icupaRootFn_arg_pos hg hI hψ hφ hy₁
  have harg₂ := icupaRootFn_arg_pos hg hI hψ hφ hy₂
  have hy₁_pos : 0 < y₁ := hy₁.1
  have hy₂_pos : 0 < y₂ := hy₂.1
  have harg_lt :
      ω * g / (I * y₂ * φ) - ψ * g / (I * φ) < ω * g / (I * y₁ * φ) - ψ * g / (I * φ) := by
    have hden_lt : I * y₁ * φ < I * y₂ * φ := by nlinarith [mul_pos hI hφ]
    have hdiv_lt : ω * g / (I * y₂ * φ) < ω * g / (I * y₁ * φ) :=
      div_lt_div_of_pos_left (mul_pos hω hg) (by positivity) hden_lt
    linarith
  have hbar_lt := strictAntiOn_icupaBarF harg₂ harg₁ harg_lt
  have hlin_lt : ψ * y₁ / ω < ψ * y₂ / ω :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hψ) hω
  rw [icupaRootFn_def, icupaRootFn_def]
  linarith

/-- Existence and uniqueness of the root `ĥ_{ij}(ψ_i, φ_i) ∈ (0, ω_j / ψ_i)` of
`h_{ij}(y_{ij}, ψ_i, φ_i) = 0` (`FurKKT4_3_1`, `FurKKT4_5`, lines 1263–1268). -/
theorem existsUnique_icupaRootFn_zero {ω g I ψ φ : ℝ}
    (hω : 0 < ω) (hg : 0 < g) (hI : 0 < I) (hψ : 0 < ψ) (hφ : 0 < φ) :
    ∃! y ∈ Set.Ioo 0 (ω / ψ), icupaRootFn ω g I ψ φ y = 0 := by
  set c : ℝ := ψ * g / (I * φ)
  have hc : 0 < c := by positivity
  have hωψ : 0 < ω / ψ := div_pos hω hψ
  -- Lower witness `yLo` near `0⁺` where `icupaRootFn ... yLo > 0`
  set M : ℝ := max 3 (Real.exp 2 / c + 1)
  have hM3 : 3 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  set ε : ℝ := 1 / M
  have hε_pos : 0 < ε := div_pos zero_lt_one hM_pos
  have hε_lt_half : ε < 1 / 2 := by
    rw [div_lt_div_iff₀ hM_pos (by norm_num)]
    linarith
  set yLo : ℝ := (ω / ψ) * ε
  have hyLo_mem : yLo ∈ Set.Ioo 0 (ω / ψ) :=
    ⟨mul_pos hωψ hε_pos, mul_lt_of_lt_one_right hωψ (by linarith)⟩
  have hyLo_pos_val : 0 < icupaRootFn ω g I ψ φ yLo := by
    have hyLo_ne : yLo ≠ 0 := ne_of_gt hyLo_mem.1
    have hI_ne : I ≠ 0 := ne_of_gt hI
    have hφ_ne : φ ≠ 0 := ne_of_gt hφ
    have hψ_ne : ψ ≠ 0 := ne_of_gt hψ
    have hω_ne : ω ≠ 0 := ne_of_gt hω
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    have harg_eq : ω * g / (I * yLo * φ) - ψ * g / (I * φ) = c * (M - 1) := by
      dsimp [yLo, ε, c]
      field_simp
    have hexp_le : Real.exp 2 ≤ c * (M - 1) := by
      have h1 : Real.exp 2 / c + 1 ≤ M := le_max_right _ _
      have h2 : Real.exp 2 / c ≤ M - 1 := by linarith
      calc
        Real.exp 2 = c * (Real.exp 2 / c) := by field_simp
        _ ≤ c * (M - 1) := mul_le_mul_of_nonneg_left h2 (le_of_lt hc)
    have hx_pos : 0 < c * (M - 1) := lt_of_lt_of_le (Real.exp_pos 2) hexp_le
    have h1x_ge : Real.exp 2 ≤ 1 + c * (M - 1) := by linarith
    have hlog_ge : 2 ≤ Real.log (1 + c * (M - 1)) := by
      calc
        2 = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (1 + c * (M - 1)) := Real.log_le_log (Real.exp_pos 2) h1x_ge
    have hbar_le : icupaBarF (c * (M - 1)) ≤ 1 / 2 := by
      rw [icupaBarF_def]
      have h1x_pos : 0 < 1 + c * (M - 1) := by linarith
      have hlog_pos : 0 < Real.log (1 + c * (M - 1)) := by linarith
      rw [div_le_div_iff₀ (mul_pos h1x_pos hlog_pos) (by norm_num)]
      nlinarith
    have hlin_eq : 1 - ψ * yLo / ω = 1 - ε := by
      dsimp [yLo]
      field_simp
    rw [icupaRootFn_def, harg_eq, hlin_eq]
    linarith
  -- Upper witness `yHi` near `(ω / ψ)⁻` where `icupaRootFn ... yHi < 0`
  set δ : ℝ := 1 / (2 * (1 + c))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_half : δ < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set yHi : ℝ := (ω / ψ) * (1 - δ)
  have hyHi_mem : yHi ∈ Set.Ioo 0 (ω / ψ) :=
    ⟨mul_pos hωψ (by linarith), mul_lt_of_lt_one_right hωψ (by linarith)⟩
  have hyLo_lt_yHi : yLo < yHi :=
    mul_lt_mul_of_pos_left (by linarith) hωψ
  have hyHi_neg_val : icupaRootFn ω g I ψ φ yHi < 0 := by
    have hyHi_ne : yHi ≠ 0 := ne_of_gt hyHi_mem.1
    have hI_ne : I ≠ 0 := ne_of_gt hI
    have hφ_ne : φ ≠ 0 := ne_of_gt hφ
    have hψ_ne : ψ ≠ 0 := ne_of_gt hψ
    have hω_ne : ω ≠ 0 := ne_of_gt hω
    have h1δ_ne : 1 - δ ≠ 0 := by linarith
    have harg_eq : ω * g / (I * yHi * φ) - ψ * g / (I * φ) = c * δ / (1 - δ) := by
      dsimp [yHi, c]
      field_simp
      ring
    have hx_pos : 0 < c * δ / (1 - δ) := div_pos (mul_pos hc hδ_pos) (by linarith)
    have hx_lt_one : c * δ / (1 - δ) < 1 := by
      rw [div_lt_one (by linarith)]
      have hcd : c * δ < 1 / 2 := by
        dsimp [δ]
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hlog_le : Real.log (1 + c * δ / (1 - δ)) ≤ c * δ / (1 - δ) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + c * δ / (1 - δ) by linarith)
      linarith
    have h1x_pos : 0 < 1 + c * δ / (1 - δ) := by linarith
    have hlog_pos : 0 < Real.log (1 + c * δ / (1 - δ)) := Real.log_pos (by linarith)
    have hbar_ge : 1 / 2 < icupaBarF (c * δ / (1 - δ)) := by
      rw [icupaBarF_def, div_lt_div_iff₀ (by norm_num) (mul_pos h1x_pos hlog_pos)]
      nlinarith
    have hlin_eq : 1 - ψ * yHi / ω = δ := by
      dsimp [yHi]
      field_simp
      ring
    rw [icupaRootFn_def, harg_eq, hlin_eq]
    linarith
  -- Apply IVT on `[yLo, yHi] ⊆ (0, ω / ψ)` and uniqueness from strict antitonicity
  have hsub : Set.Icc yLo yHi ⊆ Set.Ioo 0 (ω / ψ) :=
    fun y hy ↦ ⟨lt_of_lt_of_le hyLo_mem.1 hy.1, lt_of_le_of_lt hy.2 hyHi_mem.2⟩
  have hcont : ContinuousOn (icupaRootFn ω g I ψ φ) (Set.Ioo 0 (ω / ψ)) := by
    intro y hy
    have hy_pos : 0 < y := hy.1
    have harg_pos := icupaRootFn_arg_pos hg hI hψ hφ hy
    have hd_arg : HasDerivAt (fun t ↦ ω * g / (I * t * φ) - ψ * g / (I * φ))
        (-(ω * g * (I * φ)) / (I * y * φ) ^ 2) y := by
      have hden : HasDerivAt (fun t ↦ I * t * φ) (I * 1 * φ) y :=
        ((hasDerivAt_id y).const_mul I).mul_const φ
      have hquot : HasDerivAt (fun t ↦ ω * g / (I * t * φ))
          ((0 * (I * y * φ) - ω * g * (I * 1 * φ)) / (I * y * φ) ^ 2) y :=
        (hasDerivAt_const y (ω * g)).div hden (by positivity)
      convert hquot.sub_const (ψ * g / (I * φ)) using 1
      ring
    have hd_bar := (hasDerivAt_icupaBarF harg_pos).comp y hd_arg
    change HasDerivAt (fun t ↦ icupaBarF (ω * g / (I * t * φ) - ψ * g / (I * φ))) _ y at hd_bar
    have hd_lin : HasDerivAt (fun t ↦ 1 - ψ * t / ω) (-(ψ * 1 / ω)) y :=
      (((hasDerivAt_id y).const_mul ψ).div_const ω).const_sub 1
    have hd_tot := hd_lin.sub hd_bar
    rw [show icupaRootFn ω g I ψ φ =
      fun t ↦ 1 - ψ * t / ω - icupaBarF (ω * g / (I * t * φ) - ψ * g / (I * φ))
      from funext (icupaRootFn_def ω g I ψ φ)]
    exact hd_tot.continuousAt.continuousWithinAt
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (icupaRootFn ω g I ψ φ yHi) (icupaRootFn ω g I ψ φ yLo) :=
    ⟨le_of_lt hyHi_neg_val, le_of_lt hyLo_pos_val⟩
  rcases intermediate_value_Icc' (le_of_lt hyLo_lt_yHi) (hcont.mono hsub) hzero_mem with
    ⟨yStar, hyStar_icc, hyStar_zero⟩
  refine ⟨yStar, ⟨hsub hyStar_icc, hyStar_zero⟩, ?_⟩
  intro y ⟨hy_mem, hy_zero⟩
  exact (strictAntiOn_icupaRootFn hω hg hI hψ hφ).injOn hy_mem (hsub hyStar_icc)
    (hy_zero.trans hyStar_zero.symm)

/-- Uniqueness of the primal KKT solution `(y, q)` for fixed dual multipliers `(ψ, φ)`
(`FurKKT4_3_1`–`FurKKT4_6`, lines 1261–1273). -/
theorem icupa_kkt_unique_solution {γ : Type*} [Fintype γ] [Nonempty γ]
    {ω g I : γ → ℝ} {pBudget ψ φ : ℝ} {y₁ q₁ y₂ q₂ : γ → ℝ}
    (hω : ∀ j, 0 < ω j) (hg : ∀ j, 0 < g j) (hI : ∀ j, 0 < I j)
    (hkkt₁ : IsIcupaKKT ω g I pBudget y₁ q₁ ψ φ)
    (hkkt₂ : IsIcupaKKT ω g I pBudget y₂ q₂ ψ φ) :
    y₁ = y₂ ∧ q₁ = q₂ := by
  rcases icupa_kkt_multipliers_pos hω hg hI hkkt₁ with ⟨hψ, hφ⟩
  have hy_eq : y₁ = y₂ := by
    ext j
    rcases existsUnique_icupaRootFn_zero (hω j) (hg j) (hI j) hψ hφ with
      ⟨yStar, _, hyStar_uniq⟩
    have hmem₁ := (icupa_kkt_power_eq hω hg hI hkkt₁ j).2
    have hmem₂ := (icupa_kkt_power_eq hω hg hI hkkt₂ j).2
    have hzero₁ := icupaRootFn_eq_zero_of_isIcupaKKT hω hg hI hkkt₁ j
    have hzero₂ := icupaRootFn_eq_zero_of_isIcupaKKT hω hg hI hkkt₂ j
    exact (hyStar_uniq (y₁ j) ⟨hmem₁, hzero₁⟩).trans (hyStar_uniq (y₂ j) ⟨hmem₂, hzero₂⟩).symm
  refine ⟨hy_eq, ?_⟩
  ext j
  have hq₁ := (icupa_kkt_power_eq hω hg hI hkkt₁ j).1
  have hq₂ := (icupa_kkt_power_eq hω hg hI hkkt₂ j).1
  rw [hq₁, hq₂, hy_eq]

/-- Dual gradient projection update `ψ_i(t + 1) = [ψ_i(t) + κ(t) (∑_j y_{ij}(t + 1) - 1)]⁺`
for the resource-normalization multiplier (`FurKKT10`, line 1278). -/
noncomputable def icupaDualPsiStep {γ : Type*} [Fintype γ]
    (ψ stepSize : ℝ) (y : γ → ℝ) : ℝ :=
  max 0 (ψ + stepSize * ((∑ j, y j) - 1))

theorem icupaDualPsiStep_def {γ : Type*} [Fintype γ]
    (ψ stepSize : ℝ) (y : γ → ℝ) :
    icupaDualPsiStep ψ stepSize y = max 0 (ψ + stepSize * ((∑ j, y j) - 1)) := by
  delta icupaDualPsiStep
  rfl

lemma icupaDualPsiStep_nonneg {γ : Type*} [Fintype γ]
    (ψ stepSize : ℝ) (y : γ → ℝ) :
    0 ≤ icupaDualPsiStep ψ stepSize y := by
  rw [icupaDualPsiStep_def]
  exact le_max_left 0 _

/-- Fixed-point property of `icupaDualPsiStep`: when `∑ j, y j = 1` and `0 ≤ ψ`, the projected
dual update leaves `ψ` unchanged (`FurKKT10`, line 1278). -/
theorem icupaDualPsiStep_eq_self {γ : Type*} [Fintype γ]
    {ψ stepSize : ℝ} {y : γ → ℝ} (hy : ∑ j, y j = 1) (hψ : 0 ≤ ψ) :
    icupaDualPsiStep ψ stepSize y = ψ := by
  rw [icupaDualPsiStep_def, hy, sub_self, mul_zero, add_zero]
  exact max_eq_right hψ

/-- At any interior KKT point, `icupaDualPsiStep` leaves the multiplier `ψ` fixed (`FurKKT10`). -/
theorem icupaDualPsiStep_eq_self_of_kkt {γ : Type*} [Fintype γ] [Nonempty γ]
    {ω g I : γ → ℝ} {pBudget : ℝ} {y q : γ → ℝ} {ψ φ stepSize : ℝ}
    (hω : ∀ j, 0 < ω j) (hg : ∀ j, 0 < g j) (hI : ∀ j, 0 < I j)
    (hkkt : IsIcupaKKT ω g I pBudget y q ψ φ) :
    icupaDualPsiStep ψ stepSize y = ψ := by
  have hkkt' := hkkt
  rw [isIcupaKKT_def] at hkkt'
  rcases hkkt' with ⟨_, hy1, _, _, _⟩
  exact icupaDualPsiStep_eq_self hy1 (le_of_lt (icupa_kkt_multipliers_pos hω hg hI hkkt).1)

/-- Dual gradient projection update `φ_i(t + 1) = [φ_i(t) + κ(t) (∑_j q_{ij}(t + 1) - p*_i)]⁺`
for the average-power multiplier (`FurKKT11`, line 1282). -/
noncomputable def icupaDualPhiStep {γ : Type*} [Fintype γ]
    (φ stepSize pBudget : ℝ) (q : γ → ℝ) : ℝ :=
  max 0 (φ + stepSize * ((∑ j, q j) - pBudget))

theorem icupaDualPhiStep_def {γ : Type*} [Fintype γ]
    (φ stepSize pBudget : ℝ) (q : γ → ℝ) :
    icupaDualPhiStep φ stepSize pBudget q = max 0 (φ + stepSize * ((∑ j, q j) - pBudget)) := by
  delta icupaDualPhiStep
  rfl

lemma icupaDualPhiStep_nonneg {γ : Type*} [Fintype γ]
    (φ stepSize pBudget : ℝ) (q : γ → ℝ) :
    0 ≤ icupaDualPhiStep φ stepSize pBudget q := by
  rw [icupaDualPhiStep_def]
  exact le_max_left 0 _

/-- Fixed-point property of `icupaDualPhiStep`: when `∑ j, q j = pBudget` and `0 ≤ φ`, the
projected dual update leaves `φ` unchanged (`FurKKT11`, line 1282). -/
theorem icupaDualPhiStep_eq_self {γ : Type*} [Fintype γ]
    {φ stepSize pBudget : ℝ} {q : γ → ℝ} (hq : ∑ j, q j = pBudget) (hφ : 0 ≤ φ) :
    icupaDualPhiStep φ stepSize pBudget q = φ := by
  rw [icupaDualPhiStep_def, hq, sub_self, mul_zero, add_zero]
  exact max_eq_right hφ

/-- At any interior KKT point, `icupaDualPhiStep` leaves the multiplier `φ` fixed (`FurKKT11`). -/
theorem icupaDualPhiStep_eq_self_of_kkt {γ : Type*} [Fintype γ] [Nonempty γ]
    {ω g I : γ → ℝ} {pBudget : ℝ} {y q : γ → ℝ} {ψ φ stepSize : ℝ}
    (hω : ∀ j, 0 < ω j) (hg : ∀ j, 0 < g j) (hI : ∀ j, 0 < I j)
    (hkkt : IsIcupaKKT ω g I pBudget y q ψ φ) :
    icupaDualPhiStep φ stepSize pBudget q = φ := by
  have hkkt' := hkkt
  rw [isIcupaKKT_def] at hkkt'
  rcases hkkt' with ⟨_, _, hq1, _, _⟩
  exact icupaDualPhiStep_eq_self hq1 (le_of_lt (icupa_kkt_multipliers_pos hω hg hI hkkt).2)

/-- Non-vacuity witness for `IsIcupaKKT`: a symmetric two-user system on `Fin 2` with unit
weights, unit gains, unit interference, and power budget `2` admits an explicit positive KKT
solution with strictly positive multipliers `ψ` and `φ`. -/
theorem exists_isIcupaKKT :
    ∃ (ω g I : Fin 2 → ℝ) (pBudget : ℝ) (y q : Fin 2 → ℝ) (ψ φ : ℝ),
      (∀ j, 0 < ω j ∧ 0 < g j ∧ 0 < I j) ∧ 0 < pBudget ∧
        IsIcupaKKT ω g I pBudget y q ψ φ ∧ 0 < ψ ∧ 0 < φ := by
  have hbar := icupaBarF_mem_Ioo (by norm_num : (0 : ℝ) < 2)
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, 2, fun _ ↦ 1 / 2, fun _ ↦ 1,
    2 * (1 - icupaBarF 2), icupaBarF 2, ?_, by norm_num, ?_, by linarith [hbar.2], hbar.1⟩
  · intro _
    exact ⟨zero_lt_one, zero_lt_one, zero_lt_one⟩
  · rw [isIcupaKKT_def]
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [Fin.sum_univ_two]
      norm_num
    · rw [Fin.sum_univ_two]
      norm_num
    · rw [icupaBarF_def]
      have hlog3 : Real.log (1 + 2) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      have harg : (1 : ℝ) + 1 * 1 / (1 * (1 / 2)) = 1 + 2 := by norm_num
      rw [harg]
      field_simp
      ring
    · rw [icupaBarF_def]
      have hlog3 : Real.log (1 + 2) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      have harg : (1 : ℝ) + 1 * 1 / (1 * (1 / 2)) = 1 + 2 := by norm_num
      rw [harg]
      field_simp
      ring

end

end Papers.arxiv_1710_06587
