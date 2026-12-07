module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Shang, Felix T. S. Chan, Stephen Karungaru,
   Kenji Terada, Zuren Feng, and Liangjun Ke, "Two-stage robust optimization for orienteering
   problem with stochastic weights", arXiv:1701.00090 (v3), https://arxiv.org/abs/1701.00090.
   Original paper copyright (c) 2016–2017 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Robust.BudgetedUncertainty.Basic
public import PaperLib.Optimization.Combinatorial.SubtourElimination.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Deterministic Orienteering, Box Uncertainty Set, and Tour Prefix Lengths

Deterministic orienteering formulation, box uncertainty set, optimistic first-stage constraint,
and tour prefix-distance APIs for Ke Shang, Felix T. S. Chan, Stephen Karungaru, Kenji Terada,
Zuren Feng, and Liangjun Ke, *Two-stage robust optimization for orienteering problem with
stochastic weights* (`2ro.tex`, `arXiv:1701.00090v3`).

## Main declarations

- **Euclidean weights & arc-weight sums**: `Orienteering.euclideanWeights`,
  `Orienteering.euclideanWeights_nonneg`, `Orienteering.euclideanWeights_self`,
  `Orienteering.euclideanWeights_triangle`, `Orienteering.tourArcWeightSum`,
  `Orienteering.tourArcWeightSum_eq_sum_offDiag`, `Orienteering.tourArcWeightSum_mono`,
  `Orienteering.tourArcWeightSum_nonneg`, `Orienteering.tourArcWeightSum_tourArcFlow`.
- **Deterministic orienteering problem (`DOP`, `\label{eq:op1}`)**:
  `Orienteering.dopCustomerVisit`, `Orienteering.dopCustomerVisit_eq_sum_erase`,
  `Orienteering.dopCustomerVisit_eq_sum_of_diag_zero`,
  `Orienteering.dopCustomerVisit_tourArcFlow`, `Orienteering.dopObj`,
  `Orienteering.dopObj_tourArcFlow`, `Orienteering.IsDOPFeasible`,
  `Orienteering.isDOPFeasible_tourArcFlow_iff`, `Orienteering.finite_isDOPFeasible_x`,
  `Orienteering.dopOptVal`, `Orienteering.IsDOPOptimal`,
  `Orienteering.exists_isDOPOptimal_of_nonempty`, `Orienteering.dopOptVal_eq_sSup_tourList`.
- **Box uncertainty set & optimistic first-stage constraint**:
  `Orienteering.primitiveUncertaintyBall`, `Orienteering.mem_primitiveUncertaintyBall_iff`,
  `Orienteering.mem_primitiveUncertaintyBall_iff_abs`, `Orienteering.boxUncertaintySet`,
  `Orienteering.mem_boxUncertaintySet_iff`, `Orienteering.mem_boxUncertaintySet_iff_abs`,
  `Orienteering.boxUncertaintySet_nonempty_iff`, `Orienteering.boxUncertaintySet_mono`,
  `Orienteering.upperExtremeWeight`, `Orienteering.lowerExtremeWeight`,
  `Orienteering.upperExtremeWeight_mem_boxUncertaintySet`,
  `Orienteering.lowerExtremeWeight_mem_boxUncertaintySet`,
  `Orienteering.le_upperExtremeWeight_of_mem_boxUncertaintySet`,
  `Orienteering.lowerExtremeWeight_le_of_mem_boxUncertaintySet`,
  `Orienteering.boxUncertaintySet_eq_budgetedUncertaintySet`,
  `Orienteering.IsFirstStageFeasible`, `Orienteering.finite_isFirstStageFeasible_x`,
  `Orienteering.isFirstStageFeasible_of_forall_mem_boxUncertaintySet`.
- **Tour prefix distances & triangle-inequality monotonicity**:
  `Orienteering.tourPrefixDist`, `Orienteering.tourPrefixDist_zero`,
  `Orienteering.tourPrefixDist_one`, `Orienteering.tourPrefixDist_succ`,
  `Orienteering.tourPrefixDist_mono_weight`, `Orienteering.tourPrefixDist_mono_idx`,
  `Orienteering.tourPrefixReturnLength`, `Orienteering.tourPrefixReturnLength_zero`,
  `Orienteering.tourPrefixReturnLength_one`, `Orienteering.tourPrefixReturnLength_succ`,
  `Orienteering.tourPrefixReturnLength_mono_weight`,
  `Orienteering.tourPrefixReturnLength_le_succ`, `Orienteering.tourPrefixReturnLength_le_of_le`,
  `Orienteering.tourPrefixReturnLength_le_total`.
- **Non-vacuity & `Fin 2` witness helpers**: `Orienteering.euclideanWeights_toLp_fin2`,
  `Orienteering.isMTZTourFlow_fin2_cases`, `Orienteering.tourList_fin2_eq_of_isMTZTourFlow`,
  `Orienteering.exists_dopOptimal_and_firstStageFeasible_fin2`.

## Source correspondence

- Section 2 (`\label{section:op}`, `\label{eq:op1}`, `\label{opc:1}`–`\label{opc:6}`):
  `Orienteering.euclideanWeights`, `Orienteering.dopCustomerVisit`, `Orienteering.dopObj`,
  `Orienteering.IsDOPFeasible`, `Orienteering.dopOptVal`, `Orienteering.IsDOPOptimal`.
- Section 4 (`\label{uncertainty:set1}`–`\label{uncertainty:set2}`, `\label{2ro:2}`):
  `Orienteering.primitiveUncertaintyBall`, `Orienteering.boxUncertaintySet`,
  `Orienteering.upperExtremeWeight`, `Orienteering.lowerExtremeWeight`,
  `Orienteering.IsFirstStageFeasible`.

-/

@[expose] public section

namespace Papers.arxiv_1701_00090.Orienteering

open PaperLib

/-! ### Euclidean weights and arc-weight sums -/

section WeightsAndSums

/-- Planar Euclidean arc weight `dist (pos a) (pos b)` on `Option N` (`none` depot, `N` customer
type). -/
noncomputable def euclideanWeights {N : Type*} (pos : Option N → EuclideanSpace ℝ (Fin 2))
    (a b : Option N) : ℝ :=
  dist (pos a) (pos b)

lemma euclideanWeights_def {N : Type*} (pos : Option N → EuclideanSpace ℝ (Fin 2))
    (a b : Option N) :
    euclideanWeights pos a b = dist (pos a) (pos b) := rfl

@[simp, grind =]
lemma euclideanWeights_apply {N : Type*} (pos : Option N → EuclideanSpace ℝ (Fin 2))
    (a b : Option N) :
    euclideanWeights pos a b = dist (pos a) (pos b) := rfl

/-- Euclidean arc weights are nonnegative. -/
theorem euclideanWeights_nonneg {N : Type*} (pos : Option N → EuclideanSpace ℝ (Fin 2))
    (a b : Option N) :
    0 ≤ euclideanWeights pos a b :=
  dist_nonneg

/-- Euclidean self-arc weights vanish. -/
theorem euclideanWeights_self {N : Type*} (pos : Option N → EuclideanSpace ℝ (Fin 2))
    (a : Option N) :
    euclideanWeights pos a a = 0 :=
  dist_self (pos a)

/-- Euclidean arc weights satisfy the triangle inequality. -/
theorem euclideanWeights_triangle {N : Type*} (pos : Option N → EuclideanSpace ℝ (Fin 2))
    (a b c : Option N) :
    euclideanWeights pos a c ≤ euclideanWeights pos a b + euclideanWeights pos b c :=
  dist_triangle (pos a) (pos b) (pos c)

/-- Total weighted arc sum `∑ a, ∑ b, w a b * x a b` over all pairs in `Option N`. -/
def tourArcWeightSum {N : Type*} [Fintype N] (w : Option N → Option N → ℝ)
    (x : Option N → Option N → ℝ) : ℝ :=
  ∑ a : Option N, ∑ b : Option N, w a b * x a b

lemma tourArcWeightSum_def {N : Type*} [Fintype N] (w : Option N → Option N → ℝ)
    (x : Option N → Option N → ℝ) :
    tourArcWeightSum w x = ∑ a : Option N, ∑ b : Option N, w a b * x a b := rfl

/-- Whenever self-loops vanish (`∀ a, x a a = 0`), `tourArcWeightSum w x` equals the sum over
strictly off-diagonal arcs `(a, b)` with `a ≠ b`. -/
theorem tourArcWeightSum_eq_sum_offDiag {N : Type*} [Fintype N] [DecidableEq N]
    {w x : Option N → Option N → ℝ} (hdiag : ∀ a : Option N, x a a = 0) :
    tourArcWeightSum w x =
      ∑ p ∈ Finset.univ.filter (fun p : Option N × Option N ↦ p.1 ≠ p.2),
        w p.1 p.2 * x p.1 p.2 := by
  rw [tourArcWeightSum_def,
    ← Fintype.sum_prod_type (fun p : Option N × Option N ↦ w p.1 p.2 * x p.1 p.2),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.1 = p.2
  · simp [hp, hdiag p.2]
  · simp [hp]

/-- Weight monotonicity of `tourArcWeightSum` under nonnegative flows `0 ≤ x`. -/
theorem tourArcWeightSum_mono {N : Type*} [Fintype N]
    {w₁ w₂ x : Option N → Option N → ℝ}
    (hw : ∀ a b : Option N, w₁ a b ≤ w₂ a b) (hx : ∀ a b : Option N, 0 ≤ x a b) :
    tourArcWeightSum w₁ x ≤ tourArcWeightSum w₂ x := by
  rw [tourArcWeightSum_def, tourArcWeightSum_def]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (hw a b) (hx a b)

/-- Nonnegativity of `tourArcWeightSum` when both weights and flows are nonnegative. -/
theorem tourArcWeightSum_nonneg {N : Type*} [Fintype N]
    {w x : Option N → Option N → ℝ}
    (hw : ∀ a b : Option N, 0 ≤ w a b) (hx : ∀ a b : Option N, 0 ≤ x a b) :
    0 ≤ tourArcWeightSum w x := by
  rw [tourArcWeightSum_def]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw a b) (hx a b)

/-- Exact first-arc, customer-to-customer, and return-arc decomposition of `tourArcWeightSum` along
the canonical arc flow `Optimization.tourArcFlow L` of a nonempty duplicate-free list `L`. -/
theorem tourArcWeightSum_tourArcFlow {N : Type*} [Fintype N] {L : List N}
    (hne : L ≠ []) (hnd : L.Nodup) (w : Option N → Option N → ℝ) :
    tourArcWeightSum w (Optimization.tourArcFlow L) =
      w none (some (L.head hne)) +
        (∑ k ∈ Finset.range (L.length - 1),
          if hk : k + 1 < L.length then w (some L[k]) (some L[k + 1]) else 0) +
        w (some (L.getLast hne)) none := by
  rw [tourArcWeightSum_def]
  exact Optimization.sum_tourArcFlow_weight_split hne hnd w

end WeightsAndSums

/-! ### Deterministic Orienteering Problem (`DOP`) -/

section DeterministicOP

/-- Outgoing flow sum `∑_{j ∈ N^+ \ {i}} x_{ij}` measuring whether customer `i` is visited. -/
noncomputable def dopCustomerVisit {N : Type*} [Fintype N] (x : Option N → Option N → ℝ)
    (i : N) : ℝ :=
  ∑ j : Option N, @ite ℝ (j = some i) (Classical.propDecidable _) 0 (x (some i) j)

lemma dopCustomerVisit_def {N : Type*} [Fintype N] (x : Option N → Option N → ℝ) (i : N) :
    dopCustomerVisit x i =
      ∑ j : Option N, @ite ℝ (j = some i) (Classical.propDecidable _) 0 (x (some i) j) := rfl

/-- Under `[DecidableEq N]`, `dopCustomerVisit x i` equals the punctured sum over
`Finset.univ.erase (some i)`. -/
theorem dopCustomerVisit_eq_sum_erase {N : Type*} [Fintype N] [DecidableEq N]
    (x : Option N → Option N → ℝ) (i : N) :
    dopCustomerVisit x i = ∑ j ∈ Finset.univ.erase (some i), x (some i) j := by
  rw [dopCustomerVisit_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (some i))]
  have h0 : @ite ℝ (some i = some i) (Classical.propDecidable _) 0 (x (some i) (some i)) = 0 := by
    simp
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [Finset.ne_of_mem_erase hj]

/-- When `x (some i) (some i) = 0`, `dopCustomerVisit x i` equals the full outgoing sum at
`some i`. -/
theorem dopCustomerVisit_eq_sum_of_diag_zero {N : Type*} [Fintype N]
    {x : Option N → Option N → ℝ} {i : N} (hdiag : x (some i) (some i) = 0) :
    dopCustomerVisit x i = ∑ j : Option N, x (some i) j := by
  rw [dopCustomerVisit_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rw [hj, hdiag]
  · rfl

/-- Along a duplicate-free customer list `L`, `dopCustomerVisit (Optimization.tourArcFlow L) i`
equals `1` if `i ∈ L` and `0` otherwise. -/
theorem dopCustomerVisit_tourArcFlow {N : Type*} [Fintype N] {L : List N} (hnd : L.Nodup)
    (i : N) [Decidable (i ∈ L)] :
    dopCustomerVisit (Optimization.tourArcFlow L) i = if i ∈ L then 1 else 0 := by
  have hdiag : Optimization.tourArcFlow L (some i) (some i) = 0 := by
    rw [Optimization.tourArcFlow_eq_zero_iff]
    intro harc
    rcases L with _ | ⟨hd, tl⟩
    · exact List.not_mem_nil harc.mem_left_some
    · exact (harc.ne (List.cons_ne_nil hd tl) hnd) rfl
  rw [dopCustomerVisit_eq_sum_of_diag_zero hdiag]
  exact Optimization.sum_tourArcFlow_out_some hnd i

/-- Objective function `∑ i ∈ N, s i * ∑_{j ∈ N^+ \ {i}} x_{ij}` of the deterministic
orienteering problem. -/
noncomputable def dopObj {N : Type*} [Fintype N] (s : N → ℝ)
    (x : Option N → Option N → ℝ) : ℝ :=
  ∑ i : N, s i * dopCustomerVisit x i

lemma dopObj_def {N : Type*} [Fintype N] (s : N → ℝ) (x : Option N → Option N → ℝ) :
    dopObj s x = ∑ i : N, s i * dopCustomerVisit x i := rfl

/-- Along a duplicate-free customer list `L`, `dopObj s (Optimization.tourArcFlow L)` equals the
list score sum `(L.map s).sum`. -/
theorem dopObj_tourArcFlow_eq_listSum {N : Type*} [Fintype N] (s : N → ℝ)
    {L : List N} (hnd : L.Nodup) :
    dopObj s (Optimization.tourArcFlow L) = (L.map s).sum := by
  classical
  rw [dopObj_def]
  have hrew : (fun i : N ↦ s i * dopCustomerVisit (Optimization.tourArcFlow L) i) =
      fun i : N ↦ if i ∈ L then s i else 0 := by
    funext i
    rw [dopCustomerVisit_tourArcFlow hnd i]
    split_ifs <;> simp
  simp_rw [hrew, ← Finset.sum_filter]
  calc ∑ i ∈ Finset.univ.filter (fun i : N ↦ i ∈ L), s i
      = ∑ i ∈ L.toFinset, s i := by
        refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
        simp
    _ = (L.map s).sum := List.sum_toFinset s hnd

/-- Along a duplicate-free customer list `L`, `dopObj s (Optimization.tourArcFlow L)` equals
`∑ i ∈ L.toFinset, s i`. -/
theorem dopObj_tourArcFlow {N : Type*} [Fintype N] [DecidableEq N] (s : N → ℝ)
    {L : List N} (hnd : L.Nodup) :
    dopObj s (Optimization.tourArcFlow L) = ∑ i ∈ L.toFinset, s i := by
  rw [dopObj_tourArcFlow_eq_listSum s hnd, List.sum_toFinset s hnd]

/-- Feasibility predicate for the deterministic orienteering problem (`DOP`) with arc weights `d`
and length budget `L`: `(x, u)` satisfies the MTZ tour-flow constraints and the length budget
`tourArcWeightSum d x ≤ L`. -/
def IsDOPFeasible {N : Type*} [Fintype N] (d : Option N → Option N → ℝ) (L : ℝ)
    (x : Option N → Option N → ℝ) (u : N → ℝ) : Prop :=
  Optimization.IsMTZTourFlow x u ∧ tourArcWeightSum d x ≤ L

lemma isDOPFeasible_def {N : Type*} [Fintype N] (d : Option N → Option N → ℝ) (L : ℝ)
    (x : Option N → Option N → ℝ) (u : N → ℝ) :
    IsDOPFeasible d L x u = (Optimization.IsMTZTourFlow x u ∧ tourArcWeightSum d x ≤ L) := rfl

@[simp, grind =]
lemma isDOPFeasible_iff {N : Type*} [Fintype N] {d : Option N → Option N → ℝ} {L : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ} :
    IsDOPFeasible d L x u ↔ Optimization.IsMTZTourFlow x u ∧ tourArcWeightSum d x ≤ L := Iff.rfl

lemma IsDOPFeasible.isMTZTourFlow {N : Type*} [Fintype N] {d : Option N → Option N → ℝ} {L : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ} (h : IsDOPFeasible d L x u) :
    Optimization.IsMTZTourFlow x u := h.1

lemma IsDOPFeasible.length_le {N : Type*} [Fintype N] {d : Option N → Option N → ℝ} {L : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ} (h : IsDOPFeasible d L x u) :
    tourArcWeightSum d x ≤ L := h.2

/-- Exact `DOP` feasibility criterion for the canonical flow and potential of a nonempty
duplicate-free customer list `T`. -/
theorem isDOPFeasible_tourArcFlow_iff {N : Type*} [Fintype N]
    {d : Option N → Option N → ℝ} {L : ℝ} {T : List N} (hne : T ≠ []) (hnd : T.Nodup) :
    IsDOPFeasible d L (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) ↔
      tourArcWeightSum d (Optimization.tourArcFlow T) ≤ L := by
  rw [isDOPFeasible_iff]
  exact and_iff_right (Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential hne hnd)

/-- Exact tour-list projection equivalence for `IsDOPFeasible`: an arc flow `x` admits a feasible
order potential `u` if and only if `x = Optimization.tourArcFlow T` for a nonempty duplicate-free
list `T` whose tour length is at most `L`. -/
theorem exists_isDOPFeasible_iff_exists_tourList {N : Type*} [Fintype N]
    {d : Option N → Option N → ℝ} {L : ℝ} {x : Option N → Option N → ℝ} :
    (∃ u : N → ℝ, IsDOPFeasible d L x u) ↔
      ∃ T : List N, T ≠ [] ∧ T.Nodup ∧ x = Optimization.tourArcFlow T ∧
        tourArcWeightSum d (Optimization.tourArcFlow T) ≤ L := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨T, hne, hnd, hx, hlen⟩ ↦ ?_⟩
  · obtain ⟨T, hne, hnd, hx⟩ :=
      Optimization.exists_isMTZTourFlow_iff_exists_tourList.mp ⟨u, hu.isMTZTourFlow⟩
    exact ⟨T, hne, hnd, hx, hx ▸ hu.length_le⟩
  · exact ⟨Optimization.tourOrderPotential T,
      hx ▸ (isDOPFeasible_tourArcFlow_iff hne hnd).mpr hlen⟩

/-- The set of `DOP`-feasible arc-flow matrices `x` is finite whenever `N` is finite. -/
theorem finite_isDOPFeasible_x {N : Type*} [Fintype N] (d : Option N → Option N → ℝ) (L : ℝ) :
    {x : Option N → Option N → ℝ | ∃ u : N → ℝ, IsDOPFeasible d L x u}.Finite :=
  Optimization.finite_isMTZTourFlow_x.subset fun _ ⟨u, hu⟩ ↦ ⟨u, hu.isMTZTourFlow⟩

/-- Optimal objective value of `DOP` (guarded by feasibility nonemptiness and finiteness in
existence theorems). -/
noncomputable def dopOptVal {N : Type*} [Fintype N] (s : N → ℝ)
    (d : Option N → Option N → ℝ) (L : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x u, IsDOPFeasible d L x u ∧ v = dopObj s x}

lemma dopOptVal_def {N : Type*} [Fintype N] (s : N → ℝ) (d : Option N → Option N → ℝ) (L : ℝ) :
    dopOptVal s d L = sSup {v : ℝ | ∃ x u, IsDOPFeasible d L x u ∧ v = dopObj s x} := rfl

/-- Optimality predicate for a `DOP`-feasible pair `(x, u)`. -/
def IsDOPOptimal {N : Type*} [Fintype N] (s : N → ℝ) (d : Option N → Option N → ℝ) (L : ℝ)
    (x : Option N → Option N → ℝ) (u : N → ℝ) : Prop :=
  IsDOPFeasible d L x u ∧ ∀ x' u', IsDOPFeasible d L x' u' → dopObj s x' ≤ dopObj s x

lemma isDOPOptimal_def {N : Type*} [Fintype N] (s : N → ℝ) (d : Option N → Option N → ℝ) (L : ℝ)
    (x : Option N → Option N → ℝ) (u : N → ℝ) :
    IsDOPOptimal s d L x u =
      (IsDOPFeasible d L x u ∧ ∀ x' u', IsDOPFeasible d L x' u' → dopObj s x' ≤ dopObj s x) :=
  rfl

@[simp, grind =]
lemma isDOPOptimal_iff {N : Type*} [Fintype N] {s : N → ℝ} {d : Option N → Option N → ℝ}
    {L : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ} :
    IsDOPOptimal s d L x u ↔
      IsDOPFeasible d L x u ∧ ∀ x' u', IsDOPFeasible d L x' u' → dopObj s x' ≤ dopObj s x :=
  Iff.rfl

lemma IsDOPOptimal.isDOPFeasible {N : Type*} [Fintype N] {s : N → ℝ}
    {d : Option N → Option N → ℝ} {L : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ}
    (h : IsDOPOptimal s d L x u) :
    IsDOPFeasible d L x u := h.1

lemma IsDOPOptimal.le {N : Type*} [Fintype N] {s : N → ℝ} {d : Option N → Option N → ℝ}
    {L : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ} (h : IsDOPOptimal s d L x u)
    {x' : Option N → Option N → ℝ} {u' : N → ℝ} (h' : IsDOPFeasible d L x' u') :
    dopObj s x' ≤ dopObj s x := h.2 x' u' h'

/-- Any `DOP`-optimal solution attains `dopOptVal s d L`. -/
theorem IsDOPOptimal.dopObj_eq_dopOptVal {N : Type*} [Fintype N] {s : N → ℝ}
    {d : Option N → Option N → ℝ} {L : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ}
    (h : IsDOPOptimal s d L x u) :
    dopObj s x = dopOptVal s d L := by
  have hgreatest :
      IsGreatest {v : ℝ | ∃ x' u', IsDOPFeasible d L x' u' ∧ v = dopObj s x'} (dopObj s x) :=
    ⟨⟨x, u, h.isDOPFeasible, rfl⟩, by
      rintro v ⟨x', u', hx', rfl⟩
      exact h.le hx'⟩
  rw [dopOptVal_def, hgreatest.csSup_eq]

/-- Existence and attainment of a `DOP`-optimal solution whenever the `DOP` feasible region is
nonempty. -/
theorem exists_isDOPOptimal_of_nonempty {N : Type*} [Fintype N] (s : N → ℝ)
    (d : Option N → Option N → ℝ) (L : ℝ) (hne : ∃ x u, IsDOPFeasible d L x u) :
    ∃ x u, IsDOPOptimal s d L x u ∧ dopObj s x = dopOptVal s d L := by
  let S : Set (Option N → Option N → ℝ) := {x | ∃ u : N → ℝ, IsDOPFeasible d L x u}
  have hSfin : S.Finite := finite_isDOPFeasible_x d L
  have hSne : S.Nonempty := let ⟨x, u, hu⟩ := hne; ⟨x, u, hu⟩
  have hSfin_ne : hSfin.toFinset.Nonempty := by
    simpa [Set.Finite.mem_toFinset] using hSne
  obtain ⟨xStar, hxStar_mem, hxStar_max⟩ := hSfin.toFinset.exists_max_image (dopObj s) hSfin_ne
  obtain ⟨uStar, huStar⟩ := hSfin.mem_toFinset.mp hxStar_mem
  have hopt : IsDOPOptimal s d L xStar uStar := by
    refine ⟨huStar, fun x' u' hx' ↦ ?_⟩
    exact hxStar_max x' (hSfin.mem_toFinset.mpr ⟨u', hx'⟩)
  exact ⟨xStar, uStar, hopt, hopt.dopObj_eq_dopOptVal⟩

/-- Exact tour-list supremum representation of `dopOptVal s d L`. -/
theorem dopOptVal_eq_sSup_tourList {N : Type*} [Fintype N] (s : N → ℝ)
    (d : Option N → Option N → ℝ) (L : ℝ) :
    dopOptVal s d L =
      sSup {v : ℝ | ∃ T : List N, T ≠ [] ∧ T.Nodup ∧
        tourArcWeightSum d (Optimization.tourArcFlow T) ≤ L ∧
        v = dopObj s (Optimization.tourArcFlow T)} := by
  rw [dopOptVal_def]
  congr 1
  ext v
  constructor
  · rintro ⟨x, u, hx, rfl⟩
    obtain ⟨T, hne, hnd, rfl, hlen⟩ := exists_isDOPFeasible_iff_exists_tourList.mp ⟨u, hx⟩
    exact ⟨T, hne, hnd, hlen, rfl⟩
  · rintro ⟨T, hne, hnd, hlen, rfl⟩
    exact ⟨Optimization.tourArcFlow T, Optimization.tourOrderPotential T,
      (isDOPFeasible_tourArcFlow_iff hne hnd).mpr hlen, rfl⟩

end DeterministicOP

/-! ### Box uncertainty set and optimistic first-stage feasibility -/

section BoxUncertaintyAndFirstStage

/-- Primitive uncertainty ball `𝒵 = {ζ | ‖ζ‖_∞ ≤ Θ}` represented via `PiLp ⊤` on
`Option N × Option N → ℝ`. -/
def primitiveUncertaintyBall (N : Type*) [Fintype N] (Θ : ℝ) :
    Set (Option N × Option N → ℝ) :=
  {ζ | ‖WithLp.toLp ⊤ ζ‖ ≤ Θ}

lemma primitiveUncertaintyBall_def (N : Type*) [Fintype N] (Θ : ℝ) :
    primitiveUncertaintyBall N Θ = {ζ | ‖WithLp.toLp ⊤ ζ‖ ≤ Θ} := rfl

@[simp, grind =]
lemma mem_primitiveUncertaintyBall_iff {N : Type*} [Fintype N]
    {ζ : Option N × Option N → ℝ} {Θ : ℝ} :
    ζ ∈ primitiveUncertaintyBall N Θ ↔ ‖WithLp.toLp ⊤ ζ‖ ≤ Θ := Iff.rfl

/-- Coordinatewise absolute-value characterization of `primitiveUncertaintyBall`. -/
theorem mem_primitiveUncertaintyBall_iff_abs {N : Type*} [Fintype N]
    {ζ : Option N × Option N → ℝ} {Θ : ℝ} :
    ζ ∈ primitiveUncertaintyBall N Θ ↔ ∀ a b : Option N, |ζ (a, b)| ≤ Θ := by
  rw [mem_primitiveUncertaintyBall_iff, PiLp.norm_toLp, pi_norm_le_iff_of_nonempty]
  simp [Real.norm_eq_abs, Prod.forall]

/-- Box uncertainty set `𝒰 = {d | ∃ ζ ∈ 𝒵, ∀ a b, d a b = dBar a b + ζ (a, b) * dHat a b}`. -/
def boxUncertaintySet {N : Type*} [Fintype N] (dBar dHat : Option N → Option N → ℝ)
    (Θ : ℝ) : Set (Option N → Option N → ℝ) :=
  {d | ∃ ζ ∈ primitiveUncertaintyBall N Θ, ∀ a b, d a b = dBar a b + ζ (a, b) * dHat a b}

lemma boxUncertaintySet_def {N : Type*} [Fintype N] (dBar dHat : Option N → Option N → ℝ)
    (Θ : ℝ) :
    boxUncertaintySet dBar dHat Θ =
      {d | ∃ ζ ∈ primitiveUncertaintyBall N Θ, ∀ a b, d a b = dBar a b + ζ (a, b) * dHat a b} :=
  rfl

@[simp, grind =]
lemma mem_boxUncertaintySet_iff {N : Type*} [Fintype N]
    {dBar dHat d : Option N → Option N → ℝ} {Θ : ℝ} :
    d ∈ boxUncertaintySet dBar dHat Θ ↔
      ∃ ζ ∈ primitiveUncertaintyBall N Θ, ∀ a b, d a b = dBar a b + ζ (a, b) * dHat a b :=
  Iff.rfl

/-- Coordinatewise absolute-value membership characterization of `boxUncertaintySet`. -/
theorem mem_boxUncertaintySet_iff_abs {N : Type*} [Fintype N]
    {dBar dHat d : Option N → Option N → ℝ} {Θ : ℝ} :
    d ∈ boxUncertaintySet dBar dHat Θ ↔
      ∃ ζ : Option N × Option N → ℝ, (∀ a b, |ζ (a, b)| ≤ Θ) ∧
        ∀ a b, d a b = dBar a b + ζ (a, b) * dHat a b := by
  simp only [mem_boxUncertaintySet_iff, mem_primitiveUncertaintyBall_iff_abs]

/-- Interval membership characterization of `boxUncertaintySet` when `0 ≤ Θ` and
`∀ a b, 0 ≤ dHat a b`. -/
theorem mem_boxUncertaintySet_iff_abs_sub {N : Type*} [Fintype N]
    {dBar dHat d : Option N → Option N → ℝ} {Θ : ℝ}
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b, 0 ≤ dHat a b) :
    d ∈ boxUncertaintySet dBar dHat Θ ↔ ∀ a b, |d a b - dBar a b| ≤ Θ * dHat a b := by
  rw [mem_boxUncertaintySet_iff_abs]
  refine ⟨?_, ?_⟩
  · rintro ⟨ζ, hζ, hd⟩ a b
    rw [hd a b, add_sub_cancel_left, abs_mul, abs_of_nonneg (hdHat a b)]
    exact mul_le_mul_of_nonneg_right (hζ a b) (hdHat a b)
  · intro h
    refine ⟨fun p ↦ if dHat p.1 p.2 = 0 then 0 else (d p.1 p.2 - dBar p.1 p.2) / dHat p.1 p.2,
      fun a b ↦ ?_, fun a b ↦ ?_⟩
    · by_cases h0 : dHat a b = 0
      · simp [h0, hΘ]
      · have hpos : 0 < dHat a b := lt_of_le_of_ne (hdHat a b) (Ne.symm h0)
        simp only [h0, ↓reduceIte, abs_div, abs_of_pos hpos]
        exact (div_le_iff₀ hpos).mpr (h a b)
    · by_cases h0 : dHat a b = 0
      · have hle0 : |d a b - dBar a b| ≤ 0 := by simpa [h0] using h a b
        have heq : d a b = dBar a b := sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
        simp [h0, heq]
      · simp [h0]

/-- `boxUncertaintySet dBar dHat Θ` is nonempty if and only if `0 ≤ Θ`. -/
theorem boxUncertaintySet_nonempty_iff {N : Type*} [Fintype N]
    (dBar dHat : Option N → Option N → ℝ) {Θ : ℝ} :
    (boxUncertaintySet dBar dHat Θ).Nonempty ↔ 0 ≤ Θ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd⟩
    obtain ⟨ζ, hζ, _⟩ := mem_boxUncertaintySet_iff_abs.mp hd
    exact (abs_nonneg (ζ (none, none))).trans (hζ none none)
  · intro hΘ
    exact ⟨dBar, mem_boxUncertaintySet_iff_abs.mpr
      ⟨0, fun a b ↦ by simp [hΘ], fun a b ↦ by simp⟩⟩

/-- `boxUncertaintySet` is monotone in the size parameter `Θ`. -/
theorem boxUncertaintySet_mono {N : Type*} [Fintype N]
    (dBar dHat : Option N → Option N → ℝ) {Θ₁ Θ₂ : ℝ} (hΘ : Θ₁ ≤ Θ₂) :
    boxUncertaintySet dBar dHat Θ₁ ⊆ boxUncertaintySet dBar dHat Θ₂ := by
  intro d hd
  obtain ⟨ζ, hζ, heq⟩ := mem_boxUncertaintySet_iff_abs.mp hd
  exact mem_boxUncertaintySet_iff_abs.mpr ⟨ζ, fun a b ↦ (hζ a b).trans hΘ, heq⟩

/-- Upper extreme weight vector `d^u = dBar + Θ * dHat`. -/
def upperExtremeWeight {N : Type*} (dBar dHat : Option N → Option N → ℝ) (Θ : ℝ)
    (a b : Option N) : ℝ :=
  dBar a b + Θ * dHat a b

lemma upperExtremeWeight_def {N : Type*} (dBar dHat : Option N → Option N → ℝ) (Θ : ℝ)
    (a b : Option N) :
    upperExtremeWeight dBar dHat Θ a b = dBar a b + Θ * dHat a b := rfl

@[simp, grind =]
lemma upperExtremeWeight_apply {N : Type*} (dBar dHat : Option N → Option N → ℝ) (Θ : ℝ)
    (a b : Option N) :
    upperExtremeWeight dBar dHat Θ a b = dBar a b + Θ * dHat a b := rfl

/-- Lower extreme weight vector `d^l = dBar - Θ * dHat`. -/
def lowerExtremeWeight {N : Type*} (dBar dHat : Option N → Option N → ℝ) (Θ : ℝ)
    (a b : Option N) : ℝ :=
  dBar a b - Θ * dHat a b

lemma lowerExtremeWeight_def {N : Type*} (dBar dHat : Option N → Option N → ℝ) (Θ : ℝ)
    (a b : Option N) :
    lowerExtremeWeight dBar dHat Θ a b = dBar a b - Θ * dHat a b := rfl

@[simp, grind =]
lemma lowerExtremeWeight_apply {N : Type*} (dBar dHat : Option N → Option N → ℝ) (Θ : ℝ)
    (a b : Option N) :
    lowerExtremeWeight dBar dHat Θ a b = dBar a b - Θ * dHat a b := rfl

/-- When `0 ≤ Θ`, `upperExtremeWeight dBar dHat Θ` belongs to `boxUncertaintySet dBar dHat Θ`. -/
theorem upperExtremeWeight_mem_boxUncertaintySet {N : Type*} [Fintype N]
    (dBar dHat : Option N → Option N → ℝ) {Θ : ℝ} (hΘ : 0 ≤ Θ) :
    upperExtremeWeight dBar dHat Θ ∈ boxUncertaintySet dBar dHat Θ := by
  refine mem_boxUncertaintySet_iff_abs.mpr ⟨fun _ ↦ Θ, fun _ _ ↦ ?_, fun a b ↦ rfl⟩
  rw [abs_of_nonneg hΘ]

/-- When `0 ≤ Θ`, `lowerExtremeWeight dBar dHat Θ` belongs to `boxUncertaintySet dBar dHat Θ`. -/
theorem lowerExtremeWeight_mem_boxUncertaintySet {N : Type*} [Fintype N]
    (dBar dHat : Option N → Option N → ℝ) {Θ : ℝ} (hΘ : 0 ≤ Θ) :
    lowerExtremeWeight dBar dHat Θ ∈ boxUncertaintySet dBar dHat Θ := by
  refine mem_boxUncertaintySet_iff_abs.mpr ⟨fun _ ↦ -Θ, fun _ _ ↦ ?_, fun a b ↦ ?_⟩
  · rw [abs_neg, abs_of_nonneg hΘ]
  · simp [lowerExtremeWeight_apply, sub_eq_add_neg]

/-- Every member of `boxUncertaintySet dBar dHat Θ` is bounded coordinatewise above by
`upperExtremeWeight dBar dHat Θ` whenever `∀ a b, 0 ≤ dHat a b`. -/
theorem le_upperExtremeWeight_of_mem_boxUncertaintySet {N : Type*} [Fintype N]
    {dBar dHat d : Option N → Option N → ℝ} {Θ : ℝ}
    (hdHat : ∀ a b, 0 ≤ dHat a b) (hd : d ∈ boxUncertaintySet dBar dHat Θ) (a b : Option N) :
    d a b ≤ upperExtremeWeight dBar dHat Θ a b := by
  obtain ⟨ζ, hζ, heq⟩ := mem_boxUncertaintySet_iff_abs.mp hd
  rw [heq a b, upperExtremeWeight_apply]
  have hle : ζ (a, b) ≤ Θ := (le_abs_self _).trans (hζ a b)
  linarith [mul_le_mul_of_nonneg_right hle (hdHat a b)]

/-- Every member of `boxUncertaintySet dBar dHat Θ` is bounded coordinatewise below by
`lowerExtremeWeight dBar dHat Θ` whenever `∀ a b, 0 ≤ dHat a b`. -/
theorem lowerExtremeWeight_le_of_mem_boxUncertaintySet {N : Type*} [Fintype N]
    {dBar dHat d : Option N → Option N → ℝ} {Θ : ℝ}
    (hdHat : ∀ a b, 0 ≤ dHat a b) (hd : d ∈ boxUncertaintySet dBar dHat Θ) (a b : Option N) :
    lowerExtremeWeight dBar dHat Θ a b ≤ d a b := by
  obtain ⟨ζ, hζ, heq⟩ := mem_boxUncertaintySet_iff_abs.mp hd
  rw [heq a b, lowerExtremeWeight_apply]
  have hle : -Θ ≤ ζ (a, b) := neg_le.mp ((neg_le_abs _).trans (hζ a b))
  linarith [mul_le_mul_of_nonneg_right hle (hdHat a b)]

/-- Uncurried image bridge identifying `boxUncertaintySet dBar dHat Θ` with the full-budget
Bertsimas–Sim `Optimization.budgetedUncertaintySet` anchored at `lowerExtremeWeight dBar dHat Θ`
with deviation `2 * Θ * dHat`. -/
theorem boxUncertaintySet_eq_budgetedUncertaintySet {N : Type*} [Fintype N]
    (dBar dHat : Option N → Option N → ℝ) {Θ : ℝ} (hΘ : 0 ≤ Θ) :
    Function.uncurry '' boxUncertaintySet dBar dHat Θ =
      Optimization.budgetedUncertaintySet
        (Function.uncurry (lowerExtremeWeight dBar dHat Θ))
        (fun p ↦ 2 * Θ * dHat p.1 p.2)
        (Fintype.card (Option N × Option N)) := by
  rw [Optimization.budgetedUncertaintySet_of_card_le _ _ le_rfl]
  ext v
  simp only [Set.mem_image, mem_boxUncertaintySet_iff_abs, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨d, ⟨ζ, hζ, hd⟩, rfl⟩
    by_cases hΘ0 : Θ = 0
    · refine ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, funext fun p ↦ ?_⟩
      have hζ0 : ζ (p.1, p.2) = 0 := by
        have hle : |ζ (p.1, p.2)| ≤ 0 := by simpa [hΘ0] using hζ p.1 p.2
        exact abs_nonpos_iff.mp hle
      simp [Function.uncurry, lowerExtremeWeight_apply, hd p.1 p.2, hΘ0, hζ0]
    · have hΘpos : 0 < Θ := lt_of_le_of_ne hΘ (Ne.symm hΘ0)
      refine ⟨fun p ↦ (ζ (p.1, p.2) / Θ + 1) / 2, fun p ↦ ?_, funext fun p ↦ ?_⟩
      · have habs : -Θ ≤ ζ (p.1, p.2) ∧ ζ (p.1, p.2) ≤ Θ := abs_le.mp (hζ p.1 p.2)
        have hdiv1 : -1 ≤ ζ (p.1, p.2) / Θ := by
          rw [le_div_iff₀ hΘpos]; linarith [habs.1]
        have hdiv2 : ζ (p.1, p.2) / Θ ≤ 1 := by
          rw [div_le_iff₀ hΘpos]; linarith [habs.2]
        exact ⟨by linarith, by linarith⟩
      · simp only [Function.uncurry, lowerExtremeWeight_apply, hd p.1 p.2]
        field_simp [hΘpos.ne']
        ring
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨fun a b ↦ lowerExtremeWeight dBar dHat Θ a b + 2 * Θ * dHat a b * δ (a, b),
      ⟨fun p ↦ Θ * (2 * δ p - 1), fun a b ↦ ?_, fun a b ↦ ?_⟩, funext fun p ↦ rfl⟩
    · have h0 := (hδ (a, b)).1
      have h1 := (hδ (a, b)).2
      rw [abs_mul, abs_of_nonneg hΘ]
      have hmid : |2 * δ (a, b) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      simpa using mul_le_mul_of_nonneg_left hmid hΘ
    · simp only [lowerExtremeWeight_apply]
      ring

/-- Optimistic first-stage feasibility: `(x, u)` satisfies the MTZ tour-flow constraints and the
optimistic length budget `∑ (dBar - dHat) * x ≤ L`. -/
def IsFirstStageFeasible {N : Type*} [Fintype N] (dBar dHat : Option N → Option N → ℝ)
    (L : ℝ) (x : Option N → Option N → ℝ) (u : N → ℝ) : Prop :=
  Optimization.IsMTZTourFlow x u ∧ tourArcWeightSum (fun a b ↦ dBar a b - dHat a b) x ≤ L

lemma isFirstStageFeasible_def {N : Type*} [Fintype N] (dBar dHat : Option N → Option N → ℝ)
    (L : ℝ) (x : Option N → Option N → ℝ) (u : N → ℝ) :
    IsFirstStageFeasible dBar dHat L x u =
      (Optimization.IsMTZTourFlow x u ∧
        tourArcWeightSum (fun a b ↦ dBar a b - dHat a b) x ≤ L) := rfl

@[simp, grind =]
lemma isFirstStageFeasible_iff {N : Type*} [Fintype N]
    {dBar dHat : Option N → Option N → ℝ} {L : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ} :
    IsFirstStageFeasible dBar dHat L x u ↔
      Optimization.IsMTZTourFlow x u ∧
        tourArcWeightSum (fun a b ↦ dBar a b - dHat a b) x ≤ L := Iff.rfl

lemma IsFirstStageFeasible.isMTZTourFlow {N : Type*} [Fintype N]
    {dBar dHat : Option N → Option N → ℝ} {L : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ} (h : IsFirstStageFeasible dBar dHat L x u) :
    Optimization.IsMTZTourFlow x u := h.1

lemma IsFirstStageFeasible.length_le {N : Type*} [Fintype N]
    {dBar dHat : Option N → Option N → ℝ} {L : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ} (h : IsFirstStageFeasible dBar dHat L x u) :
    tourArcWeightSum (fun a b ↦ dBar a b - dHat a b) x ≤ L := h.2

/-- The set of first-stage feasible arc-flow matrices `x` is finite whenever `N` is finite. -/
theorem finite_isFirstStageFeasible_x {N : Type*} [Fintype N]
    (dBar dHat : Option N → Option N → ℝ) (L : ℝ) :
    {x : Option N → Option N → ℝ | ∃ u : N → ℝ, IsFirstStageFeasible dBar dHat L x u}.Finite :=
  Optimization.finite_isMTZTourFlow_x.subset fun _ ⟨u, hu⟩ ↦ ⟨u, hu.isMTZTourFlow⟩

/-- Any MTZ tour flow satisfying the length constraint for all realizations in a nonempty box
uncertainty set `boxUncertaintySet dBar dHat Θ` (`0 ≤ Θ`, `0 ≤ dHat`) satisfies the optimistic
first-stage constraint `IsFirstStageFeasible`. -/
theorem isFirstStageFeasible_of_forall_mem_boxUncertaintySet {N : Type*} [Fintype N]
    {dBar dHat : Option N → Option N → ℝ} {Θ L : ℝ} (hΘ : 0 ≤ Θ)
    (hdHat : ∀ a b, 0 ≤ dHat a b) {x : Option N → Option N → ℝ} {u : N → ℝ}
    (hmtz : Optimization.IsMTZTourFlow x u)
    (hrob : ∀ d ∈ boxUncertaintySet dBar dHat Θ, tourArcWeightSum d x ≤ L) :
    IsFirstStageFeasible dBar dHat L x u := by
  have hdBar_mem : dBar ∈ boxUncertaintySet dBar dHat Θ :=
    mem_boxUncertaintySet_iff_abs.mpr ⟨0, fun _ _ ↦ by simp [hΘ], fun _ _ ↦ by simp⟩
  have hle : tourArcWeightSum (fun a b ↦ dBar a b - dHat a b) x ≤ tourArcWeightSum dBar x :=
    tourArcWeightSum_mono (fun a b ↦ sub_le_self _ (hdHat a b))
      (fun a b ↦ (hmtz.isBinary a b).nonneg)
  exact ⟨hmtz, hle.trans (hrob dBar hdBar_mem)⟩

end BoxUncertaintyAndFirstStage

/-! ### Tour prefix distances and triangle-inequality monotonicity -/

section TourPrefixLengths

/-- Prefix path distance `dist(v_0, v_1, ..., v_k)` along a customer list `T` under weights `d`:
equals `d none (some T[0]) + ∑ r ∈ Finset.range (k - 1), d (some T[r]) (some T[r + 1])` for
`1 ≤ k ≤ T.length`, and `0` otherwise. -/
def tourPrefixDist {N : Type*} (d : Option N → Option N → ℝ) (T : List N) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ T.length then
    d none (some (T[0]'(by omega))) +
      ∑ r ∈ Finset.range (k - 1),
        if hr : r + 1 < T.length then d (some T[r]) (some T[r + 1]) else 0
  else 0

lemma tourPrefixDist_def {N : Type*} (d : Option N → Option N → ℝ) (T : List N) (k : ℕ) :
    tourPrefixDist d T k =
      if h : 1 ≤ k ∧ k ≤ T.length then
        d none (some (T[0]'(by omega))) +
          ∑ r ∈ Finset.range (k - 1),
            if hr : r + 1 < T.length then d (some T[r]) (some T[r + 1]) else 0
      else 0 := rfl

@[simp]
lemma tourPrefixDist_zero {N : Type*} (d : Option N → Option N → ℝ) (T : List N) :
    tourPrefixDist d T 0 = 0 := by rw [tourPrefixDist_def]; simp

private lemma tourPrefixDist_of_le {N : Type*} (d : Option N → Option N → ℝ)
    {T : List N} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ T.length) :
    tourPrefixDist d T k =
      d none (some (T[0]'(by omega))) +
        ∑ r ∈ Finset.range (k - 1),
          if hr : r + 1 < T.length then d (some T[r]) (some T[r + 1]) else 0 := by
  have h : 1 ≤ k ∧ k ≤ T.length := ⟨hk1, hk2⟩
  rw [tourPrefixDist_def]; simp [h]

/-- At `k = 1`, `tourPrefixDist d T 1` equals the first arc weight `d none (some T[0])`. -/
theorem tourPrefixDist_one {N : Type*} (d : Option N → Option N → ℝ) {T : List N}
    (hT : 1 ≤ T.length) :
    tourPrefixDist d T 1 = d none (some (T[0]'hT)) := by
  rw [tourPrefixDist_of_le d le_rfl hT]; simp

/-- Step recurrence for `tourPrefixDist` along `T` for `1 ≤ k` and `k + 1 ≤ T.length`. -/
theorem tourPrefixDist_succ {N : Type*} (d : Option N → Option N → ℝ) {T : List N}
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ T.length) :
    tourPrefixDist d T (k + 1) =
      tourPrefixDist d T k + d (some (T[k - 1]'(by omega))) (some (T[k]'(by omega))) := by
  rw [tourPrefixDist_of_le d (by omega) hk2, tourPrefixDist_of_le d hk1 (by omega)]
  have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
  rw [hsub, Finset.sum_range_succ]
  have hlt : (k - 1) + 1 < T.length := by omega
  have hterm :
      (if hr : (k - 1) + 1 < T.length then
          d (some T[k - 1]) (some T[(k - 1) + 1])
        else 0) = d (some (T[k - 1]'(by omega))) (some (T[k]'(by omega))) := by
    simp only [hlt, ↓reduceDIte]
    congr 2; simp [Nat.sub_add_cancel hk1]
  rw [hterm, add_assoc]

/-- Weight monotonicity of `tourPrefixDist`. -/
theorem tourPrefixDist_mono_weight {N : Type*} {d₁ d₂ : Option N → Option N → ℝ}
    (hd : ∀ a b : Option N, d₁ a b ≤ d₂ a b) (T : List N) (k : ℕ) :
    tourPrefixDist d₁ T k ≤ tourPrefixDist d₂ T k := by
  rw [tourPrefixDist_def, tourPrefixDist_def]
  split_ifs with h
  · refine add_le_add (hd _ _) (Finset.sum_le_sum fun r _ ↦ ?_)
    split_ifs <;> [exact hd _ _; exact le_rfl]
  · exact le_rfl

/-- Prefix-index monotonicity of `tourPrefixDist` when arc weights are nonnegative. -/
theorem tourPrefixDist_mono_idx {N : Type*} {d : Option N → Option N → ℝ}
    (hd : ∀ a b : Option N, 0 ≤ d a b) {T : List N} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ T.length) :
    tourPrefixDist d T k₁ ≤ tourPrefixDist d T k₂ := by
  by_cases hk₁0 : k₁ = 0
  · subst hk₁0
    rw [tourPrefixDist_zero, tourPrefixDist_def]
    split_ifs with h
    · refine add_nonneg (hd _ _) (Finset.sum_nonneg fun r _ ↦ ?_)
      split_ifs <;> [exact hd _ _; exact le_rfl]
    · exact le_rfl
  · have hk₁1 : 1 ≤ k₁ := Nat.pos_of_ne_zero hk₁0
    rw [tourPrefixDist_of_le d hk₁1 (hk.trans hk₂), tourPrefixDist_of_le d (hk₁1.trans hk) hk₂]
    refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le_sub_right hk 1)) fun r _ _ ↦ ?_)
    split_ifs <;> [exact hd _ _; exact le_rfl]

/-- Prefix length including the expected return arc to the depot: for `1 ≤ k ≤ T.length`,
`tourPrefixDist d T k + dBar (some T[k - 1]) none`, and `0` otherwise. -/
def tourPrefixReturnLength {N : Type*} (d dBar : Option N → Option N → ℝ)
    (T : List N) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ T.length then
    tourPrefixDist d T k + dBar (some (T[k - 1]'(by omega))) none
  else 0

lemma tourPrefixReturnLength_def {N : Type*} (d dBar : Option N → Option N → ℝ)
    (T : List N) (k : ℕ) :
    tourPrefixReturnLength d dBar T k =
      if h : 1 ≤ k ∧ k ≤ T.length then
        tourPrefixDist d T k + dBar (some (T[k - 1]'(by omega))) none
      else 0 := rfl

@[simp]
lemma tourPrefixReturnLength_zero {N : Type*} (d dBar : Option N → Option N → ℝ) (T : List N) :
    tourPrefixReturnLength d dBar T 0 = 0 := by rw [tourPrefixReturnLength_def]; simp

/-- Expansion of `tourPrefixReturnLength d dBar T k` for `1 ≤ k ≤ T.length`. -/
theorem tourPrefixReturnLength_eq_add {N : Type*} (d dBar : Option N → Option N → ℝ)
    {T : List N} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ T.length) :
    tourPrefixReturnLength d dBar T k =
      tourPrefixDist d T k + dBar (some (T[k - 1]'(by omega))) none := by
  have h : 1 ≤ k ∧ k ≤ T.length := ⟨hk1, hk2⟩
  rw [tourPrefixReturnLength_def]; simp [h]

/-- At `k = 1`, `tourPrefixReturnLength d dBar T 1` equals
`d none (some T[0]) + dBar (some T[0]) none`. -/
theorem tourPrefixReturnLength_one {N : Type*} (d dBar : Option N → Option N → ℝ)
    {T : List N} (hT : 1 ≤ T.length) :
    tourPrefixReturnLength d dBar T 1 =
      d none (some (T[0]'hT)) + dBar (some (T[0]'hT)) none := by
  rw [tourPrefixReturnLength_eq_add d dBar le_rfl hT, tourPrefixDist_one d hT]

/-- Step expression for `tourPrefixReturnLength` at `k + 1` (`1 ≤ k`, `k + 1 ≤ T.length`). -/
theorem tourPrefixReturnLength_succ {N : Type*} (d dBar : Option N → Option N → ℝ)
    {T : List N} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ T.length) :
    tourPrefixReturnLength d dBar T (k + 1) =
      tourPrefixDist d T k +
        d (some (T[k - 1]'(by omega))) (some (T[k]'(by omega))) +
        dBar (some (T[k]'(by omega))) none := by
  rw [tourPrefixReturnLength_eq_add d dBar (by omega) hk2, tourPrefixDist_succ d hk1 hk2]
  rfl

/-- Weight monotonicity of `tourPrefixReturnLength`. -/
theorem tourPrefixReturnLength_mono_weight {N : Type*}
    {d₁ d₂ dBar₁ dBar₂ : Option N → Option N → ℝ}
    (hd : ∀ a b : Option N, d₁ a b ≤ d₂ a b) (hdBar : ∀ a b : Option N, dBar₁ a b ≤ dBar₂ a b)
    (T : List N) (k : ℕ) :
    tourPrefixReturnLength d₁ dBar₁ T k ≤ tourPrefixReturnLength d₂ dBar₂ T k := by
  rw [tourPrefixReturnLength_def, tourPrefixReturnLength_def]
  split_ifs
  · exact add_le_add (tourPrefixDist_mono_weight hd T k) (hdBar _ _)
  · exact le_rfl

/-- Single-step monotonicity of `tourPrefixReturnLength` under the depot triangle inequality on
`dBar` and `dBar ≤ d`. -/
theorem tourPrefixReturnLength_le_succ {N : Type*} {d dBar : Option N → Option N → ℝ}
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hle : ∀ a b : Option N, dBar a b ≤ d a b) {T : List N} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ T.length) :
    tourPrefixReturnLength d dBar T k ≤ tourPrefixReturnLength d dBar T (k + 1) := by
  rw [tourPrefixReturnLength_eq_add d dBar hk1 (by omega),
    tourPrefixReturnLength_succ d dBar hk1 hk2]
  have h1 := htri (some (T[k - 1]'(by omega))) (some (T[k]'(by omega)))
  have h2 := hle (some (T[k - 1]'(by omega))) (some (T[k]'(by omega)))
  linarith

/-- Prefix-index monotonicity of `tourPrefixReturnLength` (`1 ≤ k₁ ≤ k₂ ≤ T.length`) under the
depot triangle inequality on `dBar` and `dBar ≤ d`. -/
theorem tourPrefixReturnLength_le_of_le {N : Type*} {d dBar : Option N → Option N → ℝ}
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hle : ∀ a b : Option N, dBar a b ≤ d a b) {T : List N} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ T.length) :
    tourPrefixReturnLength d dBar T k₁ ≤ tourPrefixReturnLength d dBar T k₂ := by
  induction k₂ with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · have hk₁m : k₁ ≤ m := Nat.lt_succ_iff.mp hlt
      exact (ih hk₁m (by omega)).trans
        (tourPrefixReturnLength_le_succ htri hle (hk₁.trans hk₁m) hk₂)

/-- At `k = T.length`, `tourPrefixReturnLength d d T T.length` equals the total tour length
`tourArcWeightSum d (Optimization.tourArcFlow T)` for any nonempty duplicate-free list `T`. -/
theorem tourPrefixReturnLength_length_self {N : Type*} [Fintype N]
    (d : Option N → Option N → ℝ) {T : List N} (hne : T ≠ []) (hnd : T.Nodup) :
    tourPrefixReturnLength d d T T.length = tourArcWeightSum d (Optimization.tourArcFlow T) := by
  have hpos : 1 ≤ T.length := List.length_pos_of_ne_nil hne
  rw [tourPrefixReturnLength_eq_add d d hpos le_rfl, tourPrefixDist_of_le d hpos le_rfl,
    tourArcWeightSum_tourArcFlow hne hnd d, List.head_eq_getElem_zero hne,
    List.getLast_eq_getElem hne]

/-- Every prefix return length `tourPrefixReturnLength d dBar T k` (`1 ≤ k ≤ T.length`) is bounded
above by the total tour weight `tourArcWeightSum d (Optimization.tourArcFlow T)` when `T ≠ []`,
`T.Nodup`, `dBar` satisfies the depot triangle inequality, and `dBar ≤ d`. -/
theorem tourPrefixReturnLength_le_total {N : Type*} [Fintype N]
    {d dBar : Option N → Option N → ℝ}
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hle : ∀ a b : Option N, dBar a b ≤ d a b)
    {T : List N} (hne : T ≠ []) (hnd : T.Nodup) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ T.length) :
    tourPrefixReturnLength d dBar T k ≤ tourArcWeightSum d (Optimization.tourArcFlow T) := by
  have h1 : tourPrefixReturnLength d dBar T k ≤ tourPrefixReturnLength d dBar T T.length :=
    tourPrefixReturnLength_le_of_le htri hle hk1 hk2 le_rfl
  have h2 : tourPrefixReturnLength d dBar T T.length ≤ tourPrefixReturnLength d d T T.length :=
    tourPrefixReturnLength_mono_weight (fun _ _ ↦ le_rfl) hle T T.length
  exact (h1.trans h2).trans_eq (tourPrefixReturnLength_length_self d hne hnd)

end TourPrefixLengths

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Evaluates `euclideanWeights pos a b` from explicit planar `Fin 2` coordinate triples. -/
lemma euclideanWeights_toLp_fin2 {N : Type*}
    {pos : Option N → EuclideanSpace ℝ (Fin 2)} {a b : Option N} {x₁ y₁ x₂ y₂ r : ℝ}
    (ha : pos a = WithLp.toLp 2 ![x₁, y₁]) (hb : pos b = WithLp.toLp 2 ![x₂, y₂])
    (hr : 0 ≤ r) (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) :
    euclideanWeights pos a b = r := by
  rw [euclideanWeights_apply, ha, hb]
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.dist_eq, sq_abs]
  rw [hsq, Real.sqrt_sq hr]

/-- Exact four-case classification of feasible MTZ tour arc flows over `Fin 2`. -/
lemma isMTZTourFlow_fin2_cases {x : Option (Fin 2) → Option (Fin 2) → ℝ} {u : Fin 2 → ℝ}
    (h : Optimization.IsMTZTourFlow x u) :
    x = Optimization.tourArcFlow [0] ∨ x = Optimization.tourArcFlow [1] ∨
      x = Optimization.tourArcFlow [0, 1] ∨ x = Optimization.tourArcFlow [1, 0] := by
  obtain ⟨T, hne, hnd, rfl, _, _⟩ := h.exists_tourList
  rcases T with _ | ⟨a, tl⟩
  · exact (hne rfl).elim
  · rcases tl with _ | ⟨b, tl'⟩
    · fin_cases a <;> simp
    · have hlen := hnd.length_le_card
      simp only [List.length_cons, Fintype.card_fin] at hlen
      obtain rfl : tl' = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hab : a ≠ b := fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ by simp)
      fin_cases a <;> fin_cases b <;> simp at hab ⊢

/-- Exact four-case classification of nonempty duplicate-free `Fin 2` customer lists supporting
an MTZ tour flow. -/
lemma tourList_fin2_eq_of_isMTZTourFlow {T : List (Fin 2)} (hne : T ≠ []) (hnd : T.Nodup)
    {u : Fin 2 → ℝ} (h : Optimization.IsMTZTourFlow (Optimization.tourArcFlow T) u) :
    T = [0] ∨ T = [1] ∨ T = [0, 1] ∨ T = [1, 0] := by
  rcases isMTZTourFlow_fin2_cases h with heq | heq | heq | heq
  · exact Or.inl ((Optimization.tourArcFlow_eq_iff hne hnd (by decide) (by decide)).mp heq)
  · exact Or.inr (Or.inl ((Optimization.tourArcFlow_eq_iff hne hnd (by decide) (by decide)).mp heq))
  · exact Or.inr (Or.inr (Or.inl
      ((Optimization.tourArcFlow_eq_iff hne hnd (by decide) (by decide)).mp heq)))
  · exact Or.inr (Or.inr (Or.inr
      ((Optimization.tourArcFlow_eq_iff hne hnd (by decide) (by decide)).mp heq)))

/-- Concrete 2-customer Euclidean witness on `Fin 2` (a `3–4–5` right triangle with budget `L = 12`
and uncertainty parameter `Θ = 1 / 2`) jointly inhabiting `euclideanWeights`, `IsDOPFeasible`,
`IsDOPOptimal`, `boxUncertaintySet`, `IsFirstStageFeasible`, and `tourPrefixReturnLength`. -/
theorem exists_dopOptimal_and_firstStageFeasible_fin2 :
    ∃ (pos : Option (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (s : Fin 2 → ℝ) (dHat : Option (Fin 2) → Option (Fin 2) → ℝ)
      (x : Option (Fin 2) → Option (Fin 2) → ℝ) (u : Fin 2 → ℝ),
      let dBar := euclideanWeights pos
      IsDOPOptimal s dBar 12 x u ∧
        IsFirstStageFeasible dBar dHat 12 x u ∧
        upperExtremeWeight dBar dHat (1 / 2) ∈ boxUncertaintySet dBar dHat (1 / 2) ∧
        tourPrefixReturnLength (upperExtremeWeight dBar dHat (1 / 2)) dBar [0, 1] 1 ≤ 12 := by
  let pos : Option (Fin 2) → EuclideanSpace ℝ (Fin 2)
    | none => WithLp.toLp 2 ![0, 0]
    | some 0 => WithLp.toLp 2 ![3, 0]
    | some 1 => WithLp.toLp 2 ![3, 4]
  let s : Fin 2 → ℝ := ![10, 20]
  let dBar := euclideanWeights pos
  let dHat : Option (Fin 2) → Option (Fin 2) → ℝ := fun a b ↦ (1 / 5 : ℝ) * dBar a b
  let T : List (Fin 2) := [0, 1]
  have hTne : T ≠ [] := List.cons_ne_nil _ _
  have hTnd : T.Nodup := by decide
  have hd_none_0 : dBar none (some 0) = 3 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have hd_0_1 : dBar (some 0) (some 1) = 4 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have hd_1_none : dBar (some 1) none = 5 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have hlen : tourArcWeightSum dBar (Optimization.tourArcFlow T) = 12 := by
    rw [tourArcWeightSum_tourArcFlow hTne hTnd dBar]
    simp only [T, List.head_cons, List.getLast_cons (List.cons_ne_nil _ _),
      List.getLast_singleton, List.length_cons, List.length_nil]
    norm_num [hd_none_0, hd_0_1, hd_1_none]
  have hfeas : IsDOPFeasible dBar 12 (Optimization.tourArcFlow T)
      (Optimization.tourOrderPotential T) := (isDOPFeasible_tourArcFlow_iff hTne hTnd).mpr hlen.le
  have hopt : IsDOPOptimal s dBar 12 (Optimization.tourArcFlow T)
      (Optimization.tourOrderPotential T) := by
    refine ⟨hfeas, fun x' u' hx' ↦ ?_⟩
    have hobjT : dopObj s (Optimization.tourArcFlow T) = 30 := by
      rw [dopObj_tourArcFlow_eq_listSum s hTnd]; norm_num [T, s]
    have hle_sum : dopObj s x' ≤ 30 := by
      rw [dopObj_def, Fin.sum_univ_two]
      have hvis : ∀ i : Fin 2, dopCustomerVisit x' i ≤ 1 := fun i ↦ by
        rw [dopCustomerVisit_eq_sum_of_diag_zero (hx'.isMTZTourFlow.self_eq_zero (some i))]
        exact hx'.isMTZTourFlow.sum_out_some_le_one i
      have hnonneg : ∀ i : Fin 2, 0 ≤ s i := fun i ↦ by fin_cases i <;> norm_num [s]
      have h0 := mul_le_mul_of_nonneg_left (hvis 0) (hnonneg 0)
      have h1 := mul_le_mul_of_nonneg_left (hvis 1) (hnonneg 1)
      norm_num [s] at h0 h1 ⊢; linarith
    linarith
  have hfirst : IsFirstStageFeasible dBar dHat 12 (Optimization.tourArcFlow T)
      (Optimization.tourOrderPotential T) := by
    refine ⟨hfeas.isMTZTourFlow, ?_⟩
    have hsub : tourArcWeightSum (fun a b ↦ dBar a b - dHat a b) (Optimization.tourArcFlow T) ≤
        tourArcWeightSum dBar (Optimization.tourArcFlow T) :=
      tourArcWeightSum_mono
        (fun a b ↦ sub_le_self _ (mul_nonneg (by norm_num) (euclideanWeights_nonneg pos a b)))
        (fun a b ↦ (hfeas.isMTZTourFlow.isBinary a b).nonneg)
    linarith
  have hpref : tourPrefixReturnLength (upperExtremeWeight dBar dHat (1 / 2)) dBar T 1 ≤ 12 := by
    rw [tourPrefixReturnLength_one (upperExtremeWeight dBar dHat (1 / 2)) dBar (by decide)]
    simp only [upperExtremeWeight_apply, T, List.getElem_cons_zero, dHat]
    have hd_0_none : dBar (some 0) none = 3 := by
      simpa [dBar, euclideanWeights_apply, dist_comm] using hd_none_0
    rw [hd_none_0, hd_0_none]; norm_num
  exact ⟨pos, s, dHat, Optimization.tourArcFlow T, Optimization.tourOrderPotential T,
    hopt, hfirst, upperExtremeWeight_mem_boxUncertaintySet dBar dHat (by norm_num), hpref⟩

end Witness

end Papers.arxiv_1701_00090.Orienteering
