module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Bin Xiao, Nguyen Van Tuyen, Jen-Chih Yao,
   Ching-Feng Wen, "Locally Lipschitz vector optimization problems: second-order constraint
   qualifications, regularity condition and KKT necessary optimality conditions",
   arXiv:1710.03989 (v4), https://arxiv.org/abs/1710.03989v4. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_1710_03989.ConstraintQualifications

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal First- and Second-Order Optimality Conditions for Weak and Pareto Efficiency

This module formalizes first- and second-order primal Karush–Kuhn–Tucker-type necessary optimality
conditions for local and global weak Pareto and Pareto efficient solutions of inequality-constrained
locally Lipschitz vector optimization problems on a real normed space `X` in Lean with standard
axioms:

- **First-order primal necessary optimality conditions**: inconsistency of the strict-objective /
  nonpositive-active-constraint Clarke directional derivative system under local weak efficiency
  (or local/global Pareto efficiency) and `HasWARC`, with corollaries under `HasACQ`, `HasZCQ`, and
  `HasMFCQ`.
- **Single-objective sublevel regularity bridges**: `guptaSublevelSet` and `guptaLinearizedSet`,
  showing that both the direct Bouligand inclusion and (under convexity of `feasibleSet g`) the
  closed-convex-hull Bouligand inclusion imply `HasWARC`.
- **Second-order primal necessary optimality conditions**: inconsistency of the directional
  second-order Clarke–Páles–Zeidan system along a critical direction under `HasWASRC` and of the
  full lexicographic second-order primal system when `HasWASRC` holds along all critical directions,
  with corollaries under `HasASCQ`, `HasZSCQ`, and `HasMFSCQ`, plus the `C¹` classical second-order
  directional derivative specialization.
- **Nondifferentiable and zero-interior separating examples**: `ex41Obj` / `ex41Con` (`Fin 3`
  objectives, `Fin 1` nondifferentiable constraint) separating `HasWASRC` from `HasZSCQ`, and
  `ex42Obj` / `ex42Con` (`Fin 2` objectives, `Fin 2` smooth zero-interior constraints) separating
  `HasWASRC` from `HasMFSCQ`.

## Main declarations

- `Papers.arxiv_1710_03989.not_exists_firstOrderSystem_of_isLocallyWeaklyEfficient`,
  `Papers.arxiv_1710_03989.not_exists_firstOrderSystem_of_isLocallyEfficient`,
  `Papers.arxiv_1710_03989.not_exists_firstOrderSystem_of_isWeaklyEfficient`,
  `Papers.arxiv_1710_03989.not_exists_firstOrderSystem_of_isEfficient`.
- `Papers.arxiv_1710_03989.guptaSublevelSet`, `Papers.arxiv_1710_03989.guptaLinearizedSet`,
  `Papers.arxiv_1710_03989.hasWARC_of_gupta_condition`,
  `Papers.arxiv_1710_03989.hasWARC_of_gupta_convex_condition`.
- `Papers.arxiv_1710_03989.not_exists_secondOrderDirSystem_of_isLocallyWeaklyEfficient`,
  `Papers.arxiv_1710_03989.not_exists_secondOrderDirSystem_of_isLocallyEfficient`,
  `Papers.arxiv_1710_03989.not_exists_secondOrderLexSystem_of_isLocallyWeaklyEfficient`,
  `Papers.arxiv_1710_03989.not_exists_secondOrderLexSystem_of_isLocallyEfficient`,
  `Papers.arxiv_1710_03989.not_exists_ivanovSecondOrderSystem_of_isLocallyWeaklyEfficient`.
- `Papers.arxiv_1710_03989.ex41Obj`, `Papers.arxiv_1710_03989.ex41Con`,
  `Papers.arxiv_1710_03989.isEfficient_ex41`,
  `Papers.arxiv_1710_03989.not_differentiableAt_ex41Con_zero`,
  `Papers.arxiv_1710_03989.hasWASRC_ex41_zero`, `Papers.arxiv_1710_03989.not_hasZSCQ_ex41_zero`.
- `Papers.arxiv_1710_03989.ex42Obj`, `Papers.arxiv_1710_03989.ex42Con`,
  `Papers.arxiv_1710_03989.isEfficient_ex42`,
  `Papers.arxiv_1710_03989.hasWASRC_ex42_zero`,
  `Papers.arxiv_1710_03989.not_hasMFSCQ_ex42_zero`.

## Source correspondence

Anchored to `POST-D-18-00159-R1.tex` (`arXiv:1710.03989v4`, lines 498–699):

- Theorem 4.1 (`\label{first_order_nec}`, lines 505–529):
  `not_exists_firstOrderSystem_of_isLocallyWeaklyEfficient`,
  `not_exists_firstOrderSystem_of_isLocallyEfficient`,
  `not_exists_firstOrderSystem_of_isWeaklyEfficient`,
  `not_exists_firstOrderSystem_of_isEfficient`, and corollaries under `HasACQ`, `HasZCQ`, and
  `HasMFCQ`.
- Remark 4.1 (`\label{Gupta-condition}`, lines 530–563):
  `guptaSublevelSet`, `guptaLinearizedSet`, `hasWARC_of_gupta_condition`,
  `closure_convexHull_posTangentConeAt_guptaSublevelSet_subset`, and
  `hasWARC_of_gupta_convex_condition`.
- Theorem 4.2 (`\label{nec_condition_weak_eff}`, lines 566–607)
  and Corollary 4.1 (`\label{second_order_nec}`, lines 610–617,
  together with lines 492–495):
  `not_exists_secondOrderDirSystem_of_isLocallyWeaklyEfficient`,
  `not_exists_secondOrderDirSystem_of_isLocallyEfficient`,
  `not_exists_secondOrderLexSystem_of_isLocallyWeaklyEfficient`,
  `not_exists_secondOrderLexSystem_of_isLocallyEfficient`, and corollaries under `HasASCQ`,
  `HasZSCQ`, and `HasMFSCQ`.
- Remark 4.2 (`\label{Ivanov_condition}`, lines 618–641):
  `not_exists_ivanovSecondOrderSystem_of_isLocallyWeaklyEfficient` and
  `not_exists_ivanovSecondOrderSystem_of_isLocallyWeaklyEfficient_of_hasZSCQ`.
- Example 4.1 (`\label{ex4.1}`, lines 642–682):
  `ex41Obj`, `ex41Con`, `isEfficient_ex41`, `isLocallyWeaklyEfficient_ex41`,
  `isLocallyLipschitzAt_ex41Obj`, `isLocallyLipschitzAt_ex41Con`,
  `not_differentiableAt_ex41Con_zero`, `clarkeDirDeriv_ex41Obj_zero`, `clarkeDirDeriv_ex41Obj_one`,
  `clarkeDirDeriv_ex41Obj_two`, `clarkeDirDeriv_ex41Con`, `criticalDirections_ex41`,
  `secondOrderLinearizedLevelSet_ex41_zero`, `posTangentConeAt_ex41_eq`,
  `secondOrderTangentSet_ex41_zero`, `hasWASRC_ex41_zero`, `zangwillLinearizedSet_ex41_zero`,
  `ex41_parabolic_ineq_iff`, `zangwillCone_ex41_zero`, `not_hasZSCQ_ex41_zero`, and
  `not_exists_secondOrderDirSystem_ex41_zero`.
- Example 4.2 (`\label{ex4.2}`, lines 688–698):
  `ex42Obj`, `ex42Con`, `isEfficient_ex42`, `isLocallyWeaklyEfficient_ex42`,
  `isLocallyLipschitzAt_ex42Obj`, `isLocallyLipschitzAt_ex42Con`,
  `secondOrderLinearizedLevelSet_ex42_zero`, `posTangentConeAt_ex42_eq`,
  `secondOrderTangentSet_ex42_zero`, `hasWASRC_ex42_zero`, `not_hasMFSCQ_ex42_zero`, and
  `not_exists_secondOrderDirSystem_ex42_zero`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1710_03989

open Filter Set
open scoped Topology

/-! ### First-order primal necessary optimality conditions -/

section FirstOrderOptimality

/-- First-order primal necessary optimality condition under `HasWARC`: if `xBar` is locally weakly
Pareto efficient for `f` on `feasibleSet g`, each `f · i` is locally Lipschitz at `xBar`, and
`HasWARC f g xBar` holds, then there is no `u : X` with `f_i°(xBar, u) < 0` (`∀ i : I`) and
`g_j°(xBar, u) ≤ 0` (`∀ j ∈ activeSet g xBar`). -/
theorem not_exists_firstOrderSystem_of_isLocallyWeaklyEfficient {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] {f : X → I → ℝ} {g : X → J → ℝ}
    {xBar : X} (hEff : Multiobjective.IsLocallyWeaklyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hWARC : HasWARC f g xBar) :
    ¬ ∃ u : X,
      (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) := by
  rintro ⟨u, huF, huG⟩
  have huL : u ∈ firstOrderLinearizedLevelSet f g xBar :=
    mem_firstOrderLinearizedLevelSet_iff.mpr ⟨fun i ↦ (huF i).le, huG⟩
  obtain ⟨t, uSeq, ht_pos, ht0, hu_lim, hfeas⟩ :=
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp
      (hasWARC_iff_subset_posTangentConeAt.mp hWARC huL)
  have hev_lt : ∀ᶠ k in atTop, ∀ i : I, f (xBar + t k • uSeq k) i < f xBar i :=
    Filter.eventually_all.mpr fun i ↦
      eventually_lt_of_clarkeDirDeriv_lt_zero (hLipF i) (huF i) ht_pos ht0 hu_lim
  obtain ⟨_, U, hU, hWeakU⟩ := Multiobjective.isLocallyWeaklyEfficient_iff.mp hEff
  have hx_lim : Tendsto (fun k ↦ xBar + t k • uSeq k) atTop (𝓝 xBar) := by
    simpa using (tendsto_const_nhds (x := xBar)).add (ht0.smul hu_lim)
  obtain ⟨k, hkU, hk_lt⟩ := (hx_lim.eventually hU |>.and hev_lt).exists
  exact (isWeaklyEfficient_iff_not_exists_forall_lt.mp hWeakU).2
    ⟨xBar + t k • uSeq k, ⟨hfeas k, hkU⟩, hk_lt⟩

/-- First-order primal necessary optimality condition for locally Pareto-efficient solutions under
`HasWARC`. -/
theorem not_exists_firstOrderSystem_of_isLocallyEfficient {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Nonempty I] {f : X → I → ℝ}
    {g : X → J → ℝ} {xBar : X} (hEff : Multiobjective.IsLocallyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hWARC : HasWARC f g xBar) :
    ¬ ∃ u : X,
      (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_firstOrderSystem_of_isLocallyWeaklyEfficient hEff.isLocallyWeaklyEfficient hLipF hWARC

/-- First-order primal necessary optimality condition for globally weakly Pareto-efficient solutions
under `HasWARC`. -/
theorem not_exists_firstOrderSystem_of_isWeaklyEfficient {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] {f : X → I → ℝ} {g : X → J → ℝ}
    {xBar : X} (hEff : Multiobjective.IsWeaklyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hWARC : HasWARC f g xBar) :
    ¬ ∃ u : X,
      (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_firstOrderSystem_of_isLocallyWeaklyEfficient hEff.isLocallyWeaklyEfficient hLipF hWARC

/-- First-order primal necessary optimality condition for globally Pareto-efficient solutions under
`HasWARC`. -/
theorem not_exists_firstOrderSystem_of_isEfficient {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Nonempty I] {f : X → I → ℝ}
    {g : X → J → ℝ} {xBar : X} (hEff : Multiobjective.IsEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hWARC : HasWARC f g xBar) :
    ¬ ∃ u : X,
      (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_firstOrderSystem_of_isLocallyEfficient hEff.isLocallyEfficient hLipF hWARC

/-- First-order primal necessary optimality condition under `HasACQ`. -/
theorem not_exists_firstOrderSystem_of_isLocallyWeaklyEfficient_of_hasACQ {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] {f : X → I → ℝ} {g : X → J → ℝ}
    {xBar : X} (hEff : Multiobjective.IsLocallyWeaklyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hACQ : HasACQ g xBar) :
    ¬ ∃ u : X,
      (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_firstOrderSystem_of_isLocallyWeaklyEfficient hEff hLipF (hACQ.hasWARC f)

/-- First-order primal necessary optimality condition under `HasZCQ`. -/
theorem not_exists_firstOrderSystem_of_isLocallyWeaklyEfficient_of_hasZCQ {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Finite J] {f : X → I → ℝ}
    {g : X → J → ℝ} {xBar : X}
    (hEff : Multiobjective.IsLocallyWeaklyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hZCQ : HasZCQ g xBar) :
    ¬ ∃ u : X,
      (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_firstOrderSystem_of_isLocallyWeaklyEfficient hEff hLipF
    (hZCQ.hasWARC f hEff.mem hLipG hContG)

/-- First-order primal necessary optimality condition under `HasMFCQ`. -/
theorem not_exists_firstOrderSystem_of_isLocallyWeaklyEfficient_of_hasMFCQ {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Finite J] {f : X → I → ℝ}
    {g : X → J → ℝ} {xBar : X}
    (hEff : Multiobjective.IsLocallyWeaklyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hMFCQ : HasMFCQ g xBar) :
    ¬ ∃ u : X,
      (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_firstOrderSystem_of_isLocallyWeaklyEfficient hEff hLipF
    (hMFCQ.hasWARC f hEff.mem hLipG hContG)

end FirstOrderOptimality

/-! ### Single-objective sublevel regularity conditions and convex tangent cones -/

section GuptaConditions

/-- Single-objective feasible sublevel set `M^i = {x ∈ feasibleSet g | f x i ≤ f xBar i}`. -/
def guptaSublevelSet {X I J : Type*} (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) (i : I) : Set X :=
  {x ∈ feasibleSet g | f x i ≤ f xBar i}

/-- Definitional equality for `guptaSublevelSet`. -/
theorem guptaSublevelSet_def {X I J : Type*} (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) (i : I) :
    guptaSublevelSet f g xBar i = {x ∈ feasibleSet g | f x i ≤ f xBar i} := rfl

/-- Membership characterization for `guptaSublevelSet`. -/
@[simp, grind =]
theorem mem_guptaSublevelSet_iff {X I J : Type*} {f : X → I → ℝ} {g : X → J → ℝ} {xBar x : X}
    {i : I} :
    x ∈ guptaSublevelSet f g xBar i ↔ x ∈ feasibleSet g ∧ f x i ≤ f xBar i := Iff.rfl

/-- Inclusion `guptaSublevelSet f g xBar i ⊆ feasibleSet g`. -/
theorem guptaSublevelSet_subset_feasibleSet {X I J : Type*} (f : X → I → ℝ) (g : X → J → ℝ)
    (xBar : X) (i : I) :
    guptaSublevelSet f g xBar i ⊆ feasibleSet g := fun _ hx ↦ hx.1

/-- Single-objective linearized cone `L(M^i; xBar)` of directions `u : X` satisfying
`f_i°(xBar, u) ≤ 0` and `g_j°(xBar, u) ≤ 0` for all `j ∈ activeSet g xBar`. -/
def guptaLinearizedSet {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) (i : I) : Set X :=
  {u : X | VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u ≤ 0 ∧
    ∀ j ∈ activeSet g xBar, VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0}

/-- Definitional equality for `guptaLinearizedSet`. -/
theorem guptaLinearizedSet_def {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) (i : I) :
    guptaLinearizedSet f g xBar i =
      {u : X | VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u ≤ 0 ∧
        ∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0} := rfl

/-- Membership characterization for `guptaLinearizedSet`. -/
@[simp, grind =]
theorem mem_guptaLinearizedSet_iff {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar u : X} {i : I} :
    u ∈ guptaLinearizedSet f g xBar i ↔
      VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u ≤ 0 ∧
        ∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0 := Iff.rfl

/-- Inclusion `L(Q; xBar) ⊆ L(M^i; xBar)` for every `i : I`. -/
theorem firstOrderLinearizedLevelSet_subset_guptaLinearizedSet {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) (i : I) :
    firstOrderLinearizedLevelSet f g xBar ⊆ guptaLinearizedSet f g xBar i := by
  intro u hu
  obtain ⟨huF, huG⟩ := mem_firstOrderLinearizedLevelSet_iff.mp hu
  exact mem_guptaLinearizedSet_iff.mpr ⟨huF i, huG⟩

/-- Isotone tangent-cone inclusion `T(M^i; xBar) ⊆ T(Q_0; xBar)` for every `i : I`. -/
theorem posTangentConeAt_guptaSublevelSet_subset {X I J : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) (i : I) :
    posTangentConeAt (guptaSublevelSet f g xBar i) xBar ⊆ posTangentConeAt (feasibleSet g) xBar :=
  tangentConeAt_mono (guptaSublevelSet_subset_feasibleSet f g xBar i)

/-- If `L(M^i; xBar) ⊆ T(M^i; xBar)` holds for some `i : I`, then `HasWARC f g xBar` holds. -/
theorem hasWARC_of_gupta_condition {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hGupta : ∃ i : I,
      guptaLinearizedSet f g xBar i ⊆ posTangentConeAt (guptaSublevelSet f g xBar i) xBar) :
    HasWARC f g xBar := by
  obtain ⟨i, hi⟩ := hGupta
  rw [hasWARC_iff_subset_posTangentConeAt]
  exact ((firstOrderLinearizedLevelSet_subset_guptaLinearizedSet f g xBar i).trans hi).trans
    (posTangentConeAt_guptaSublevelSet_subset f g xBar i)

/-- The Bouligand tangent cone `posTangentConeAt S xBar` to a convex set `S` at `xBar ∈ S` is
convex. -/
private lemma convex_posTangentConeAt_of_convex {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set X} (hS : Convex ℝ S) {xBar : X} (hxBar : xBar ∈ S) :
    Convex ℝ (posTangentConeAt S xBar) := by
  rw [VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex hS hxBar]
  refine Convex.closure ?_
  rintro v₁ ⟨t₁, ht₁, y₁, hy₁, rfl⟩ v₂ ⟨t₂, ht₂, y₂, hy₂, rfl⟩ a b ha hb hab
  let t : ℝ := a * t₁ + b * t₂
  have ht_nn : 0 ≤ t := by dsimp [t]; positivity
  rcases eq_or_lt_of_le ht_nn with ht_zero | ht_pos
  · have hat₁ : a * t₁ = 0 := by
      dsimp [t] at ht_zero; nlinarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
    have hbt₂ : b * t₂ = 0 := by
      dsimp [t] at ht_zero; nlinarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
    refine ⟨0, le_rfl, xBar, hxBar, ?_⟩
    rw [smul_smul, smul_smul, hat₁, hbt₂, zero_smul, zero_smul, add_zero, sub_self, smul_zero]
  · let α : ℝ := a * t₁ / t
    let β : ℝ := b * t₂ / t
    have hα : 0 ≤ α := div_nonneg (mul_nonneg ha ht₁) ht_pos.le
    have hβ : 0 ≤ β := div_nonneg (mul_nonneg hb ht₂) ht_pos.le
    have hαβ : α + β = 1 := by dsimp [α, β, t]; rw [← add_div, div_self ht_pos.ne']
    refine ⟨t, ht_pos.le, α • y₁ + β • y₂, hS hy₁ hy₂ hα hβ hαβ, ?_⟩
    have hsub : α • y₁ + β • y₂ - xBar = α • (y₁ - xBar) + β • (y₂ - xBar) := by
      calc α • y₁ + β • y₂ - xBar
          = α • y₁ + β • y₂ - (α + β) • xBar := by rw [hαβ, one_smul]
        _ = α • (y₁ - xBar) + β • (y₂ - xBar) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ (a * t₁) ht_pos.ne', mul_div_cancel₀ (b * t₂) ht_pos.ne']

/-- When `feasibleSet g` is convex and `xBar ∈ feasibleSet g`, the closed convex hull of
`posTangentConeAt (guptaSublevelSet f g xBar i) xBar` lies in
`posTangentConeAt (feasibleSet g) xBar`. -/
theorem closure_convexHull_posTangentConeAt_guptaSublevelSet_subset {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hConv : Convex ℝ (feasibleSet g)) (hxBar : xBar ∈ feasibleSet g) (i : I) :
    closure (convexHull ℝ (posTangentConeAt (guptaSublevelSet f g xBar i) xBar)) ⊆
      posTangentConeAt (feasibleSet g) xBar :=
  closure_minimal
    (convexHull_min (posTangentConeAt_guptaSublevelSet_subset f g xBar i)
      (convex_posTangentConeAt_of_convex hConv hxBar))
    (VariationalAnalysis.isClosed_posTangentConeAt (feasibleSet g) xBar)

/-- Under convexity of `feasibleSet g` and `xBar ∈ feasibleSet g`, if
`L(M^i; xBar) ⊆ closure (convexHull ℝ T(M^i; xBar))` holds for some `i : I`, then
`HasWARC f g xBar` holds. -/
theorem hasWARC_of_gupta_convex_condition {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hConv : Convex ℝ (feasibleSet g)) (hxBar : xBar ∈ feasibleSet g)
    (hGupta : ∃ i : I,
      guptaLinearizedSet f g xBar i ⊆
        closure (convexHull ℝ (posTangentConeAt (guptaSublevelSet f g xBar i) xBar))) :
    HasWARC f g xBar := by
  obtain ⟨i, hi⟩ := hGupta
  rw [hasWARC_iff_subset_posTangentConeAt]
  exact ((firstOrderLinearizedLevelSet_subset_guptaLinearizedSet f g xBar i).trans hi).trans
    (closure_convexHull_posTangentConeAt_guptaSublevelSet_subset hConv hxBar i)

end GuptaConditions

/-! ### Second-order primal necessary optimality conditions -/

section SecondOrderOptimality

/-- Directional second-order primal necessary optimality condition under `HasWASRC` along a critical
direction `u ∈ criticalDirections f g xBar`. -/
theorem not_exists_secondOrderDirSystem_of_isLocallyWeaklyEfficient {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] {f : X → I → ℝ} {g : X → J → ℝ}
    {xBar u : X} (hEff : Multiobjective.IsLocallyWeaklyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hu : u ∈ criticalDirections f g xBar) (hWASRC : HasWASRC f g xBar u) :
    ¬ ∃ v : X,
      (∀ i ∈ objZeroDirSet f xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
          clarkeSecondDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeDirSet g xBar u,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
            clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≤ 0) := by
  rintro ⟨v, hvF, hvG⟩
  obtain ⟨huF_le, -, huG_le⟩ := isCriticalDirection_iff.mp (mem_criticalDirections_iff.mp hu)
  have hvL : v ∈ secondOrderLinearizedLevelSet f g xBar u := by
    rw [mem_secondOrderLinearizedLevelSet_iff]
    refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
    · rw [secondOrderObjPair_apply, lexLe_zero_iff]
      exact ⟨huF_le i, fun hi0 ↦ (hvF i (mem_objZeroDirSet_iff.mpr hi0)).le⟩
    · rw [secondOrderConPair_apply, lexLe_zero_iff]
      exact ⟨huG_le j hj, fun hj0 ↦ hvG j (mem_activeDirSet_iff.mpr ⟨hj, hj0⟩)⟩
  obtain ⟨t, vSeq, ht_pos, ht0, hv_lim, hfeas⟩ :=
    mem_secondOrderTangentSet_iff.mp (hasWASRC_iff.mp hWASRC hvL)
  let xSeq : ℕ → X := fun k ↦ xBar + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • vSeq k
  have hev_lt : ∀ᶠ k in atTop, ∀ i : I, f (xSeq k) i < f xBar i := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    by_cases hi : i ∈ objZeroDirSet f xBar u
    · exact eventually_secondOrder_lt_of_clarkeDirDeriv_eq_zero (hLipF i)
        (mem_objZeroDirSet_iff.mp hi) (hvF i hi) ht_pos ht0 hv_lim
    · have hi_lt : VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u < 0 :=
        lt_of_le_of_ne (huF_le i) (by simpa only [mem_objZeroDirSet_iff] using hi)
      let uSeq : ℕ → X := fun k ↦ u + ((1 / 2 : ℝ) * t k) • vSeq k
      have huSeq_lim : Tendsto uSeq atTop (𝓝 u) := by
        have hcoef : Tendsto (fun k ↦ (1 / 2 : ℝ) * t k) atTop (𝓝 0) := by
          simpa using ht0.const_mul (1 / 2 : ℝ)
        simpa [uSeq] using (tendsto_const_nhds (x := u)).add (hcoef.smul hv_lim)
      refine (eventually_lt_of_clarkeDirDeriv_lt_zero (hLipF i) hi_lt ht_pos ht0 huSeq_lim).mono
        fun k hk ↦ ?_
      have hrew : xBar + t k • uSeq k = xSeq k := by
        dsimp [uSeq, xSeq]; rw [smul_add, smul_smul, ← add_assoc]; congr 2; ring
      rwa [← hrew]
  obtain ⟨_, U, hU, hWeakU⟩ := Multiobjective.isLocallyWeaklyEfficient_iff.mp hEff
  have hx_lim : Tendsto xSeq atTop (𝓝 xBar) := by
    have h1 : Tendsto (fun k ↦ xBar + t k • u) atTop (𝓝 xBar) := by
      simpa using (tendsto_const_nhds (x := xBar)).add (ht0.smul_const u)
    have h2 : Tendsto (fun k ↦ (1 / 2 : ℝ) * t k ^ 2) atTop (𝓝 0) := by
      simpa using (ht0.pow 2).const_mul (1 / 2 : ℝ)
    simpa [xSeq] using h1.add (h2.smul hv_lim)
  obtain ⟨k, hkU, hk_lt⟩ := (hx_lim.eventually hU |>.and hev_lt).exists
  exact (isWeaklyEfficient_iff_not_exists_forall_lt.mp hWeakU).2
    ⟨xSeq k, ⟨hfeas k, hkU⟩, hk_lt⟩

/-- Directional second-order primal necessary optimality condition for locally Pareto-efficient
solutions under `HasWASRC`. -/
theorem not_exists_secondOrderDirSystem_of_isLocallyEfficient {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Nonempty I] {f : X → I → ℝ}
    {g : X → J → ℝ} {xBar u : X} (hEff : Multiobjective.IsLocallyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hu : u ∈ criticalDirections f g xBar) (hWASRC : HasWASRC f g xBar u) :
    ¬ ∃ v : X,
      (∀ i ∈ objZeroDirSet f xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
          clarkeSecondDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeDirSet g xBar u,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
            clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_secondOrderDirSystem_of_isLocallyWeaklyEfficient hEff.isLocallyWeaklyEfficient hLipF hu
    hWASRC

/-- Directional second-order primal necessary optimality condition under `HasASCQ`. -/
theorem not_exists_secondOrderDirSystem_of_isLocallyWeaklyEfficient_of_hasASCQ {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] {f : X → I → ℝ} {g : X → J → ℝ}
    {xBar u : X} (hEff : Multiobjective.IsLocallyWeaklyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hu : u ∈ criticalDirections f g xBar) (hASCQ : HasASCQ g xBar u) :
    ¬ ∃ v : X,
      (∀ i ∈ objZeroDirSet f xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
          clarkeSecondDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeDirSet g xBar u,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
            clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_secondOrderDirSystem_of_isLocallyWeaklyEfficient hEff hLipF hu (hASCQ.hasWASRC f)

/-- Directional second-order primal necessary optimality condition under `HasZSCQ`. -/
theorem not_exists_secondOrderDirSystem_of_isLocallyWeaklyEfficient_of_hasZSCQ {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Finite J] {f : X → I → ℝ}
    {g : X → J → ℝ} {xBar u : X}
    (hEff : Multiobjective.IsLocallyWeaklyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hu : u ∈ criticalDirections f g xBar) (hZSCQ : HasZSCQ g xBar u) :
    ¬ ∃ v : X,
      (∀ i ∈ objZeroDirSet f xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
          clarkeSecondDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeDirSet g xBar u,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
            clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_secondOrderDirSystem_of_isLocallyWeaklyEfficient hEff hLipF hu
    (hZSCQ.hasWASRC f hEff.mem hLipG hContG)

/-- Directional second-order primal necessary optimality condition under `HasMFSCQ`. -/
theorem not_exists_secondOrderDirSystem_of_isLocallyWeaklyEfficient_of_hasMFSCQ {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Finite J] {f : X → I → ℝ}
    {g : X → J → ℝ} {xBar u : X}
    (hEff : Multiobjective.IsLocallyWeaklyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hu : u ∈ criticalDirections f g xBar) (hMFSCQ : HasMFSCQ g xBar u) :
    ¬ ∃ v : X,
      (∀ i ∈ objZeroDirSet f xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
          clarkeSecondDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeDirSet g xBar u,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
            clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_secondOrderDirSystem_of_isLocallyWeaklyEfficient hEff hLipF hu
    (hMFSCQ.hasWASRC f hEff.mem hLipG hContG)

/-- Lexicographic second-order primal necessary optimality condition when `HasWASRC f g xBar u`
holds for every `u ∈ criticalDirections f g xBar`. -/
theorem not_exists_secondOrderLexSystem_of_isLocallyWeaklyEfficient {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Nonempty I]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : Multiobjective.IsLocallyWeaklyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hWASRC : ∀ u ∈ criticalDirections f g xBar, HasWASRC f g xBar u) :
    ¬ ∃ p : X × X,
      (∀ i : I, lexLt (secondOrderObjPair f xBar p.1 p.2 i) (0, 0)) ∧
        (∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar p.1 p.2 j) (0, 0)) := by
  rintro ⟨⟨u, v⟩, hObj, hCon⟩
  have huF_le :
      ∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u ≤ 0 := fun i ↦ by
    have hlex := hObj i; rw [secondOrderObjPair_apply, lexLt_zero_iff] at hlex; exact hlex.1
  have huG_le :
      ∀ j ∈ activeSet g xBar, VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0 :=
    fun j hj ↦ by
      have hlex := hCon j hj; rw [secondOrderConPair_apply, lexLe_zero_iff] at hlex; exact hlex.1
  have hWARC : HasWARC f g xBar := by
    rw [hasWARC_def]; exact hWASRC 0 (zero_mem_criticalDirections f g xBar)
  have hex_zero : ∃ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u = 0 := by
    by_contra! hne
    exact not_exists_firstOrderSystem_of_isLocallyWeaklyEfficient hEff hLipF hWARC
      ⟨u, fun i ↦ lt_of_le_of_ne (huF_le i) (hne i), huG_le⟩
  have hu_crit : u ∈ criticalDirections f g xBar :=
    mem_criticalDirections_iff.mpr (isCriticalDirection_iff.mpr ⟨huF_le, hex_zero, huG_le⟩)
  refine not_exists_secondOrderDirSystem_of_isLocallyWeaklyEfficient hEff hLipF hu_crit
    (hWASRC u hu_crit) ⟨v, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have hlex := hObj i
    rw [secondOrderObjPair_apply, lexLt_zero_iff] at hlex
    exact hlex.2 (mem_objZeroDirSet_iff.mp hi)
  · obtain ⟨hj_act, hj0⟩ := mem_activeDirSet_iff.mp hj
    have hlex := hCon j hj_act
    rw [secondOrderConPair_apply, lexLe_zero_iff] at hlex
    exact hlex.2 hj0

/-- Lexicographic second-order primal necessary optimality condition for locally Pareto-efficient
solutions under `HasWASRC`. -/
theorem not_exists_secondOrderLexSystem_of_isLocallyEfficient {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Nonempty I]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : Multiobjective.IsLocallyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hWASRC : ∀ u ∈ criticalDirections f g xBar, HasWASRC f g xBar u) :
    ¬ ∃ p : X × X,
      (∀ i : I, lexLt (secondOrderObjPair f xBar p.1 p.2 i) (0, 0)) ∧
        (∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar p.1 p.2 j) (0, 0)) :=
  not_exists_secondOrderLexSystem_of_isLocallyWeaklyEfficient hEff.isLocallyWeaklyEfficient hLipF
    hWASRC

/-- Lexicographic second-order primal necessary optimality condition under `HasASCQ` along all
critical directions. -/
theorem not_exists_secondOrderLexSystem_of_isLocallyWeaklyEfficient_of_hasASCQ {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Nonempty I]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : Multiobjective.IsLocallyWeaklyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hASCQ : ∀ u ∈ criticalDirections f g xBar, HasASCQ g xBar u) :
    ¬ ∃ p : X × X,
      (∀ i : I, lexLt (secondOrderObjPair f xBar p.1 p.2 i) (0, 0)) ∧
        (∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar p.1 p.2 j) (0, 0)) :=
  not_exists_secondOrderLexSystem_of_isLocallyWeaklyEfficient hEff hLipF
    fun u hu ↦ (hASCQ u hu).hasWASRC f

/-- Lexicographic second-order primal necessary optimality condition under `HasZSCQ` along all
critical directions. -/
theorem not_exists_secondOrderLexSystem_of_isLocallyWeaklyEfficient_of_hasZSCQ {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Nonempty I] [Finite J]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : Multiobjective.IsLocallyWeaklyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hZSCQ : ∀ u ∈ criticalDirections f g xBar, HasZSCQ g xBar u) :
    ¬ ∃ p : X × X,
      (∀ i : I, lexLt (secondOrderObjPair f xBar p.1 p.2 i) (0, 0)) ∧
        (∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar p.1 p.2 j) (0, 0)) :=
  not_exists_secondOrderLexSystem_of_isLocallyWeaklyEfficient hEff hLipF
    fun u hu ↦ (hZSCQ u hu).hasWASRC f hEff.mem hLipG hContG

/-- Lexicographic second-order primal necessary optimality condition under `HasMFSCQ` along all
critical directions. -/
theorem not_exists_secondOrderLexSystem_of_isLocallyWeaklyEfficient_of_hasMFSCQ {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Nonempty I] [Finite J]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : Multiobjective.IsLocallyWeaklyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hMFSCQ : ∀ u ∈ criticalDirections f g xBar, HasMFSCQ g xBar u) :
    ¬ ∃ p : X × X,
      (∀ i : I, lexLt (secondOrderObjPair f xBar p.1 p.2 i) (0, 0)) ∧
        (∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar p.1 p.2 j) (0, 0)) :=
  not_exists_secondOrderLexSystem_of_isLocallyWeaklyEfficient hEff hLipF
    fun u hu ↦ (hMFSCQ u hu).hasWASRC f hEff.mem hLipG hContG

end SecondOrderOptimality

/-! ### Classical second-order directional derivative specialization -/

section IvanovSpecialization

/-- Every function strictly Fréchet differentiable at `xBar` is locally Lipschitz at `xBar`. -/
private lemma isLocallyLipschitzAt_of_hasStrictFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} {f' : E →L[ℝ] ℝ} {xBar : E}
    (hF : HasStrictFDerivAt F f' xBar) :
    VariationalAnalysis.IsLocallyLipschitzAt F xBar := by
  have hbound := hF.isLittleO.bound (zero_lt_one : (0 : ℝ) < 1)
  rw [nhds_prod_eq] at hbound
  obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hbound
  refine VariationalAnalysis.isLocallyLipschitzAt_iff.mpr
    ⟨‖f'‖ + 1, VariationalAnalysis.isLocallyLipschitzWithAt_iff.mpr
      ⟨by positivity, U ∩ V, Filter.inter_mem hU hV, fun x hx y hy ↦ ?_⟩⟩
  have hxy := hsub (Set.mk_mem_prod hx.1 hy.2)
  change ‖F x - F y - f' (x - y)‖ ≤ 1 * ‖x - y‖ at hxy
  rw [Real.norm_eq_abs, one_mul] at hxy
  have hlin : |f' (x - y)| ≤ ‖f'‖ * ‖x - y‖ := by
    simpa only [Real.norm_eq_abs] using f'.le_opNorm (x - y)
  calc |F x - F y|
      = |(F x - F y - f' (x - y)) + f' (x - y)| := by ring_nf
    _ ≤ |F x - F y - f' (x - y)| + |f' (x - y)| := abs_add_le _ _
    _ ≤ ‖x - y‖ + ‖f'‖ * ‖x - y‖ := add_le_add hxy hlin
    _ = (‖f'‖ + 1) * ‖x - y‖ := by ring

/-- Classical `C¹` / second-order directional derivative specialization under `HasWASRC`. -/
theorem not_exists_ivanovSecondOrderSystem_of_isLocallyWeaklyEfficient {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] {f : X → I → ℝ} {g : X → J → ℝ}
    {xBar u : X} {fSecond : I → ℝ} {gSecond : J → ℝ}
    (hEff : Multiobjective.IsLocallyWeaklyEfficient (feasibleSet g) f xBar)
    (hDiffF : ∀ i : I, ContDiffAt ℝ 1 (fun x ↦ f x i) xBar)
    (hDiffG : ∀ j ∈ activeSet g xBar, ContDiffAt ℝ 1 (fun x ↦ g x j) xBar)
    (hfSecond : ∀ i ∈ objZeroDirSet f xBar u,
      Tendsto (fun t : ℝ ↦
        (f (xBar + t • u) i - f xBar i - t * fderiv ℝ (fun x ↦ f x i) xBar u) /
          ((1 / 2 : ℝ) * t ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (fSecond i)))
    (hgSecond : ∀ j ∈ activeDirSet g xBar u,
      Tendsto (fun t : ℝ ↦
        (g (xBar + t • u) j - g xBar j - t * fderiv ℝ (fun x ↦ g x j) xBar u) /
          ((1 / 2 : ℝ) * t ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (gSecond j)))
    (hu : u ∈ criticalDirections f g xBar) (hWASRC : HasWASRC f g xBar u) :
    ¬ ∃ v : X,
      (∀ i ∈ objZeroDirSet f xBar u, fderiv ℝ (fun x ↦ f x i) xBar v + fSecond i < 0) ∧
        (∀ j ∈ activeDirSet g xBar u, fderiv ℝ (fun x ↦ g x j) xBar v + gSecond j ≤ 0) := by
  rintro ⟨v, hvF, hvG⟩
  have hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar := fun i ↦
    isLocallyLipschitzAt_of_hasStrictFDerivAt ((hDiffF i).hasStrictFDerivAt_fderiv one_ne_zero)
  refine not_exists_secondOrderDirSystem_of_isLocallyWeaklyEfficient hEff hLipF hu hWASRC
    ⟨v, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [((hDiffF i).hasStrictFDerivAt_fderiv one_ne_zero).clarkeDirDeriv_eq v,
      clarkeSecondDirDeriv_eq_of_contDiffAt (hDiffF i) one_ne_zero (hfSecond i hi),
      ← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.mpr (hvF i hi)
  · rw [((hDiffG j hj.1).hasStrictFDerivAt_fderiv one_ne_zero).clarkeDirDeriv_eq v,
      clarkeSecondDirDeriv_eq_of_contDiffAt (hDiffG j hj.1) one_ne_zero (hgSecond j hj),
      ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (hvG j hj)

/-- Classical `C¹` / second-order directional derivative specialization under `HasZSCQ` and
continuity of inactive constraints at `xBar`. -/
theorem not_exists_ivanovSecondOrderSystem_of_isLocallyWeaklyEfficient_of_hasZSCQ {X I J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Finite J]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar u : X} {fSecond : I → ℝ} {gSecond : J → ℝ}
    (hEff : Multiobjective.IsLocallyWeaklyEfficient (feasibleSet g) f xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hDiffF : ∀ i : I, ContDiffAt ℝ 1 (fun x ↦ f x i) xBar)
    (hDiffG : ∀ j ∈ activeSet g xBar, ContDiffAt ℝ 1 (fun x ↦ g x j) xBar)
    (hfSecond : ∀ i ∈ objZeroDirSet f xBar u,
      Tendsto (fun t : ℝ ↦
        (f (xBar + t • u) i - f xBar i - t * fderiv ℝ (fun x ↦ f x i) xBar u) /
          ((1 / 2 : ℝ) * t ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (fSecond i)))
    (hgSecond : ∀ j ∈ activeDirSet g xBar u,
      Tendsto (fun t : ℝ ↦
        (g (xBar + t • u) j - g xBar j - t * fderiv ℝ (fun x ↦ g x j) xBar u) /
          ((1 / 2 : ℝ) * t ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (gSecond j)))
    (hu : u ∈ criticalDirections f g xBar) (hZSCQ : HasZSCQ g xBar u) :
    ¬ ∃ v : X,
      (∀ i ∈ objZeroDirSet f xBar u, fderiv ℝ (fun x ↦ f x i) xBar v + fSecond i < 0) ∧
        (∀ j ∈ activeDirSet g xBar u, fderiv ℝ (fun x ↦ g x j) xBar v + gSecond j ≤ 0) := by
  have hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar := fun j hj ↦
    isLocallyLipschitzAt_of_hasStrictFDerivAt ((hDiffG j hj).hasStrictFDerivAt_fderiv one_ne_zero)
  exact not_exists_ivanovSecondOrderSystem_of_isLocallyWeaklyEfficient hEff hDiffF hDiffG hfSecond
    hgSecond hu (hZSCQ.hasWASRC f hEff.mem hLipG hContG)

end IvanovSpecialization

/-! ### Nondifferentiable example separating `HasWASRC` from `HasZSCQ` -/

section Example41

/-- Pointwise Lipschitz-difference bound `|(s * |s| - t * |t|)| ≤ (|s| + |t|) * |s - t|` on `ℝ`. -/
private lemma abs_mul_abs_sub_le (s t : ℝ) :
    |(s * |s| - t * |t|)| ≤ (|s| + |t|) * |s - t| := by
  rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg hs, abs_of_nonneg ht,
      show s * s - t * t = (s + t) * (s - t) by ring, abs_mul, abs_of_nonneg (add_nonneg hs ht)]
  · rw [abs_of_nonneg hs, abs_of_neg ht, abs_of_nonneg (by linarith : 0 ≤ s - t),
      abs_of_nonneg (by nlinarith : 0 ≤ s * s - t * -t)]
    nlinarith [mul_nonneg hs (neg_nonneg.mpr ht.le)]
  · rw [abs_of_neg hs, abs_of_nonneg ht,
      show s - t = -(t - s) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ t - s),
      show s * -s - t * t = -(s * s + t * t) by ring, abs_neg,
      abs_of_nonneg (by nlinarith [mul_self_nonneg s, mul_self_nonneg t] : 0 ≤ s * s + t * t)]
    nlinarith [mul_nonneg (neg_nonneg.mpr hs.le) ht]
  · rw [abs_of_neg hs, abs_of_neg ht,
      show s * -s - t * -t = ((-s) + (-t)) * (s - t) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ -s + -t)]

/-- Strict Fréchet differentiability of `x ↦ x 0 * |x 0|` at `0` on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma hasStrictFDerivAt_mul_abs_zero :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * |x 0|)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := c / 2
  have hδ : 0 < δ := half_pos hc
  have hprod :
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ ×ˢ
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ ∈
          𝓝 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2))) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds 0 hδ) (Metric.ball_mem_nhds 0 hδ)
  filter_upwards [hprod] with p ⟨hx, hy⟩
  have hx0 : |p.1 0| ≤ δ := by
    have h1 : ‖p.1 0‖ ≤ ‖p.1‖ := PiLp.norm_apply_le p.1 0
    have h2 : ‖p.1‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [Real.norm_eq_abs] at h1; exact h1.trans h2.le
  have hy0 : |p.2 0| ≤ δ := by
    have h1 : ‖p.2 0‖ ≤ ‖p.2‖ := PiLp.norm_apply_le p.2 0
    have h2 : ‖p.2‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    rw [Real.norm_eq_abs] at h1; exact h1.trans h2.le
  have hcoord : |p.1 0 - p.2 0| ≤ ‖p.1 - p.2‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p.1 - p.2) 0
  simp only [zero_apply, sub_zero, Real.norm_eq_abs]
  calc |(p.1 0 * |p.1 0| - p.2 0 * |p.2 0|)|
      ≤ (|p.1 0| + |p.2 0|) * |p.1 0 - p.2 0| := abs_mul_abs_sub_le (p.1 0) (p.2 0)
    _ ≤ (δ + δ) * ‖p.1 - p.2‖ := by gcongr
    _ = c * ‖p.1 - p.2‖ := by dsimp [δ]; ring

/-- Strict Fréchet derivative of `(x i) ^ 2` at `0` on `EuclideanSpace ℝ (Fin 2)` is `0`. -/
private lemma hasStrictFDerivAt_coord_sq (i : Fin 2) :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x i) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hL : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) L 0 := L.hasStrictFDerivAt
  simpa [L, sq] using hL.fun_mul hL

/-- Strict Fréchet derivative of `(x 1) ^ 3` at `0` on `EuclideanSpace ℝ (Fin 2)` is `0`. -/
private lemma hasStrictFDerivAt_coord1_cube :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 3)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h1 : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) L₁ 0 := L₁.hasStrictFDerivAt
  simpa [L₁, pow_succ] using (hasStrictFDerivAt_coord_sq 1).fun_mul h1

/-- Coordinate convergence helper on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma tendsto_coord {w : ℕ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)}
    (hw : Tendsto w atTop (𝓝 v)) (i : Fin 2) :
    Tendsto (fun k ↦ w k i) atTop (𝓝 (v i)) :=
  ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.tendsto v).comp hw

/-- Adding a perturbation with zero strict Fréchet derivative at `xBar` leaves `clarkeDirDeriv`
unchanged for any locally Lipschitz function `F`. -/
private lemma clarkeDirDeriv_add_of_hasStrictFDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F G : E → ℝ} {xBar : E}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F xBar)
    (hG : HasStrictFDerivAt G (0 : E →L[ℝ] ℝ) xBar) (u : E) :
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ F x + G x) xBar u =
      VariationalAnalysis.clarkeDirDeriv F xBar u := by
  have hLipG : VariationalAnalysis.IsLocallyLipschitzAt G xBar :=
    isLocallyLipschitzAt_of_hasStrictFDerivAt hG
  have hNegG : HasStrictFDerivAt (-G) (0 : E →L[ℝ] ℝ) xBar := by simpa using hG.neg
  refine le_antisymm ?_ ?_
  · calc VariationalAnalysis.clarkeDirDeriv (F + G) xBar u
        ≤ VariationalAnalysis.clarkeDirDeriv F xBar u +
            VariationalAnalysis.clarkeDirDeriv G xBar u :=
          VariationalAnalysis.clarkeDirDeriv_add_le (Or.inl hF) u
      _ = VariationalAnalysis.clarkeDirDeriv F xBar u := by rw [hG.clarkeDirDeriv_eq u]; simp
  · have hsum : F = (F + G) + (-G) := by ext x; simp
    calc VariationalAnalysis.clarkeDirDeriv F xBar u
        = VariationalAnalysis.clarkeDirDeriv ((F + G) + (-G)) xBar u := by rw [← hsum]
      _ ≤ VariationalAnalysis.clarkeDirDeriv (F + G) xBar u +
            VariationalAnalysis.clarkeDirDeriv (-G) xBar u :=
          VariationalAnalysis.clarkeDirDeriv_add_le (Or.inr hLipG.neg) u
      _ = VariationalAnalysis.clarkeDirDeriv (F + G) xBar u := by
          rw [hNegG.clarkeDirDeriv_eq u]; simp

/-- Objective map `f : EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ` for the nondifferentiable constraint
example: `f(x) = (x_2, x_1 + x_2^2, -x_1 - x_1 |x_1| + x_2^2)`. -/
noncomputable def ex41Obj (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  fun i ↦
    if i = 0 then x 1
    else if i = 1 then x 0 + (x 1) ^ 2
    else -(x 0) - x 0 * |x 0| + (x 1) ^ 2

/-- Definitional equality for `ex41Obj`. -/
theorem ex41Obj_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex41Obj x = fun i ↦
      if i = 0 then x 1
      else if i = 1 then x 0 + (x 1) ^ 2
      else -(x 0) - x 0 * |x 0| + (x 1) ^ 2 := rfl

/-- Evaluation of `ex41Obj` at index `0`. -/
@[simp, grind =]
theorem ex41Obj_zero (x : EuclideanSpace ℝ (Fin 2)) : ex41Obj x 0 = x 1 := by simp [ex41Obj]

/-- Evaluation of `ex41Obj` at index `1`. -/
@[simp, grind =]
theorem ex41Obj_one (x : EuclideanSpace ℝ (Fin 2)) : ex41Obj x 1 = x 0 + (x 1) ^ 2 := by
  simp [ex41Obj]

/-- Evaluation of `ex41Obj` at index `2`. -/
@[simp, grind =]
theorem ex41Obj_two (x : EuclideanSpace ℝ (Fin 2)) :
    ex41Obj x 2 = -(x 0) - x 0 * |x 0| + (x 1) ^ 2 := by simp [ex41Obj]

/-- Constraint map `g : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ` for the nondifferentiable constraint
example: `g(x) = |x_1| + x_2^3 - x_1^2`. -/
noncomputable def ex41Con (x : EuclideanSpace ℝ (Fin 2)) : Fin 1 → ℝ :=
  fun _ ↦ |x 0| + (x 1) ^ 3 - (x 0) ^ 2

/-- Definitional equality for `ex41Con`. -/
theorem ex41Con_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex41Con x = fun _ ↦ |x 0| + (x 1) ^ 3 - (x 0) ^ 2 := rfl

/-- Evaluation of `ex41Con` at any `j : Fin 1`. -/
@[simp, grind =]
theorem ex41Con_apply (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    ex41Con x j = |x 0| + (x 1) ^ 3 - (x 0) ^ 2 := rfl

/-- The origin `0 : EuclideanSpace ℝ (Fin 2)` is feasible for `ex41Con`. -/
theorem zero_mem_feasibleSet_ex41 :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet ex41Con := by
  rw [mem_feasibleSet_iff]; intro _; simp

/-- Global Pareto efficiency of `0` for `ex41Obj` on `feasibleSet ex41Con`. -/
theorem isEfficient_ex41 :
    Multiobjective.IsEfficient (feasibleSet ex41Con) ex41Obj 0 := by
  rw [isEfficient_iff_not_exists_le_ne]
  refine ⟨zero_mem_feasibleSet_ex41, ?_⟩
  rintro ⟨x, _, hle, hne⟩
  have h1 : x 0 + (x 1) ^ 2 ≤ 0 := by simpa using hle 1
  have h2 : -(x 0) - x 0 * |x 0| + (x 1) ^ 2 ≤ 0 := by simpa using hle 2
  have hx0_nonpos : x 0 ≤ 0 := by nlinarith [sq_nonneg (x 1)]
  rw [abs_of_nonpos hx0_nonpos] at h2
  have hx0_zero : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1_zero : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 1)])
  apply hne; ext i; fin_cases i <;> simp [hx0_zero, hx1_zero]

/-- Local weak Pareto efficiency of `0` for `ex41Obj` on `feasibleSet ex41Con`. -/
theorem isLocallyWeaklyEfficient_ex41 :
    Multiobjective.IsLocallyWeaklyEfficient (feasibleSet ex41Con) ex41Obj 0 :=
  isEfficient_ex41.isLocallyEfficient.isLocallyWeaklyEfficient

/-- Strict Fréchet derivative of `ex41Obj · 0` at `0`. -/
private lemma hasStrictFDerivAt_ex41Obj_zero :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ex41Obj x 0)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 :=
  (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasStrictFDerivAt

/-- Strict Fréchet derivative of `ex41Obj · 1` at `0`. -/
private lemma hasStrictFDerivAt_ex41Obj_one :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ex41Obj x 1)
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have h0 : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) L₀ 0 := L₀.hasStrictFDerivAt
  change HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + (x 1) ^ 2) L₀ 0
  simpa using h0.fun_add (hasStrictFDerivAt_coord_sq 1)

/-- Strict Fréchet derivative of `ex41Obj · 2` at `0`. -/
private lemma hasStrictFDerivAt_ex41Obj_two :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ex41Obj x 2)
      (-(EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 := by
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have h0 : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) L₀ 0 := L₀.hasStrictFDerivAt
  have hsub : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ex41Obj x 2) =
      fun x ↦ (-(x 0) + -(x 0 * |x 0|)) + (x 1) ^ 2 := by ext x; simp [sub_eq_add_neg]
  rw [hsub]
  simpa using (h0.fun_neg.fun_add hasStrictFDerivAt_mul_abs_zero.fun_neg).fun_add
    (hasStrictFDerivAt_coord_sq 1)

/-- Every objective component of `ex41Obj` is locally Lipschitz at `0`. -/
theorem isLocallyLipschitzAt_ex41Obj :
    ∀ i : Fin 3, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ ex41Obj x i) 0 := by
  intro i; fin_cases i
  · exact isLocallyLipschitzAt_of_hasStrictFDerivAt hasStrictFDerivAt_ex41Obj_zero
  · exact isLocallyLipschitzAt_of_hasStrictFDerivAt hasStrictFDerivAt_ex41Obj_one
  · exact isLocallyLipschitzAt_of_hasStrictFDerivAt hasStrictFDerivAt_ex41Obj_two

/-- Local `1`-Lipschitz continuity of `x ↦ |x 0|` on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma isLocallyLipschitzAt_abs_coord0 :
    VariationalAnalysis.IsLocallyLipschitzAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) 0 := by
  refine VariationalAnalysis.isLocallyLipschitzAt_iff.mpr
    ⟨1, VariationalAnalysis.isLocallyLipschitzWithAt_iff.mpr
      ⟨zero_le_one, Set.univ, Filter.univ_mem, fun x _ y _ ↦ ?_⟩⟩
  rw [one_mul]
  exact (abs_abs_sub_abs_le_abs_sub (x 0) (y 0)).trans
    (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0)

/-- Strict Fréchet derivative of `x ↦ (x 1) ^ 3 - (x 0) ^ 2` at `0` is `0`. -/
private lemma hasStrictFDerivAt_cube_sub_sq_zero :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 3 - (x 0) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 3 - (x 0) ^ 2) =
      fun x ↦ (x 1) ^ 3 + -((x 0) ^ 2) := by ext x; ring
  rw [hfun]
  simpa using hasStrictFDerivAt_coord1_cube.fun_add (hasStrictFDerivAt_coord_sq 0).fun_neg

/-- Every constraint component of `ex41Con` is locally Lipschitz at `0`. -/
theorem isLocallyLipschitzAt_ex41Con :
    ∀ j : Fin 1, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ ex41Con x j) 0 := by
  intro j
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ex41Con x j) =
      (fun x ↦ |x 0|) + (fun x ↦ (x 1) ^ 3 - (x 0) ^ 2) := by
    ext x; simp [ex41Con_apply, add_sub_assoc]
  rw [hfun]
  exact isLocallyLipschitzAt_abs_coord0.add
    (isLocallyLipschitzAt_of_hasStrictFDerivAt hasStrictFDerivAt_cube_sub_sq_zero)

/-- The constraint `ex41Con · 0` is not Fréchet differentiable at `0`. -/
theorem not_differentiableAt_ex41Con_zero :
    ¬ DifferentiableAt ℝ (fun x ↦ ex41Con x 0) 0 := by
  intro hdiff
  let f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fderiv ℝ (fun x ↦ ex41Con x 0) 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hf : HasFDerivAt (fun x ↦ ex41Con x 0) f' 0 := hdiff.hasFDerivAt
  have hhalf : ∀ s : ℝ, s = 1 ∨ s = -1 → (1 / 2 : ℝ) ≤ s * f' e₀ := fun s hs ↦ by
    have hbd := hf.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 4)
    have hcont : Continuous (fun t : ℝ ↦ (t * s) • e₀) :=
      (continuous_id.mul continuous_const).smul continuous_const
    have hlim : Tendsto (fun t : ℝ ↦ (t * s) • e₀) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using hcont.tendsto 0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually hbd)
    let t : ℝ := min (δ / 2) (1 / 4)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
    have ht_le : t ≤ 1 / 4 := min_le_right _ _
    have ht_lt : |t - 0| < δ := by
      rw [sub_zero, abs_of_pos ht_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hineq := hball ht_lt
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hval : ex41Con ((t * s) • e₀) 0 = t - t ^ 2 := by
      simp [e₀, abs_mul, abs_of_pos ht_pos, hs_abs, mul_pow, hs_sq]
    have hnorm : ‖(t * s) • e₀‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos, hs_abs, mul_one]; simp [e₀]
    change ‖ex41Con ((t * s) • e₀) 0 - ex41Con 0 0 - f' ((t * s) • e₀ - 0)‖ ≤
      (1 / 4 : ℝ) * ‖(t * s) • e₀ - 0‖ at hineq
    rw [hval, show ex41Con 0 0 = 0 by simp, sub_zero, sub_zero, f'.map_smul, smul_eq_mul, hnorm,
      Real.norm_eq_abs] at hineq
    have hlower : t - t ^ 2 - (t * s) * f' e₀ ≤ (1 / 4 : ℝ) * t := (abs_le.mp hineq).2
    exact le_of_mul_le_mul_left (by nlinarith : t * (1 / 2 : ℝ) ≤ t * (s * f' e₀)) ht_pos
  linarith [hhalf 1 (Or.inl rfl), hhalf (-1) (Or.inr rfl)]

/-- Clarke directional derivative of `ex41Obj · 0` at `0`: `f_1°(0, u) = u 1`. -/
theorem clarkeDirDeriv_ex41Obj_zero (u : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex41Obj x 0) 0 u = (u 1 : EReal) := by
  rw [hasStrictFDerivAt_ex41Obj_zero.clarkeDirDeriv_eq]; simp

/-- Clarke directional derivative of `ex41Obj · 1` at `0`: `f_2°(0, u) = u 0`. -/
theorem clarkeDirDeriv_ex41Obj_one (u : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex41Obj x 1) 0 u = (u 0 : EReal) := by
  rw [hasStrictFDerivAt_ex41Obj_one.clarkeDirDeriv_eq]; simp

/-- Clarke directional derivative of `ex41Obj · 2` at `0`: `f_3°(0, u) = -(u 0)`. -/
theorem clarkeDirDeriv_ex41Obj_two (u : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex41Obj x 2) 0 u = ((-(u 0) : ℝ) : EReal) := by
  rw [hasStrictFDerivAt_ex41Obj_two.clarkeDirDeriv_eq]; simp

/-- Clarke directional derivative of `x ↦ |x 0|` at `0` on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma clarkeDirDeriv_abs_coord0 (u : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.clarkeDirDeriv (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) 0 u =
      ((|u 0| : ℝ) : EReal) := by
  rw [VariationalAnalysis.clarkeDirDeriv_def]
  let q : EuclideanSpace ℝ (Fin 2) × ℝ → EReal :=
    fun p ↦ (((|(p.1 + p.2 • u) 0| - |p.1 0|) / p.2 : ℝ) : EReal)
  change Filter.limsup q (𝓝 0 ×ˢ 𝓝[>] (0 : ℝ)) = ((|u 0| : ℝ) : EReal)
  refine le_antisymm ?_ ?_
  · have hev : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) ×ˢ 𝓝[>] (0 : ℝ),
        q p ≤ ((|u 0| : ℝ) : EReal) := by
      filter_upwards [Filter.prod_mem_prod Filter.univ_mem
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))] with p ⟨_, (ht : 0 < p.2)⟩
      dsimp only [q]
      rw [EReal.coe_le_coe_iff, div_le_iff₀ ht]
      calc |(p.1 + p.2 • u) 0| - |p.1 0|
          ≤ |(p.1 + p.2 • u) 0 - p.1 0| := abs_sub_abs_le_abs_sub _ _
        _ = |u 0| * p.2 := by simp [abs_mul, abs_of_pos ht, mul_comm]
    refine le_of_le_of_eq ?_
      (Filter.limsup_const (f := 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) ×ˢ 𝓝[>] (0 : ℝ))
        ((|u 0| : ℝ) : EReal))
    rw [Filter.limsup_eq, Filter.limsup_eq]
    exact sInf_le_sInf fun b hb ↦ (hev.and hb).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2
  · have hΦ : Tendsto (fun t : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin 2)), t))
        (𝓝[>] (0 : ℝ)) (𝓝 0 ×ˢ 𝓝[>] (0 : ℝ)) := tendsto_const_nhds.prodMk tendsto_id
    have hslice : Filter.limsup (fun t : ℝ ↦ q (0, t)) (𝓝[>] (0 : ℝ)) ≤
        Filter.limsup q (𝓝 0 ×ˢ 𝓝[>] (0 : ℝ)) := by
      rw [Filter.limsup_eq, Filter.limsup_eq]
      exact sInf_le_sInf fun b hb ↦ hΦ.eventually hb
    have hcongr : (fun t : ℝ ↦ q (0, t)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ ((|u 0| : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t (ht : 0 < t)
      dsimp only [q]; simp [abs_mul, abs_of_pos ht, mul_div_cancel_left₀ _ ht.ne']
    exact (le_of_eq (by rw [Filter.limsup_congr hcongr, Filter.limsup_const])).trans hslice

/-- Clarke directional derivative of `ex41Con` at `0`: `g°(0, u) = |u 0|`. -/
theorem clarkeDirDeriv_ex41Con (u : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex41Con x j) 0 u = ((|u 0| : ℝ) : EReal) := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ex41Con x j) =
      fun x ↦ |x 0| + ((x 1) ^ 3 - (x 0) ^ 2) := by
    ext x; simp [ex41Con_apply, add_sub_assoc]
  rw [hfun, clarkeDirDeriv_add_of_hasStrictFDerivAt_zero isLocallyLipschitzAt_abs_coord0
    hasStrictFDerivAt_cube_sub_sq_zero u, clarkeDirDeriv_abs_coord0]

/-- Critical directions at `0` for `(ex41Obj, ex41Con)`:
`criticalDirections ex41Obj ex41Con 0 = {u | u 0 = 0 ∧ u 1 ≤ 0}`. -/
theorem criticalDirections_ex41 :
    criticalDirections ex41Obj ex41Con 0 =
      {u : EuclideanSpace ℝ (Fin 2) | u 0 = 0 ∧ u 1 ≤ 0} := by
  ext u
  rw [mem_criticalDirections_iff, isCriticalDirection_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨huF, -, _⟩
    have h0 := huF 0; rw [clarkeDirDeriv_ex41Obj_zero, EReal.coe_nonpos] at h0
    have h1 := huF 1; rw [clarkeDirDeriv_ex41Obj_one, EReal.coe_nonpos] at h1
    have h2 := huF 2; rw [clarkeDirDeriv_ex41Obj_two, EReal.coe_nonpos] at h2
    exact ⟨by linarith, h0⟩
  · rintro ⟨hu0, hu1⟩
    refine ⟨fun i ↦ ?_, ⟨1, by rw [clarkeDirDeriv_ex41Obj_one, hu0, EReal.coe_zero]⟩,
      fun j _ ↦ by rw [clarkeDirDeriv_ex41Con, hu0, abs_zero, EReal.coe_zero]⟩
    fin_cases i
    · change VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex41Obj x 0) 0 u ≤ 0
      rw [clarkeDirDeriv_ex41Obj_zero, EReal.coe_nonpos]; exact hu1
    · change VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex41Obj x 1) 0 u ≤ 0
      rw [clarkeDirDeriv_ex41Obj_one, hu0, EReal.coe_zero]
    · change VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex41Obj x 2) 0 u ≤ 0
      rw [clarkeDirDeriv_ex41Obj_two, hu0, neg_zero, EReal.coe_zero]

/-- Second-order linearized sublevel set at `(0, 0)` for `(ex41Obj, ex41Con)`:
`secondOrderLinearizedLevelSet ex41Obj ex41Con 0 0 = {v | v 0 = 0 ∧ v 1 ≤ 0}`. -/
theorem secondOrderLinearizedLevelSet_ex41_zero :
    secondOrderLinearizedLevelSet ex41Obj ex41Con 0 0 =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0 ∧ v 1 ≤ 0} := by
  rw [← firstOrderLinearizedLevelSet_def]
  ext v
  rw [mem_firstOrderLinearizedLevelSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hvF, _⟩
    have h0 := hvF 0; rw [clarkeDirDeriv_ex41Obj_zero, EReal.coe_nonpos] at h0
    have h1 := hvF 1; rw [clarkeDirDeriv_ex41Obj_one, EReal.coe_nonpos] at h1
    have h2 := hvF 2; rw [clarkeDirDeriv_ex41Obj_two, EReal.coe_nonpos] at h2
    exact ⟨by linarith, h0⟩
  · rintro ⟨hv0, hv1⟩
    refine ⟨fun i ↦ ?_, fun j _ ↦ by rw [clarkeDirDeriv_ex41Con, hv0, abs_zero, EReal.coe_zero]⟩
    fin_cases i
    · change VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex41Obj x 0) 0 v ≤ 0
      rw [clarkeDirDeriv_ex41Obj_zero, EReal.coe_nonpos]; exact hv1
    · change VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex41Obj x 1) 0 v ≤ 0
      rw [clarkeDirDeriv_ex41Obj_one, hv0, EReal.coe_zero]
    · change VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex41Obj x 2) 0 v ≤ 0
      rw [clarkeDirDeriv_ex41Obj_two, hv0, neg_zero, EReal.coe_zero]

/-- Bouligand tangent cone to `feasibleSet ex41Con` at `0`:
`posTangentConeAt (feasibleSet ex41Con) 0 = {v | v 0 = 0 ∧ v 1 ≤ 0}`. -/
theorem posTangentConeAt_ex41_eq :
    posTangentConeAt (feasibleSet ex41Con) 0 =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0 ∧ v 1 ≤ 0} := by
  ext v
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, w, ht_pos, ht0, hw, hmem⟩
    have hw0 := tendsto_coord hw 0
    have hw1 := tendsto_coord hw 1
    have hcon : ∀ k,
        t k * |w k 0| + (t k) ^ 3 * (w k 1) ^ 3 - (t k) ^ 2 * (w k 0) ^ 2 ≤ 0 := fun k ↦ by
      simpa [abs_mul, abs_of_pos (ht_pos k), mul_pow] using mem_feasibleSet_iff.mp (hmem k) 0
    have hv0_abs_le : ∀ k, |w k 0| ≤ t k * (w k 0) ^ 2 - (t k) ^ 2 * (w k 1) ^ 3 := fun k ↦
      le_of_mul_le_mul_left
        (by linarith [hcon k] : t k * |w k 0| ≤ t k * (t k * (w k 0) ^ 2 - (t k) ^ 2 * (w k 1) ^ 3))
        (ht_pos k)
    have hlim_rhs :
        Tendsto (fun k ↦ t k * (w k 0) ^ 2 - (t k) ^ 2 * (w k 1) ^ 3) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ t k * (w k 0) ^ 2) atTop (𝓝 0) := by
        simpa using ht0.mul (hw0.pow 2)
      have h2 : Tendsto (fun k ↦ (t k) ^ 2 * (w k 1) ^ 3) atTop (𝓝 0) := by
        simpa using (ht0.pow 2).mul (hw1.pow 3)
      simpa using h1.sub h2
    have hv0_eq : v 0 = 0 := abs_nonpos_iff.mp
      (le_of_tendsto_of_tendsto hw0.abs hlim_rhs (Eventually.of_forall hv0_abs_le))
    have htw0_lim : Tendsto (fun k ↦ t k * |w k 0|) atTop (𝓝 0) := by simpa using ht0.mul hw0.abs
    have hev_cube : ∀ᶠ k in atTop, (w k 1) ^ 3 ≤ 0 := by
      refine (htw0_lim.eventually (Iio_mem_nhds zero_lt_one)).mono fun k hk ↦ ?_
      have htk : 0 < t k := ht_pos k
      have hnonneg : 0 ≤ t k * |w k 0| - (t k) ^ 2 * (w k 0) ^ 2 := by
        rw [show t k * |w k 0| - (t k) ^ 2 * (w k 0) ^ 2 =
          (t k * |w k 0|) * (1 - t k * |w k 0|) by rw [← sq_abs (w k 0)]; ring]
        exact mul_nonneg (by positivity) (by linarith)
      exact le_of_mul_le_mul_left (by linarith [hcon k] : (t k) ^ 3 * (w k 1) ^ 3 ≤ (t k) ^ 3 * 0)
        (pow_pos htk 3)
    have hv1_cube : (v 1) ^ 3 ≤ 0 :=
      le_of_tendsto_of_tendsto (hw1.pow 3) tendsto_const_nhds hev_cube
    exact ⟨hv0_eq, by by_contra! hpos; linarith [pow_pos hpos 3]⟩
  · rintro ⟨hv0, hv1⟩
    refine ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ v, fun k ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun k ↦ ?_⟩
    rw [mem_feasibleSet_iff]; intro _
    have hy : ((1 : ℝ) / ((k : ℝ) + 1)) * v 1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hv1
    have hcube : (((1 : ℝ) / ((k : ℝ) + 1)) * v 1) ^ 3 ≤ 0 := by
      rw [show (((1 : ℝ) / ((k : ℝ) + 1)) * v 1) ^ 3 =
        (((1 : ℝ) / ((k : ℝ) + 1)) * v 1) * (((1 : ℝ) / ((k : ℝ) + 1)) * v 1) ^ 2 by ring]
      exact mul_nonpos_of_nonpos_of_nonneg hy (sq_nonneg _)
    simpa [hv0] using hcube

/-- Second-order tangent set to `feasibleSet ex41Con` at `(0, 0)`:
`secondOrderTangentSet (feasibleSet ex41Con) 0 0 = {v | v 0 = 0 ∧ v 1 ≤ 0}`. -/
theorem secondOrderTangentSet_ex41_zero :
    secondOrderTangentSet (feasibleSet ex41Con) 0 0 =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0 ∧ v 1 ≤ 0} := by
  rw [secondOrderTangentSet_zero, posTangentConeAt_ex41_eq]

/-- `HasWASRC ex41Obj ex41Con 0 0` holds at `0` for the critical direction `0`. -/
theorem hasWASRC_ex41_zero :
    HasWASRC ex41Obj ex41Con 0 0 := by
  rw [hasWASRC_iff, secondOrderLinearizedLevelSet_ex41_zero, secondOrderTangentSet_ex41_zero]

/-- Zangwill linearized set at `(0, 0)` for `ex41Con`:
`zangwillLinearizedSet ex41Con 0 0 = {v | v 0 = 0}`. -/
theorem zangwillLinearizedSet_ex41_zero :
    zangwillLinearizedSet ex41Con 0 0 =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} := by
  rw [zangwillLinearizedSet_zero]
  ext v
  simp only [Set.mem_ofPred_eq, mem_activeSet_iff]
  constructor
  · intro hv
    have h0 := hv 0 (by simp)
    rw [clarkeDirDeriv_ex41Con, EReal.coe_nonpos, abs_nonpos_iff] at h0
    exact h0
  · intro hv0 j _
    rw [clarkeDirDeriv_ex41Con, hv0, abs_zero, EReal.coe_zero]

/-- Exact characterization of the scaled parabolic constraint inequality
`|v 0| - (1 / 2) * t ^ 2 * (v 0) ^ 2 + (1 / 4) * t ^ 4 * (v 1) ^ 3 ≤ 0` on `(0, δ)`. -/
theorem ex41_parabolic_ineq_iff (v : EuclideanSpace ℝ (Fin 2)) :
    (∃ δ > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      |v 0| - (1 / 2 : ℝ) * t ^ 2 * (v 0) ^ 2 + (1 / 4 : ℝ) * t ^ 4 * (v 1) ^ 3 ≤ 0) ↔
      v 0 = 0 ∧ v 1 ≤ 0 := by
  constructor
  · rintro ⟨δ, hδ, hineq⟩
    let tSeq : ℕ → ℝ := fun k ↦ δ / ((k : ℝ) + 2)
    have htSeq_mem : ∀ k, tSeq k ∈ Set.Ioo (0 : ℝ) δ := fun k ↦
      ⟨by dsimp [tSeq]; positivity, div_lt_self hδ (by linarith)⟩
    have htSeq_lim : Tendsto tSeq atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
        dsimp only [Function.comp_def]; push_cast; ring
      simpa [tSeq, div_eq_mul_inv] using hinv.const_mul δ
    have hlim :
        Tendsto (fun k ↦ |v 0| - (1 / 2 : ℝ) * (tSeq k) ^ 2 * (v 0) ^ 2 +
          (1 / 4 : ℝ) * (tSeq k) ^ 4 * (v 1) ^ 3) atTop (𝓝 |v 0|) := by
      have h2 : Tendsto (fun k ↦ (1 / 2 : ℝ) * (tSeq k) ^ 2 * (v 0) ^ 2) atTop (𝓝 0) := by
        simpa using ((htSeq_lim.pow 2).const_mul (1 / 2 : ℝ)).mul_const ((v 0) ^ 2)
      have h4 : Tendsto (fun k ↦ (1 / 4 : ℝ) * (tSeq k) ^ 4 * (v 1) ^ 3) atTop (𝓝 0) := by
        simpa using ((htSeq_lim.pow 4).const_mul (1 / 4 : ℝ)).mul_const ((v 1) ^ 3)
      simpa using ((tendsto_const_nhds (x := |v 0|)).sub h2).add h4
    have hv0_eq : v 0 = 0 := abs_nonpos_iff.mp
      (le_of_tendsto_of_tendsto hlim tendsto_const_nhds
        (Eventually.of_forall fun k ↦ hineq (tSeq k) (htSeq_mem k)))
    have hmid := hineq (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩
    rw [hv0_eq, abs_zero] at hmid
    have hv1_le : v 1 ≤ 0 := by
      by_contra! hv1_pos
      have hpos : 0 < (1 / 4 : ℝ) * (δ / 2) ^ 4 * (v 1) ^ 3 := by positivity
      linarith
    exact ⟨hv0_eq, hv1_le⟩
  · rintro ⟨hv0, hv1⟩
    refine ⟨1, zero_lt_one, fun t ⟨ht_pos, _⟩ ↦ ?_⟩
    rw [hv0, abs_zero]
    have hcube : (v 1) ^ 3 ≤ 0 := by
      rw [show (v 1) ^ 3 = v 1 * (v 1) ^ 2 by ring]
      exact mul_nonpos_of_nonpos_of_nonneg hv1 (sq_nonneg _)
    have hprod : (1 / 4 : ℝ) * t ^ 4 * (v 1) ^ 3 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hcube
    linarith

/-- Parabolic arc evaluation formula for `ex41Con` along `0 + t • 0 + ((1 / 2) * t ^ 2) • v`. -/
private lemma ex41Con_parabolic_eq {t : ℝ} (ht : 0 < t) (v : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    ex41Con (0 + t • (0 : EuclideanSpace ℝ (Fin 2)) + ((1 / 2 : ℝ) * t ^ 2) • v) j =
      ((1 / 2 : ℝ) * t ^ 2) *
        (|v 0| - (1 / 2 : ℝ) * t ^ 2 * (v 0) ^ 2 + (1 / 4 : ℝ) * t ^ 4 * (v 1) ^ 3) := by
  have hs_pos : 0 < (1 / 2 : ℝ) * t ^ 2 := by positivity
  simp only [ex41Con_apply, smul_zero, add_zero, zero_add, PiLp.smul_apply, smul_eq_mul,
    abs_mul, abs_of_pos hs_pos]
  ring

/-- Zangwill parabolic arc cone at `(0, 0)` for `ex41Con`:
`zangwillCone ex41Con 0 0 = {v | v 0 = 0 ∧ v 1 ≤ 0}`. -/
theorem zangwillCone_ex41_zero :
    zangwillCone ex41Con 0 0 =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0 ∧ v 1 ≤ 0} := by
  ext v
  rw [mem_zangwillCone_iff, Set.mem_ofPred_eq, ← ex41_parabolic_ineq_iff v]
  have hact : (0 : Fin 1) ∈ activeDirSet ex41Con 0 0 := by simp
  constructor
  · intro hv
    obtain ⟨δ, hδ, hineq⟩ := hv 0 hact
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := ht.1
    have hs_pos : 0 < (1 / 2 : ℝ) * t ^ 2 := by positivity
    have hraw := hineq t ht
    rw [ex41Con_parabolic_eq ht_pos v 0] at hraw
    exact le_of_mul_le_mul_left (by linarith) hs_pos
  · rintro ⟨δ, hδ, hineq⟩ j _
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := ht.1
    rw [ex41Con_parabolic_eq ht_pos v j]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hineq t ht)

/-- Zangwill's second-order constraint qualification fails at `(0, 0)` for `ex41Con`
(`HasWASRC ⇏ HasZSCQ`). -/
theorem not_hasZSCQ_ex41_zero :
    ¬ HasZSCQ ex41Con 0 0 := by
  rw [hasZSCQ_iff, zangwillLinearizedSet_ex41_zero, zangwillCone_ex41_zero]
  intro hsub
  have hclosed : IsClosed {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0 ∧ v 1 ≤ 0} := by
    let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    exact (isClosed_eq L₀.continuous continuous_const).inter
      (isClosed_le L₁.continuous continuous_const)
  rw [hclosed.closure_eq] at hsub
  have hv_mem : EuclideanSpace.single 1 (1 : ℝ) ∈ {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} := by
    simp
  have hv1 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 ≤ 0 := (hsub hv_mem).2
  have hv1_eq : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by simp
  linarith

/-- Directional second-order primal necessary optimality condition instantiated on `(ex41Obj,
ex41Con)` at `xBar = 0` and critical direction `u = 0`. -/
theorem not_exists_secondOrderDirSystem_ex41_zero :
    ¬ ∃ v : EuclideanSpace ℝ (Fin 2),
      (∀ i ∈ objZeroDirSet ex41Obj 0 0,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex41Obj x i) 0 v +
          clarkeSecondDirDeriv (fun x ↦ ex41Obj x i) 0 0 < 0) ∧
        (∀ j ∈ activeDirSet ex41Con 0 0,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex41Con x j) 0 v +
            clarkeSecondDirDeriv (fun x ↦ ex41Con x j) 0 0 ≤ 0) :=
  not_exists_secondOrderDirSystem_of_isLocallyWeaklyEfficient isLocallyWeaklyEfficient_ex41
    isLocallyLipschitzAt_ex41Obj (zero_mem_criticalDirections ex41Obj ex41Con 0) hasWASRC_ex41_zero

end Example41

/-! ### Smooth zero-interior example separating `HasWASRC` from `HasMFSCQ` -/

section Example42

/-- Objective map `f(x) = (x_1 + x_2^2, -x_1 - x_1 |x_1| + x_2^2)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ex42Obj (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then x 0 + (x 1) ^ 2 else -(x 0) - x 0 * |x 0| + (x 1) ^ 2

/-- Definitional equality for `ex42Obj`. -/
theorem ex42Obj_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex42Obj x =
      fun i ↦ if i = 0 then x 0 + (x 1) ^ 2 else -(x 0) - x 0 * |x 0| + (x 1) ^ 2 := rfl

/-- Evaluation of `ex42Obj` at index `0`. -/
@[simp, grind =] theorem ex42Obj_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ex42Obj x 0 = x 0 + (x 1) ^ 2 := by simp [ex42Obj]

/-- Evaluation of `ex42Obj` at index `1`. -/
@[simp, grind =] theorem ex42Obj_one (x : EuclideanSpace ℝ (Fin 2)) :
    ex42Obj x 1 = -(x 0) - x 0 * |x 0| + (x 1) ^ 2 := by simp [ex42Obj]

/-- Constraint map `g(x) = (x_1 - x_2^2, -x_1 - x_2^2)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ex42Con (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  fun j ↦ if j = 0 then x 0 - (x 1) ^ 2 else -(x 0) - (x 1) ^ 2

/-- Definitional equality for `ex42Con`. -/
theorem ex42Con_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex42Con x = fun j ↦ if j = 0 then x 0 - (x 1) ^ 2 else -(x 0) - (x 1) ^ 2 := rfl

/-- Evaluation of `ex42Con` at index `0`. -/
@[simp, grind =] theorem ex42Con_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ex42Con x 0 = x 0 - (x 1) ^ 2 := by simp [ex42Con]

/-- Evaluation of `ex42Con` at index `1`. -/
@[simp, grind =] theorem ex42Con_one (x : EuclideanSpace ℝ (Fin 2)) :
    ex42Con x 1 = -(x 0) - (x 1) ^ 2 := by simp [ex42Con]

/-- The origin `0 : EuclideanSpace ℝ (Fin 2)` belongs to `feasibleSet ex42Con`. -/
theorem zero_mem_feasibleSet_ex42 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet ex42Con := by
  rw [mem_feasibleSet_iff]; intro j; fin_cases j <;> simp

/-- Global Pareto efficiency of `0` for `ex42Obj` on `feasibleSet ex42Con`. -/
theorem isEfficient_ex42 : Multiobjective.IsEfficient (feasibleSet ex42Con) ex42Obj 0 := by
  rw [isEfficient_iff_not_exists_le_ne]
  refine ⟨zero_mem_feasibleSet_ex42, ?_⟩
  rintro ⟨x, _, hle, hne⟩
  have h0 : x 0 + (x 1) ^ 2 ≤ 0 := by simpa using hle 0
  have h1 : -(x 0) - x 0 * |x 0| + (x 1) ^ 2 ≤ 0 := by simpa using hle 1
  rw [abs_of_nonpos (by nlinarith [sq_nonneg (x 1)] : x 0 ≤ 0)] at h1
  have hx0_zero : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1_zero : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 1)])
  apply hne; ext i; fin_cases i <;> simp [hx0_zero, hx1_zero]

/-- Local weak Pareto efficiency of `0` for `ex42Obj` on `feasibleSet ex42Con`. -/
theorem isLocallyWeaklyEfficient_ex42 :
    Multiobjective.IsLocallyWeaklyEfficient (feasibleSet ex42Con) ex42Obj 0 :=
  isEfficient_ex42.isLocallyEfficient.isLocallyWeaklyEfficient

/-- Strict Fréchet derivative of `ex42Con · 0` at `0`. -/
private lemma hasStrictFDerivAt_ex42Con_zero :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ex42Con x 0)
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have h0 : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) L₀ 0 := L₀.hasStrictFDerivAt
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ex42Con x 0) =
      fun x ↦ x 0 + -((x 1) ^ 2) := by ext x; simp [sub_eq_add_neg]
  rw [hfun]; simpa using h0.fun_add (hasStrictFDerivAt_coord_sq 1).fun_neg

/-- Strict Fréchet derivative of `ex42Con · 1` at `0`. -/
private lemma hasStrictFDerivAt_ex42Con_one :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ex42Con x 1)
      (-(EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 := by
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have h0 : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) L₀ 0 := L₀.hasStrictFDerivAt
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ex42Con x 1) =
      fun x ↦ -(x 0) + -((x 1) ^ 2) := by ext x; simp [sub_eq_add_neg]
  rw [hfun]; simpa using h0.fun_neg.fun_add (hasStrictFDerivAt_coord_sq 1).fun_neg

/-- Every objective component of `ex42Obj` is locally Lipschitz at `0`. -/
theorem isLocallyLipschitzAt_ex42Obj :
    ∀ i : Fin 2, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ ex42Obj x i) 0 := by
  intro i; fin_cases i
  · exact isLocallyLipschitzAt_of_hasStrictFDerivAt hasStrictFDerivAt_ex41Obj_one
  · exact isLocallyLipschitzAt_of_hasStrictFDerivAt hasStrictFDerivAt_ex41Obj_two

/-- Every constraint component of `ex42Con` is locally Lipschitz at `0`. -/
theorem isLocallyLipschitzAt_ex42Con :
    ∀ j : Fin 2, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ ex42Con x j) 0 := by
  intro j; fin_cases j
  · exact isLocallyLipschitzAt_of_hasStrictFDerivAt hasStrictFDerivAt_ex42Con_zero
  · exact isLocallyLipschitzAt_of_hasStrictFDerivAt hasStrictFDerivAt_ex42Con_one

/-- Clarke directional derivative of `ex42Obj · 0` at `0`: `f_1°(0, u) = u 0`. -/
theorem clarkeDirDeriv_ex42Obj_zero (u : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex42Obj x 0) 0 u = (u 0 : EReal) :=
  clarkeDirDeriv_ex41Obj_one u

/-- Clarke directional derivative of `ex42Obj · 1` at `0`: `f_2°(0, u) = -(u 0)`. -/
theorem clarkeDirDeriv_ex42Obj_one (u : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex42Obj x 1) 0 u = ((-(u 0) : ℝ) : EReal) :=
  clarkeDirDeriv_ex41Obj_two u

/-- Clarke directional derivative of `ex42Con · 0` at `0`: `g_1°(0, u) = u 0`. -/
theorem clarkeDirDeriv_ex42Con_zero (u : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex42Con x 0) 0 u = (u 0 : EReal) := by
  rw [hasStrictFDerivAt_ex42Con_zero.clarkeDirDeriv_eq]; simp

/-- Clarke directional derivative of `ex42Con · 1` at `0`: `g_2°(0, u) = -(u 0)`. -/
theorem clarkeDirDeriv_ex42Con_one (u : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex42Con x 1) 0 u = ((-(u 0) : ℝ) : EReal) := by
  rw [hasStrictFDerivAt_ex42Con_one.clarkeDirDeriv_eq]; simp

/-- Second-order linearized sublevel set at `(0, 0)` for `(ex42Obj, ex42Con)`. -/
theorem secondOrderLinearizedLevelSet_ex42_zero :
    secondOrderLinearizedLevelSet ex42Obj ex42Con 0 0 =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} := by
  rw [← firstOrderLinearizedLevelSet_def]
  ext v
  rw [mem_firstOrderLinearizedLevelSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hvF, _⟩
    have h0 := hvF 0; rw [clarkeDirDeriv_ex42Obj_zero, EReal.coe_nonpos] at h0
    have h1 := hvF 1; rw [clarkeDirDeriv_ex42Obj_one, EReal.coe_nonpos] at h1
    linarith
  · intro hv0
    refine ⟨fun i ↦ ?_, fun j _ ↦ ?_⟩
    · fin_cases i
      · change VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex42Obj x 0) 0 v ≤ 0
        rw [clarkeDirDeriv_ex42Obj_zero, hv0, EReal.coe_zero]
      · change VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex42Obj x 1) 0 v ≤ 0
        rw [clarkeDirDeriv_ex42Obj_one, hv0, neg_zero, EReal.coe_zero]
    · fin_cases j
      · change VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex42Con x 0) 0 v ≤ 0
        rw [clarkeDirDeriv_ex42Con_zero, hv0, EReal.coe_zero]
      · change VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex42Con x 1) 0 v ≤ 0
        rw [clarkeDirDeriv_ex42Con_one, hv0, neg_zero, EReal.coe_zero]

/-- Bouligand tangent cone to `feasibleSet ex42Con` at `0`. -/
theorem posTangentConeAt_ex42_eq :
    posTangentConeAt (feasibleSet ex42Con) 0 =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} := by
  ext v
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, w, ht_pos, ht0, hw, hmem⟩
    have hw0 := tendsto_coord hw 0
    have hw1 := tendsto_coord hw 1
    have hupper : ∀ k, w k 0 ≤ t k * (w k 1) ^ 2 := fun k ↦ by
      have hk0 : t k * w k 0 - (t k) ^ 2 * (w k 1) ^ 2 ≤ 0 := by
        simpa [mul_pow] using mem_feasibleSet_iff.mp (hmem k) 0
      exact le_of_mul_le_mul_left (by linarith) (ht_pos k)
    have hlower : ∀ k, -(t k * (w k 1) ^ 2) ≤ w k 0 := fun k ↦ by
      have hk1 : -(t k * w k 0) - (t k) ^ 2 * (w k 1) ^ 2 ≤ 0 := by
        simpa [mul_pow] using mem_feasibleSet_iff.mp (hmem k) 1
      exact le_of_mul_le_mul_left (by linarith : t k * -(t k * (w k 1) ^ 2) ≤ t k * w k 0)
        (ht_pos k)
    have hlim_rhs : Tendsto (fun k ↦ t k * (w k 1) ^ 2) atTop (𝓝 0) := by
      simpa using ht0.mul (hw1.pow 2)
    have hv_le : v 0 ≤ 0 := le_of_tendsto_of_tendsto hw0 hlim_rhs (Eventually.of_forall hupper)
    have hv_ge : 0 ≤ v 0 := le_of_tendsto_of_tendsto (by simpa using hlim_rhs.neg) hw0
      (Eventually.of_forall hlower)
    linarith
  · intro hv0
    refine ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ v, fun k ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun k ↦ ?_⟩
    rw [mem_feasibleSet_iff]; intro j
    have hsq : 0 ≤ ((1 / ((k : ℝ) + 1)) * v 1) ^ 2 := sq_nonneg _
    fin_cases j <;> simpa [hv0, one_div] using hsq

/-- Second-order tangent set to `feasibleSet ex42Con` at `(0, 0)`. -/
theorem secondOrderTangentSet_ex42_zero :
    secondOrderTangentSet (feasibleSet ex42Con) 0 0 =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} := by
  rw [secondOrderTangentSet_zero, posTangentConeAt_ex42_eq]

/-- `HasWASRC ex42Obj ex42Con 0 0` holds at `0` for the critical direction `0`. -/
theorem hasWASRC_ex42_zero : HasWASRC ex42Obj ex42Con 0 0 := by
  rw [hasWASRC_iff, secondOrderLinearizedLevelSet_ex42_zero, secondOrderTangentSet_ex42_zero]

/-- Mangasarian–Fromovitz's second-order constraint qualification fails at `(0, 0)` for `ex42Con`
(`HasWASRC ⇏ HasMFSCQ`). -/
theorem not_hasMFSCQ_ex42_zero : ¬ HasMFSCQ ex42Con 0 0 := by
  rw [hasMFSCQ_iff]
  rintro ⟨v, hv⟩
  rw [mem_secondOrderStrictLinearizedCone_zero_iff] at hv
  have hv0 := hv 0 (by simp); rw [clarkeDirDeriv_ex42Con_zero, EReal.coe_neg'] at hv0
  have hv1 := hv 1 (by simp); rw [clarkeDirDeriv_ex42Con_one, EReal.coe_neg'] at hv1
  linarith

/-- Directional second-order primal necessary optimality condition instantiated on `(ex42Obj,
ex42Con)` at `xBar = 0` and critical direction `u = 0`. -/
theorem not_exists_secondOrderDirSystem_ex42_zero :
    ¬ ∃ v : EuclideanSpace ℝ (Fin 2),
      (∀ i ∈ objZeroDirSet ex42Obj 0 0,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex42Obj x i) 0 v +
          clarkeSecondDirDeriv (fun x ↦ ex42Obj x i) 0 0 < 0) ∧
        (∀ j ∈ activeDirSet ex42Con 0 0,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex42Con x j) 0 v +
            clarkeSecondDirDeriv (fun x ↦ ex42Con x j) 0 0 ≤ 0) :=
  not_exists_secondOrderDirSystem_of_isLocallyWeaklyEfficient isLocallyWeaklyEfficient_ex42
    isLocallyLipschitzAt_ex42Obj (zero_mem_criticalDirections ex42Obj ex42Con 0) hasWASRC_ex42_zero

end Example42

end Papers.arxiv_1710_03989
