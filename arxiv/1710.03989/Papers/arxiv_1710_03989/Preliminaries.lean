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

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Preliminaries: Efficiency Notions, Second-Order Tangent Sets, and Clarke Derivatives

This module formalizes the preliminary definitions and variational-analytic lemmas for
inequality-constrained locally Lipschitz vector optimization on a real normed space `X` under
standard Lean axioms:

- **Feasible set and efficiency notions**: the inequality-constrained feasible set `feasibleSet`,
  local Geoffrion proper efficiency `IsLocallyGeoffrionProperlyEfficient`, structural implications
  to local Pareto and local weak Pareto efficiency, and exact equivalences to the trade-off ratio
  and neighborhood intersection formulations.
- **First- and second-order tangent sets**: the second-order tangent set `secondOrderTangentSet`,
  eventual and strictly decreasing positive-step characterizations, isotony, closedness via metric
  diagonalization, and coincidence `secondOrderTangentSet Ω xBar 0 = posTangentConeAt Ω xBar` at
  zero first-order direction.
- **Clarke first- and second-order generalized directional derivatives**: the Páles–Zeidan
  second-order upper generalized directional derivative `clarkeSecondDirDeriv`, real-quotient
  representation under pointwise local Lipschitz continuity, coincidence with classical
  second-order directional derivatives under strict Fréchet differentiability or continuous
  differentiability, and the sequential first- and second-order directional-derivative inequalities
  together with their contrapositive eventual strict-decrease criteria.

## Main declarations

- `Papers.arxiv_1710_03989.feasibleSet`,
  `Papers.arxiv_1710_03989.IsLocallyGeoffrionProperlyEfficient`,
  `Papers.arxiv_1710_03989.isEfficient_iff_not_exists_le_ne`,
  `Papers.arxiv_1710_03989.isWeaklyEfficient_iff_not_exists_forall_lt`,
  `Papers.arxiv_1710_03989.isGeoffrionProperlyEfficient_iff_paper_ratio`,
  `Papers.arxiv_1710_03989.isLocallyEfficient_iff_inter_left`,
  `Papers.arxiv_1710_03989.isLocallyWeaklyEfficient_iff_inter_left`,
  `Papers.arxiv_1710_03989.isLocallyGeoffrionProperlyEfficient_iff_inter_left`.
- `Papers.arxiv_1710_03989.secondOrderTangentSet`,
  `Papers.arxiv_1710_03989.mem_secondOrderTangentSet_iff_eventually`,
  `Papers.arxiv_1710_03989.mem_secondOrderTangentSet_iff_strictAnti`,
  `Papers.arxiv_1710_03989.secondOrderTangentSet_mono`,
  `Papers.arxiv_1710_03989.isClosed_secondOrderTangentSet`,
  `Papers.arxiv_1710_03989.secondOrderTangentSet_zero`,
  `Papers.arxiv_1710_03989.zero_mem_secondOrderTangentSet_zero`,
  `Papers.arxiv_1710_03989.nonempty_secondOrderTangentSet_zero`.
- `Papers.arxiv_1710_03989.clarkeSecondDirDeriv`,
  `Papers.arxiv_1710_03989.clarkeSecondDirDeriv_eq_of_isLocallyLipschitzAt`,
  `Papers.arxiv_1710_03989.clarkeSecondDirDeriv_eq_of_hasStrictFDerivAt`,
  `Papers.arxiv_1710_03989.clarkeSecondDirDeriv_eq_of_contDiffAt`,
  `Papers.arxiv_1710_03989.clarkeDirDeriv_nonneg_of_seq_ge`,
  `Papers.arxiv_1710_03989.eventually_lt_of_clarkeDirDeriv_lt_zero`,
  `Papers.arxiv_1710_03989.eventually_secondOrder_quotient_lt_of_clarkeDirDeriv_eq_zero`,
  `Papers.arxiv_1710_03989.eventually_secondOrder_lt_of_clarkeDirDeriv_eq_zero`,
  `Papers.arxiv_1710_03989.clarkeDirDeriv_add_clarkeSecondDirDeriv_nonneg_of_seq_ge`.

## Source correspondence

Anchored to `POST-D-18-00159-R1.tex` (`arXiv:1710.03989v4`):

- Problem `\label{problem}` and Definition 2.1 (lines 101–106, 151–160): `feasibleSet`,
  `IsLocallyGeoffrionProperlyEfficient`, `isEfficient_iff_not_exists_le_ne`,
  `isWeaklyEfficient_iff_not_exists_forall_lt`, `isGeoffrionProperlyEfficient_iff_paper_ratio`,
  `isLocallyEfficient_iff_inter_left`, `isLocallyWeaklyEfficient_iff_inter_left`,
  `isLocallyGeoffrionProperlyEfficient_iff_inter_left`, reusing `Multiobjective.IsEfficient`,
  `Multiobjective.IsWeaklyEfficient`, `Multiobjective.IsGeoffrionProperlyEfficient`,
  `Multiobjective.IsLocallyEfficient`, and `Multiobjective.IsLocallyWeaklyEfficient`.
- Definition 2.2 and remarks (lines 165–183): `secondOrderTangentSet`,
  `mem_posTangentConeAt_iff_strictAnti`, `mem_secondOrderTangentSet_iff_strictAnti`,
  `secondOrderTangentSet_mono`, `isClosed_secondOrderTangentSet`, `secondOrderTangentSet_zero`,
  `zero_mem_secondOrderTangentSet_zero`, `nonempty_secondOrderTangentSet_zero`, reusing
  `posTangentConeAt`.
- Definition 2.3 and Remark 4.2 (lines 184–202, 618–620): `clarkeSecondDirDeriv`,
  `clarkeSecondDirDeriv_zero_right`, `clarkeSecondDirDeriv_zero_left`, `clarkeSecondDirDeriv_const`,
  `clarkeSecondDirDeriv_eq_of_isLocallyLipschitzAt`, `clarkeSecondDirDeriv_eq_of_hasStrictFDerivAt`,
  `clarkeSecondDirDeriv_eq_of_contDiffAt`, `clarkeSecondDirDeriv_eq_of_contDiff`, reusing
  `VariationalAnalysis.IsLocallyLipschitzAt` and `VariationalAnalysis.clarkeDirDeriv`.
- Lemma 2.1 (`\label{lemma1}`, lines 204–228): `clarkeDirDeriv_nonneg_of_seq_ge`,
  `eventually_lt_of_clarkeDirDeriv_lt_zero`.
- Lemma 2.2 (`\label{lemma2}`, lines 229–262):
  `eventually_secondOrder_quotient_lt_of_clarkeDirDeriv_eq_zero`,
  `eventually_secondOrder_lt_of_clarkeDirDeriv_eq_zero`,
  `clarkeDirDeriv_add_clarkeSecondDirDeriv_nonneg_of_seq_ge`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1710_03989

open Filter Set
open scoped Topology

/-! ### Feasible set and efficiency notions -/

section Efficiency

/-- The feasible set `{x : X | ∀ j : J, g x j ≤ 0}` defined by componentwise nonpositivity of a
constraint map `g : X → J → ℝ`. -/
def feasibleSet {X J : Type*} (g : X → J → ℝ) : Set X :=
  {x : X | ∀ j : J, g x j ≤ 0}

/-- Definitional equality for `feasibleSet`. -/
theorem feasibleSet_def {X J : Type*} (g : X → J → ℝ) :
    feasibleSet g = {x : X | ∀ j : J, g x j ≤ 0} := rfl

/-- Pointwise nonpositivity characterization of membership in `feasibleSet g`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {X J : Type*} {g : X → J → ℝ} {x : X} :
    x ∈ feasibleSet g ↔ ∀ j : J, g x j ≤ 0 := Iff.rfl

/-- `xBar` is locally Geoffrion properly efficient on `S` for `f` if `xBar ∈ S` and there exists a
neighborhood `U ∈ 𝓝 xBar` such that `xBar` is Geoffrion properly efficient on `S ∩ U`. -/
def IsLocallyGeoffrionProperlyEfficient {X I : Type*} [TopologicalSpace X]
    (S : Set X) (f : X → I → ℝ) (xBar : X) : Prop :=
  xBar ∈ S ∧ ∃ U ∈ 𝓝 xBar, Multiobjective.IsGeoffrionProperlyEfficient (S ∩ U) f xBar

/-- Definitional equality for `IsLocallyGeoffrionProperlyEfficient`. -/
theorem isLocallyGeoffrionProperlyEfficient_def {X I : Type*} [TopologicalSpace X]
    (S : Set X) (f : X → I → ℝ) (xBar : X) :
    IsLocallyGeoffrionProperlyEfficient S f xBar =
      (xBar ∈ S ∧ ∃ U ∈ 𝓝 xBar, Multiobjective.IsGeoffrionProperlyEfficient (S ∩ U) f xBar) := rfl

/-- Logical characterization of `IsLocallyGeoffrionProperlyEfficient`. -/
@[simp, grind =]
theorem isLocallyGeoffrionProperlyEfficient_iff {X I : Type*} [TopologicalSpace X]
    {S : Set X} {f : X → I → ℝ} {xBar : X} :
    IsLocallyGeoffrionProperlyEfficient S f xBar ↔
      xBar ∈ S ∧ ∃ U ∈ 𝓝 xBar, Multiobjective.IsGeoffrionProperlyEfficient (S ∩ U) f xBar :=
  Iff.rfl

/-- Feasibility projection for `IsLocallyGeoffrionProperlyEfficient`. -/
theorem IsLocallyGeoffrionProperlyEfficient.mem {X I : Type*} [TopologicalSpace X]
    {S : Set X} {f : X → I → ℝ} {xBar : X}
    (h : IsLocallyGeoffrionProperlyEfficient S f xBar) : xBar ∈ S := h.1

/-- Restriction of `IsLocallyGeoffrionProperlyEfficient` to a subset `S ⊆ T` containing `xBar`. -/
theorem IsLocallyGeoffrionProperlyEfficient.of_subset {X I : Type*} [TopologicalSpace X]
    {S T : Set X} {f : X → I → ℝ} {xBar : X}
    (hT : IsLocallyGeoffrionProperlyEfficient T f xBar) (hST : S ⊆ T) (hxBar : xBar ∈ S) :
    IsLocallyGeoffrionProperlyEfficient S f xBar := by
  obtain ⟨_, U, hU, hGU⟩ := hT
  exact ⟨hxBar, U, hU, hGU.of_subset (Set.inter_subset_inter_left U hST)
    ⟨hxBar, mem_of_mem_nhds hU⟩⟩

/-- Every globally Geoffrion properly efficient decision is locally Geoffrion properly
efficient. -/
theorem isLocallyGeoffrionProperlyEfficient_of_isGeoffrionProperlyEfficient {X I : Type*}
    [TopologicalSpace X] {S : Set X} {f : X → I → ℝ} {xBar : X}
    (h : Multiobjective.IsGeoffrionProperlyEfficient S f xBar) :
    IsLocallyGeoffrionProperlyEfficient S f xBar :=
  ⟨h.mem, Set.univ, Filter.univ_mem, by simpa only [Set.inter_univ] using h⟩

/-- Local Geoffrion proper efficiency implies local Pareto efficiency. -/
theorem IsLocallyGeoffrionProperlyEfficient.isLocallyEfficient {X I : Type*}
    [TopologicalSpace X] {S : Set X} {f : X → I → ℝ} {xBar : X}
    (h : IsLocallyGeoffrionProperlyEfficient S f xBar) :
    Multiobjective.IsLocallyEfficient S f xBar := by
  obtain ⟨hxBar, U, hU, hGU⟩ := h
  exact Multiobjective.isLocallyEfficient_iff.mpr ⟨hxBar, U, hU, hGU.isEfficient⟩

/-- On `[Nonempty I]`, local Geoffrion proper efficiency implies local weak Pareto efficiency. -/
theorem IsLocallyGeoffrionProperlyEfficient.isLocallyWeaklyEfficient {X I : Type*}
    [TopologicalSpace X] [Nonempty I] {S : Set X} {f : X → I → ℝ} {xBar : X}
    (h : IsLocallyGeoffrionProperlyEfficient S f xBar) :
    Multiobjective.IsLocallyWeaklyEfficient S f xBar :=
  h.isLocallyEfficient.isLocallyWeaklyEfficient

/-- Nonexistence characterization of Pareto efficiency: `xBar ∈ S` and there is no `x ∈ S`
satisfying `∀ i, f x i ≤ f xBar i` and `f x ≠ f xBar`. -/
theorem isEfficient_iff_not_exists_le_ne {X I : Type*} {S : Set X} {f : X → I → ℝ} {xBar : X} :
    Multiobjective.IsEfficient S f xBar ↔
      xBar ∈ S ∧ ¬ ∃ x ∈ S, (∀ i, f x i ≤ f xBar i) ∧ f x ≠ f xBar := by
  rw [Multiobjective.isEfficient_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [lt_iff_le_and_ne, Pi.le_def, not_exists, not_and]

/-- Nonexistence characterization of weak Pareto efficiency: `xBar ∈ S` and there is no `x ∈ S`
satisfying `∀ i, f x i < f xBar i`. -/
theorem isWeaklyEfficient_iff_not_exists_forall_lt {X I : Type*} {S : Set X} {f : X → I → ℝ}
    {xBar : X} :
    Multiobjective.IsWeaklyEfficient S f xBar ↔
      xBar ∈ S ∧ ¬ ∃ x ∈ S, ∀ i, f x i < f xBar i := by
  rw [Multiobjective.isWeaklyEfficient_iff]
  simp only [Multiobjective.stronglyDominates_iff, not_exists, not_and]

/-- Trade-off quotient characterization of Geoffrion proper efficiency in the negative-numerator /
negative-denominator ratio form `(f x i - f xBar i) / (f xBar j - f x j) ≤ M`. -/
theorem isGeoffrionProperlyEfficient_iff_paper_ratio {X I : Type*} {S : Set X} {f : X → I → ℝ}
    {xBar : X} :
    Multiobjective.IsGeoffrionProperlyEfficient S f xBar ↔
      Multiobjective.IsEfficient S f xBar ∧
        ∃ M : ℝ, 0 < M ∧ ∀ i : I, ∀ x ∈ S, f x i < f xBar i →
          ∃ j : I, f xBar j < f x j ∧ (f x i - f xBar i) / (f xBar j - f x j) ≤ M := by
  rw [Multiobjective.isGeoffrionProperlyEfficient_iff_div]
  refine and_congr_right fun _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  have hswap :
      (∀ x ∈ S, ∀ i : I, f x i < f xBar i →
          ∃ j : I, f xBar j < f x j ∧ (f xBar i - f x i) / (f x j - f xBar j) ≤ M) ↔
        ∀ i : I, ∀ x ∈ S, f x i < f xBar i →
          ∃ j : I, f xBar j < f x j ∧ (f xBar i - f x i) / (f x j - f xBar j) ≤ M :=
    ⟨fun h i x hx hlt ↦ h x hx i hlt, fun h x hx i hlt ↦ h i x hx hlt⟩
  rw [hswap]
  refine forall_congr' fun i ↦ forall₂_congr fun x _ ↦ imp_congr_right fun _ ↦
    exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  have hratio :
      (f xBar i - f x i) / (f x j - f xBar j) = (f x i - f xBar i) / (f xBar j - f x j) := by
    rw [show f x i - f xBar i = -(f xBar i - f x i) by ring,
      show f xBar j - f x j = -(f x j - f xBar j) by ring, neg_div_neg_eq]
  rw [hratio]

/-- Left-intersected neighborhood characterization `U ∩ S` of
`Multiobjective.IsLocallyEfficient`. -/
theorem isLocallyEfficient_iff_inter_left {X I : Type*} [TopologicalSpace X] {S : Set X}
    {f : X → I → ℝ} {xBar : X} :
    Multiobjective.IsLocallyEfficient S f xBar ↔
      xBar ∈ S ∧ ∃ U ∈ 𝓝 xBar, Multiobjective.IsEfficient (U ∩ S) f xBar := by
  simp only [Multiobjective.isLocallyEfficient_iff, Set.inter_comm]

/-- Left-intersected neighborhood characterization `U ∩ S` of
`Multiobjective.IsLocallyWeaklyEfficient`. -/
theorem isLocallyWeaklyEfficient_iff_inter_left {X I : Type*} [TopologicalSpace X] {S : Set X}
    {f : X → I → ℝ} {xBar : X} :
    Multiobjective.IsLocallyWeaklyEfficient S f xBar ↔
      xBar ∈ S ∧ ∃ U ∈ 𝓝 xBar, Multiobjective.IsWeaklyEfficient (U ∩ S) f xBar := by
  simp only [Multiobjective.isLocallyWeaklyEfficient_iff, Set.inter_comm]

/-- Left-intersected neighborhood characterization `U ∩ S` of
`IsLocallyGeoffrionProperlyEfficient`. -/
theorem isLocallyGeoffrionProperlyEfficient_iff_inter_left {X I : Type*} [TopologicalSpace X]
    {S : Set X} {f : X → I → ℝ} {xBar : X} :
    IsLocallyGeoffrionProperlyEfficient S f xBar ↔
      xBar ∈ S ∧ ∃ U ∈ 𝓝 xBar, Multiobjective.IsGeoffrionProperlyEfficient (U ∩ S) f xBar := by
  simp only [isLocallyGeoffrionProperlyEfficient_iff, Set.inter_comm]

end Efficiency

/-! ### First- and second-order tangent sets -/

section TangentSets

/-- Every positive sequence converging to `0` admits a strictly decreasing subsequence. -/
private lemma exists_strictMono_strictAnti_of_pos_tendsto_zero {t : ℕ → ℝ}
    (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (t ∘ φ) := by
  have hstep : ∀ m : ℕ, ∃ n : ℕ, m < n ∧ t n < t m := fun m ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_lim.eventually (Iio_mem_nhds (ht_pos m)))
    exact ⟨max (m + 1) N, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _),
      hN _ (le_max_right _ _)⟩
  choose next hlt hdec using hstep
  let φ : ℕ → ℕ := fun k ↦ next^[k] 0
  have hφ_succ : ∀ k, φ (k + 1) = next (φ k) := fun k ↦ Function.iterate_succ_apply' next k 0
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ ?_, strictAnti_nat_of_succ_lt fun k ↦ ?_⟩
  · rw [hφ_succ]; exact hlt (φ k)
  · change t (φ (k + 1)) < t (φ k); rw [hφ_succ]; exact hdec (φ k)

/-- Characterization of `posTangentConeAt Ω xBar` via strictly decreasing positive step sequences
`t_k ↓ 0` and direction approximations `d_k → d` with `xBar + t_k • d_k ∈ Ω` for all `k`. -/
theorem mem_posTangentConeAt_iff_strictAnti {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} {xBar d : X} :
    d ∈ posTangentConeAt Ω xBar ↔
      ∃ (t : ℕ → ℝ) (dSeq : ℕ → X),
        (∀ k, 0 < t k) ∧ StrictAnti t ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto dSeq atTop (𝓝 d) ∧
          ∀ k, xBar + t k • dSeq k ∈ Ω := by
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
  constructor
  · rintro ⟨t, dSeq, ht_pos, ht0, hd, hmem⟩
    obtain ⟨φ, hφ_mono, hφ_anti⟩ := exists_strictMono_strictAnti_of_pos_tendsto_zero ht_pos ht0
    exact ⟨t ∘ φ, dSeq ∘ φ, fun k ↦ ht_pos (φ k), hφ_anti, ht0.comp hφ_mono.tendsto_atTop,
      hd.comp hφ_mono.tendsto_atTop, fun k ↦ hmem (φ k)⟩
  · rintro ⟨t, dSeq, ht_pos, -, ht0, hd, hmem⟩
    exact ⟨t, dSeq, ht_pos, ht0, hd, hmem⟩

/-- The second-order tangent set `T²(Ω; xBar, u)` to `Ω : Set X` at `xBar` with respect to the
direction `u`, consisting of all `v : X` admitting positive steps `t_k → 0` and approximations
`w_k → v` such that `xBar + t_k • u + ((1 / 2) * t_k ^ 2) • w_k ∈ Ω` for all `k : ℕ`. -/
def secondOrderTangentSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Ω : Set X) (xBar u : X) : Set X :=
  {v : X | ∃ (t : ℕ → ℝ) (w : ℕ → X),
    (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 v) ∧
      ∀ k, xBar + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • w k ∈ Ω}

/-- Definitional equality for `secondOrderTangentSet`. -/
theorem secondOrderTangentSet_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Ω : Set X) (xBar u : X) :
    secondOrderTangentSet Ω xBar u =
      {v : X | ∃ (t : ℕ → ℝ) (w : ℕ → X),
        (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 v) ∧
          ∀ k, xBar + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • w k ∈ Ω} := rfl

/-- Membership characterization for `secondOrderTangentSet`. -/
@[simp, grind =]
theorem mem_secondOrderTangentSet_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} {xBar u v : X} :
    v ∈ secondOrderTangentSet Ω xBar u ↔
      ∃ (t : ℕ → ℝ) (w : ℕ → X),
        (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 v) ∧
          ∀ k, xBar + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • w k ∈ Ω := Iff.rfl

/-- Eventual-membership characterization of `secondOrderTangentSet` along `atTop`. -/
theorem mem_secondOrderTangentSet_iff_eventually {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Set X} {xBar u v : X} :
    v ∈ secondOrderTangentSet Ω xBar u ↔
      ∃ (t : ℕ → ℝ) (w : ℕ → X),
        (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 v) ∧
          ∀ᶠ k in atTop, xBar + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • w k ∈ Ω := by
  rw [mem_secondOrderTangentSet_iff]
  constructor
  · rintro ⟨t, w, ht_pos, ht0, hw, hmem⟩
    exact ⟨t, w, ht_pos, ht0, hw, Eventually.of_forall hmem⟩
  · rintro ⟨t, w, ht_pos, ht0, hw, hev⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact ⟨fun k ↦ t (k + N), fun k ↦ w (k + N), fun k ↦ ht_pos (k + N),
      ht0.comp (tendsto_add_atTop_nat N), hw.comp (tendsto_add_atTop_nat N),
      fun k ↦ hN (k + N) (Nat.le_add_left N k)⟩

/-- Strictly decreasing step characterization of `secondOrderTangentSet` (`t_k ↓ 0`). -/
theorem mem_secondOrderTangentSet_iff_strictAnti {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Set X} {xBar u v : X} :
    v ∈ secondOrderTangentSet Ω xBar u ↔
      ∃ (t : ℕ → ℝ) (w : ℕ → X),
        (∀ k, 0 < t k) ∧ StrictAnti t ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 v) ∧
          ∀ k, xBar + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • w k ∈ Ω := by
  rw [mem_secondOrderTangentSet_iff]
  constructor
  · rintro ⟨t, w, ht_pos, ht0, hw, hmem⟩
    obtain ⟨φ, hφ_mono, hφ_anti⟩ := exists_strictMono_strictAnti_of_pos_tendsto_zero ht_pos ht0
    exact ⟨t ∘ φ, w ∘ φ, fun k ↦ ht_pos (φ k), hφ_anti, ht0.comp hφ_mono.tendsto_atTop,
      hw.comp hφ_mono.tendsto_atTop, fun k ↦ hmem (φ k)⟩
  · rintro ⟨t, w, ht_pos, -, ht0, hw, hmem⟩
    exact ⟨t, w, ht_pos, ht0, hw, hmem⟩

/-- Isotony of `secondOrderTangentSet` in the underlying set `Ω`. -/
theorem secondOrderTangentSet_mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω₁ Ω₂ : Set X} {xBar u : X} (hΩ : Ω₁ ⊆ Ω₂) :
    secondOrderTangentSet Ω₁ xBar u ⊆ secondOrderTangentSet Ω₂ xBar u :=
  fun _ ⟨t, w, ht_pos, ht0, hw, hmem⟩ ↦ ⟨t, w, ht_pos, ht0, hw, fun k ↦ hΩ (hmem k)⟩

/-- For every subset `Ω : Set X`, base point `xBar : X`, and direction `u : X`, the second-order
tangent set `secondOrderTangentSet Ω xBar u` is closed in `X`. -/
theorem isClosed_secondOrderTangentSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Ω : Set X) (xBar u : X) : IsClosed (secondOrderTangentSet Ω xBar u) := by
  refine isClosed_of_closure_subset fun v hv ↦ ?_
  let r : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hr_pos : ∀ m, 0 < r m := fun m ↦ by dsimp [r]; positivity
  have hex : ∀ m : ℕ, ∃ (tVal : ℝ) (wVal : X),
      0 < tVal ∧ tVal < r m ∧ ‖wVal - v‖ < r m ∧
        xBar + tVal • u + ((1 / 2 : ℝ) * tVal ^ 2) • wVal ∈ Ω := fun m ↦ by
    obtain ⟨vm, hvm_mem, hvm_dist⟩ :=
      Metric.mem_closure_iff.mp hv (r m / 2) (half_pos (hr_pos m))
    obtain ⟨tm, wm, htm_pos, htm0, hwm, hmem⟩ := hvm_mem
    have hev_t : ∀ᶠ k in atTop, tm k < r m := htm0.eventually (Iio_mem_nhds (hr_pos m))
    have hev_w : ∀ᶠ k in atTop, ‖wm k - vm‖ < r m / 2 := by
      have hdist := hwm.eventually (Metric.ball_mem_nhds vm (half_pos (hr_pos m)))
      exact hdist.mono fun k hk ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hk
    obtain ⟨k, htk, hwk⟩ := (hev_t.and hev_w).exists
    have hvm_norm : ‖vm - v‖ < r m / 2 := by
      rw [dist_comm, dist_eq_norm] at hvm_dist; exact hvm_dist
    refine ⟨tm k, wm k, htm_pos k, htk, ?_, hmem k⟩
    calc ‖wm k - v‖ = ‖(wm k - vm) + (vm - v)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖wm k - vm‖ + ‖vm - v‖ := norm_add_le _ _
      _ < r m / 2 + r m / 2 := add_lt_add hwk hvm_norm
      _ = r m := add_halves (r m)
  choose t w ht_pos ht_lt hw_lt hmem using hex
  have hr_lim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨t, w, ht_pos,
    squeeze_zero (fun m ↦ (ht_pos m).le) (fun m ↦ (ht_lt m).le) hr_lim, ?_, hmem⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun m ↦ norm_nonneg _) (fun m ↦ (hw_lt m).le) hr_lim

/-- At direction `u = 0`, the second-order tangent set `secondOrderTangentSet Ω xBar 0` coincides
with the Bouligand tangent cone `posTangentConeAt Ω xBar`. -/
@[simp]
theorem secondOrderTangentSet_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Ω : Set X) (xBar : X) :
    secondOrderTangentSet Ω xBar 0 = posTangentConeAt Ω xBar := by
  ext v
  rw [mem_secondOrderTangentSet_iff, VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
  constructor
  · rintro ⟨t, w, ht_pos, ht0, hw, hmem⟩
    let s : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * t k ^ 2
    have hs_pos : ∀ k, 0 < s k := fun k ↦ by
      dsimp [s]; have := ht_pos k; positivity
    have hs0 : Tendsto s atTop (𝓝 0) := by
      have hsq : Tendsto (fun k ↦ t k ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) := ht0.pow 2
      simpa [s] using hsq.const_mul (1 / 2 : ℝ)
    refine ⟨s, w, hs_pos, hs0, hw, fun k ↦ ?_⟩
    have hk := hmem k
    rwa [smul_zero, add_zero] at hk
  · rintro ⟨s, w, hs_pos, hs0, hw, hmem⟩
    let t : ℕ → ℝ := fun k ↦ Real.sqrt (2 * s k)
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by
      dsimp [t]; exact Real.sqrt_pos.mpr (by linarith [hs_pos k])
    have ht0 : Tendsto t atTop (𝓝 0) := by
      have h2s : Tendsto (fun k ↦ 2 * s k) atTop (𝓝 0) := by
        simpa using hs0.const_mul (2 : ℝ)
      have hsqrt0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
        simpa using Real.continuous_sqrt.tendsto 0
      exact hsqrt0.comp h2s
    refine ⟨t, w, ht_pos, ht0, hw, fun k ↦ ?_⟩
    have hsq : (1 / 2 : ℝ) * t k ^ 2 = s k := by
      dsimp [t]
      rw [Real.sq_sqrt (by linarith [hs_pos k])]
      ring
    rw [smul_zero, add_zero, hsq]
    exact hmem k

/-- Whenever `xBar ∈ Ω`, the origin belongs to `secondOrderTangentSet Ω xBar 0`. -/
theorem zero_mem_secondOrderTangentSet_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} {xBar : X} (hxBar : xBar ∈ Ω) :
    (0 : X) ∈ secondOrderTangentSet Ω xBar 0 := by
  rw [secondOrderTangentSet_zero]
  exact VariationalAnalysis.zero_mem_posTangentConeAt_of_mem hxBar

/-- Whenever `xBar ∈ Ω`, the second-order tangent set `secondOrderTangentSet Ω xBar 0` is
nonempty. -/
theorem nonempty_secondOrderTangentSet_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} {xBar : X} (hxBar : xBar ∈ Ω) :
    (secondOrderTangentSet Ω xBar 0).Nonempty :=
  ⟨0, zero_mem_secondOrderTangentSet_zero hxBar⟩

end TangentSets

/-! ### Clarke first- and second-order generalized directional derivatives -/

section ClarkeSecondOrder

/-- The Clarke directional derivative of a constant function vanishes everywhere. -/
private lemma clarkeDirDeriv_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : ℝ) (xBar u : X) :
    VariationalAnalysis.clarkeDirDeriv (fun _ : X ↦ c) xBar u = 0 := by
  simp [VariationalAnalysis.clarkeDirDeriv_def]

/-- The second-order upper generalized directional derivative `F°°(xBar, u) ∈ EReal` of
`F : X → ℝ` at `xBar : X` in direction `u : X`, defined as the upper limit as `t → 0⁺` of
`(F(xBar + t • u) - F(xBar) - t * F°(xBar, u)) / ((1 / 2) * t ^ 2)`. -/
noncomputable def clarkeSecondDirDeriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X → ℝ) (xBar u : X) : EReal :=
  Filter.limsup
    (fun t : ℝ ↦
      (((F (xBar + t • u) : EReal) - (F xBar : EReal) -
          (t : EReal) * VariationalAnalysis.clarkeDirDeriv F xBar u) /
        (((1 / 2 : ℝ) * t ^ 2 : ℝ) : EReal)))
    (𝓝[>] (0 : ℝ))

/-- Definitional equality for `clarkeSecondDirDeriv`. -/
theorem clarkeSecondDirDeriv_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X → ℝ) (xBar u : X) :
    clarkeSecondDirDeriv F xBar u =
      Filter.limsup
        (fun t : ℝ ↦
          (((F (xBar + t • u) : EReal) - (F xBar : EReal) -
              (t : EReal) * VariationalAnalysis.clarkeDirDeriv F xBar u) /
            (((1 / 2 : ℝ) * t ^ 2 : ℝ) : EReal)))
        (𝓝[>] (0 : ℝ)) := rfl

/-- At direction `u = 0`, `clarkeSecondDirDeriv F xBar 0 = 0`. -/
@[simp]
theorem clarkeSecondDirDeriv_zero_right {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X → ℝ) (xBar : X) :
    clarkeSecondDirDeriv F xBar 0 = 0 := by
  simp [clarkeSecondDirDeriv_def, EReal.zero_div]

/-- The second-order upper generalized directional derivative of the zero function vanishes. -/
@[simp]
theorem clarkeSecondDirDeriv_zero_left {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (xBar u : X) :
    clarkeSecondDirDeriv (0 : X → ℝ) xBar u = 0 := by
  simp [clarkeSecondDirDeriv_def, EReal.zero_div]

/-- The second-order upper generalized directional derivative of any constant function vanishes. -/
@[simp]
theorem clarkeSecondDirDeriv_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : ℝ) (xBar u : X) :
    clarkeSecondDirDeriv (fun _ : X ↦ c) xBar u = 0 := by
  simp [clarkeSecondDirDeriv_def, clarkeDirDeriv_const, EReal.zero_div]

/-- When `F` is locally Lipschitz at `xBar`, `F°(xBar, u)` is finite and
`clarkeSecondDirDeriv F xBar u` is the upper limit of the real-valued second-order difference
quotient along `𝓝[>] 0`. -/
theorem clarkeSecondDirDeriv_eq_of_isLocallyLipschitzAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {F : X → ℝ} {xBar : X}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F xBar) (u : X) :
    clarkeSecondDirDeriv F xBar u =
      Filter.limsup
        (fun t : ℝ ↦
          (((F (xBar + t • u) - F xBar -
              t * (VariationalAnalysis.clarkeDirDeriv F xBar u).toReal) /
            ((1 / 2 : ℝ) * t ^ 2) : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) := by
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.mp hF
  rw [clarkeSecondDirDeriv_def]
  congr 1
  ext t
  conv_lhs => rw [← hK.coe_toReal_clarkeDirDeriv u]
  rw [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_div]

/-- If `F` has strict Fréchet derivative `f'` at `xBar` and its classical second-order directional
difference quotient along `u` converges to `d : ℝ` as `t → 0⁺`, then
`clarkeSecondDirDeriv F xBar u = (d : EReal)`. -/
theorem clarkeSecondDirDeriv_eq_of_hasStrictFDerivAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {F : X → ℝ} {f' : X →L[ℝ] ℝ} {xBar u : X} {d : ℝ}
    (hF : HasStrictFDerivAt F f' xBar)
    (hd : Tendsto (fun t : ℝ ↦ (F (xBar + t • u) - F xBar - t * f' u) / ((1 / 2 : ℝ) * t ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 d)) :
    clarkeSecondDirDeriv F xBar u = (d : EReal) := by
  have hfun :
      (fun t : ℝ ↦
          (((F (xBar + t • u) : EReal) - (F xBar : EReal) -
              (t : EReal) * VariationalAnalysis.clarkeDirDeriv F xBar u) /
            (((1 / 2 : ℝ) * t ^ 2 : ℝ) : EReal))) =
        fun t : ℝ ↦
          (((F (xBar + t • u) - F xBar - t * f' u) / ((1 / 2 : ℝ) * t ^ 2) : ℝ) : EReal) := by
    ext t
    rw [hF.clarkeDirDeriv_eq u, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub,
      ← EReal.coe_div]
  rw [clarkeSecondDirDeriv_def, hfun]
  exact ((continuous_coe_real_ereal.tendsto d).comp hd).limsup_eq

/-- If `F` is `C^n` (`n ≠ 0`) at `xBar` and its second-order directional difference quotient along
`u` converges to `d : ℝ` as `t → 0⁺`, then `clarkeSecondDirDeriv F xBar u = (d : EReal)`. -/
theorem clarkeSecondDirDeriv_eq_of_contDiffAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : WithTop ℕ∞} {F : X → ℝ} {xBar u : X} {d : ℝ}
    (hF : ContDiffAt ℝ n F xBar) (hn : n ≠ 0)
    (hd : Tendsto
      (fun t : ℝ ↦ (F (xBar + t • u) - F xBar - t * fderiv ℝ F xBar u) / ((1 / 2 : ℝ) * t ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 d)) :
    clarkeSecondDirDeriv F xBar u = (d : EReal) :=
  clarkeSecondDirDeriv_eq_of_hasStrictFDerivAt (hF.hasStrictFDerivAt_fderiv hn) hd

/-- Global `C¹` specialization: if `ContDiff ℝ 1 F` and the second-order directional difference
quotient at `xBar` along `u` converges to `d : ℝ` as `t → 0⁺`, then
`clarkeSecondDirDeriv F xBar u = (d : EReal)`. -/
theorem clarkeSecondDirDeriv_eq_of_contDiff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {F : X → ℝ} {xBar u : X} {d : ℝ}
    (hF : ContDiff ℝ 1 F)
    (hd : Tendsto
      (fun t : ℝ ↦ (F (xBar + t • u) - F xBar - t * fderiv ℝ F xBar u) / ((1 / 2 : ℝ) * t ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 d)) :
    clarkeSecondDirDeriv F xBar u = (d : EReal) :=
  clarkeSecondDirDeriv_eq_of_contDiffAt hF.contDiffAt one_ne_zero hd

/-- Eventual strict-decrease criterion under negative Clarke directional derivative: if `F` is
locally Lipschitz at `xBar`, `F°(xBar, u) < 0`, `t_k > 0`, `t_k → 0`, and `u_k → u`, then
eventually `F (xBar + t_k • u_k) < F xBar`. -/
theorem eventually_lt_of_clarkeDirDeriv_lt_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {F : X → ℝ} {xBar u : X}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F xBar)
    (hlt : VariationalAnalysis.clarkeDirDeriv F xBar u < 0)
    {t : ℕ → ℝ} {uSeq : ℕ → X}
    (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 0))
    (hu_lim : Tendsto uSeq atTop (𝓝 u)) :
    ∀ᶠ k in atTop, F (xBar + t k • uSeq k) < F xBar := by
  obtain ⟨L, hL⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.mp hF
  obtain ⟨_, U, hU, hlip⟩ := VariationalAnalysis.isLocallyLipschitzWithAt_iff.mp hL
  let r : ℝ := (VariationalAnalysis.clarkeDirDeriv F xBar u).toReal
  have hr_coe : (r : EReal) = VariationalAnalysis.clarkeDirDeriv F xBar u :=
    hL.coe_toReal_clarkeDirDeriv u
  have hr_neg : r < 0 := EReal.coe_lt_coe_iff.mp (by simpa [hr_coe] using hlt)
  let ε : ℝ := -r / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hclarke_lt : VariationalAnalysis.clarkeDirDeriv F xBar u < ((r + ε : ℝ) : EReal) := by
    rw [← hr_coe, EReal.coe_lt_coe_iff]; linarith
  rw [VariationalAnalysis.clarkeDirDeriv_def] at hclarke_lt
  have hev_prod := Filter.eventually_lt_of_limsup_lt hclarke_lt
  have ht_nhdsGT : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall ht_pos⟩
  have hev_dir : ∀ᶠ k in atTop, (F (xBar + t k • u) - F xBar) / t k < r + ε := by
    refine (((tendsto_const_nhds (x := xBar)).prodMk ht_nhdsGT).eventually hev_prod).mono
      fun k hk ↦ ?_
    exact EReal.coe_lt_coe_iff.mp hk
  have hx_seq : Tendsto (fun k ↦ xBar + t k • uSeq k) atTop (𝓝 xBar) := by
    simpa using (tendsto_const_nhds (x := xBar)).add (ht_lim.smul hu_lim)
  have hx_ray : Tendsto (fun k ↦ xBar + t k • u) atTop (𝓝 xBar) := by
    simpa using (tendsto_const_nhds (x := xBar)).add (ht_lim.smul_const u)
  have hev_err : ∀ᶠ k in atTop, L * ‖uSeq k - u‖ < ε := by
    have hnorm0 : Tendsto (fun k ↦ L * ‖uSeq k - u‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu_lim).const_mul L
    exact hnorm0.eventually (Iio_mem_nhds hε_pos)
  filter_upwards [hx_seq.eventually hU, hx_ray.eventually hU, hev_dir, hev_err] with k
    hmem_seq hmem_ray hdir herr
  have htk : 0 < t k := ht_pos k
  have hdiff_lip : F (xBar + t k • uSeq k) - F (xBar + t k • u) ≤ t k * (L * ‖uSeq k - u‖) := by
    calc F (xBar + t k • uSeq k) - F (xBar + t k • u)
        ≤ |F (xBar + t k • uSeq k) - F (xBar + t k • u)| := le_abs_self _
      _ ≤ L * ‖(xBar + t k • uSeq k) - (xBar + t k • u)‖ := hlip _ hmem_seq _ hmem_ray
      _ = L * ‖t k • (uSeq k - u)‖ := by rw [add_sub_add_left_eq_sub, ← smul_sub]
      _ = t k * (L * ‖uSeq k - u‖) := by rw [norm_smul, Real.norm_of_nonneg htk.le]; ring
  have hdiff_dir : F (xBar + t k • u) - F xBar < t k * (r + ε) := by
    have h := (div_lt_iff₀ htk).mp hdir; linarith
  have hsum_zero : r + 2 * ε = 0 := by dsimp [ε]; ring
  nlinarith [mul_lt_mul_of_pos_left herr htk]

/-- Sequential nonnegativity criterion for the Clarke generalized directional derivative: if `F` is
locally Lipschitz at `xBar`, `t_k > 0`, `t_k → 0`, `u_k → u`, and
`F xBar ≤ F (xBar + t_k • u_k)` for all `k : ℕ`, then `0 ≤ F°(xBar, u)`. -/
theorem clarkeDirDeriv_nonneg_of_seq_ge {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} {xBar u : X}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F xBar)
    {t : ℕ → ℝ} {uSeq : ℕ → X}
    (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 0))
    (hu_lim : Tendsto uSeq atTop (𝓝 u))
    (hge : ∀ k, F xBar ≤ F (xBar + t k • uSeq k)) :
    (0 : EReal) ≤ VariationalAnalysis.clarkeDirDeriv F xBar u := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := (eventually_lt_of_clarkeDirDeriv_lt_zero hF hlt ht_pos ht_lim hu_lim).exists
  exact not_lt_of_ge (hge k) hk

/-- Quantitative second-order quotient upper bound: if `F` is locally Lipschitz at `xBar`,
`F°(xBar, u) = 0`, and `F°(xBar, v) + F°°(xBar, u) < c` (`c : ℝ`), then for any sequences
`t_k > 0` with `t_k → 0` and `v_k → v`, eventually
`(F (xBar + t_k • u + ((1 / 2) * t_k ^ 2) • v_k) - F xBar) / ((1 / 2) * t_k ^ 2) < c`. -/
theorem eventually_secondOrder_quotient_lt_of_clarkeDirDeriv_eq_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X → ℝ} {xBar u v : X} {c : ℝ}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F xBar)
    (hu0 : VariationalAnalysis.clarkeDirDeriv F xBar u = 0)
    (hlt :
      VariationalAnalysis.clarkeDirDeriv F xBar v + clarkeSecondDirDeriv F xBar u < (c : EReal))
    {t : ℕ → ℝ} {vSeq : ℕ → X}
    (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 0))
    (hv_lim : Tendsto vSeq atTop (𝓝 v)) :
    ∀ᶠ k in atTop,
      (F (xBar + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • vSeq k) - F xBar) /
        ((1 / 2 : ℝ) * t k ^ 2) < c := by
  obtain ⟨L, hL⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.mp hF
  obtain ⟨_, U, hU, hlip⟩ := VariationalAnalysis.isLocallyLipschitzWithAt_iff.mp hL
  let r : ℝ := (VariationalAnalysis.clarkeDirDeriv F xBar v).toReal
  have hr_coe : (r : EReal) = VariationalAnalysis.clarkeDirDeriv F xBar v :=
    hL.coe_toReal_clarkeDirDeriv v
  rw [← hr_coe] at hlt
  have hexb : ∃ b : ℝ, clarkeSecondDirDeriv F xBar u < (b : EReal) ∧ b < c - r := by
    generalize clarkeSecondDirDeriv F xBar u = z at hlt ⊢
    induction z with
    | bot => exact ⟨c - r - 1, EReal.bot_lt_coe _, by linarith⟩
    | top =>
      rw [EReal.coe_add_top] at hlt
      exact False.elim (not_top_lt hlt)
    | coe d =>
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt
      exact ⟨(d + (c - r)) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
  obtain ⟨b, hb_gt, hb_lt⟩ := hexb
  let ε : ℝ := (c - r - b) / 3
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let s : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * t k ^ 2
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by dsimp [s]; have := ht_pos k; positivity
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ t k ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) := ht_lim.pow 2
    simpa [s] using hsq.const_mul (1 / 2 : ℝ)
  let zSeq : ℕ → X := fun k ↦ xBar + t k • u
  let ySeq : ℕ → X := fun k ↦ zSeq k + s k • v
  let xSeq : ℕ → X := fun k ↦ zSeq k + s k • vSeq k
  have hz_lim : Tendsto zSeq atTop (𝓝 xBar) := by
    simpa [zSeq] using (tendsto_const_nhds (x := xBar)).add (ht_lim.smul_const u)
  have hy_lim : Tendsto ySeq atTop (𝓝 xBar) := by
    simpa [ySeq] using hz_lim.add (hs_lim.smul_const v)
  have hx_lim : Tendsto xSeq atTop (𝓝 xBar) := by
    simpa [xSeq] using hz_lim.add (hs_lim.smul hv_lim)
  have hev_err : ∀ᶠ k in atTop, L * ‖vSeq k - v‖ < ε := by
    have hnorm0 : Tendsto (fun k ↦ L * ‖vSeq k - v‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hv_lim).const_mul L
    exact hnorm0.eventually (Iio_mem_nhds hε_pos)
  have hev_v : ∀ᶠ k in atTop, (F (ySeq k) - F (zSeq k)) / s k < r + ε := by
    have hv_lt : VariationalAnalysis.clarkeDirDeriv F xBar v < ((r + ε : ℝ) : EReal) := by
      rw [← hr_coe, EReal.coe_lt_coe_iff]; linarith
    rw [VariationalAnalysis.clarkeDirDeriv_def] at hv_lt
    have hs_nhdsGT : Tendsto s atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hs_lim, Eventually.of_forall hs_pos⟩
    refine ((hz_lim.prodMk hs_nhdsGT).eventually
      (Filter.eventually_lt_of_limsup_lt hv_lt)).mono fun k hk ↦ ?_
    exact EReal.coe_lt_coe_iff.mp hk
  have hev_u : ∀ᶠ k in atTop, (F (zSeq k) - F xBar) / s k < b := by
    rw [clarkeSecondDirDeriv_eq_of_isLocallyLipschitzAt hF u, hu0, EReal.toReal_zero] at hb_gt
    have ht_nhdsGT : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall ht_pos⟩
    refine (ht_nhdsGT.eventually (Filter.eventually_lt_of_limsup_lt hb_gt)).mono fun k hk ↦ ?_
    have hk' := EReal.coe_lt_coe_iff.mp hk
    simpa [zSeq, s] using hk'
  filter_upwards [hx_lim.eventually hU, hy_lim.eventually hU, hev_err, hev_v, hev_u] with k
    hxU hyU herr hv_step hu_step
  have hsk : 0 < s k := hs_pos k
  have hxy : (F (xSeq k) - F (ySeq k)) / s k ≤ L * ‖vSeq k - v‖ := by
    rw [div_le_iff₀ hsk]
    calc F (xSeq k) - F (ySeq k)
        ≤ |F (xSeq k) - F (ySeq k)| := le_abs_self _
      _ ≤ L * ‖xSeq k - ySeq k‖ := hlip _ hxU _ hyU
      _ = L * ‖s k • (vSeq k - v)‖ := by
          dsimp [xSeq, ySeq]; rw [add_sub_add_left_eq_sub, ← smul_sub]
      _ = L * ‖vSeq k - v‖ * s k := by rw [norm_smul, Real.norm_of_nonneg hsk.le]; ring
  have hdecomp :
      (F (xSeq k) - F xBar) / s k =
        (F (xSeq k) - F (ySeq k)) / s k + (F (ySeq k) - F (zSeq k)) / s k +
          (F (zSeq k) - F xBar) / s k := by ring
  change (F (xSeq k) - F xBar) / s k < c
  have hsum : ε + (r + ε) + b < c := by dsimp [ε]; linarith
  linarith

/-- Eventual second-order strict-decrease specialization (`c = 0`): if `F` is locally Lipschitz at
`xBar`, `F°(xBar, u) = 0`, and `F°(xBar, v) + F°°(xBar, u) < 0`, then for any `t_k > 0` with
`t_k → 0` and `v_k → v`, eventually
`F (xBar + t_k • u + ((1 / 2) * t_k ^ 2) • v_k) < F xBar`. -/
theorem eventually_secondOrder_lt_of_clarkeDirDeriv_eq_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {F : X → ℝ} {xBar u v : X}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F xBar)
    (hu0 : VariationalAnalysis.clarkeDirDeriv F xBar u = 0)
    (hlt : VariationalAnalysis.clarkeDirDeriv F xBar v + clarkeSecondDirDeriv F xBar u < 0)
    {t : ℕ → ℝ} {vSeq : ℕ → X}
    (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 0))
    (hv_lim : Tendsto vSeq atTop (𝓝 v)) :
    ∀ᶠ k in atTop, F (xBar + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • vSeq k) < F xBar := by
  have hlt' :
      VariationalAnalysis.clarkeDirDeriv F xBar v +
        clarkeSecondDirDeriv F xBar u < ((0 : ℝ) : EReal) :=
    hlt
  refine (eventually_secondOrder_quotient_lt_of_clarkeDirDeriv_eq_zero hF hu0 hlt'
    ht_pos ht_lim hv_lim).mono fun k hk ↦ ?_
  have hs_pos : 0 < (1 / 2 : ℝ) * t k ^ 2 := by have := ht_pos k; positivity
  have hsub := (div_lt_iff₀ hs_pos).mp hk
  linarith

/-- Second-order sequential nonnegativity criterion: if `F` is locally Lipschitz at `xBar`,
`t_k > 0`, `t_k → 0`, `v_k → v`, `F xBar ≤ F (xBar + t_k • u + ((1 / 2) * t_k ^ 2) • v_k)` for all
`k : ℕ`, and `F°(xBar, u) = 0`, then `0 ≤ F°(xBar, v) + F°°(xBar, u)`. -/
theorem clarkeDirDeriv_add_clarkeSecondDirDeriv_nonneg_of_seq_ge {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X → ℝ} {xBar u v : X}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F xBar)
    {t : ℕ → ℝ} {vSeq : ℕ → X}
    (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 0))
    (hv_lim : Tendsto vSeq atTop (𝓝 v))
    (hge : ∀ k, F xBar ≤ F (xBar + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • vSeq k))
    (hu0 : VariationalAnalysis.clarkeDirDeriv F xBar u = 0) :
    (0 : EReal) ≤ VariationalAnalysis.clarkeDirDeriv F xBar v + clarkeSecondDirDeriv F xBar u := by
  by_contra! hlt
  obtain ⟨k, hk⟩ :=
    (eventually_secondOrder_lt_of_clarkeDirDeriv_eq_zero hF hu0 hlt ht_pos ht_lim hv_lim).exists
  exact not_lt_of_ge (hge k) hk

end ClarkeSecondOrder

end Papers.arxiv_1710_03989
