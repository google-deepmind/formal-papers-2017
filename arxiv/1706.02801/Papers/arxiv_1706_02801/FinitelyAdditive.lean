module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pachl, Pedro Sánchez Terraf,
   "Semipullbacks of labelled Markov processes", arXiv:1706.02801v4,
   https://arxiv.org/abs/1706.02801v4, DOI: https://doi.org/10.23638/LMCS-17(2:3)2021. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.MeasureTheory.Measure.AddContent.Basic
public import TauCeti.MeasureTheory.SetAlgebra

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Finitely Additive Measures, Simple Functions, and Measurable Hahn–Banach Extension

This module develops the functional-analytic and finitely additive measure-theoretic preliminaries
on bounded real-valued functions `ℓ_∞(S)` of Jan Pachl and Pedro Sánchez Terraf,
*"Semipullbacks of labelled Markov processes"* (`arXiv:1706.02801v4`), used in the construction of
semipullbacks of labelled Markov processes, formalized under standard Lean axioms.

Given a set `S` and an algebra of subsets `𝔄` of `S`, we formalize:
* the positive cone `V⁺` of pointwise nonnegative elements in a linear subspace `V ⊆ ℓ_∞(S)`,
  together with bounded indicator functions `χ_A ∈ ℓ_∞(S)`;
* the linear subspace `L(𝔄) ⊆ ℓ_∞(S)` of simple `𝔄`-measurable functions, its equivalence with
  finite real linear combinations of indicator functions of sets in `𝔄`, and its countable
  algebraic dimension whenever `𝔄` is countable;
* the finitely additive integral `ν̄ : L(𝔄) →ₗ[ℝ] ℝ` associated with a real-valued finitely
  additive content `ν` on `𝔄`, its formula on arbitrary finite linear combinations of indicators,
  positivity, subalgebra restriction compatibility, and measurability in a parameter `x ∈ X`;
* the Strassen–Fremlin common extension theorem for two finitely additive probability contents
  `ν₁` on `𝔄₁` and `ν₂` on `𝔄₂` satisfying `ν₁(A₁) + ν₂(A₂) ≤ 1` on disjoint pairs;
* the measurable positive Hahn–Banach extension theorem for measurably indexed families of positive
  normalized linear functionals on subspaces of countable algebraic dimension in `ℓ_∞(S)`.

## Main declarations

* `Papers.arxiv_1706_02801.nonnegCone`: the positive cone `V⁺ = {f ∈ V | f ≥ 0}` of a subspace
  `V` of `ℓ_∞(S)`.
* `Papers.arxiv_1706_02801.indicatorLp`: the bounded indicator function `χ_A ∈ ℓ_∞(S)`.
* `Papers.arxiv_1706_02801.simpleSubmodule`: the subspace `L(𝔄) ≤ ℓ_∞(S)` of simple
  `𝔄`-measurable functions.
* `Papers.arxiv_1706_02801.mem_simpleSubmodule_iff_exists_finset`: characterization of `L(𝔄)` as
  finite real linear combinations `∑ i ∈ F, r_i • χ_{A_i}` with `A_i ∈ 𝔄`.
* `Papers.arxiv_1706_02801.rank_simpleSubmodule_le_aleph0`: countable dimension bound
  `Module.rank ℝ (L(𝔄)) ≤ ℵ₀` for countable set algebras `𝔄`.
* `Papers.arxiv_1706_02801.finitelyAdditiveIntegral`: the finitely additive integral linear
  functional `ν̄ : L(𝔄) →ₗ[ℝ] ℝ` of a real-valued content `ν`.
* `Papers.arxiv_1706_02801.exists_addContent_extension_of_disjoint_add_le_one`: common finitely
  additive probability extension on an ambient algebra `𝔄` from two subalgebras `𝔄₁, 𝔄₂`.
* `Papers.arxiv_1706_02801.exists_ennrealAddContent_extension_of_disjoint_add_le_one`: the
  corresponding `ℝ≥0∞`-valued finitely additive probability extension theorem.
* `Papers.arxiv_1706_02801.exists_measurable_positive_linearMap_extension`: measurable positive
  Hahn–Banach extension from `W` to a countably-dimensional subspace `V ⊆ ℓ_∞(S)`.

## Source correspondence

Source file: `Semipullback_LMCS.tex`

* Section 3 (`\label{sec:preliminaries}`), lines 450–476: `nonnegCone`, `indicatorLp`,
  `simpleSubmodule`, `finitelyAdditiveIntegral`, `finitelyAdditiveIntegral_sum_smul_indicatorLp`,
  and `measurable_finitelyAdditiveIntegral`.
* Section 3, Lemma 3.3 (`\label{lem:extend}`, lines 544–554, citing Fremlin 457C):
  `exists_addContent_extension_of_disjoint_add_le_one` and
  `exists_ennrealAddContent_extension_of_disjoint_add_le_one`.
* Section 3, Lemma 3.4 (`\label{lem:measurable}`, lines 559–621):
  `exists_measurable_positive_linearMap_extension`.
-/

@[expose] public section

open scoped ENNReal Cardinal

namespace Papers.arxiv_1706_02801

/-! ### Positive cones in `ℓ_∞(S)` and bounded indicator functions -/

/-- The positive cone `V⁺ = {f ∈ V | ∀ s, 0 ≤ f(s)}` of pointwise nonnegative functions in a
linear subspace `V` of `ℓ_∞(S)`. -/
def nonnegCone (S : Type*) (V : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)) : Set V :=
  {f : V | ∀ s : S, 0 ≤ (f.1 : S → ℝ) s}

/-- Unfolding identity for `nonnegCone`. -/
theorem nonnegCone_def (S : Type*) (V : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)) :
    nonnegCone S V = {f : V | ∀ s : S, 0 ≤ (f.1 : S → ℝ) s} := rfl

/-- Membership in `nonnegCone S V` is pointwise nonnegativity on `S`. -/
@[simp, grind =]
theorem mem_nonnegCone_iff {S : Type*} {V : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} {f : V} :
    f ∈ nonnegCone S V ↔ ∀ s : S, 0 ≤ (f.1 : S → ℝ) s := Iff.rfl

/-- Zero belongs to `nonnegCone S V`. -/
theorem zero_mem_nonnegCone {S : Type*} (V : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)) :
    (0 : V) ∈ nonnegCone S V := fun _ ↦ le_rfl

/-- `nonnegCone S V` is closed under addition. -/
theorem add_mem_nonnegCone {S : Type*} {V : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} {f g : V}
    (hf : f ∈ nonnegCone S V) (hg : g ∈ nonnegCone S V) :
    f + g ∈ nonnegCone S V := fun s ↦ add_nonneg (hf s) (hg s)

/-- `nonnegCone S V` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_nonnegCone {S : Type*} {V : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} {c : ℝ}
    (hc : 0 ≤ c) {f : V} (hf : f ∈ nonnegCone S V) :
    c • f ∈ nonnegCone S V := fun s ↦ mul_nonneg hc (hf s)

/-- The bounded real-valued indicator function `χ_A` of a subset `A ⊆ S` as an element of
`ℓ_∞(S)`. -/
noncomputable def indicatorLp {S : Type*} (A : Set S) : lp (fun _ : S ↦ ℝ) ∞ :=
  ⟨A.indicator 1, by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    by_cases hs : s ∈ A <;> simp [hs]⟩

/-- Coercion of `indicatorLp A` to `S → ℝ` is `A.indicator 1`. -/
theorem indicatorLp_def {S : Type*} (A : Set S) :
    (indicatorLp A : S → ℝ) = A.indicator 1 := rfl

/-- Pointwise evaluation of `indicatorLp A` at `s : S`. -/
@[simp, grind =]
theorem indicatorLp_apply {S : Type*} (A : Set S) (s : S) :
    (indicatorLp A : S → ℝ) s = A.indicator 1 s := rfl

/-- Pointwise nonnegativity of `indicatorLp A`. -/
theorem indicatorLp_nonneg {S : Type*} (A : Set S) (s : S) :
    0 ≤ (indicatorLp A : S → ℝ) s := by
  by_cases hs : s ∈ A <;> simp [hs]

/-- Pointwise upper bound `indicatorLp A s ≤ 1`. -/
theorem indicatorLp_le_one {S : Type*} (A : Set S) (s : S) :
    (indicatorLp A : S → ℝ) s ≤ 1 := by
  by_cases hs : s ∈ A <;> simp [hs]

/-- The indicator of the empty set in `ℓ_∞(S)` is `0`. -/
@[simp]
theorem indicatorLp_empty {S : Type*} : indicatorLp (∅ : Set S) = 0 := by
  ext s; simp

/-- The indicator of `Set.univ` in `ℓ_∞(S)` is the constant function `1`. -/
@[simp]
theorem indicatorLp_univ {S : Type*} : indicatorLp (Set.univ : Set S) = 1 := by
  ext s; simp

/-- Finite additivity of `indicatorLp` on two disjoint subsets of `S`. -/
theorem indicatorLp_union_disjoint {S : Type*} {A B : Set S} (hAB : Disjoint A B) :
    indicatorLp (A ∪ B) = indicatorLp A + indicatorLp B := by
  ext s; simp [Set.indicator_union_of_disjoint hAB]

/-- Indicator of a complement in `ℓ_∞(S)`: `χ_{Aᶜ} = 1 - χ_A`. -/
theorem indicatorLp_compl {S : Type*} (A : Set S) :
    indicatorLp Aᶜ = 1 - indicatorLp A := by
  ext s
  change (indicatorLp Aᶜ : S → ℝ) s = 1 - (indicatorLp A : S → ℝ) s
  by_cases hs : s ∈ A <;> simp [hs]

/-- Indicator of a pairwise disjoint finite union in `ℓ_∞(S)`. -/
theorem indicatorLp_biUnion_disjoint {S ι : Type*} {F : Finset ι} {A : ι → Set S}
    (hdis : (F : Set ι).PairwiseDisjoint A) :
    indicatorLp (⋃ i ∈ F, A i) = ∑ i ∈ F, indicatorLp (A i) := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | insert i F hiF ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hiF] at hdis
    rw [Finset.set_biUnion_insert, Finset.sum_insert hiF, ← ih hdis.1]
    exact indicatorLp_union_disjoint (Set.disjoint_iUnion₂_right.2 fun j hj ↦ hdis.2 j hj)

/-! ### The space `L(𝔄)` of simple `𝔄`-measurable functions -/

/-- Zero belongs to the carrier of `simpleSubmodule`. -/
private theorem zero_mem_simpleSubmodule_aux {S : Type*} {𝔄 : Set (Set S)}
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) :
    (Set.range ((0 : lp (fun _ : S ↦ ℝ) ∞) : S → ℝ)).Finite ∧
      ∀ r : ℝ, ((0 : lp (fun _ : S ↦ ℝ) ∞) : S → ℝ) ⁻¹' {r} ∈ 𝔄 := by
  refine ⟨(Set.finite_singleton (0 : ℝ)).subset fun _ ⟨s, hs⟩ ↦ by simp [← hs], fun r ↦ ?_⟩
  by_cases hr : r = 0
  · subst hr
    convert h𝔄.univ_mem
    exact Set.eq_univ_of_forall fun _ ↦ rfl
  · convert h𝔄.empty_mem
    exact Set.eq_empty_of_forall_notMem fun _ hs ↦ hr hs.symm

/-- The linear subspace `L(𝔄) ⊆ ℓ_∞(S)` of simple `𝔄`-measurable functions associated with an
algebra of sets `𝔄` on `S`, defined via finite range and `𝔄`-measurability of all level sets. -/
def simpleSubmodule {S : Type*} (𝔄 : Set (Set S)) (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) :
    Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞) where
  carrier := {f : lp (fun _ : S ↦ ℝ) ∞ |
    (Set.range (f : S → ℝ)).Finite ∧ ∀ r : ℝ, (f : S → ℝ) ⁻¹' {r} ∈ 𝔄}
  zero_mem' := by exact zero_mem_simpleSubmodule_aux h𝔄
  add_mem' := by
    intro f g hf hg
    refine ⟨(hf.1.image2 (· + ·) hg.1).subset ?_, fun r ↦ ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨(f : S → ℝ) s, ⟨s, rfl⟩, (g : S → ℝ) s, ⟨s, rfl⟩, rfl⟩
    · have hpre : ((f + g : lp (fun _ : S ↦ ℝ) ∞) : S → ℝ) ⁻¹' {r} =
          ⋃ a ∈ hf.1.toFinset, ((f : S → ℝ) ⁻¹' {a} ∩ (g : S → ℝ) ⁻¹' {r - a}) := by
        ext s
        simp only [lp.coeFn_add, Pi.add_apply, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_range, Set.mem_inter_iff]
        exact ⟨fun hfg ↦ ⟨(f : S → ℝ) s, ⟨s, rfl⟩, rfl, by linarith⟩,
          fun ⟨a, _, hfs, hgs⟩ ↦ by linarith⟩
      rw [hpre]
      exact h𝔄.biUnion_mem hf.1.toFinset fun a _ ↦ h𝔄.inter_mem (hf.2 a) (hg.2 (r - a))
  smul_mem' := by
    intro c f hf
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul]
      exact zero_mem_simpleSubmodule_aux h𝔄
    · refine ⟨(hf.1.image (c * ·)).subset fun _ ⟨s, hs⟩ ↦ ⟨(f : S → ℝ) s, ⟨s, rfl⟩, hs⟩,
        fun r ↦ ?_⟩
      have h : ((c • f : lp (fun _ : S ↦ ℝ) ∞) : S → ℝ) ⁻¹' {r} =
          (f : S → ℝ) ⁻¹' {c⁻¹ * r} := by
        ext s
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Set.mem_preimage,
          Set.mem_singleton_iff]
        exact ⟨fun hcs ↦ by rw [← hcs, inv_mul_cancel_left₀ hc],
          fun hfs ↦ by rw [hfs, mul_inv_cancel_left₀ hc]⟩
      rw [h]
      exact hf.2 (c⁻¹ * r)

/-- Carrier unfolding identity for `simpleSubmodule`. -/
theorem simpleSubmodule_def {S : Type*} (𝔄 : Set (Set S)) (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) :
    (simpleSubmodule 𝔄 h𝔄 : Set (lp (fun _ : S ↦ ℝ) ∞)) =
      {f : lp (fun _ : S ↦ ℝ) ∞ |
        (Set.range (f : S → ℝ)).Finite ∧ ∀ r : ℝ, (f : S → ℝ) ⁻¹' {r} ∈ 𝔄} := rfl

/-- Membership in `simpleSubmodule 𝔄 h𝔄` holds if and only if `f` has finite range and all its
level sets belong to `𝔄`. -/
@[simp, grind =]
theorem mem_simpleSubmodule_iff {S : Type*} {𝔄 : Set (Set S)}
    {h𝔄 : MeasureTheory.IsSetAlgebra 𝔄} {f : lp (fun _ : S ↦ ℝ) ∞} :
    f ∈ simpleSubmodule 𝔄 h𝔄 ↔
      (Set.range (f : S → ℝ)).Finite ∧ ∀ r : ℝ, (f : S → ℝ) ⁻¹' {r} ∈ 𝔄 := Iff.rfl

/-- The indicator function `indicatorLp A` belongs to `simpleSubmodule 𝔄 h𝔄` whenever `A ∈ 𝔄`. -/
theorem indicatorLp_mem_simpleSubmodule {S : Type*} {𝔄 : Set (Set S)}
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) {A : Set S} (hA : A ∈ 𝔄) :
    indicatorLp A ∈ simpleSubmodule 𝔄 h𝔄 := by
  refine ⟨(({0, 1} : Set ℝ).toFinite).subset ?_, fun r ↦ ?_⟩
  · rintro _ ⟨s, rfl⟩; by_cases hs : s ∈ A <;> simp [hs]
  · by_cases hr1 : r = 1
    · subst hr1
      have h : (indicatorLp A : S → ℝ) ⁻¹' {(1 : ℝ)} = A := by
        ext s; by_cases hs : s ∈ A <;> simp [hs]
      rwa [h]
    · by_cases hr0 : r = 0
      · subst hr0
        have h : (indicatorLp A : S → ℝ) ⁻¹' {(0 : ℝ)} = Aᶜ := by
          ext s; by_cases hs : s ∈ A <;> simp [hs]
        rw [h]
        exact h𝔄.compl_mem hA
      · have h : (indicatorLp A : S → ℝ) ⁻¹' {r} = ∅ := by
          ext s; by_cases hs : s ∈ A <;> simp [hs, Ne.symm hr1, Ne.symm hr0]
        rw [h]
        exact h𝔄.empty_mem

/-- The constant function `1` belongs to `simpleSubmodule 𝔄 h𝔄`. -/
theorem one_mem_simpleSubmodule {S : Type*} {𝔄 : Set (Set S)}
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) :
    (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ simpleSubmodule 𝔄 h𝔄 := by
  rw [← indicatorLp_univ]
  exact indicatorLp_mem_simpleSubmodule h𝔄 h𝔄.univ_mem

/-- Every function in `simpleSubmodule 𝔄 h𝔄` is the canonical finite sum over its range of its
level-set indicators. -/
theorem eq_sum_levelSet_simpleSubmodule {S : Type*} {𝔄 : Set (Set S)}
    {h𝔄 : MeasureTheory.IsSetAlgebra 𝔄} {f : lp (fun _ : S ↦ ℝ) ∞}
    (hf : f ∈ simpleSubmodule 𝔄 h𝔄) :
    f = ∑ r ∈ hf.1.toFinset, r • indicatorLp ((f : S → ℝ) ⁻¹' {r}) := by
  ext s
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single ((f : S → ℝ) s)]
  · simp
  · intro r _ hr; simp [hr.symm]
  · exact fun hnot ↦ absurd (hf.1.mem_toFinset.2 ⟨s, rfl⟩) hnot

/-- Equivalence between the level-set definition of `simpleSubmodule 𝔄 h𝔄` and finite real linear
combinations `∑ i ∈ F, r_i • χ_{A_i}` of indicator functions of sets `A_i ∈ 𝔄`. -/
theorem mem_simpleSubmodule_iff_exists_finset {S : Type*} {𝔄 : Set (Set S)}
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) {f : lp (fun _ : S ↦ ℝ) ∞} :
    f ∈ simpleSubmodule 𝔄 h𝔄 ↔
      ∃ (ι : Type) (F : Finset ι) (r : ι → ℝ) (A : ι → Set S),
        (∀ i ∈ F, A i ∈ 𝔄) ∧ f = ∑ i ∈ F, r i • indicatorLp (A i) := by
  refine ⟨fun hf ↦ ⟨ℝ, hf.1.toFinset, id, fun r ↦ (f : S → ℝ) ⁻¹' {r}, fun r _ ↦ hf.2 r,
    eq_sum_levelSet_simpleSubmodule hf⟩, ?_⟩
  rintro ⟨ι, F, r, A, hA, rfl⟩
  exact Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ (indicatorLp_mem_simpleSubmodule h𝔄 (hA i hi))

/-- `simpleSubmodule 𝔄 h𝔄` coincides with the `ℝ`-linear span of `{χ_A | A ∈ 𝔄}`. -/
theorem simpleSubmodule_eq_span {S : Type*} (𝔄 : Set (Set S))
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) :
    simpleSubmodule 𝔄 h𝔄 = Submodule.span ℝ (indicatorLp '' 𝔄) := by
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.2 ?_)
  · rw [eq_sum_levelSet_simpleSubmodule hf]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(f : S → ℝ) ⁻¹' {r}, hf.2 r, rfl⟩)
  · rintro _ ⟨A, hA, rfl⟩
    exact indicatorLp_mem_simpleSubmodule h𝔄 hA

/-- Monotonicity of `simpleSubmodule` with respect to inclusion of set algebras. -/
theorem simpleSubmodule_mono {S : Type*} {𝔄₁ 𝔄₂ : Set (Set S)}
    (h𝔄₁ : MeasureTheory.IsSetAlgebra 𝔄₁) (h𝔄₂ : MeasureTheory.IsSetAlgebra 𝔄₂)
    (hsub : 𝔄₁ ⊆ 𝔄₂) :
    simpleSubmodule 𝔄₁ h𝔄₁ ≤ simpleSubmodule 𝔄₂ h𝔄₂ :=
  fun _ hf ↦ ⟨hf.1, fun r ↦ hsub (hf.2 r)⟩

/-- Superlevel sets `{s | c ≤ f s}` of any simple `𝔄`-measurable function belong to `𝔄`. -/
theorem setOf_le_mem_of_mem_simpleSubmodule {S : Type*} {𝔄 : Set (Set S)}
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) {f : lp (fun _ : S ↦ ℝ) ∞}
    (hf : f ∈ simpleSubmodule 𝔄 h𝔄) (c : ℝ) :
    {s : S | c ≤ (f : S → ℝ) s} ∈ 𝔄 := by
  classical
  have hset : {s : S | c ≤ (f : S → ℝ) s} =
      ⋃ r ∈ hf.1.toFinset.filter (c ≤ ·), (f : S → ℝ) ⁻¹' {r} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Set.Finite.mem_toFinset,
      Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hs ↦ ⟨(f : S → ℝ) s, ⟨⟨s, rfl⟩, hs⟩, rfl⟩, by rintro ⟨r, ⟨-, hcr⟩, rfl⟩; exact hcr⟩
  rw [hset]
  exact h𝔄.biUnion_mem _ fun r _ ↦ hf.2 r

/-- Whenever a set algebra `𝔄` is countable, the space `L(𝔄)` of simple `𝔄`-measurable functions
has countable algebraic dimension (`Module.rank ℝ (simpleSubmodule 𝔄 h𝔄) ≤ ℵ₀`). -/
theorem rank_simpleSubmodule_le_aleph0 {S : Type*} {𝔄 : Set (Set S)}
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) (hcount : 𝔄.Countable) :
    Module.rank ℝ (simpleSubmodule 𝔄 h𝔄) ≤ Cardinal.aleph0 := by
  refine (LinearEquiv.ofEq _ _ (simpleSubmodule_eq_span 𝔄 h𝔄)).rank_eq.trans_le ?_
  exact (rank_span_le (R := ℝ) (indicatorLp '' 𝔄)).trans
    (Cardinal.le_aleph0_iff_set_countable.2 (hcount.image indicatorLp))

/-! ### The finitely additive integral `ν̄` on `L(𝔄)` -/

/-- Partition evaluation identity for the canonical level-set sum: if `E` is a finite pairwise
disjoint `𝔄`-partition of `S` on each piece `E i` of which `f ∈ L(𝔄)` takes the constant value
`c i`, then the canonical level-set sum equals `∑ i ∈ F, c i * ν (E i)`. -/
private theorem levelSet_sum_eq_sum_partition {S ι : Type*} {𝔄 : Set (Set S)}
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) (ν : MeasureTheory.AddContent ℝ 𝔄)
    (f : simpleSubmodule 𝔄 h𝔄) (F : Finset ι) (c : ι → ℝ) (E : ι → Set S)
    (hE_mem : ∀ i ∈ F, E i ∈ 𝔄) (hE_disj : (F : Set ι).PairwiseDisjoint E)
    (hE_univ : ⋃ i ∈ F, E i = Set.univ)
    (hE_const : ∀ i ∈ F, ∀ s ∈ E i, (f.1 : S → ℝ) s = c i) :
    ∑ r ∈ f.2.1.toFinset, r * ν ((f.1 : S → ℝ) ⁻¹' {r}) = ∑ i ∈ F, c i * ν (E i) := by
  classical
  let R : Finset ℝ := f.2.1.toFinset ∪ F.image c
  have hsub : ∑ r ∈ f.2.1.toFinset, r * ν ((f.1 : S → ℝ) ⁻¹' {r}) =
      ∑ r ∈ R, r * ν ((f.1 : S → ℝ) ⁻¹' {r}) := by
    refine Finset.sum_subset Finset.subset_union_left fun r _ hr ↦ ?_
    have hempty : (f.1 : S → ℝ) ⁻¹' {r} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hfs ↦ hr (f.2.1.mem_toFinset.2 ⟨s, hfs⟩)
    simp [hempty]
  have hlevel (r : ℝ) :
      (f.1 : S → ℝ) ⁻¹' {r} = ⋃ i ∈ F.filter (fun i ↦ c i = r), E i := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter]
    refine ⟨fun hfs ↦ ?_, fun ⟨i, ⟨hiF, hci⟩, hsi⟩ ↦ (hE_const i hiF s hsi).trans hci⟩
    have hs : s ∈ ⋃ i ∈ F, E i := hE_univ.symm ▸ Set.mem_univ s
    rcases Set.mem_iUnion₂.1 hs with ⟨i, hiF, hsi⟩
    exact ⟨i, ⟨hiF, (hE_const i hiF s hsi).symm.trans hfs⟩, hsi⟩
  have hterm (r : ℝ) :
      r * ν ((f.1 : S → ℝ) ⁻¹' {r}) =
        ∑ i ∈ F.filter (fun i ↦ c i = r), c i * ν (E i) := by
    rw [hlevel r, MeasureTheory.addContent_biUnion_eq h𝔄.isSetRing
      (fun i hi ↦ hE_mem i (Finset.mem_of_mem_filter i hi))
      (hE_disj.subset (Finset.coe_subset.2 (Finset.filter_subset _ F))), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
  rw [hsub]
  simp_rw [hterm]
  exact Finset.sum_fiberwise_of_maps_to (f := fun i ↦ c i * ν (E i))
    fun i hi ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem c hi)

/-- The finitely additive integral `ν̄ : L(𝔄) →ₗ[ℝ] ℝ` associated with an algebra of sets `𝔄` and
a real-valued finitely additive content `ν` on `𝔄`. -/
noncomputable def finitelyAdditiveIntegral {S : Type*} {𝔄 : Set (Set S)}
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) (ν : MeasureTheory.AddContent ℝ 𝔄) :
    simpleSubmodule 𝔄 h𝔄 →ₗ[ℝ] ℝ where
  toFun f := ∑ r ∈ f.2.1.toFinset, r * ν ((f.1 : S → ℝ) ⁻¹' {r})
  map_add' := by
    intro f g
    classical
    let F : Finset (ℝ × ℝ) := f.2.1.toFinset ×ˢ g.2.1.toFinset
    let E : ℝ × ℝ → Set S := fun p ↦ (f.1 : S → ℝ) ⁻¹' {p.1} ∩ (g.1 : S → ℝ) ⁻¹' {p.2}
    have hE_mem : ∀ p ∈ F, E p ∈ 𝔄 := fun p _ ↦ h𝔄.inter_mem (f.2.2 p.1) (g.2.2 p.2)
    have hE_disj : (F : Set (ℝ × ℝ)).PairwiseDisjoint E := by
      intro p _ q _ hpq
      refine Set.disjoint_left.2 ?_
      rintro s ⟨hfp, hgp⟩ ⟨hfq, hgq⟩
      exact hpq (Prod.ext (hfp.symm.trans hfq) (hgp.symm.trans hgq))
    have hE_univ : ⋃ p ∈ F, E p = Set.univ := by
      refine Set.eq_univ_of_forall fun s ↦ Set.mem_iUnion₂.2 ?_
      exact ⟨((f.1 : S → ℝ) s, (g.1 : S → ℝ) s),
        Finset.mem_product.2 ⟨f.2.1.mem_toFinset.2 ⟨s, rfl⟩, g.2.1.mem_toFinset.2 ⟨s, rfl⟩⟩,
        rfl, rfl⟩
    rw [levelSet_sum_eq_sum_partition h𝔄 ν (f + g) F (fun p ↦ p.1 + p.2) E hE_mem hE_disj hE_univ,
      levelSet_sum_eq_sum_partition h𝔄 ν f F Prod.fst E hE_mem hE_disj hE_univ,
      levelSet_sum_eq_sum_partition h𝔄 ν g F Prod.snd E hE_mem hE_disj hE_univ,
      ← Finset.sum_add_distrib]
    · exact Finset.sum_congr rfl fun p _ ↦ add_mul p.1 p.2 (ν (E p))
    · exact fun _ _ _ hs ↦ hs.2
    · exact fun _ _ _ hs ↦ hs.1
    · intro p _ s hs
      change (f.1 : S → ℝ) s + (g.1 : S → ℝ) s = p.1 + p.2
      rw [hs.1, hs.2]
  map_smul' := by
    intro a f
    let F : Finset ℝ := f.2.1.toFinset
    let E : ℝ → Set S := fun r ↦ (f.1 : S → ℝ) ⁻¹' {r}
    have hE_mem : ∀ r ∈ F, E r ∈ 𝔄 := fun r _ ↦ f.2.2 r
    have hE_disj : (F : Set ℝ).PairwiseDisjoint E := fun _ _ _ _ hr ↦
      Set.disjoint_left.2 fun _ hs₁ hs₂ ↦ hr (hs₁.symm.trans hs₂)
    have hE_univ : ⋃ r ∈ F, E r = Set.univ :=
      Set.eq_univ_of_forall fun s ↦
        Set.mem_iUnion₂.2 ⟨(f.1 : S → ℝ) s, f.2.1.mem_toFinset.2 ⟨s, rfl⟩, rfl⟩
    rw [levelSet_sum_eq_sum_partition h𝔄 ν (a • f) F (fun r ↦ a * r) E hE_mem hE_disj hE_univ]
    · simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, E, F]
    · intro r _ s hs
      change a * (f.1 : S → ℝ) s = a * r
      rw [hs]

/-- Unfolding formula for `finitelyAdditiveIntegral`. -/
theorem finitelyAdditiveIntegral_def {S : Type*} {𝔄 : Set (Set S)}
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) (ν : MeasureTheory.AddContent ℝ 𝔄)
    (f : simpleSubmodule 𝔄 h𝔄) :
    finitelyAdditiveIntegral h𝔄 ν f =
      ∑ r ∈ f.2.1.toFinset, r * ν ((f.1 : S → ℝ) ⁻¹' {r}) := rfl

/-- The finitely additive integral of an indicator `χ_A` (`A ∈ 𝔄`) equals `ν A`. -/
@[simp]
theorem finitelyAdditiveIntegral_indicatorLp {S : Type*} {𝔄 : Set (Set S)}
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) (ν : MeasureTheory.AddContent ℝ 𝔄)
    {A : Set S} (hA : A ∈ 𝔄) :
    finitelyAdditiveIntegral h𝔄 ν ⟨indicatorLp A, indicatorLp_mem_simpleSubmodule h𝔄 hA⟩ = ν A := by
  let E : Bool → Set S := fun b ↦ if b then A else Aᶜ
  let c : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hE_mem : ∀ b ∈ (Finset.univ : Finset Bool), E b ∈ 𝔄 := by
    rintro (_ | _) _ <;> [exact h𝔄.compl_mem hA; exact hA]
  have hE_disj : ((Finset.univ : Finset Bool) : Set Bool).PairwiseDisjoint E := by
    rintro (_ | _) _ (_ | _) _ hb
    · exact absurd rfl hb
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact absurd rfl hb
  have hE_univ : ⋃ b ∈ (Finset.univ : Finset Bool), E b = Set.univ := by
    refine Set.eq_univ_of_forall fun s ↦ Set.mem_iUnion₂.2 ?_
    by_cases hs : s ∈ A
    · exact ⟨true, Finset.mem_univ _, hs⟩
    · exact ⟨false, Finset.mem_univ _, hs⟩
  have hE_const : ∀ b ∈ (Finset.univ : Finset Bool), ∀ s ∈ E b,
      (indicatorLp A : S → ℝ) s = c b := by
    rintro (_ | _) _ s hs
    · have hsA : s ∉ A := hs; simp [c, hsA]
    · have hsA : s ∈ A := hs; simp [c, hsA]
  rw [finitelyAdditiveIntegral_def,
    levelSet_sum_eq_sum_partition h𝔄 ν _ Finset.univ c E hE_mem hE_disj hE_univ hE_const]
  simp [c, E]

/-- The finitely additive integral of the constant function `1` equals `ν Set.univ`. -/
@[simp]
theorem finitelyAdditiveIntegral_one {S : Type*} {𝔄 : Set (Set S)}
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) (ν : MeasureTheory.AddContent ℝ 𝔄) :
    finitelyAdditiveIntegral h𝔄 ν ⟨1, one_mem_simpleSubmodule h𝔄⟩ = ν Set.univ := by
  have heq : (⟨1, one_mem_simpleSubmodule h𝔄⟩ : simpleSubmodule 𝔄 h𝔄) =
      ⟨indicatorLp Set.univ, indicatorLp_mem_simpleSubmodule h𝔄 h𝔄.univ_mem⟩ := by
    ext s; simp
  rw [heq, finitelyAdditiveIntegral_indicatorLp h𝔄 ν h𝔄.univ_mem]

/-- Linearity formula for the finitely additive integral on any finite linear combination
`∑ i ∈ F, r i • χ_{A i}` of indicators of sets in `𝔄` (not necessarily disjoint). -/
theorem finitelyAdditiveIntegral_sum_smul_indicatorLp {S ι : Type*} {𝔄 : Set (Set S)}
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) (ν : MeasureTheory.AddContent ℝ 𝔄)
    (F : Finset ι) (r : ι → ℝ) (A : ι → Set S) (hA : ∀ i ∈ F, A i ∈ 𝔄)
    (hf : ∑ i ∈ F, r i • indicatorLp (A i) ∈ simpleSubmodule 𝔄 h𝔄 :=
      Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (indicatorLp_mem_simpleSubmodule h𝔄 (hA i hi))) :
    finitelyAdditiveIntegral h𝔄 ν ⟨∑ i ∈ F, r i • indicatorLp (A i), hf⟩ =
      ∑ i ∈ F, r i * ν (A i) := by
  classical
  induction F using Finset.induction with
  | empty =>
    have h0 : (⟨∑ i ∈ (∅ : Finset ι), r i • indicatorLp (A i), hf⟩ : simpleSubmodule 𝔄 h𝔄) = 0 :=
      Subtype.ext (by simp)
    rw [h0, map_zero, Finset.sum_empty]
  | insert i F hiF ih =>
    have hi : A i ∈ 𝔄 := hA i (Finset.mem_insert_self i F)
    have hF : ∀ j ∈ F, A j ∈ 𝔄 := fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    have hfF : ∑ j ∈ F, r j • indicatorLp (A j) ∈ simpleSubmodule 𝔄 h𝔄 :=
      Submodule.sum_mem _ fun j hj ↦
        Submodule.smul_mem _ _ (indicatorLp_mem_simpleSubmodule h𝔄 (hF j hj))
    have hsplit : (⟨∑ j ∈ insert i F, r j • indicatorLp (A j), hf⟩ : simpleSubmodule 𝔄 h𝔄) =
        r i • ⟨indicatorLp (A i), indicatorLp_mem_simpleSubmodule h𝔄 hi⟩ +
          ⟨∑ j ∈ F, r j • indicatorLp (A j), hfF⟩ :=
      Subtype.ext (Finset.sum_insert hiF)
    rw [hsplit, map_add, map_smul, smul_eq_mul, finitelyAdditiveIntegral_indicatorLp h𝔄 ν hi,
      ih hF hfF, Finset.sum_insert hiF]

/-- Nonnegativity of `finitelyAdditiveIntegral`: if `ν` is nonnegative on `𝔄`, then `ν̄(f) ≥ 0`
for every `f` in the positive cone `(L(𝔄))⁺`. -/
theorem finitelyAdditiveIntegral_nonneg {S : Type*} {𝔄 : Set (Set S)}
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) (ν : MeasureTheory.AddContent ℝ 𝔄)
    (hν : ∀ A ∈ 𝔄, 0 ≤ ν A) {f : simpleSubmodule 𝔄 h𝔄}
    (hf : f ∈ nonnegCone S (simpleSubmodule 𝔄 h𝔄)) :
    0 ≤ finitelyAdditiveIntegral h𝔄 ν f := by
  rw [finitelyAdditiveIntegral_def]
  refine Finset.sum_nonneg fun r hr ↦ ?_
  obtain ⟨s, rfl⟩ := f.2.1.mem_toFinset.1 hr
  exact mul_nonneg (hf s) (hν _ (f.2.2 _))

/-- Subalgebra compatibility: if `ν` extends `ν₁` from a subalgebra `𝔄₁ ⊆ 𝔄`, then `ν̄` extends
`ν̄₁` along `L(𝔄₁) ≤ L(𝔄)`. -/
theorem finitelyAdditiveIntegral_subalgebra {S : Type*} {𝔄₁ 𝔄 : Set (Set S)}
    (h𝔄₁ : MeasureTheory.IsSetAlgebra 𝔄₁) (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄)
    (hsub : 𝔄₁ ⊆ 𝔄) (ν₁ : MeasureTheory.AddContent ℝ 𝔄₁) (ν : MeasureTheory.AddContent ℝ 𝔄)
    (hext : ∀ A ∈ 𝔄₁, ν A = ν₁ A) (f : simpleSubmodule 𝔄₁ h𝔄₁) :
    finitelyAdditiveIntegral h𝔄 ν ⟨f.1, simpleSubmodule_mono h𝔄₁ h𝔄 hsub f.2⟩ =
      finitelyAdditiveIntegral h𝔄₁ ν₁ f := by
  simp only [finitelyAdditiveIntegral_def]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hext _ (f.2.2 r)]

/-- Parameter measurability of `finitelyAdditiveIntegral`: if `x ↦ ν x A` is measurable for every
`A ∈ 𝔄`, then `x ↦ ν̄^x(f)` is measurable for every `f ∈ L(𝔄)`. -/
theorem measurable_finitelyAdditiveIntegral {S X : Type*} [MeasurableSpace X]
    {𝔄 : Set (Set S)} (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄)
    (ν : X → MeasureTheory.AddContent ℝ 𝔄) (hν_meas : ∀ A ∈ 𝔄, Measurable fun x ↦ ν x A)
    (f : simpleSubmodule 𝔄 h𝔄) :
    Measurable fun x ↦ finitelyAdditiveIntegral h𝔄 (ν x) f := by
  simp only [finitelyAdditiveIntegral_def]
  exact Finset.measurable_sum _ fun r _ ↦ (hν_meas _ (f.2.2 r)).const_mul r

/-! ### Common extension of two finitely additive probability contents -/

/-- Discrete Choquet layer-cake decomposition of a nonnegative simple `𝔄`-measurable function over
any finite grid `T ⊆ [0, ∞)` containing `0` and all values of `g`. -/
private theorem eq_sum_layercake_of_mem_finset {S : Type*} {g : lp (fun _ : S ↦ ℝ) ∞}
    {T : Finset ℝ} (h0 : (0 : ℝ) ∈ T) (hnonneg : ∀ r ∈ T, 0 ≤ r)
    (hgT : ∀ s : S, (g : S → ℝ) s ∈ T) :
    let e : Fin T.card ≃o T := T.orderIsoOfFin rfl
    let t : ℕ → ℝ := fun i ↦ if hi : i < T.card then (e ⟨i, hi⟩ : ℝ) else 0
    g = ∑ i ∈ Finset.range (T.card - 1),
      (t (i + 1) - t i) • indicatorLp {s : S | t (i + 1) ≤ (g : S → ℝ) s} := by
  classical
  intro e t
  have hpos : 0 < T.card := Finset.card_pos.2 ⟨0, h0⟩
  have ht0 : t 0 = 0 := by
    rw [show t 0 = (e ⟨0, hpos⟩ : ℝ) from dite_eq_left hpos]
    refine le_antisymm ?_ (hnonneg _ (e ⟨0, hpos⟩).2)
    let k : Fin T.card := e.symm ⟨0, h0⟩
    have hle : (e ⟨0, hpos⟩ : ℝ) ≤ (e k : ℝ) := e.monotone (Fin.mk_le_mk.2 (Nat.zero_le k.1))
    simpa [k] using hle
  ext s
  rw [lp.coeFn_sum, Finset.sum_apply]
  let j : Fin T.card := e.symm ⟨(g : S → ℝ) s, hgT s⟩
  have hej : (e j : ℝ) = (g : S → ℝ) s := by simp [j]
  have htj : t j.1 = (g : S → ℝ) s := by simp [t, j.isLt, hej]
  have hterm : ∀ i ∈ Finset.range (T.card - 1),
      (((t (i + 1) - t i) • indicatorLp {x : S | t (i + 1) ≤ (g : S → ℝ) x} :
        lp (fun _ : S ↦ ℝ) ∞) : S → ℝ) s =
        if i < j.1 then t (i + 1) - t i else 0 := by
    intro i hi
    have hi_lt : i < T.card - 1 := Finset.mem_range.1 hi
    have hi1 : i + 1 < T.card := by omega
    have hiff : t (i + 1) ≤ (g : S → ℝ) s ↔ i < j.1 := by
      rw [show t (i + 1) = (e ⟨i + 1, hi1⟩ : ℝ) from dite_eq_left hi1, ← hej, Subtype.coe_le_coe,
        e.le_iff_le, Fin.mk_le_mk]
      exact Nat.succ_le_iff
    by_cases hij : i < j.1
    · simp [hij, hiff.2 hij]
    · have hnot : ¬ t (i + 1) ≤ (g : S → ℝ) s := fun h ↦ hij (hiff.1 h)
      simp [hij, hnot]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilter : (Finset.range (T.card - 1)).filter (· < j.1) = Finset.range j.1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have hj_lt : j.1 < T.card := j.isLt
    omega
  rw [hfilter, Finset.sum_range_sub t j.1, htj, ht0, sub_zero]

/-- Monotonicity comparison between two finitely additive integrals under the disjoint subalgebra
bound `ν₁ A₁ + ν₂ A₂ ≤ 1`: if `0 ≤ g₁ ≤ g₂` pointwise with `g₁ ∈ L(𝔄₁)` and `g₂ ∈ L(𝔄₂)`, then
`ν̄₁(g₁) ≤ ν̄₂(g₂)`. -/
private theorem finitelyAdditiveIntegral_le_of_disjoint_add_le_one
    {S : Type*} {𝔄₁ 𝔄₂ : Set (Set S)}
    (h𝔄₁ : MeasureTheory.IsSetAlgebra 𝔄₁) (h𝔄₂ : MeasureTheory.IsSetAlgebra 𝔄₂)
    (ν₁ : MeasureTheory.AddContent ℝ 𝔄₁) (ν₂ : MeasureTheory.AddContent ℝ 𝔄₂)
    (hν₁_nonneg : ∀ A ∈ 𝔄₁, 0 ≤ ν₁ A) (hν₂_nonneg : ∀ A ∈ 𝔄₂, 0 ≤ ν₂ A)
    (hν₁_univ : ν₁ Set.univ = 1) (hν₂_univ : ν₂ Set.univ = 1)
    (hdisj : ∀ A₁ ∈ 𝔄₁, ∀ A₂ ∈ 𝔄₂, Disjoint A₁ A₂ → ν₁ A₁ + ν₂ A₂ ≤ 1)
    {g₁ : simpleSubmodule 𝔄₁ h𝔄₁} {g₂ : simpleSubmodule 𝔄₂ h𝔄₂}
    (hg₁_nonneg : ∀ s : S, 0 ≤ (g₁.1 : S → ℝ) s)
    (hgle : ∀ s : S, (g₁.1 : S → ℝ) s ≤ (g₂.1 : S → ℝ) s) :
    finitelyAdditiveIntegral h𝔄₁ ν₁ g₁ ≤ finitelyAdditiveIntegral h𝔄₂ ν₂ g₂ := by
  classical
  let T : Finset ℝ := {0} ∪ g₁.2.1.toFinset ∪ g₂.2.1.toFinset
  have h0T : (0 : ℝ) ∈ T := by simp [T]
  have hT_nonneg : ∀ r ∈ T, 0 ≤ r := by
    intro r hr
    simp only [T, Finset.mem_union, Finset.mem_singleton, Set.Finite.mem_toFinset,
      Set.mem_range] at hr
    rcases hr with (rfl | ⟨s, rfl⟩) | ⟨s, rfl⟩
    · exact le_rfl
    · exact hg₁_nonneg s
    · exact (hg₁_nonneg s).trans (hgle s)
  have hg₁T : ∀ s : S, (g₁.1 : S → ℝ) s ∈ T := fun s ↦ by
    simp [T, g₁.2.1.mem_toFinset.2 ⟨s, rfl⟩]
  have hg₂T : ∀ s : S, (g₂.1 : S → ℝ) s ∈ T := fun s ↦ by
    simp [T, g₂.2.1.mem_toFinset.2 ⟨s, rfl⟩]
  let e : Fin T.card ≃o T := T.orderIsoOfFin rfl
  let t : ℕ → ℝ := fun i ↦ if hi : i < T.card then (e ⟨i, hi⟩ : ℝ) else 0
  have hdecomp₁ : g₁.1 = ∑ i ∈ Finset.range (T.card - 1),
      (t (i + 1) - t i) • indicatorLp {s : S | t (i + 1) ≤ (g₁.1 : S → ℝ) s} :=
    eq_sum_layercake_of_mem_finset h0T hT_nonneg hg₁T
  have hdecomp₂ : g₂.1 = ∑ i ∈ Finset.range (T.card - 1),
      (t (i + 1) - t i) • indicatorLp {s : S | t (i + 1) ≤ (g₂.1 : S → ℝ) s} :=
    eq_sum_layercake_of_mem_finset h0T hT_nonneg hg₂T
  have hmem₁ : ∀ i ∈ Finset.range (T.card - 1),
      {s : S | t (i + 1) ≤ (g₁.1 : S → ℝ) s} ∈ 𝔄₁ :=
    fun i _ ↦ setOf_le_mem_of_mem_simpleSubmodule h𝔄₁ g₁.2 (t (i + 1))
  have hmem₂ : ∀ i ∈ Finset.range (T.card - 1),
      {s : S | t (i + 1) ≤ (g₂.1 : S → ℝ) s} ∈ 𝔄₂ :=
    fun i _ ↦ setOf_le_mem_of_mem_simpleSubmodule h𝔄₂ g₂.2 (t (i + 1))
  have hI₁ : finitelyAdditiveIntegral h𝔄₁ ν₁ g₁ =
      ∑ i ∈ Finset.range (T.card - 1),
        (t (i + 1) - t i) * ν₁ {s : S | t (i + 1) ≤ (g₁.1 : S → ℝ) s} := by
    have hg₁_eq : g₁ = ⟨∑ i ∈ Finset.range (T.card - 1),
        (t (i + 1) - t i) • indicatorLp {s : S | t (i + 1) ≤ (g₁.1 : S → ℝ) s},
        hdecomp₁ ▸ g₁.2⟩ := Subtype.ext hdecomp₁
    conv_lhs => rw [hg₁_eq]
    exact finitelyAdditiveIntegral_sum_smul_indicatorLp h𝔄₁ ν₁ _ _ _ hmem₁ _
  have hI₂ : finitelyAdditiveIntegral h𝔄₂ ν₂ g₂ =
      ∑ i ∈ Finset.range (T.card - 1),
        (t (i + 1) - t i) * ν₂ {s : S | t (i + 1) ≤ (g₂.1 : S → ℝ) s} := by
    have hg₂_eq : g₂ = ⟨∑ i ∈ Finset.range (T.card - 1),
        (t (i + 1) - t i) • indicatorLp {s : S | t (i + 1) ≤ (g₂.1 : S → ℝ) s},
        hdecomp₂ ▸ g₂.2⟩ := Subtype.ext hdecomp₂
    conv_lhs => rw [hg₂_eq]
    exact finitelyAdditiveIntegral_sum_smul_indicatorLp h𝔄₂ ν₂ _ _ _ hmem₂ _
  rw [hI₁, hI₂]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_lt : i < T.card - 1 := Finset.mem_range.1 hi
  have hi1 : i + 1 < T.card := by omega
  have hi0 : i < T.card := by omega
  have ht_nonneg : 0 ≤ t (i + 1) - t i := by
    rw [show t i = (e ⟨i, hi0⟩ : ℝ) from dite_eq_left hi0,
      show t (i + 1) = (e ⟨i + 1, hi1⟩ : ℝ) from dite_eq_left hi1,
      sub_nonneg, Subtype.coe_le_coe, e.le_iff_le, Fin.mk_le_mk]
    exact Nat.le_succ i
  let A₁ := {s : S | t (i + 1) ≤ (g₁.1 : S → ℝ) s}
  let B₂ := {s : S | t (i + 1) ≤ (g₂.1 : S → ℝ) s}
  have hA₁ : A₁ ∈ 𝔄₁ := hmem₁ i hi
  have hB₂ : B₂ ∈ 𝔄₂ := hmem₂ i hi
  have hν_le : ν₁ A₁ ≤ ν₂ B₂ := by
    by_cases hA₁_empty : A₁ = ∅
    · rw [hA₁_empty, MeasureTheory.addContent_empty]
      exact hν₂_nonneg B₂ hB₂
    · by_cases hB₂_univ : B₂ = Set.univ
      · rw [hB₂_univ, hν₂_univ]
        have hc₁ : 0 ≤ ν₁ A₁ᶜ := hν₁_nonneg A₁ᶜ (h𝔄₁.compl_mem hA₁)
        have hu₁ : ν₁ A₁ + ν₁ A₁ᶜ = 1 := by
          rw [← MeasureTheory.addContent_union h𝔄₁.isSetRing hA₁ (h𝔄₁.compl_mem hA₁)
            disjoint_compl_right, Set.union_compl_self, hν₁_univ]
        linarith
      · have hdisj_AB : Disjoint A₁ B₂ᶜ :=
          Set.disjoint_left.2 fun s (hs₁ : t (i + 1) ≤ _) (hs₂ : ¬ t (i + 1) ≤ _) ↦
            hs₂ (hs₁.trans (hgle s))
        have hsum_le : ν₁ A₁ + ν₂ B₂ᶜ ≤ 1 := hdisj A₁ hA₁ B₂ᶜ (h𝔄₂.compl_mem hB₂) hdisj_AB
        have hsum_univ : ν₂ B₂ + ν₂ B₂ᶜ = 1 := by
          rw [← MeasureTheory.addContent_union h𝔄₂.isSetRing hB₂ (h𝔄₂.compl_mem hB₂)
            disjoint_compl_right, Set.union_compl_self, hν₂_univ]
        linarith
  exact mul_le_mul_of_nonneg_left hν_le ht_nonneg

/-- Common finitely additive probability extension theorem on set algebras: if `𝔄₁` and `𝔄₂` are
subalgebras of an algebra of sets `𝔄` on `S`, and `ν₁, ν₂` are nonnegative real-valued finitely
additive probability contents on `𝔄₁, 𝔄₂` satisfying `ν₁(A₁) + ν₂(A₂) ≤ 1` whenever `A₁ ∩ A₂ = ∅`,
then there exists a finitely additive content `ν` on `𝔄` with values in `[0, 1]` extending both
`ν₁` and `ν₂`. -/
theorem exists_addContent_extension_of_disjoint_add_le_one
    {S : Type*} {𝔄 𝔄₁ 𝔄₂ : Set (Set S)}
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄)
    (h𝔄₁ : MeasureTheory.IsSetAlgebra 𝔄₁)
    (h𝔄₂ : MeasureTheory.IsSetAlgebra 𝔄₂)
    (hsub₁ : 𝔄₁ ⊆ 𝔄) (hsub₂ : 𝔄₂ ⊆ 𝔄)
    (ν₁ : MeasureTheory.AddContent ℝ 𝔄₁)
    (ν₂ : MeasureTheory.AddContent ℝ 𝔄₂)
    (hν₁_nonneg : ∀ A ∈ 𝔄₁, 0 ≤ ν₁ A)
    (hν₂_nonneg : ∀ A ∈ 𝔄₂, 0 ≤ ν₂ A)
    (hν₁_univ : ν₁ Set.univ = 1)
    (hν₂_univ : ν₂ Set.univ = 1)
    (hdisj : ∀ A₁ ∈ 𝔄₁, ∀ A₂ ∈ 𝔄₂, Disjoint A₁ A₂ → ν₁ A₁ + ν₂ A₂ ≤ 1) :
    ∃ ν : MeasureTheory.AddContent ℝ 𝔄,
      (∀ A ∈ 𝔄, 0 ≤ ν A ∧ ν A ≤ 1) ∧
      (∀ A₁ ∈ 𝔄₁, ν A₁ = ν₁ A₁) ∧
      (∀ A₂ ∈ 𝔄₂, ν A₂ = ν₂ A₂) := by
  have hadd_nonneg : ∀ (f₁ : simpleSubmodule 𝔄₁ h𝔄₁) (f₂ : simpleSubmodule 𝔄₂ h𝔄₂),
      (∀ s : S, 0 ≤ (f₁.1 : S → ℝ) s + (f₂.1 : S → ℝ) s) →
      0 ≤ finitelyAdditiveIntegral h𝔄₁ ν₁ f₁ + finitelyAdditiveIntegral h𝔄₂ ν₂ f₂ := by
    intro f₁ f₂ hsum
    let c : ℝ := ‖f₁.1‖
    have hf₁_le : ∀ s : S, (f₁.1 : S → ℝ) s ≤ c := fun s ↦
      (le_abs_self _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero f₁.1 s)
    let g₁ : simpleSubmodule 𝔄₁ h𝔄₁ := c • ⟨1, one_mem_simpleSubmodule h𝔄₁⟩ - f₁
    let g₂ : simpleSubmodule 𝔄₂ h𝔄₂ := c • ⟨1, one_mem_simpleSubmodule h𝔄₂⟩ + f₂
    have hg₁_nonneg : ∀ s : S, 0 ≤ (g₁.1 : S → ℝ) s := fun s ↦ by
      change 0 ≤ c * 1 - (f₁.1 : S → ℝ) s; linarith [hf₁_le s]
    have hgle : ∀ s : S, (g₁.1 : S → ℝ) s ≤ (g₂.1 : S → ℝ) s := fun s ↦ by
      change c * 1 - (f₁.1 : S → ℝ) s ≤ c * 1 + (f₂.1 : S → ℝ) s; linarith [hsum s]
    have hcmp := finitelyAdditiveIntegral_le_of_disjoint_add_le_one h𝔄₁ h𝔄₂ ν₁ ν₂
      hν₁_nonneg hν₂_nonneg hν₁_univ hν₂_univ hdisj hg₁_nonneg hgle
    simp only [g₁, g₂, map_sub, map_add, map_smul, smul_eq_mul, finitelyAdditiveIntegral_one,
      hν₁_univ, hν₂_univ, mul_one] at hcmp
    linarith
  let E := simpleSubmodule 𝔄 h𝔄
  let p₁ : E →ₗ.[ℝ] ℝ :=
    { domain := (simpleSubmodule 𝔄₁ h𝔄₁).comap E.subtype
      toFun :=
        { toFun := fun x ↦ finitelyAdditiveIntegral h𝔄₁ ν₁ ⟨x.1.1, x.2⟩
          map_add' := fun x y ↦
            (finitelyAdditiveIntegral h𝔄₁ ν₁).map_add ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
          map_smul' := fun r x ↦
            (finitelyAdditiveIntegral h𝔄₁ ν₁).map_smul r ⟨x.1.1, x.2⟩ } }
  let p₂ : E →ₗ.[ℝ] ℝ :=
    { domain := (simpleSubmodule 𝔄₂ h𝔄₂).comap E.subtype
      toFun :=
        { toFun := fun x ↦ finitelyAdditiveIntegral h𝔄₂ ν₂ ⟨x.1.1, x.2⟩
          map_add' := fun x y ↦
            (finitelyAdditiveIntegral h𝔄₂ ν₂).map_add ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
          map_smul' := fun r x ↦
            (finitelyAdditiveIntegral h𝔄₂ ν₂).map_smul r ⟨x.1.1, x.2⟩ } }
  have hp_compat : ∀ (x : p₁.domain) (y : p₂.domain), (x : E) = y → p₁ x = p₂ y := by
    intro x y hxy
    have hval : (x.1.1 : S → ℝ) = (y.1.1 : S → ℝ) := congr_arg (fun z : E ↦ (z.1 : S → ℝ)) hxy
    have h1 := hadd_nonneg ⟨x.1.1, x.2⟩ (-⟨y.1.1, y.2⟩) fun s ↦ by
      change 0 ≤ (x.1.1 : S → ℝ) s + -(y.1.1 : S → ℝ) s; simp [hval]
    have h2 := hadd_nonneg (-⟨x.1.1, x.2⟩) ⟨y.1.1, y.2⟩ fun s ↦ by
      change 0 ≤ -(x.1.1 : S → ℝ) s + (y.1.1 : S → ℝ) s; simp [hval]
    simp only [map_neg] at h1 h2
    change finitelyAdditiveIntegral h𝔄₁ ν₁ ⟨x.1.1, x.2⟩ =
      finitelyAdditiveIntegral h𝔄₂ ν₂ ⟨y.1.1, y.2⟩
    linarith
  let Ψ : E →ₗ.[ℝ] ℝ := p₁.sup p₂ hp_compat
  let cone : PointedCone ℝ E :=
    { carrier := nonnegCone S E
      zero_mem' := zero_mem_nonnegCone E
      add_mem' := fun hf hg ↦ add_mem_nonnegCone hf hg
      smul_mem' := fun c f hf ↦ smul_mem_nonnegCone c.2 hf }
  have hΨ_nonneg : ∀ z : Ψ.domain, (z : E) ∈ cone → 0 ≤ Ψ z := by
    intro z hz
    rcases Submodule.mem_sup.1 z.2 with ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩
    rw [LinearPMap.sup_apply hp_compat ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ z hu_eq]
    refine hadd_nonneg ⟨u₁.1, hu₁⟩ ⟨u₂.1, hu₂⟩ fun s ↦ ?_
    have hz_s : 0 ≤ (z.1.1 : S → ℝ) s := hz s
    have h_eq_s : (u₁.1 : S → ℝ) s + (u₂.1 : S → ℝ) s = (z.1.1 : S → ℝ) s :=
      congr_fun (congr_arg (fun w : E ↦ (w.1 : S → ℝ)) hu_eq) s
    linarith
  have hΨ_dense : ∀ y : E, ∃ x : Ψ.domain, (x : E) + y ∈ cone := fun y ↦ by
    refine ⟨‖y.1‖ • ⟨⟨1, one_mem_simpleSubmodule h𝔄⟩,
      Submodule.mem_sup_left (one_mem_simpleSubmodule h𝔄₁)⟩, fun s ↦ ?_⟩
    change 0 ≤ ‖y.1‖ * 1 + (y.1 : S → ℝ) s
    linarith [neg_le_of_abs_le (lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 s)]
  obtain ⟨Φ, hΦ_ext, hΦ_nonneg⟩ := riesz_extension cone Ψ hΨ_nonneg hΨ_dense
  classical
  let m : Set S → ℝ := fun A ↦
    if hA : A ∈ 𝔄 then Φ ⟨indicatorLp A, indicatorLp_mem_simpleSubmodule h𝔄 hA⟩ else 0
  have hm_empty : m ∅ = 0 := by
    simp only [m, h𝔄.empty_mem, ↓reduceDIte]
    have h0 : (⟨indicatorLp (∅ : Set S),
        indicatorLp_mem_simpleSubmodule h𝔄 h𝔄.empty_mem⟩ : E) = 0 := by ext s; simp
    rw [h0, map_zero]
  have hm_union : ∀ {A B : Set S}, A ∈ 𝔄 → B ∈ 𝔄 → Disjoint A B → m (A ∪ B) = m A + m B := by
    intro A B hA hB hAB
    have hAB_mem : A ∪ B ∈ 𝔄 := h𝔄.union_mem hA hB
    simp only [m, hAB_mem, hA, hB, ↓reduceDIte]
    have hsum : (⟨indicatorLp (A ∪ B), indicatorLp_mem_simpleSubmodule h𝔄 hAB_mem⟩ : E) =
        ⟨indicatorLp A, indicatorLp_mem_simpleSubmodule h𝔄 hA⟩ +
          ⟨indicatorLp B, indicatorLp_mem_simpleSubmodule h𝔄 hB⟩ := by
      ext s; simp [indicatorLp_union_disjoint hAB]
    rw [hsum, map_add]
  let ν : MeasureTheory.AddContent ℝ 𝔄 := h𝔄.isSetRing.addContent_of_union m hm_empty hm_union
  have hν_apply : ∀ {A : Set S} (hA : A ∈ 𝔄),
      ν A = Φ ⟨indicatorLp A, indicatorLp_mem_simpleSubmodule h𝔄 hA⟩ := fun {A} hA ↦ by
    change m A = _; simp [m, hA]
  have hext₁ : ∀ A₁ ∈ 𝔄₁, ν A₁ = ν₁ A₁ := fun A₁ hA₁ ↦ by
    rw [hν_apply (hsub₁ hA₁)]
    let xE : E := ⟨indicatorLp A₁, indicatorLp_mem_simpleSubmodule h𝔄 (hsub₁ hA₁)⟩
    have hx₁ : xE ∈ p₁.domain := indicatorLp_mem_simpleSubmodule h𝔄₁ hA₁
    have hxΨ : xE ∈ Ψ.domain := Submodule.mem_sup_left hx₁
    rw [hΦ_ext ⟨xE, hxΨ⟩, ← (p₁.left_le_sup p₂ hp_compat).2 (x := ⟨xE, hx₁⟩) (y := ⟨xE, hxΨ⟩) rfl]
    exact finitelyAdditiveIntegral_indicatorLp h𝔄₁ ν₁ hA₁
  have hext₂ : ∀ A₂ ∈ 𝔄₂, ν A₂ = ν₂ A₂ := fun A₂ hA₂ ↦ by
    rw [hν_apply (hsub₂ hA₂)]
    let xE : E := ⟨indicatorLp A₂, indicatorLp_mem_simpleSubmodule h𝔄 (hsub₂ hA₂)⟩
    have hx₂ : xE ∈ p₂.domain := indicatorLp_mem_simpleSubmodule h𝔄₂ hA₂
    have hxΨ : xE ∈ Ψ.domain := Submodule.mem_sup_right hx₂
    rw [hΦ_ext ⟨xE, hxΨ⟩,
      ← (p₁.right_le_sup p₂ hp_compat).2 (x := ⟨xE, hx₂⟩) (y := ⟨xE, hxΨ⟩) rfl]
    exact finitelyAdditiveIntegral_indicatorLp h𝔄₂ ν₂ hA₂
  have hν_univ : ν Set.univ = 1 := by rw [hext₁ Set.univ h𝔄₁.univ_mem, hν₁_univ]
  refine ⟨ν, fun A hA ↦ ⟨?_, ?_⟩, hext₁, hext₂⟩
  · rw [hν_apply hA]; exact hΦ_nonneg _ fun s ↦ indicatorLp_nonneg A s
  · have hc_nonneg : 0 ≤ ν Aᶜ := by
      rw [hν_apply (h𝔄.compl_mem hA)]; exact hΦ_nonneg _ fun s ↦ indicatorLp_nonneg Aᶜ s
    have hsum : ν A + ν Aᶜ = 1 := by
      rw [← MeasureTheory.addContent_union h𝔄.isSetRing hA (h𝔄.compl_mem hA)
        disjoint_compl_right, Set.union_compl_self, hν_univ]
    linarith

/-- `ℝ≥0∞`-valued counterpart of `exists_addContent_extension_of_disjoint_add_le_one`: two
`ℝ≥0∞`-valued finitely additive probability contents `ν₁, ν₂` on subalgebras `𝔄₁, 𝔄₂ ⊆ 𝔄`
satisfying `ν₁(A₁) + ν₂(A₂) ≤ 1` on disjoint sets admit a common finitely additive probability
extension `ν` on `𝔄`. -/
theorem exists_ennrealAddContent_extension_of_disjoint_add_le_one
    {S : Type*} {𝔄 𝔄₁ 𝔄₂ : Set (Set S)}
    (h𝔄 : MeasureTheory.IsSetAlgebra 𝔄) (h𝔄₁ : MeasureTheory.IsSetAlgebra 𝔄₁)
    (h𝔄₂ : MeasureTheory.IsSetAlgebra 𝔄₂) (hsub₁ : 𝔄₁ ⊆ 𝔄) (hsub₂ : 𝔄₂ ⊆ 𝔄)
    (ν₁ : MeasureTheory.AddContent ℝ≥0∞ 𝔄₁) (ν₂ : MeasureTheory.AddContent ℝ≥0∞ 𝔄₂)
    (hν₁_univ : ν₁ Set.univ = 1) (hν₂_univ : ν₂ Set.univ = 1)
    (hdisj : ∀ A₁ ∈ 𝔄₁, ∀ A₂ ∈ 𝔄₂, Disjoint A₁ A₂ → ν₁ A₁ + ν₂ A₂ ≤ 1) :
    ∃ ν : MeasureTheory.AddContent ℝ≥0∞ 𝔄,
      ν Set.univ = 1 ∧ (∀ A ∈ 𝔄, ν A ≤ 1) ∧
      (∀ A₁ ∈ 𝔄₁, ν A₁ = ν₁ A₁) ∧ (∀ A₂ ∈ 𝔄₂, ν A₂ = ν₂ A₂) := by
  have hfin₁ : ∀ A ∈ 𝔄₁, ν₁ A ≠ ∞ := fun A hA ↦
    ne_top_of_le_ne_top (by simp [hν₁_univ])
      (MeasureTheory.addContent_mono h𝔄₁.isSetRing.isSetSemiring hA h𝔄₁.univ_mem
        (Set.subset_univ A))
  have hfin₂ : ∀ A ∈ 𝔄₂, ν₂ A ≠ ∞ := fun A hA ↦
    ne_top_of_le_ne_top (by simp [hν₂_univ])
      (MeasureTheory.addContent_mono h𝔄₂.isSetRing.isSetSemiring hA h𝔄₂.univ_mem
        (Set.subset_univ A))
  let ν₁' := ν₁.toReal hfin₁
  let ν₂' := ν₂.toReal hfin₂
  have hdisj' : ∀ A₁ ∈ 𝔄₁, ∀ A₂ ∈ 𝔄₂, Disjoint A₁ A₂ → ν₁' A₁ + ν₂' A₂ ≤ 1 := by
    intro A₁ hA₁ A₂ hA₂ hAB
    simp only [ν₁', ν₂', MeasureTheory.AddContent.toReal_apply]
    rw [← ENNReal.toReal_add (hfin₁ A₁ hA₁) (hfin₂ A₂ hA₂)]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hdisj A₁ hA₁ A₂ hA₂ hAB)
  obtain ⟨ν', hν'_bounds, hext₁', hext₂'⟩ :=
    exists_addContent_extension_of_disjoint_add_le_one h𝔄 h𝔄₁ h𝔄₂ hsub₁ hsub₂ ν₁' ν₂'
      (fun A _ ↦ MeasureTheory.AddContent.toReal_nonneg ν₁ hfin₁ A)
      (fun A _ ↦ MeasureTheory.AddContent.toReal_nonneg ν₂ hfin₂ A)
      (by simp [ν₁', hν₁_univ]) (by simp [ν₂', hν₂_univ]) hdisj'
  let ν := ν'.ofReal fun A hA ↦ (hν'_bounds A hA).1
  refine ⟨ν, ?_, fun A hA ↦ ?_, fun A₁ hA₁ ↦ ?_, fun A₂ hA₂ ↦ ?_⟩
  · simp [ν, hext₁' Set.univ h𝔄₁.univ_mem, ν₁', hν₁_univ]
  · simpa [ν] using ENNReal.ofReal_le_ofReal (hν'_bounds A hA).2
  · simp [ν, hext₁' A₁ hA₁, ν₁', ENNReal.ofReal_toReal (hfin₁ A₁ hA₁)]
  · simp [ν, hext₂' A₂ hA₂, ν₂', ENNReal.ofReal_toReal (hfin₂ A₂ hA₂)]

/-! ### Measurable positive Hahn–Banach extension on `ℓ_∞(S)` -/

section MeasurableHahnBanach

/-- Monotonicity of a positive linear functional on a subspace `U ≤ ℓ_∞(S)`. -/
private theorem posLinearMap_mono {S : Type*} {U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)}
    {φ : U →ₗ[ℝ] ℝ} (hφ_nonneg : ∀ g : U, g ∈ nonnegCone S U → 0 ≤ φ g)
    {g₁ g₂ : U} (hle : ∀ s : S, (g₁.1 : S → ℝ) s ≤ (g₂.1 : S → ℝ) s) :
    φ g₁ ≤ φ g₂ := by
  rw [← sub_nonneg, ← map_sub]
  exact hφ_nonneg (g₂ - g₁) fun s ↦ sub_nonneg.2 (hle s)

/-- Norm bound `|φ g| ≤ ‖g.1‖` for a positive linear functional `φ` normalized by `φ(1) = 1`. -/
private theorem abs_posLinearMap_le_norm {S : Type*}
    {U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} (h1U : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U)
    {φ : U →ₗ[ℝ] ℝ} (hφ_one : φ ⟨1, h1U⟩ = 1)
    (hφ_nonneg : ∀ g : U, g ∈ nonnegCone S U → 0 ≤ φ g) (g : U) :
    |φ g| ≤ ‖g.1‖ := by
  have h1 : ∀ s : S, (g.1 : S → ℝ) s ≤ ((‖g.1‖ • (⟨1, h1U⟩ : U)).1 : S → ℝ) s := fun s ↦ by
    change (g.1 : S → ℝ) s ≤ ‖g.1‖ * 1
    linarith [(le_abs_self ((g.1 : S → ℝ) s)).trans
      (lp.norm_apply_le_norm ENNReal.top_ne_zero g.1 s)]
  have h2 : ∀ s : S, ((-(‖g.1‖ • (⟨1, h1U⟩ : U))).1 : S → ℝ) s ≤ (g.1 : S → ℝ) s := fun s ↦ by
    change -(‖g.1‖ * 1) ≤ (g.1 : S → ℝ) s
    linarith [neg_le_of_abs_le (lp.norm_apply_le_norm ENNReal.top_ne_zero g.1 s)]
  have hle_up := posLinearMap_mono hφ_nonneg h1
  have hle_lo := posLinearMap_mono hφ_nonneg h2
  simp only [map_neg, map_smul, smul_eq_mul, hφ_one, mul_one] at hle_up hle_lo
  exact abs_le.2 ⟨hle_lo, hle_up⟩

/-- Every subspace `U ≤ ℓ_∞(S)` of countable algebraic dimension containing `1` admits a countable
subset `U_rat ⊆ U` that uniformly approximates every `g ∈ U` from above in `ℓ_∞(S)`. -/
private theorem exists_countable_dense_above {S : Type*} [Nonempty S]
    (U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)) (hU_rank : Module.rank ℝ U ≤ Cardinal.aleph0)
    (h1U : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U) :
    ∃ U_rat : Set U, U_rat.Countable ∧
      ∀ (g : U) {ε : ℝ}, 0 < ε →
        ∃ q ∈ U_rat, (∀ s : S, (g.1 : S → ℝ) s ≤ (q.1 : S → ℝ) s) ∧ ‖q.1 - g.1‖ < ε := by
  classical
  let B := Module.Basis.ofVectorSpace ℝ U
  have hcount_idx : Countable (Module.Basis.ofVectorSpaceIndex ℝ U) := by
    rw [← Cardinal.mk_le_aleph0_iff, B.mk_eq_rank'']; exact hU_rank
  let liftRat : (Module.Basis.ofVectorSpaceIndex ℝ U →₀ ℚ) →+ U :=
    Finsupp.liftAddHom fun i ↦
      { toFun := fun r : ℚ ↦ (r : ℝ) • B i
        map_zero' := by simp
        map_add' := fun a b ↦ by push_cast; rw [add_smul] }
  let U_rat : Set U := Set.range fun p : ℚ × (Module.Basis.ofVectorSpaceIndex ℝ U →₀ ℚ) ↦
    (p.1 : ℝ) • (⟨1, h1U⟩ : U) + liftRat p.2
  refine ⟨U_rat, Set.countable_range _, fun g ε hε ↦ ?_⟩
  let F := (B.repr g).support
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_rat_btwn (div_pos hε (by norm_num : (0 : ℝ) < 3))
  let M : ℝ := 1 + ∑ i ∈ F, ‖(B i).1‖
  have hsum_nonneg : 0 ≤ ∑ i ∈ F, ‖(B i).1‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hM_pos : 0 < M := by linarith
  have hη_pos : 0 < (δ : ℝ) / M := div_pos hδ_pos hM_pos
  have hex_q : ∀ i : Module.Basis.ofVectorSpaceIndex ℝ U,
      ∃ q : ℚ, |(q : ℝ) - B.repr g i| < (δ : ℝ) / M := fun i ↦ by
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn
      (show B.repr g i - (δ : ℝ) / M < B.repr g i + (δ : ℝ) / M by linarith)
    exact ⟨q, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩⟩
  choose q hq using hex_q
  let c : Module.Basis.ofVectorSpaceIndex ℝ U →₀ ℚ := ∑ i ∈ F, Finsupp.single i (q i)
  let g_rat : U := (δ : ℝ) • (⟨1, h1U⟩ : U) + liftRat c
  have hlift_c : liftRat c = ∑ i ∈ F, (q i : ℝ) • B i := by
    simp only [c, map_sum, liftRat, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
  have hg_repr : g = ∑ i ∈ F, (B.repr g i) • B i := by
    simpa [F, Finsupp.linearCombination_apply, Finsupp.sum] using (B.linearCombination_repr g).symm
  let Δ : lp (fun _ : S ↦ ℝ) ∞ := (∑ i ∈ F, (q i : ℝ) • (B i).1) - g.1
  have hΔ_eq : Δ = ∑ i ∈ F, ((q i : ℝ) - B.repr g i) • (B i).1 := by
    have hg1 : g.1 = ∑ i ∈ F, (B.repr g i) • (B i).1 := by
      conv_lhs => rw [hg_repr]
      simp
    dsimp only [Δ]
    rw [hg1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
  have hΔ_norm : ‖Δ‖ ≤ (δ : ℝ) := by
    rw [hΔ_eq]
    calc ‖∑ i ∈ F, ((q i : ℝ) - B.repr g i) • (B i).1‖
      _ ≤ ∑ i ∈ F, ‖((q i : ℝ) - B.repr g i) • (B i).1‖ := norm_sum_le F _
      _ = ∑ i ∈ F, |(q i : ℝ) - B.repr g i| * ‖(B i).1‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i ∈ F, ((δ : ℝ) / M) * ‖(B i).1‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hq i).le (norm_nonneg _)
      _ = ((δ : ℝ) / M) * ∑ i ∈ F, ‖(B i).1‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ ((δ : ℝ) / M) * M := mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hη_pos.le
      _ = (δ : ℝ) := div_mul_cancel₀ (δ : ℝ) hM_pos.ne'
  have hg_rat_sub : g_rat.1 - g.1 = (δ : ℝ) • (1 : lp (fun _ : S ↦ ℝ) ∞) + Δ := by
    simp only [g_rat, hlift_c, Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_sum, Δ]
    abel
  refine ⟨g_rat, ⟨(δ, c), rfl⟩, fun s ↦ ?_, ?_⟩
  · rw [← sub_nonneg]
    have hval := congr_arg (fun w : lp (fun _ : S ↦ ℝ) ∞ ↦ (w : S → ℝ) s) hg_rat_sub
    change (g_rat.1 : S → ℝ) s - (g.1 : S → ℝ) s = (δ : ℝ) * 1 + (Δ : S → ℝ) s at hval
    linarith [neg_le_of_abs_le (lp.norm_apply_le_norm ENNReal.top_ne_zero Δ s)]
  · rw [hg_rat_sub]
    calc ‖(δ : ℝ) • (1 : lp (fun _ : S ↦ ℝ) ∞) + Δ‖
      _ ≤ ‖(δ : ℝ) • (1 : lp (fun _ : S ↦ ℝ) ∞)‖ + ‖Δ‖ := norm_add_le _ _
      _ = (δ : ℝ) + ‖Δ‖ := by
          rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos hδ_pos]
      _ ≤ (δ : ℝ) + (δ : ℝ) := by linarith
      _ < ε := by linarith

/-- The upper sublinear envelope `p(f) = inf {φ(g) | g ∈ U, f ≤ g}` for `f ∈ ℓ_∞(S)`. -/
private noncomputable def upperEnvelope {S : Type*}
    (U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)) (φ : U →ₗ[ℝ] ℝ)
    (f : lp (fun _ : S ↦ ℝ) ∞) : ℝ :=
  sInf ((fun g : U ↦ φ g) '' {g : U | ∀ s : S, (f : S → ℝ) s ≤ (g.1 : S → ℝ) s})

private theorem upperEnvelope_set_nonempty {S : Type*}
    {U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} (h1U : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U)
    (φ : U →ₗ[ℝ] ℝ) (f : lp (fun _ : S ↦ ℝ) ∞) :
    ((fun g : U ↦ φ g) '' {g : U | ∀ s : S, (f : S → ℝ) s ≤ (g.1 : S → ℝ) s}).Nonempty := by
  refine Set.Nonempty.image _ ⟨‖f‖ • ⟨1, h1U⟩, fun s ↦ ?_⟩
  change (f : S → ℝ) s ≤ ‖f‖ * 1
  linarith [(le_abs_self ((f : S → ℝ) s)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero f s)]

private theorem upperEnvelope_set_bddBelow {S : Type*}
    {U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} (h1U : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U)
    {φ : U →ₗ[ℝ] ℝ} (hφ_one : φ ⟨1, h1U⟩ = 1)
    (hφ_nonneg : ∀ g : U, g ∈ nonnegCone S U → 0 ≤ φ g) (f : lp (fun _ : S ↦ ℝ) ∞) :
    BddBelow ((fun g : U ↦ φ g) '' {g : U | ∀ s : S, (f : S → ℝ) s ≤ (g.1 : S → ℝ) s}) := by
  refine ⟨-‖f‖, ?_⟩
  rintro _ ⟨g, hfg, rfl⟩
  have hle : ∀ s : S, ((-(‖f‖ • (⟨1, h1U⟩ : U))).1 : S → ℝ) s ≤ (g.1 : S → ℝ) s := fun s ↦ by
    change -(‖f‖ * 1) ≤ (g.1 : S → ℝ) s
    linarith [neg_le_of_abs_le (lp.norm_apply_le_norm ENNReal.top_ne_zero f s), hfg s]
  have hmono := posLinearMap_mono hφ_nonneg hle
  simp only [map_neg, map_smul, smul_eq_mul, hφ_one, mul_one] at hmono
  exact hmono

private theorem upperEnvelope_le_of_le {S : Type*}
    {U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} (h1U : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U)
    {φ : U →ₗ[ℝ] ℝ} (hφ_one : φ ⟨1, h1U⟩ = 1)
    (hφ_nonneg : ∀ g : U, g ∈ nonnegCone S U → 0 ≤ φ g)
    {f : lp (fun _ : S ↦ ℝ) ∞} {g : U} (hfg : ∀ s : S, (f : S → ℝ) s ≤ (g.1 : S → ℝ) s) :
    upperEnvelope U φ f ≤ φ g :=
  csInf_le (upperEnvelope_set_bddBelow h1U hφ_one hφ_nonneg f) ⟨g, hfg, rfl⟩

private theorem upperEnvelope_apply_mem {S : Type*}
    {U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} (h1U : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U)
    {φ : U →ₗ[ℝ] ℝ} (hφ_one : φ ⟨1, h1U⟩ = 1)
    (hφ_nonneg : ∀ g : U, g ∈ nonnegCone S U → 0 ≤ φ g) (u : U) :
    upperEnvelope U φ u.1 = φ u := by
  refine le_antisymm (upperEnvelope_le_of_le h1U hφ_one hφ_nonneg fun _ ↦ le_rfl) ?_
  refine le_csInf (upperEnvelope_set_nonempty h1U φ u.1) ?_
  rintro _ ⟨g, hug, rfl⟩
  exact posLinearMap_mono hφ_nonneg hug

private theorem upperEnvelope_mono {S : Type*}
    {U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} (h1U : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U)
    {φ : U →ₗ[ℝ] ℝ} (hφ_one : φ ⟨1, h1U⟩ = 1)
    (hφ_nonneg : ∀ g : U, g ∈ nonnegCone S U → 0 ≤ φ g)
    {f₁ f₂ : lp (fun _ : S ↦ ℝ) ∞} (hle : ∀ s : S, (f₁ : S → ℝ) s ≤ (f₂ : S → ℝ) s) :
    upperEnvelope U φ f₁ ≤ upperEnvelope U φ f₂ := by
  refine csInf_le_csInf (upperEnvelope_set_bddBelow h1U hφ_one hφ_nonneg f₁)
    (upperEnvelope_set_nonempty h1U φ f₂) ?_
  rintro _ ⟨g, hf₂g, rfl⟩
  exact ⟨g, fun s ↦ (hle s).trans (hf₂g s), rfl⟩

private theorem upperEnvelope_add_le {S : Type*}
    {U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} (h1U : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U)
    {φ : U →ₗ[ℝ] ℝ} (hφ_one : φ ⟨1, h1U⟩ = 1)
    (hφ_nonneg : ∀ g : U, g ∈ nonnegCone S U → 0 ≤ φ g) (f₁ f₂ : lp (fun _ : S ↦ ℝ) ∞) :
    upperEnvelope U φ (f₁ + f₂) ≤ upperEnvelope U φ f₁ + upperEnvelope U φ f₂ := by
  have h1 : ∀ g₁ : U, (∀ s : S, (f₁ : S → ℝ) s ≤ (g₁.1 : S → ℝ) s) →
      upperEnvelope U φ (f₁ + f₂) - φ g₁ ≤ upperEnvelope U φ f₂ := fun g₁ hg₁ ↦ by
    refine le_csInf (upperEnvelope_set_nonempty h1U φ f₂) ?_
    rintro _ ⟨g₂, hg₂, rfl⟩
    have hle := upperEnvelope_le_of_le h1U hφ_one hφ_nonneg (f := f₁ + f₂) (g := g₁ + g₂)
      fun s ↦ add_le_add (hg₁ s) (hg₂ s)
    rw [map_add] at hle; linarith
  have h2 : upperEnvelope U φ (f₁ + f₂) - upperEnvelope U φ f₂ ≤ upperEnvelope U φ f₁ := by
    refine le_csInf (upperEnvelope_set_nonempty h1U φ f₁) ?_
    rintro _ ⟨g₁, hg₁, rfl⟩; linarith [h1 g₁ hg₁]
  linarith

private theorem upperEnvelope_smul_pos {S : Type*}
    {U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} (h1U : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U)
    {φ : U →ₗ[ℝ] ℝ} (hφ_one : φ ⟨1, h1U⟩ = 1)
    (hφ_nonneg : ∀ g : U, g ∈ nonnegCone S U → 0 ≤ φ g)
    {r : ℝ} (hr : 0 < r) (f : lp (fun _ : S ↦ ℝ) ∞) :
    upperEnvelope U φ (r • f) = r * upperEnvelope U φ f := by
  have hle_gen : ∀ {c : ℝ}, 0 < c → ∀ h : lp (fun _ : S ↦ ℝ) ∞,
      upperEnvelope U φ (c • h) ≤ c * upperEnvelope U φ h := fun {c} hc h ↦ by
    refine (inv_mul_le_iff₀ hc).1 (le_csInf (upperEnvelope_set_nonempty h1U φ h) ?_)
    rintro _ ⟨g, hhg, rfl⟩
    have hle := upperEnvelope_le_of_le h1U hφ_one hφ_nonneg (f := c • h) (g := c • g)
      fun s ↦ mul_le_mul_of_nonneg_left (hhg s) hc.le
    rw [map_smul, smul_eq_mul] at hle
    exact (inv_mul_le_iff₀ hc).2 hle
  refine le_antisymm (hle_gen hr f) ?_
  have hinv := hle_gen (inv_pos.2 hr) (r • f)
  rw [inv_smul_smul₀ hr.ne'] at hinv
  exact (le_inv_mul_iff₀ hr).1 hinv

/-- Strict sublevel characterization of `upperEnvelope` over a dense-from-above rational subset. -/
private theorem upperEnvelope_lt_iff_rat {S : Type*}
    {U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} (h1U : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U)
    {φ : U →ₗ[ℝ] ℝ} (hφ_one : φ ⟨1, h1U⟩ = 1)
    (hφ_nonneg : ∀ g : U, g ∈ nonnegCone S U → 0 ≤ φ g) {U_rat : Set U}
    (hU_rat : ∀ (g : U) {ε : ℝ}, 0 < ε →
      ∃ q ∈ U_rat, (∀ s : S, (g.1 : S → ℝ) s ≤ (q.1 : S → ℝ) s) ∧ ‖q.1 - g.1‖ < ε)
    (f : lp (fun _ : S ↦ ℝ) ∞) (c : ℝ) :
    upperEnvelope U φ f < c ↔
      ∃ q ∈ U_rat, (∀ s : S, (f : S → ℝ) s ≤ (q.1 : S → ℝ) s) ∧ φ q < c := by
  refine ⟨fun hlt ↦ ?_, fun ⟨q, _, hfq, hqc⟩ ↦
    (upperEnvelope_le_of_le h1U hφ_one hφ_nonneg hfq).trans_lt hqc⟩
  rcases (csInf_lt_iff (upperEnvelope_set_bddBelow h1U hφ_one hφ_nonneg f)
    (upperEnvelope_set_nonempty h1U φ f)).1 hlt with ⟨_, ⟨g, hfg, rfl⟩, hgc⟩
  obtain ⟨q, hq_mem, hgq, hq_norm⟩ := hU_rat g (sub_pos.2 hgc)
  refine ⟨q, hq_mem, fun s ↦ (hfg s).trans (hgq s), ?_⟩
  have hdiff : φ q - φ g ≤ ‖q.1 - g.1‖ := by
    rw [← map_sub]
    exact (le_abs_self _).trans (abs_posLinearMap_le_norm h1U hφ_one hφ_nonneg (q - g))
  linarith

/-- The Hahn–Banach one-step extension value `α = inf {p(g + f₀) - φ(g) | g ∈ U}`. -/
private noncomputable def extCoordVal {S : Type*}
    (U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)) (φ : U →ₗ[ℝ] ℝ) (f₀ : lp (fun _ : S ↦ ℝ) ∞) : ℝ :=
  sInf (Set.range fun g : U ↦ upperEnvelope U φ (g.1 + f₀) - φ g)

private theorem extCoordVal_bddBelow {S : Type*}
    {U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} (h1U : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U)
    {φ : U →ₗ[ℝ] ℝ} (hφ_one : φ ⟨1, h1U⟩ = 1)
    (hφ_nonneg : ∀ g : U, g ∈ nonnegCone S U → 0 ≤ φ g) (f₀ : lp (fun _ : S ↦ ℝ) ∞) :
    BddBelow (Set.range fun g : U ↦ upperEnvelope U φ (g.1 + f₀) - φ g) := by
  refine ⟨-upperEnvelope U φ (-f₀), ?_⟩
  rintro _ ⟨g, rfl⟩
  have hg : φ g ≤ upperEnvelope U φ (g.1 + f₀) + upperEnvelope U φ (-f₀) := by
    rw [← upperEnvelope_apply_mem h1U hφ_one hφ_nonneg g]
    have heq : g.1 = (g.1 + f₀) + -f₀ := by abel
    conv_lhs => rw [heq]
    exact upperEnvelope_add_le h1U hφ_one hφ_nonneg (g.1 + f₀) (-f₀)
  linarith

private theorem extCoordVal_domination {S : Type*}
    {U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} (h1U : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U)
    {φ : U →ₗ[ℝ] ℝ} (hφ_one : φ ⟨1, h1U⟩ = 1)
    (hφ_nonneg : ∀ g : U, g ∈ nonnegCone S U → 0 ≤ φ g)
    (f₀ : lp (fun _ : S ↦ ℝ) ∞) (u : U) (r : ℝ) :
    φ u + r * extCoordVal U φ f₀ ≤ upperEnvelope U φ (u.1 + r • f₀) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hr_pos : 0 < -r := neg_pos.2 hr
    have hlow : -upperEnvelope U φ (-(r⁻¹ • u.1) - f₀) - φ (r⁻¹ • u) ≤ extCoordVal U φ f₀ := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨g, rfl⟩
      have hsub : φ g - φ (r⁻¹ • u) ≤
          upperEnvelope U φ (g.1 + f₀) + upperEnvelope U φ (-(r⁻¹ • u.1) - f₀) := by
        rw [← map_sub, ← upperEnvelope_apply_mem h1U hφ_one hφ_nonneg (g - r⁻¹ • u)]
        have heq : (g - r⁻¹ • u : U).1 = (g.1 + f₀) + (-(r⁻¹ • u.1) - f₀) := by
          change g.1 - r⁻¹ • u.1 = _; abel
        rw [heq]
        exact upperEnvelope_add_le h1U hφ_one hφ_nonneg (g.1 + f₀) (-(r⁻¹ • u.1) - f₀)
      linarith
    have hmul : r * extCoordVal U φ f₀ ≤
        r * (-upperEnvelope U φ (-(r⁻¹ • u.1) - f₀) - φ (r⁻¹ • u)) :=
      mul_le_mul_of_nonpos_left hlow hr.le
    have hrhs : r * (-upperEnvelope U φ (-(r⁻¹ • u.1) - f₀) - φ (r⁻¹ • u)) =
        upperEnvelope U φ (u.1 + r • f₀) - φ u := by
      have h1 : r * (-upperEnvelope U φ (-(r⁻¹ • u.1) - f₀) - φ (r⁻¹ • u)) =
          (-r) * upperEnvelope U φ (-(r⁻¹ • u.1) - f₀) - r * φ (r⁻¹ • u) := by ring
      have h2 : r * φ (r⁻¹ • u) = φ u := by
        rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne, one_mul]
      have h3 : (-r) * upperEnvelope U φ (-(r⁻¹ • u.1) - f₀) =
          upperEnvelope U φ (u.1 + r • f₀) := by
        rw [← upperEnvelope_smul_pos h1U hφ_one hφ_nonneg hr_pos]
        congr 1
        ext s
        simp only [lp.coeFn_smul, lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_add, Pi.smul_apply,
          Pi.sub_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul]
        have hr0 : r ≠ 0 := hr.ne
        field_simp [hr0]
        ring
      rw [h1, h2, h3]
    linarith
  · simpa using (upperEnvelope_apply_mem h1U hφ_one hφ_nonneg u).symm.le
  · have hle : extCoordVal U φ f₀ ≤ upperEnvelope U φ ((r⁻¹ • u : U).1 + f₀) - φ (r⁻¹ • u) :=
      csInf_le (extCoordVal_bddBelow h1U hφ_one hφ_nonneg f₀) ⟨r⁻¹ • u, rfl⟩
    have hmul : r * extCoordVal U φ f₀ ≤
        r * (upperEnvelope U φ (r⁻¹ • u.1 + f₀) - φ (r⁻¹ • u)) :=
      mul_le_mul_of_nonneg_left hle hr.le
    have hrhs : r * (upperEnvelope U φ (r⁻¹ • u.1 + f₀) - φ (r⁻¹ • u)) =
        upperEnvelope U φ (u.1 + r • f₀) - φ u := by
      rw [mul_sub, ← upperEnvelope_smul_pos h1U hφ_one hφ_nonneg hr, smul_add, smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul, map_smul, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hr.ne', one_mul]
    linarith

private theorem extCoordVal_lt_iff_rat {S : Type*}
    {U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} (h1U : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U)
    {φ : U →ₗ[ℝ] ℝ} (hφ_one : φ ⟨1, h1U⟩ = 1)
    (hφ_nonneg : ∀ g : U, g ∈ nonnegCone S U → 0 ≤ φ g) {U_rat : Set U}
    (hU_rat : ∀ (g : U) {ε : ℝ}, 0 < ε →
      ∃ q ∈ U_rat, (∀ s : S, (g.1 : S → ℝ) s ≤ (q.1 : S → ℝ) s) ∧ ‖q.1 - g.1‖ < ε)
    (f₀ : lp (fun _ : S ↦ ℝ) ∞) (c : ℝ) :
    extCoordVal U φ f₀ < c ↔
      ∃ q ∈ U_rat, upperEnvelope U φ (q.1 + f₀) - φ q < c := by
  refine ⟨fun hlt ↦ ?_, fun ⟨q, _, hqc⟩ ↦
    (csInf_le (extCoordVal_bddBelow h1U hφ_one hφ_nonneg f₀) ⟨q, rfl⟩).trans_lt hqc⟩
  rcases (csInf_lt_iff (extCoordVal_bddBelow h1U hφ_one hφ_nonneg f₀)
    (Set.range_nonempty _)).1 hlt with ⟨_, ⟨g, rfl⟩, hgc⟩
  obtain ⟨q, hq_mem, -, hq_norm⟩ := hU_rat g (half_pos (sub_pos.2 hgc))
  refine ⟨q, hq_mem, ?_⟩
  have hp_le : upperEnvelope U φ (q.1 + f₀) ≤ upperEnvelope U φ (g.1 + f₀) + ‖q.1 - g.1‖ := by
    have hpt : ∀ s : S, ((q.1 + f₀ : lp (fun _ : S ↦ ℝ) ∞) : S → ℝ) s ≤
        (((g.1 + f₀) + ‖q.1 - g.1‖ • (1 : lp (fun _ : S ↦ ℝ) ∞) :
          lp (fun _ : S ↦ ℝ) ∞) : S → ℝ) s := fun s ↦ by
      have habs : (q.1 : S → ℝ) s - (g.1 : S → ℝ) s ≤ ‖q.1 - g.1‖ :=
        (le_abs_self _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero (q.1 - g.1) s)
      change (q.1 : S → ℝ) s + (f₀ : S → ℝ) s ≤
        ((g.1 : S → ℝ) s + (f₀ : S → ℝ) s) + ‖q.1 - g.1‖ * 1
      linarith
    calc upperEnvelope U φ (q.1 + f₀)
      _ ≤ upperEnvelope U φ ((g.1 + f₀) + ‖q.1 - g.1‖ • (1 : lp (fun _ : S ↦ ℝ) ∞)) :=
          upperEnvelope_mono h1U hφ_one hφ_nonneg hpt
      _ ≤ upperEnvelope U φ (g.1 + f₀) + upperEnvelope U φ ((‖q.1 - g.1‖ • (⟨1, h1U⟩ : U)).1) :=
          upperEnvelope_add_le h1U hφ_one hφ_nonneg _ _
      _ = upperEnvelope U φ (g.1 + f₀) + ‖q.1 - g.1‖ := by
          rw [upperEnvelope_apply_mem h1U hφ_one hφ_nonneg, map_smul, smul_eq_mul, hφ_one, mul_one]
  have hφ_le : φ g - φ q ≤ ‖q.1 - g.1‖ := by
    rw [← map_sub, norm_sub_rev]
    exact (le_abs_self _).trans (abs_posLinearMap_le_norm h1U hφ_one hφ_nonneg (g - q))
  linarith

/-- Bundle of a measurably indexed family of positive normalized linear functionals on `U`. -/
private structure MeasPosFam {S X : Type*} [MeasurableSpace X]
    (U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)) (h1U : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U) where
  fn : X → (U →ₗ[ℝ] ℝ)
  meas : ∀ f : U, Measurable fun x ↦ fn x f
  one : ∀ x : X, fn x ⟨1, h1U⟩ = 1
  nonneg : ∀ (x : X) (f : U), f ∈ nonnegCone S U → 0 ≤ fn x f

/-- One-step measurable positive Hahn–Banach extension from `U` to `U ⊔ ℝ ∙ f₀`. -/
private noncomputable def extendMeasPosFamStep {S X : Type*} [Nonempty S] [MeasurableSpace X]
    {U : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞)} (hU_rank : Module.rank ℝ U ≤ Cardinal.aleph0)
    (h1U : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U) (F : MeasPosFam (X := X) U h1U)
    (f₀ : lp (fun _ : S ↦ ℝ) ∞) :
    { F' : MeasPosFam (X := X) (U ⊔ ℝ ∙ f₀) (Submodule.mem_sup_left h1U) //
      ∀ (x : X) (f : U), F'.fn x ⟨f.1, Submodule.mem_sup_left f.2⟩ = F.fn x f } := by
  classical
  by_cases hf₀ : f₀ ∈ U
  · have hsup : U ⊔ ℝ ∙ f₀ = U := sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hf₀)
    let e : ↥(U ⊔ ℝ ∙ f₀) ≃ₗ[ℝ] U := LinearEquiv.ofEq _ _ hsup
    exact ⟨{
      fn := fun x ↦ (F.fn x).comp e.toLinearMap
      meas := fun f ↦ F.meas (e f)
      one := fun x ↦ F.one x
      nonneg := fun x f hf ↦ F.nonneg x (e f) hf }, fun _ _ ↦ rfl⟩
  · have hex := exists_countable_dense_above U hU_rank h1U
    let U_rat : Set U := Classical.choose hex
    have hU_rat_count : U_rat.Countable := (Classical.choose_spec hex).1
    have hU_rat_approx : ∀ (g : U) {ε : ℝ}, 0 < ε →
        ∃ q ∈ U_rat, (∀ s : S, (g.1 : S → ℝ) s ≤ (q.1 : S → ℝ) s) ∧ ‖q.1 - g.1‖ < ε :=
      fun g _ hε ↦ (Classical.choose_spec hex).2 g hε
    have hp_meas : ∀ h : lp (fun _ : S ↦ ℝ) ∞,
        Measurable fun x ↦ upperEnvelope U (F.fn x) h := fun h ↦ by
      refine measurable_of_Iio fun c ↦ ?_
      have hset : (fun x ↦ upperEnvelope U (F.fn x) h) ⁻¹' Set.Iio c =
          ⋃ q ∈ U_rat,
            if ∀ s : S, (h : S → ℝ) s ≤ (q.1 : S → ℝ) s then (fun x ↦ F.fn x q) ⁻¹' Set.Iio c
            else ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iio,
          upperEnvelope_lt_iff_rat h1U (F.one x) (F.nonneg x) hU_rat_approx h c, Set.mem_iUnion]
        refine ⟨fun ⟨q, hqU, hhq, hlt⟩ ↦ ⟨q, hqU, by rwa [ite_eq_left hhq]⟩, fun ⟨q, hqU, hx⟩ ↦ ?_⟩
        by_cases hhq : ∀ s : S, (h : S → ℝ) s ≤ (q.1 : S → ℝ) s
        · rw [ite_eq_left hhq] at hx; exact ⟨q, hqU, hhq, hx⟩
        · rw [ite_eq_right hhq] at hx; exact False.elim hx
      rw [hset]
      refine MeasurableSet.biUnion hU_rat_count fun q _ ↦ ?_
      split_ifs
      · exact F.meas q measurableSet_Iio
      · exact MeasurableSet.empty
    have hα_meas : Measurable fun x ↦ extCoordVal U (F.fn x) f₀ := by
      refine measurable_of_Iio fun c ↦ ?_
      have hset : (fun x ↦ extCoordVal U (F.fn x) f₀) ⁻¹' Set.Iio c =
          ⋃ q ∈ U_rat,
            (fun x ↦ upperEnvelope U (F.fn x) (q.1 + f₀) - F.fn x q) ⁻¹' Set.Iio c := by
        ext x
        simp [extCoordVal_lt_iff_rat h1U (F.one x) (F.nonneg x) hU_rat_approx f₀ c]
      rw [hset]
      exact MeasurableSet.biUnion hU_rat_count fun q _ ↦
        ((hp_meas (q.1 + f₀)).sub (F.meas q)) measurableSet_Iio
    let P : X → (lp (fun _ : S ↦ ℝ) ∞ →ₗ.[ℝ] ℝ) := fun x ↦
      LinearPMap.supSpanSingleton ⟨U, F.fn x⟩ f₀ (extCoordVal U (F.fn x) f₀) hf₀
    let fn' : X → (↥(U ⊔ ℝ ∙ f₀) →ₗ[ℝ] ℝ) := fun x ↦ (P x).toFun
    have hfn'_mk : ∀ (x : X) (u : lp (fun _ : S ↦ ℝ) ∞) (hu : u ∈ U) (r : ℝ),
        fn' x ⟨u + r • f₀,
          Submodule.mem_sup.2 ⟨u, hu, _, Submodule.mem_span_singleton.2 ⟨r, rfl⟩, rfl⟩⟩ =
          F.fn x ⟨u, hu⟩ + r * extCoordVal U (F.fn x) f₀ := fun x u hu r ↦ by
      change P x ⟨u + r • f₀, _⟩ = _
      rw [LinearPMap.supSpanSingleton_apply_mk ⟨U, F.fn x⟩ f₀
        (extCoordVal U (F.fn x) f₀) hf₀ u hu r]
      simp
    have hfn'_ext : ∀ (x : X) (f : U), fn' x ⟨f.1, Submodule.mem_sup_left f.2⟩ = F.fn x f :=
      fun x f ↦ LinearPMap.supSpanSingleton_apply_mk_of_mem ⟨U, F.fn x⟩ _ hf₀ f.2
    have hfn'_le_p : ∀ (x : X) (f : ↥(U ⊔ ℝ ∙ f₀)),
        fn' x f ≤ upperEnvelope U (F.fn x) f.1 := fun x f ↦ by
      rcases Submodule.mem_sup.1 f.2 with ⟨u, hu, y, hy, huy⟩
      rcases Submodule.mem_span_singleton.1 hy with ⟨r, rfl⟩
      have hf_eq : f = ⟨u + r • f₀,
          Submodule.mem_sup.2 ⟨u, hu, _, Submodule.mem_span_singleton.2 ⟨r, rfl⟩, rfl⟩⟩ :=
        Subtype.ext huy.symm
      rw [hf_eq, hfn'_mk x u hu r]
      exact extCoordVal_domination h1U (F.one x) (F.nonneg x) f₀ ⟨u, hu⟩ r
    refine ⟨{
      fn := fn'
      meas := fun f ↦ by
        rcases Submodule.mem_sup.1 f.2 with ⟨u, hu, y, hy, huy⟩
        rcases Submodule.mem_span_singleton.1 hy with ⟨r, rfl⟩
        have hf_eq : f = ⟨u + r • f₀,
            Submodule.mem_sup.2 ⟨u, hu, _, Submodule.mem_span_singleton.2 ⟨r, rfl⟩, rfl⟩⟩ :=
          Subtype.ext huy.symm
        have hfun : (fun x ↦ fn' x f) =
            fun x ↦ F.fn x ⟨u, hu⟩ + r * extCoordVal U (F.fn x) f₀ :=
          funext fun x ↦ by rw [hf_eq, hfn'_mk x u hu r]
        rw [hfun]
        exact (F.meas ⟨u, hu⟩).add (measurable_const.mul hα_meas)
      one := fun x ↦ by rw [hfn'_ext x ⟨1, h1U⟩, F.one x]
      nonneg := fun x f hf ↦ by
        have hneg_le : ∀ s : S, ((-f : ↥(U ⊔ ℝ ∙ f₀)).1 : S → ℝ) s ≤
            (((0 : U).1 : lp (fun _ : S ↦ ℝ) ∞) : S → ℝ) s := fun s ↦ by
          simpa using neg_nonpos.2 (hf s)
        have hp_nonpos : upperEnvelope U (F.fn x) (-f).1 ≤ 0 := by
          simpa using upperEnvelope_le_of_le h1U (F.one x) (F.nonneg x) hneg_le
        have hfn_neg : fn' x (-f) ≤ 0 := (hfn'_le_p x (-f)).trans hp_nonpos
        rw [map_neg] at hfn_neg; linarith }, hfn'_ext⟩

/-- Measurable positive Hahn–Banach extension theorem: let `S` be nonempty, `V ⊆ ℓ_∞(S)` be a
linear subspace of countable algebraic dimension, and `W ≤ V` be a subspace containing the constant
function `1`. Every measurably indexed family `Ψ : X → (W →ₗ[ℝ] ℝ)` of positive linear functionals
with `Ψ x 1 = 1` extends to a measurably indexed family `Φ : X → (V →ₗ[ℝ] ℝ)` of positive linear
functionals on `V`. -/
theorem exists_measurable_positive_linearMap_extension
    {S X : Type*} [Nonempty S] [MeasurableSpace X]
    (V W : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞))
    (hV_countable : Module.rank ℝ V ≤ Cardinal.aleph0)
    (hWV : W ≤ V)
    (h1W : (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ W)
    (Ψ : X → (W →ₗ[ℝ] ℝ))
    (hΨ_meas : ∀ f : W, Measurable fun x ↦ Ψ x f)
    (hΨ_one : ∀ x : X, Ψ x ⟨1, h1W⟩ = 1)
    (hΨ_nonneg : ∀ (x : X) (f : W), f ∈ nonnegCone S W → 0 ≤ Ψ x f) :
    ∃ Φ : X → (V →ₗ[ℝ] ℝ),
      (∀ (x : X) (f : W), Φ x ⟨f.1, hWV f.2⟩ = Ψ x f) ∧
      (∀ f : V, Measurable fun x ↦ Φ x f) ∧
      (∀ (x : X) (f : V), f ∈ nonnegCone S V → 0 ≤ Φ x f) := by
  let B := Module.Basis.ofVectorSpace ℝ V
  have hcount_idx : Countable (Module.Basis.ofVectorSpaceIndex ℝ V) := by
    rw [← Cardinal.mk_le_aleph0_iff, B.mk_eq_rank'']; exact hV_countable
  obtain ⟨v, hv_range⟩ :=
    ((Set.countable_range B).insert 0).exists_eq_range (Set.insert_nonempty 0 (Set.range B))
  have hv_span : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [← hv_range, Submodule.span_insert_zero, B.span_eq]
  let U : ℕ → Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞) := Nat.rec W fun n Un ↦ Un ⊔ ℝ ∙ (v n).1
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun _ ↦ le_sup_left
  have hU_le_V : ∀ n : ℕ, U n ≤ V := fun n ↦ by
    induction n with
    | zero => exact hWV
    | succ n ih => exact sup_le ih ((Submodule.span_singleton_le_iff_mem _ _).2 (v n).2)
  have hU_rank := fun n : ℕ ↦ (Submodule.rank_mono (hU_le_V n)).trans hV_countable
  have h1U : ∀ n : ℕ, (1 : lp (fun _ : S ↦ ℝ) ∞) ∈ U n := fun n ↦ hU_mono (Nat.zero_le n) h1W
  have hV_mem_iSup : ∀ f : V, ∃ n : ℕ, f.1 ∈ U n := by
    have hsub_V : V ≤ ⨆ n : ℕ, U n := by
      have hcomap : (⊤ : Submodule ℝ V) ≤ (⨆ n : ℕ, U n).comap V.subtype := by
        rw [← hv_span, Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact Submodule.mem_iSup_of_mem (k + 1)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      exact fun x hx ↦ hcomap (Submodule.mem_top : (⟨x, hx⟩ : V) ∈ ⊤)
    exact fun f ↦ (Submodule.mem_iSup_of_directed _ hU_mono.directed_le).1 (hsub_V f.2)
  let F0 : MeasPosFam (X := X) (U 0) (h1U 0) :=
    { fn := Ψ, meas := hΨ_meas, one := hΨ_one, nonneg := hΨ_nonneg }
  let stepFn := fun (n : ℕ) (Fn : MeasPosFam (X := X) (U n) (h1U n)) ↦
    extendMeasPosFamStep (hU_rank n) (h1U n) Fn (v n).1
  let F : ∀ n : ℕ, MeasPosFam (X := X) (U n) (h1U n) := Nat.rec F0 fun n Fn ↦ (stepFn n Fn).1
  have hF_le : ∀ {n m : ℕ} (hle : n ≤ m) (x : X) (f : U n),
      (F m).fn x ⟨f.1, hU_mono hle f.2⟩ = (F n).fn x f := by
    intro n m hle
    induction hle with
    | refl => exact fun _ _ ↦ rfl
    | @step m hnm ih =>
      exact fun x f ↦ ((stepFn m (F m)).2 x ⟨f.1, hU_mono hnm f.2⟩).trans (ih x f)
  let idx : V → ℕ := fun f ↦ Classical.choose (hV_mem_iSup f)
  have hidx : ∀ f : V, f.1 ∈ U (idx f) := fun f ↦ Classical.choose_spec (hV_mem_iSup f)
  let evalV : X → V → ℝ := fun x f ↦ (F (idx f)).fn x ⟨f.1, hidx f⟩
  have hevalV_eq : ∀ (x : X) (f : V) (n : ℕ) (hf : f.1 ∈ U n),
      evalV x f = (F n).fn x ⟨f.1, hf⟩ := fun x f n hf ↦
    (hF_le (le_max_left (idx f) n) x ⟨f.1, hidx f⟩).symm.trans
      (hF_le (le_max_right (idx f) n) x ⟨f.1, hf⟩)
  let Φ : X → (V →ₗ[ℝ] ℝ) := fun x ↦
    { toFun := evalV x
      map_add' := fun f g ↦ by
        let M := max (idx f) (idx g)
        have hfM : f.1 ∈ U M := hU_mono (le_max_left _ _) (hidx f)
        have hgM : g.1 ∈ U M := hU_mono (le_max_right _ _) (hidx g)
        rw [hevalV_eq x f M hfM, hevalV_eq x g M hgM,
          hevalV_eq x (f + g) M ((U M).add_mem hfM hgM)]
        exact ((F M).fn x).map_add ⟨f.1, hfM⟩ ⟨g.1, hgM⟩
      map_smul' := fun r f ↦ by
        have hrf : (r • f).1 ∈ U (idx f) := (U (idx f)).smul_mem r (hidx f)
        rw [hevalV_eq x (r • f) (idx f) hrf]
        exact ((F (idx f)).fn x).map_smul r ⟨f.1, hidx f⟩ }
  exact ⟨Φ, fun x f ↦ hevalV_eq x ⟨f.1, hWV f.2⟩ 0 f.2,
    fun f ↦ (F (idx f)).meas ⟨f.1, hidx f⟩,
    fun x f hf ↦ (F (idx f)).nonneg x ⟨f.1, hidx f⟩ hf⟩

end MeasurableHahnBanach

end Papers.arxiv_1706_02801
