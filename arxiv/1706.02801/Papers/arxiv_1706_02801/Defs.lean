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

public import PaperLib.MeasureTheory.Measure.ChoksiContent
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Labelled Markov Processes, Radon Kernels, and Categorical Semipullbacks

This module formalizes the foundational categorical, measure-theoretic, and probabilistic
definitions of Jan Pachl and Pedro Sánchez Terraf, *"Semipullbacks of labelled Markov processes"*
(`arXiv:1706.02801v4`), under standard Lean axioms.

## Main declarations

1. **Categorical semipullbacks, spans, and cospans**:
   - `Papers.arxiv_1706_02801.IsSemipullback`, `HasSemipullback`, `HasSemipullbacks`:
     commutative squares completing a cospan, existence of a semipullback for a cospan, and
     existence of semipullbacks for all cospans in a category.
   - `Papers.arxiv_1706_02801.HasSpan`, `HasCospan`: existence of connecting spans and cospans,
     with reflexivity, symmetry, `HasSemipullbacks.hasSpan_of_hasCospan`, and transitivity of
     `HasSpan` in any category admitting semipullbacks (`HasSemipullbacks.hasSpan_trans`).

2. **Subprobability kernels, Radon kernels, and kernel morphisms**:
   - `Papers.arxiv_1706_02801.IsSubprobabilityKernel`: kernels bounded by `1` on `Set.univ`.
   - `Papers.arxiv_1706_02801.IsRadonKernel`, `IsRadonProbabilityKernel`,
     `IsRadonSubprobabilityKernel`: Borel kernels whose fiber measures are Radon Borel measures.
   - `Papers.arxiv_1706_02801.IsKernelMorphism`: surjective measurable fiberwise
     measure-preserving maps between kernels from a fixed measurable space `X`.
   - `Papers.arxiv_1706_02801.KernelObj`, `RadonSubprobSepMetricKernelObj`,
     `RadonProbSepMetricKernelObj`: bundled categories of kernels from `X` and of Radon
     (sub)probability kernels from `X` to separable metric spaces.

3. **Set and measurable pullbacks of cospans**:
   - `Papers.arxiv_1706_02801.cospanPullbackSet`, `cospanPullbackFst`, `cospanPullbackSnd`:
     the set-theoretic pullback `{(x₁, x₂) ∈ S₁ × S₂ | h₁ x₁ = h₂ x₂}` equipped with the trace of
     the product σ-algebra and natural projections `k₁`, `k₂`, together with surjectivity under
     surjective legs and inherited `MetricSpace`, `SeparableSpace`, and `BorelSpace` structures.

4. **Labelled Markov processes, zigzag morphisms, bisimilarity, and behavioral equivalence**:
   - `Papers.arxiv_1706_02801.LMP`, `IsZigzagMorphism`, `LMPObj`, `ZigzagHom`:
     labelled Markov processes, surjective transition-preserving zigzag morphisms, their category,
     and the pullback bridge to `IsKernelMorphism` via `ProbabilityTheory.Kernel.comap`.
   - `Papers.arxiv_1706_02801.AreBisimilar`, `AreBehaviorallyEquivalent`: categorical span and
     cospan equivalences on `LMPObj L`, together with proofs that bisimilar labelled Markov
     processes are behaviorally equivalent (`AreBisimilar.areBehaviorallyEquivalent`) and that
     behavioral equivalence is an equivalence relation (`AreBehaviorallyEquivalent.trans`).

## Source correspondence

Source file: `Semipullback_LMCS.tex`

- Section 1 (`\label{sec:introduction}`, lines 194–324): labelled Markov processes, Definition 1.1
  (lines 226–233, zigzag morphism), bisimilarity, behavioral equivalence, bisimilarity implies
  behavioral equivalence, transitivity of behavioral equivalence, and semipullbacks of cospans.
- Section 2 (`\label{sec:statement-problem}`, lines 325–443): probability, subprobability, and
  Radon kernels, Definition 2.1 (lines 364–374, kernel morphism), Figure 1 (`\label{fig:diagram}`,
  lines 408–417), and Equation (2.1) (`\label{eq:1}`, lines 428–434) defining the measurable
  cospan pullback `(S₃, Σ₃, k₁, k₂)`.
- Section 5.1 (`\label{sec:markov-kernels}`, lines 828–892): fiberwise `Kernel.comap` bridge between
  zigzag morphisms of labelled Markov processes and kernel morphisms used in Theorem 5.1
  (`\label{th:Markov}`, lines 838–891).
-/

@[expose] public section

noncomputable section

open CategoryTheory MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace Papers.arxiv_1706_02801

/-! ### Section 1: Categorical semipullbacks, spans, and cospans -/

section CategoricalSemipullbacks

universe u₁ v₁

variable {C : Type u₁} [Category.{v₁} C]

/-- A pair of morphisms `k₁ : P ⟶ X₁` and `k₂ : P ⟶ X₂` forms a *semipullback* of a cospan
`h₁ : X₁ ⟶ X₀`, `h₂ : X₂ ⟶ X₀` if the resulting square commutes (`k₁ ≫ h₁ = k₂ ≫ h₂`). -/
def IsSemipullback {X₁ X₀ X₂ P : C} (h₁ : X₁ ⟶ X₀) (h₂ : X₂ ⟶ X₀)
    (k₁ : P ⟶ X₁) (k₂ : P ⟶ X₂) : Prop :=
  k₁ ≫ h₁ = k₂ ≫ h₂

lemma isSemipullback_def {X₁ X₀ X₂ P : C} (h₁ : X₁ ⟶ X₀) (h₂ : X₂ ⟶ X₀)
    (k₁ : P ⟶ X₁) (k₂ : P ⟶ X₂) :
    IsSemipullback h₁ h₂ k₁ k₂ ↔ k₁ ≫ h₁ = k₂ ≫ h₂ := Iff.rfl

@[simp, grind =] lemma isSemipullback_iff {X₁ X₀ X₂ P : C} {h₁ : X₁ ⟶ X₀} {h₂ : X₂ ⟶ X₀}
    {k₁ : P ⟶ X₁} {k₂ : P ⟶ X₂} : IsSemipullback h₁ h₂ k₁ k₂ ↔ k₁ ≫ h₁ = k₂ ≫ h₂ := Iff.rfl

/-- Symmetry of the semipullback square condition upon swapping the two legs. -/
lemma IsSemipullback.symm {X₁ X₀ X₂ P : C} {h₁ : X₁ ⟶ X₀} {h₂ : X₂ ⟶ X₀}
    {k₁ : P ⟶ X₁} {k₂ : P ⟶ X₂} (h : IsSemipullback h₁ h₂ k₁ k₂) :
    IsSemipullback h₂ h₁ k₂ k₁ := Eq.symm h

/-- Precomposing a semipullback apex with any morphism preserves the semipullback property. -/
lemma IsSemipullback.precomp {X₁ X₀ X₂ P Q : C} {h₁ : X₁ ⟶ X₀} {h₂ : X₂ ⟶ X₀}
    {k₁ : P ⟶ X₁} {k₂ : P ⟶ X₂} (h : IsSemipullback h₁ h₂ k₁ k₂) (f : Q ⟶ P) :
    IsSemipullback h₁ h₂ (f ≫ k₁) (f ≫ k₂) := by
  rw [isSemipullback_iff] at h ⊢; simp only [Category.assoc, h]

/-- A cospan `h₁ : X₁ ⟶ X₀`, `h₂ : X₂ ⟶ X₀` *has a semipullback* if there exist an object `P` and
morphisms `k₁ : P ⟶ X₁`, `k₂ : P ⟶ X₂` completing the cospan to a commutative square. -/
def HasSemipullback {X₁ X₀ X₂ : C} (h₁ : X₁ ⟶ X₀) (h₂ : X₂ ⟶ X₀) : Prop :=
  ∃ (P : C) (k₁ : P ⟶ X₁) (k₂ : P ⟶ X₂), IsSemipullback h₁ h₂ k₁ k₂

lemma hasSemipullback_def {X₁ X₀ X₂ : C} (h₁ : X₁ ⟶ X₀) (h₂ : X₂ ⟶ X₀) :
    HasSemipullback h₁ h₂ ↔
      ∃ (P : C) (k₁ : P ⟶ X₁) (k₂ : P ⟶ X₂), IsSemipullback h₁ h₂ k₁ k₂ := Iff.rfl

@[simp, grind =] lemma hasSemipullback_iff {X₁ X₀ X₂ : C} {h₁ : X₁ ⟶ X₀} {h₂ : X₂ ⟶ X₀} :
    HasSemipullback h₁ h₂ ↔
      ∃ (P : C) (k₁ : P ⟶ X₁) (k₂ : P ⟶ X₂), IsSemipullback h₁ h₂ k₁ k₂ := Iff.rfl

/-- Symmetry of `HasSemipullback` in the two legs of the cospan. -/
lemma HasSemipullback.symm {X₁ X₀ X₂ : C} {h₁ : X₁ ⟶ X₀} {h₂ : X₂ ⟶ X₀}
    (h : HasSemipullback h₁ h₂) : HasSemipullback h₂ h₁ :=
  let ⟨P, k₁, k₂, hk⟩ := h; ⟨P, k₂, k₁, hk.symm⟩

/-- A category `C` *has semipullbacks* if every cospan in `C` admits a semipullback. -/
def HasSemipullbacks (C : Type u₁) [Category.{v₁} C] : Prop :=
  ∀ ⦃X₁ X₀ X₂ : C⦄ (h₁ : X₁ ⟶ X₀) (h₂ : X₂ ⟶ X₀), HasSemipullback h₁ h₂

lemma hasSemipullbacks_def (C : Type u₁) [Category.{v₁} C] :
    HasSemipullbacks C ↔
      ∀ ⦃X₁ X₀ X₂ : C⦄ (h₁ : X₁ ⟶ X₀) (h₂ : X₂ ⟶ X₀), HasSemipullback h₁ h₂ := Iff.rfl

lemma hasSemipullbacks_iff :
    HasSemipullbacks C ↔
      ∀ ⦃X₁ X₀ X₂ : C⦄ (h₁ : X₁ ⟶ X₀) (h₂ : X₂ ⟶ X₀), HasSemipullback h₁ h₂ := Iff.rfl

/-- Two objects `X` and `Y` in `C` are linked by a *span* if there exist an object `T` and
morphisms `T ⟶ X` and `T ⟶ Y`. -/
def HasSpan (X Y : C) : Prop := ∃ (T : C) (_ : T ⟶ X) (_ : T ⟶ Y), True

lemma hasSpan_def (X Y : C) : HasSpan X Y ↔ ∃ (T : C) (_ : T ⟶ X) (_ : T ⟶ Y), True := Iff.rfl

@[simp, grind =] lemma hasSpan_iff {X Y : C} :
    HasSpan X Y ↔ ∃ (T : C) (_ : T ⟶ X) (_ : T ⟶ Y), True := Iff.rfl

/-- Reflexivity of `HasSpan` via identity morphisms. -/
lemma HasSpan.refl (X : C) : HasSpan X X := ⟨X, 𝟙 X, 𝟙 X, trivial⟩

/-- Symmetry of `HasSpan` by swapping the two projections of a span. -/
lemma HasSpan.symm {X Y : C} (h : HasSpan X Y) : HasSpan Y X :=
  let ⟨T, f, g, _⟩ := h; ⟨T, g, f, trivial⟩

/-- Two objects `X` and `Y` in `C` are linked by a *cospan* if there exist an object `U` and
morphisms `X ⟶ U` and `Y ⟶ U`. -/
def HasCospan (X Y : C) : Prop := ∃ (U : C) (_ : X ⟶ U) (_ : Y ⟶ U), True

lemma hasCospan_def (X Y : C) : HasCospan X Y ↔ ∃ (U : C) (_ : X ⟶ U) (_ : Y ⟶ U), True := Iff.rfl

@[simp, grind =] lemma hasCospan_iff {X Y : C} :
    HasCospan X Y ↔ ∃ (U : C) (_ : X ⟶ U) (_ : Y ⟶ U), True := Iff.rfl

/-- Reflexivity of `HasCospan` via identity morphisms. -/
lemma HasCospan.refl (X : C) : HasCospan X X := ⟨X, 𝟙 X, 𝟙 X, trivial⟩

/-- Symmetry of `HasCospan` by swapping the two legs of a cospan. -/
lemma HasCospan.symm {X Y : C} (h : HasCospan X Y) : HasCospan Y X :=
  let ⟨U, f, g, _⟩ := h; ⟨U, g, f, trivial⟩

/-- In a category with semipullbacks, every cospan between `X` and `Y` yields a span between
`X` and `Y`. -/
theorem HasSemipullbacks.hasSpan_of_hasCospan (hC : HasSemipullbacks C) {X Y : C}
    (h : HasCospan X Y) : HasSpan X Y := by
  rcases h with ⟨U, h₁, h₂, -⟩
  rcases hC h₁ h₂ with ⟨P, k₁, k₂, -⟩
  exact ⟨P, k₁, k₂, trivial⟩

/-- In a category with semipullbacks, the relation `HasSpan` is transitive: two spans
`X ← T₁ → Y` and `Y ← T₂ → Z` compose via a semipullback of `T₁ → Y ← T₂`. -/
theorem HasSemipullbacks.hasSpan_trans (hC : HasSemipullbacks C) {X Y Z : C}
    (hXY : HasSpan X Y) (hYZ : HasSpan Y Z) : HasSpan X Z := by
  rcases hXY with ⟨T₁, f₁, g₁, -⟩
  rcases hYZ with ⟨T₂, f₂, g₂, -⟩
  rcases hC g₁ f₂ with ⟨P, k₁, k₂, -⟩
  exact ⟨P, k₁ ≫ f₁, k₂ ≫ g₂, trivial⟩

/-- In a category with semipullbacks, `HasSpan` is an equivalence relation on objects. -/
theorem HasSemipullbacks.equivalence_hasSpan (hC : HasSemipullbacks C) :
    Equivalence (HasSpan (C := C)) :=
  ⟨HasSpan.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ hC.hasSpan_trans h₁ h₂⟩

end CategoricalSemipullbacks

/-! ### Section 2: Subprobability kernels, Radon kernels, and kernel morphisms -/

section Kernels

universe u v v₁ v₂ v₃

section SubprobabilityAndRadon

variable {X : Type u} {S : Type v} [MeasurableSpace X]

/-- A kernel `μ` from `X` to `S` is a *subprobability kernel* if `μ x Set.univ ≤ 1` for every
`x : X`. -/
def IsSubprobabilityKernel [MeasurableSpace S] (μ : Kernel X S) : Prop :=
  ∀ x : X, μ x Set.univ ≤ 1

lemma isSubprobabilityKernel_def [MeasurableSpace S] (μ : Kernel X S) :
    IsSubprobabilityKernel μ ↔ ∀ x : X, μ x Set.univ ≤ 1 := Iff.rfl

@[simp, grind =] lemma isSubprobabilityKernel_iff [MeasurableSpace S] {μ : Kernel X S} :
    IsSubprobabilityKernel μ ↔ ∀ x : X, μ x Set.univ ≤ 1 := Iff.rfl

/-- Every set has fiber measure at most `1` under a subprobability kernel. -/
lemma IsSubprobabilityKernel.measure_le_one [MeasurableSpace S] {μ : Kernel X S}
    (hμ : IsSubprobabilityKernel μ) (x : X) (A : Set S) : μ x A ≤ 1 :=
  (measure_mono (subset_univ A)).trans (hμ x)

/-- Every fiber measure of a subprobability kernel is a finite measure. -/
lemma IsSubprobabilityKernel.isFiniteMeasure [MeasurableSpace S] {μ : Kernel X S}
    (hμ : IsSubprobabilityKernel μ) (x : X) : IsFiniteMeasure (μ x) :=
  ⟨(hμ x).trans_lt ENNReal.one_lt_top⟩

/-- Every subprobability kernel is a finite kernel with uniform bound `1`. -/
lemma IsSubprobabilityKernel.isFiniteKernel [MeasurableSpace S] {μ : Kernel X S}
    (hμ : IsSubprobabilityKernel μ) : IsFiniteKernel μ :=
  ⟨⟨1, ENNReal.one_lt_top, hμ⟩⟩

/-- Every probability (Markov) kernel is a subprobability kernel. -/
lemma isSubprobabilityKernel_of_isMarkovKernel [MeasurableSpace S] (μ : Kernel X S)
    [IsMarkovKernel μ] : IsSubprobabilityKernel μ := fun _ ↦ by simp [measure_univ]

/-- The zero kernel is a subprobability kernel. -/
lemma isSubprobabilityKernel_zero [MeasurableSpace S] :
    IsSubprobabilityKernel (0 : Kernel X S) := fun _ ↦ by simp

/-- Pulling back a subprobability kernel along a measurable map preserves the subprobability
bound. -/
lemma IsSubprobabilityKernel.comap {Y : Type*} [MeasurableSpace Y] [MeasurableSpace S]
    {μ : Kernel X S} (hμ : IsSubprobabilityKernel μ) {g : Y → X} (hg : Measurable g) :
    IsSubprobabilityKernel (Kernel.comap μ g hg) := fun y ↦ hμ (g y)

/-- Pushing forward a subprobability kernel along a measurable map preserves the subprobability
bound. -/
lemma IsSubprobabilityKernel.map {T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {μ : Kernel X S} (hμ : IsSubprobabilityKernel μ) {f : S → T} (hf : Measurable f) :
    IsSubprobabilityKernel (Kernel.map μ f) := fun x ↦ by
  rw [Kernel.map_apply' μ hf x MeasurableSet.univ, preimage_univ]; exact hμ x

/-- Restricting a subprobability kernel to a measurable set yields a subprobability kernel. -/
lemma IsSubprobabilityKernel.restrict [MeasurableSpace S] {μ : Kernel X S}
    (hμ : IsSubprobabilityKernel μ) {A : Set S} (hA : MeasurableSet A) :
    IsSubprobabilityKernel (μ.restrict hA) := fun x ↦ by
  rw [Kernel.restrict_apply μ hA x, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact hμ.measure_le_one x A

/-- A kernel `μ` from `X` to a topological measurable space `S` is a *Radon kernel* if `S` carries
its Borel σ-algebra and every fiber measure `μ x` is a Radon Borel measure. -/
def IsRadonKernel [TopologicalSpace S] [MeasurableSpace S] (μ : Kernel X S) : Prop :=
  BorelSpace S ∧ ∀ x : X, IsRadonBorelMeasure (μ x)

lemma isRadonKernel_def [TopologicalSpace S] [MeasurableSpace S] (μ : Kernel X S) :
    IsRadonKernel μ ↔ BorelSpace S ∧ ∀ x : X, IsRadonBorelMeasure (μ x) := Iff.rfl

@[simp, grind =] lemma isRadonKernel_iff [TopologicalSpace S] [MeasurableSpace S]
    {μ : Kernel X S} : IsRadonKernel μ ↔ BorelSpace S ∧ ∀ x : X, IsRadonBorelMeasure (μ x) :=
  Iff.rfl

/-- Extraction of `BorelSpace S` from `IsRadonKernel μ`. -/
lemma IsRadonKernel.borelSpace [TopologicalSpace S] [MeasurableSpace S] {μ : Kernel X S}
    (hμ : IsRadonKernel μ) : BorelSpace S := hμ.1

/-- Extraction of the fiberwise Radon property from `IsRadonKernel μ`. -/
lemma IsRadonKernel.isRadonBorelMeasure [TopologicalSpace S] [MeasurableSpace S] {μ : Kernel X S}
    (hμ : IsRadonKernel μ) (x : X) : IsRadonBorelMeasure (μ x) := hμ.2 x

/-- When every fiber measure `μ x` is finite, `μ` is a Radon kernel if and only if `S` is a Borel
space and every fiber measure `μ x` is inner regular with respect to compact sets. -/
theorem isRadonKernel_iff_innerRegular [TopologicalSpace S] [MeasurableSpace S]
    (μ : Kernel X S) (hfin : ∀ x : X, IsFiniteMeasure (μ x)) :
    IsRadonKernel μ ↔ BorelSpace S ∧ ∀ x : X, (μ x).InnerRegular := by
  refine ⟨fun ⟨hB, hR⟩ ↦ ⟨hB, fun x ↦ (hR x).innerRegular⟩, fun ⟨hB, hI⟩ ↦ ⟨hB, fun x ↦ ?_⟩⟩
  have := hfin x; exact ⟨hB, inferInstance, hI x⟩

/-- Pulling back a Radon kernel along a measurable map yields a Radon kernel. -/
lemma IsRadonKernel.comap {Y : Type*} [MeasurableSpace Y] [TopologicalSpace S] [MeasurableSpace S]
    {μ : Kernel X S} (hμ : IsRadonKernel μ) {g : Y → X} (hg : Measurable g) :
    IsRadonKernel (Kernel.comap μ g hg) := ⟨hμ.borelSpace, fun y ↦ hμ.isRadonBorelMeasure (g y)⟩

/-- The zero kernel into a Borel space is a Radon kernel. -/
lemma isRadonKernel_zero [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] :
    IsRadonKernel (0 : Kernel X S) := ⟨inferInstance, fun _ ↦ isRadonBorelMeasure_zero⟩

/-- A kernel `μ` from `X` to `S` is a *Radon probability kernel* if it is both a Markov
(probability) kernel and a Radon kernel. -/
def IsRadonProbabilityKernel [TopologicalSpace S] [MeasurableSpace S] (μ : Kernel X S) : Prop :=
  IsMarkovKernel μ ∧ IsRadonKernel μ

lemma isRadonProbabilityKernel_def [TopologicalSpace S] [MeasurableSpace S] (μ : Kernel X S) :
    IsRadonProbabilityKernel μ ↔ IsMarkovKernel μ ∧ IsRadonKernel μ := Iff.rfl

@[simp, grind =] lemma isRadonProbabilityKernel_iff [TopologicalSpace S] [MeasurableSpace S]
    {μ : Kernel X S} : IsRadonProbabilityKernel μ ↔ IsMarkovKernel μ ∧ IsRadonKernel μ := Iff.rfl

/-- A kernel `μ` from `X` to `S` is a *Radon subprobability kernel* if it is both a subprobability
kernel and a Radon kernel. -/
def IsRadonSubprobabilityKernel [TopologicalSpace S] [MeasurableSpace S] (μ : Kernel X S) : Prop :=
  IsSubprobabilityKernel μ ∧ IsRadonKernel μ

lemma isRadonSubprobabilityKernel_def [TopologicalSpace S] [MeasurableSpace S] (μ : Kernel X S) :
    IsRadonSubprobabilityKernel μ ↔ IsSubprobabilityKernel μ ∧ IsRadonKernel μ := Iff.rfl

@[simp, grind =] lemma isRadonSubprobabilityKernel_iff [TopologicalSpace S] [MeasurableSpace S]
    {μ : Kernel X S} : IsRadonSubprobabilityKernel μ ↔ IsSubprobabilityKernel μ ∧ IsRadonKernel μ :=
  Iff.rfl

/-- Every Radon probability kernel is a Radon subprobability kernel. -/
lemma IsRadonProbabilityKernel.isRadonSubprobabilityKernel [TopologicalSpace S] [MeasurableSpace S]
    {μ : Kernel X S} (hμ : IsRadonProbabilityKernel μ) : IsRadonSubprobabilityKernel μ :=
  have := hμ.1; ⟨isSubprobabilityKernel_of_isMarkovKernel μ, hμ.2⟩

end SubprobabilityAndRadon

section KernelMorphisms

variable {X : Type u} {S₁ : Type v₁} {S₂ : Type v₂} {S₃ : Type v₃}
  [MeasurableSpace X] [MeasurableSpace S₁] [MeasurableSpace S₂] [MeasurableSpace S₃]

/-- A map `h : S₁ → S₂` is a *kernel morphism* from `μ₁ : Kernel X S₁` to `μ₂ : Kernel X S₂` if
`h` is measurable, surjective, and fiberwise measure-preserving:
`μ₁ x (h ⁻¹' A) = μ₂ x A` for all `x : X` and measurable `A ⊆ S₂`. -/
def IsKernelMorphism (μ₁ : Kernel X S₁) (μ₂ : Kernel X S₂) (h : S₁ → S₂) : Prop :=
  Measurable h ∧ Function.Surjective h ∧
    ∀ (x : X) (A : Set S₂), MeasurableSet A → μ₁ x (h ⁻¹' A) = μ₂ x A

lemma isKernelMorphism_def (μ₁ : Kernel X S₁) (μ₂ : Kernel X S₂) (h : S₁ → S₂) :
    IsKernelMorphism μ₁ μ₂ h ↔ Measurable h ∧ Function.Surjective h ∧
      ∀ (x : X) (A : Set S₂), MeasurableSet A → μ₁ x (h ⁻¹' A) = μ₂ x A := Iff.rfl

@[simp, grind =] lemma isKernelMorphism_iff {μ₁ : Kernel X S₁} {μ₂ : Kernel X S₂} {h : S₁ → S₂} :
    IsKernelMorphism μ₁ μ₂ h ↔ Measurable h ∧ Function.Surjective h ∧
      ∀ (x : X) (A : Set S₂), MeasurableSet A → μ₁ x (h ⁻¹' A) = μ₂ x A := Iff.rfl

/-- A kernel morphism is measurable. -/
lemma IsKernelMorphism.measurable {μ₁ : Kernel X S₁} {μ₂ : Kernel X S₂} {h : S₁ → S₂}
    (hh : IsKernelMorphism μ₁ μ₂ h) : Measurable h := hh.1

/-- A kernel morphism is surjective. -/
lemma IsKernelMorphism.surjective {μ₁ : Kernel X S₁} {μ₂ : Kernel X S₂} {h : S₁ → S₂}
    (hh : IsKernelMorphism μ₁ μ₂ h) : Function.Surjective h := hh.2.1

/-- A kernel morphism preserves fiber measures under preimage of measurable sets. -/
lemma IsKernelMorphism.measure_preimage {μ₁ : Kernel X S₁} {μ₂ : Kernel X S₂} {h : S₁ → S₂}
    (hh : IsKernelMorphism μ₁ μ₂ h) (x : X) (A : Set S₂) (hA : MeasurableSet A) :
    μ₁ x (h ⁻¹' A) = μ₂ x A := hh.2.2 x A hA

/-- Characterization of kernel morphisms via pushforward of fiber measures `(μ₁ x).map h = μ₂ x`. -/
theorem isKernelMorphism_iff_map {μ₁ : Kernel X S₁} {μ₂ : Kernel X S₂} {h : S₁ → S₂} :
    IsKernelMorphism μ₁ μ₂ h ↔
      Measurable h ∧ Function.Surjective h ∧ ∀ x : X, (μ₁ x).map h = μ₂ x := by
  refine ⟨fun ⟨hm, hs, hp⟩ ↦ ⟨hm, hs, fun x ↦ Measure.ext fun A hA ↦ ?_⟩,
    fun ⟨hm, hs, hmap⟩ ↦ ⟨hm, hs, fun x A hA ↦ ?_⟩⟩
  · rw [Measure.map_apply hm hA, hp x A hA]
  · rw [← hmap x, Measure.map_apply hm hA]

/-- Fiberwise measure pushforward identity for a kernel morphism. -/
lemma IsKernelMorphism.map_eq {μ₁ : Kernel X S₁} {μ₂ : Kernel X S₂} {h : S₁ → S₂}
    (hh : IsKernelMorphism μ₁ μ₂ h) (x : X) : (μ₁ x).map h = μ₂ x :=
  (isKernelMorphism_iff_map.1 hh).2.2 x

/-- Kernel-level pushforward identity `Kernel.map μ₁ h = μ₂` for a kernel morphism. -/
lemma IsKernelMorphism.kernel_map_eq {μ₁ : Kernel X S₁} {μ₂ : Kernel X S₂} {h : S₁ → S₂}
    (hh : IsKernelMorphism μ₁ μ₂ h) : Kernel.map μ₁ h = μ₂ := by
  ext x; rw [Kernel.map_apply μ₁ hh.measurable x, hh.map_eq x]

/-- The identity map is a kernel morphism from any kernel to itself. -/
lemma IsKernelMorphism.id (μ : Kernel X S₁) : IsKernelMorphism μ μ _root_.id :=
  ⟨measurable_id, Function.surjective_id, fun _ _ _ ↦ rfl⟩

/-- Kernel morphisms are closed under composition. -/
lemma IsKernelMorphism.comp {μ₁ : Kernel X S₁} {μ₂ : Kernel X S₂} {μ₃ : Kernel X S₃}
    {h₁₂ : S₁ → S₂} {h₂₃ : S₂ → S₃} (h₂ : IsKernelMorphism μ₂ μ₃ h₂₃)
    (h₁ : IsKernelMorphism μ₁ μ₂ h₁₂) :
    IsKernelMorphism μ₁ μ₃ (h₂₃ ∘ h₁₂) := by
  refine ⟨h₂.measurable.comp h₁.measurable, h₂.surjective.comp h₁.surjective, fun x A hA ↦ ?_⟩
  rw [preimage_comp, h₁.measure_preimage x (h₂₃ ⁻¹' A) (h₂.measurable hA),
    h₂.measure_preimage x A hA]

end KernelMorphisms

section KernelCategories

/-- An object of the category of kernels from a fixed measurable space `X`, bundling a target
measurable space `(carrier, measurableSpace)` and a kernel `kernel : Kernel X carrier`. -/
structure KernelObj (X : Type u) [MeasurableSpace X] : Type (max u (v + 1)) where
  /-- The underlying target type of the kernel. -/
  carrier : Type v
  /-- The σ-algebra on `carrier`. -/
  [measurableSpace : MeasurableSpace carrier]
  /-- The kernel from `X` to `carrier`. -/
  kernel : Kernel X carrier

instance instMeasurableSpaceKernelObj {X : Type u} [MeasurableSpace X] (K : KernelObj.{u, v} X) :
    MeasurableSpace K.carrier :=
  K.measurableSpace

/-- A bundled morphism of kernels from `X` between `K₁` and `K₂`. -/
@[ext]
structure KernelHom {X : Type u} [MeasurableSpace X] (K₁ K₂ : KernelObj.{u, v} X) : Type v where
  /-- The underlying map between target spaces. -/
  toFun : K₁.carrier → K₂.carrier
  /-- Proof that `toFun` is a kernel morphism. -/
  isKernelMorphism : IsKernelMorphism K₁.kernel K₂.kernel toFun

/-- Coercion of `KernelHom` to functions. -/
instance instFunLikeKernelHom {X : Type u} [MeasurableSpace X] (K₁ K₂ : KernelObj.{u, v} X) :
    FunLike (KernelHom K₁ K₂) K₁.carrier K₂.carrier where
  coe := KernelHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] lemma KernelHom.coe_mk {X : Type u} [MeasurableSpace X] {K₁ K₂ : KernelObj.{u, v} X}
    (f : K₁.carrier → K₂.carrier) (hf : IsKernelMorphism K₁.kernel K₂.kernel f) :
    ((⟨f, hf⟩ : KernelHom K₁ K₂) : K₁.carrier → K₂.carrier) = f := rfl

/-- Category structure on kernels from a fixed measurable space `X` with surjective
measure-preserving kernel morphisms. -/
instance instCategoryKernelObj (X : Type u) [MeasurableSpace X] :
    Category.{v} (KernelObj.{u, v} X) where
  Hom := KernelHom
  id K := ⟨_root_.id, IsKernelMorphism.id K.kernel⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isKernelMorphism.comp f.isKernelMorphism⟩

@[simp] lemma KernelObj.id_toFun {X : Type u} [MeasurableSpace X] (K : KernelObj.{u, v} X) :
    (𝟙 K : K ⟶ K).toFun = _root_.id := rfl

@[simp] lemma KernelObj.comp_toFun {X : Type u} [MeasurableSpace X]
    {K₁ K₂ K₃ : KernelObj.{u, v} X} (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

/-- An object of the category of Radon subprobability kernels from `X` to separable metric
spaces. -/
structure RadonSubprobSepMetricKernelObj (X : Type u) [MeasurableSpace X] :
    Type (max u (v + 1)) where
  /-- The underlying separable metric target space. -/
  carrier : Type v
  /-- The metric space structure on `carrier`. -/
  [metricSpace : MetricSpace carrier]
  /-- Separability of the metric space `carrier`. -/
  [separableSpace : SeparableSpace carrier]
  /-- The σ-algebra on `carrier`. -/
  [measurableSpace : MeasurableSpace carrier]
  /-- Compatibility of `measurableSpace` with the Borel σ-algebra of `metricSpace`. -/
  [borelSpace : BorelSpace carrier]
  /-- The kernel from `X` to `carrier`. -/
  kernel : Kernel X carrier
  /-- Subprobability bound `kernel x Set.univ ≤ 1` for all `x : X`. -/
  isSubprob : IsSubprobabilityKernel kernel
  /-- Radon Borel regularity of every fiber measure `kernel x`. -/
  isRadon : IsRadonKernel kernel

instance instMetricSpaceRadonSubprobSepMetricKernelObj {X : Type u} [MeasurableSpace X]
    (K : RadonSubprobSepMetricKernelObj.{u, v} X) : MetricSpace K.carrier :=
  K.metricSpace

instance instSeparableSpaceRadonSubprobSepMetricKernelObj {X : Type u} [MeasurableSpace X]
    (K : RadonSubprobSepMetricKernelObj.{u, v} X) : SeparableSpace K.carrier :=
  K.separableSpace

instance instMeasurableSpaceRadonSubprobSepMetricKernelObj {X : Type u} [MeasurableSpace X]
    (K : RadonSubprobSepMetricKernelObj.{u, v} X) : MeasurableSpace K.carrier :=
  K.measurableSpace

instance instBorelSpaceRadonSubprobSepMetricKernelObj {X : Type u} [MeasurableSpace X]
    (K : RadonSubprobSepMetricKernelObj.{u, v} X) : BorelSpace K.carrier :=
  K.borelSpace

/-- Underlying `KernelObj` of a `RadonSubprobSepMetricKernelObj`. -/
def RadonSubprobSepMetricKernelObj.toKernelObj {X : Type u} [MeasurableSpace X]
    (K : RadonSubprobSepMetricKernelObj.{u, v} X) : KernelObj.{u, v} X :=
  ⟨K.carrier, K.kernel⟩

/-- A bundled kernel morphism between Radon subprobability kernels on separable metric spaces. -/
@[ext]
structure RadonSubprobSepMetricKernelHom {X : Type u} [MeasurableSpace X]
    (K₁ K₂ : RadonSubprobSepMetricKernelObj.{u, v} X) : Type v where
  /-- The underlying map between separable metric spaces. -/
  toFun : K₁.carrier → K₂.carrier
  /-- Proof that `toFun` is a kernel morphism. -/
  isKernelMorphism : IsKernelMorphism K₁.kernel K₂.kernel toFun

/-- Coercion of `RadonSubprobSepMetricKernelHom` to functions. -/
instance instFunLikeRadonSubprobSepMetricKernelHom {X : Type u} [MeasurableSpace X]
    (K₁ K₂ : RadonSubprobSepMetricKernelObj.{u, v} X) :
    FunLike (RadonSubprobSepMetricKernelHom K₁ K₂) K₁.carrier K₂.carrier where
  coe := RadonSubprobSepMetricKernelHom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Category structure on Radon subprobability kernels from `X` to separable metric spaces. -/
instance instCategoryRadonSubprobSepMetricKernelObj (X : Type u) [MeasurableSpace X] :
    Category.{v} (RadonSubprobSepMetricKernelObj.{u, v} X) where
  Hom := RadonSubprobSepMetricKernelHom
  id K := ⟨_root_.id, IsKernelMorphism.id K.kernel⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isKernelMorphism.comp f.isKernelMorphism⟩

@[simp] lemma RadonSubprobSepMetricKernelObj.id_toFun {X : Type u} [MeasurableSpace X]
    (K : RadonSubprobSepMetricKernelObj.{u, v} X) : (𝟙 K : K ⟶ K).toFun = _root_.id := rfl

@[simp] lemma RadonSubprobSepMetricKernelObj.comp_toFun {X : Type u} [MeasurableSpace X]
    {K₁ K₂ K₃ : RadonSubprobSepMetricKernelObj.{u, v} X} (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

/-- An object of the category of Radon probability kernels from `X` to separable metric spaces. -/
structure RadonProbSepMetricKernelObj (X : Type u) [MeasurableSpace X] :
    Type (max u (v + 1)) where
  /-- The underlying separable metric target space. -/
  carrier : Type v
  /-- The metric space structure on `carrier`. -/
  [metricSpace : MetricSpace carrier]
  /-- Separability of the metric space `carrier`. -/
  [separableSpace : SeparableSpace carrier]
  /-- The σ-algebra on `carrier`. -/
  [measurableSpace : MeasurableSpace carrier]
  /-- Compatibility of `measurableSpace` with the Borel σ-algebra of `metricSpace`. -/
  [borelSpace : BorelSpace carrier]
  /-- The kernel from `X` to `carrier`. -/
  kernel : Kernel X carrier
  /-- Markov (probability) property of `kernel`. -/
  [isMarkov : IsMarkovKernel kernel]
  /-- Radon Borel regularity of every fiber measure `kernel x`. -/
  isRadon : IsRadonKernel kernel

instance instMetricSpaceRadonProbSepMetricKernelObj {X : Type u} [MeasurableSpace X]
    (K : RadonProbSepMetricKernelObj.{u, v} X) : MetricSpace K.carrier :=
  K.metricSpace

instance instSeparableSpaceRadonProbSepMetricKernelObj {X : Type u} [MeasurableSpace X]
    (K : RadonProbSepMetricKernelObj.{u, v} X) : SeparableSpace K.carrier :=
  K.separableSpace

instance instMeasurableSpaceRadonProbSepMetricKernelObj {X : Type u} [MeasurableSpace X]
    (K : RadonProbSepMetricKernelObj.{u, v} X) : MeasurableSpace K.carrier :=
  K.measurableSpace

instance instBorelSpaceRadonProbSepMetricKernelObj {X : Type u} [MeasurableSpace X]
    (K : RadonProbSepMetricKernelObj.{u, v} X) : BorelSpace K.carrier :=
  K.borelSpace

instance instIsMarkovKernelRadonProbSepMetricKernelObj {X : Type u} [MeasurableSpace X]
    (K : RadonProbSepMetricKernelObj.{u, v} X) : IsMarkovKernel K.kernel :=
  K.isMarkov

/-- Forgetful conversion from `RadonProbSepMetricKernelObj` to
`RadonSubprobSepMetricKernelObj`. -/
def RadonProbSepMetricKernelObj.toSubprobObj {X : Type u} [MeasurableSpace X]
    (K : RadonProbSepMetricKernelObj.{u, v} X) : RadonSubprobSepMetricKernelObj.{u, v} X :=
  ⟨K.carrier, K.kernel, isSubprobabilityKernel_of_isMarkovKernel K.kernel, K.isRadon⟩

/-- A bundled kernel morphism between Radon probability kernels on separable metric spaces. -/
@[ext]
structure RadonProbSepMetricKernelHom {X : Type u} [MeasurableSpace X]
    (K₁ K₂ : RadonProbSepMetricKernelObj.{u, v} X) : Type v where
  /-- The underlying map between separable metric spaces. -/
  toFun : K₁.carrier → K₂.carrier
  /-- Proof that `toFun` is a kernel morphism. -/
  isKernelMorphism : IsKernelMorphism K₁.kernel K₂.kernel toFun

/-- Coercion of `RadonProbSepMetricKernelHom` to functions. -/
instance instFunLikeRadonProbSepMetricKernelHom {X : Type u} [MeasurableSpace X]
    (K₁ K₂ : RadonProbSepMetricKernelObj.{u, v} X) :
    FunLike (RadonProbSepMetricKernelHom K₁ K₂) K₁.carrier K₂.carrier where
  coe := RadonProbSepMetricKernelHom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Category structure on Radon probability kernels from `X` to separable metric spaces. -/
instance instCategoryRadonProbSepMetricKernelObj (X : Type u) [MeasurableSpace X] :
    Category.{v} (RadonProbSepMetricKernelObj.{u, v} X) where
  Hom := RadonProbSepMetricKernelHom
  id K := ⟨_root_.id, IsKernelMorphism.id K.kernel⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isKernelMorphism.comp f.isKernelMorphism⟩

@[simp] lemma RadonProbSepMetricKernelObj.id_toFun {X : Type u} [MeasurableSpace X]
    (K : RadonProbSepMetricKernelObj.{u, v} X) : (𝟙 K : K ⟶ K).toFun = _root_.id := rfl

@[simp] lemma RadonProbSepMetricKernelObj.comp_toFun {X : Type u} [MeasurableSpace X]
    {K₁ K₂ K₃ : RadonProbSepMetricKernelObj.{u, v} X} (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

end KernelCategories

end Kernels

/-! ### Section 3: Set and measurable pullback of a cospan -/

section CospanPullback

universe v₁ v₀ v₂

variable {S₁ : Type v₁} {S₀ : Type v₀} {S₂ : Type v₂}

/-- The set-theoretic pullback `{(x₁, x₂) ∈ S₁ × S₂ | h₁ x₁ = h₂ x₂}` of a cospan
`h₁ : S₁ → S₀`, `h₂ : S₂ → S₀`. -/
def cospanPullbackSet (h₁ : S₁ → S₀) (h₂ : S₂ → S₀) : Set (S₁ × S₂) :=
  {p : S₁ × S₂ | h₁ p.1 = h₂ p.2}

lemma cospanPullbackSet_def (h₁ : S₁ → S₀) (h₂ : S₂ → S₀) :
    cospanPullbackSet h₁ h₂ = {p : S₁ × S₂ | h₁ p.1 = h₂ p.2} := rfl

@[simp, grind =] lemma mem_cospanPullbackSet_iff {h₁ : S₁ → S₀} {h₂ : S₂ → S₀} {p : S₁ × S₂} :
    p ∈ cospanPullbackSet h₁ h₂ ↔ h₁ p.1 = h₂ p.2 := Iff.rfl

/-- The first projection `k₁ : cospanPullbackSet h₁ h₂ → S₁` restricting `Prod.fst` to the
set-theoretic pullback. -/
def cospanPullbackFst (h₁ : S₁ → S₀) (h₂ : S₂ → S₀) (p : cospanPullbackSet h₁ h₂) : S₁ := p.1.1

@[simp, grind =] lemma cospanPullbackFst_apply (h₁ : S₁ → S₀) (h₂ : S₂ → S₀)
    (p : cospanPullbackSet h₁ h₂) : cospanPullbackFst h₁ h₂ p = p.1.1 := rfl

/-- The second projection `k₂ : cospanPullbackSet h₁ h₂ → S₂` restricting `Prod.snd` to the
set-theoretic pullback. -/
def cospanPullbackSnd (h₁ : S₁ → S₀) (h₂ : S₂ → S₀) (p : cospanPullbackSet h₁ h₂) : S₂ := p.1.2

@[simp, grind =] lemma cospanPullbackSnd_apply (h₁ : S₁ → S₀) (h₂ : S₂ → S₀)
    (p : cospanPullbackSet h₁ h₂) : cospanPullbackSnd h₁ h₂ p = p.1.2 := rfl

/-- Pointwise commutativity `h₁ (k₁ p) = h₂ (k₂ p)` on `cospanPullbackSet h₁ h₂`. -/
lemma cospanPullback_comm_apply (h₁ : S₁ → S₀) (h₂ : S₂ → S₀) (p : cospanPullbackSet h₁ h₂) :
    h₁ (cospanPullbackFst h₁ h₂ p) = h₂ (cospanPullbackSnd h₁ h₂ p) := p.2

/-- Functional commutativity `h₁ ∘ k₁ = h₂ ∘ k₂` of the cospan pullback projections. -/
theorem cospanPullback_comm (h₁ : S₁ → S₀) (h₂ : S₂ → S₀) :
    h₁ ∘ cospanPullbackFst h₁ h₂ = h₂ ∘ cospanPullbackSnd h₁ h₂ :=
  funext (cospanPullback_comm_apply h₁ h₂)

/-- Measurability of the first pullback projection `cospanPullbackFst` with respect to the
trace of the product σ-algebra. -/
@[fun_prop] lemma measurable_cospanPullbackFst [MeasurableSpace S₁] [MeasurableSpace S₂]
    (h₁ : S₁ → S₀) (h₂ : S₂ → S₀) : Measurable (cospanPullbackFst h₁ h₂) :=
  measurable_fst.comp measurable_subtype_coe

/-- Measurability of the second pullback projection `cospanPullbackSnd` with respect to the
trace of the product σ-algebra. -/
@[fun_prop] lemma measurable_cospanPullbackSnd [MeasurableSpace S₁] [MeasurableSpace S₂]
    (h₁ : S₁ → S₀) (h₂ : S₂ → S₀) : Measurable (cospanPullbackSnd h₁ h₂) :=
  measurable_snd.comp measurable_subtype_coe

/-- When `h₂ : S₂ → S₀` is surjective, the first pullback projection `k₁ : S₃ → S₁` is
surjective. -/
theorem surjective_cospanPullbackFst {h₁ : S₁ → S₀} {h₂ : S₂ → S₀}
    (hh₂ : Function.Surjective h₂) : Function.Surjective (cospanPullbackFst h₁ h₂) := fun x₁ ↦
  let ⟨x₂, hx₂⟩ := hh₂ (h₁ x₁); ⟨⟨(x₁, x₂), hx₂.symm⟩, rfl⟩

/-- When `h₁ : S₁ → S₀` is surjective, the second pullback projection `k₂ : S₃ → S₂` is
surjective. -/
theorem surjective_cospanPullbackSnd {h₁ : S₁ → S₀} {h₂ : S₂ → S₀}
    (hh₁ : Function.Surjective h₁) : Function.Surjective (cospanPullbackSnd h₁ h₂) := fun x₂ ↦
  let ⟨x₁, hx₁⟩ := hh₁ (h₂ x₂); ⟨⟨(x₁, x₂), hx₁⟩, rfl⟩

/-- Every subspace of a product of two separable metric spaces is separable, since separable
metric spaces are second-countable and second-countability passes to products and subspaces. -/
lemma separableSpace_cospanPullbackSet [MetricSpace S₁] [SeparableSpace S₁]
    [MetricSpace S₂] [SeparableSpace S₂] (h₁ : S₁ → S₀) (h₂ : S₂ → S₀) :
    SeparableSpace (cospanPullbackSet h₁ h₂) := by
  have : SecondCountableTopology S₁ := UniformSpace.secondCountable_of_separable S₁
  have : SecondCountableTopology S₂ := UniformSpace.secondCountable_of_separable S₂
  infer_instance

/-- When `S₁` and `S₂` are separable metric spaces equipped with their Borel σ-algebras, the
subtype `cospanPullbackSet h₁ h₂` with the trace of `Prod.instMeasurableSpace` is a `BorelSpace`
for its subspace metric topology. -/
lemma borelSpace_cospanPullbackSet [MetricSpace S₁] [SeparableSpace S₁] [MeasurableSpace S₁]
    [BorelSpace S₁] [MetricSpace S₂] [SeparableSpace S₂] [MeasurableSpace S₂] [BorelSpace S₂]
    (h₁ : S₁ → S₀) (h₂ : S₂ → S₀) : BorelSpace (cospanPullbackSet h₁ h₂) := by
  have : SecondCountableTopology S₁ := UniformSpace.secondCountable_of_separable S₁
  infer_instance

/-- Induced separable metric space and Borel space instances on `cospanPullbackSet h₁ h₂` when
`S₁` and `S₂` are separable Borel metric spaces: `MetricSpace`, `SeparableSpace`, and `BorelSpace`
all hold simultaneously on the subtype. -/
theorem metric_separable_borel_cospanPullbackSet
    [MetricSpace S₁] [SeparableSpace S₁] [MeasurableSpace S₁] [BorelSpace S₁]
    [MetricSpace S₂] [SeparableSpace S₂] [MeasurableSpace S₂] [BorelSpace S₂]
    (h₁ : S₁ → S₀) (h₂ : S₂ → S₀) :
    SeparableSpace (cospanPullbackSet h₁ h₂) ∧ BorelSpace (cospanPullbackSet h₁ h₂) :=
  ⟨separableSpace_cospanPullbackSet h₁ h₂, borelSpace_cospanPullbackSet h₁ h₂⟩

end CospanPullback

/-! ### Section 4: Labelled Markov processes, zigzag morphisms, bisimilarity, and behavioral
equivalence -/

section LabelledMarkovProcesses

universe w v v₁ v₂ v₃

/-- A *labelled Markov process (LMP)* with label type `L` over a measurable state space `S`
consists of an `L`-indexed family of subprobability transition kernels `τ : L → Kernel S S`. -/
@[ext] structure LMP (L : Type w) (S : Type v) [MeasurableSpace S] where
  /-- The `L`-indexed family of Markov (subprobability) transition kernels on `S`. -/
  τ : L → Kernel S S
  /-- Every transition kernel `τ a` is a subprobability kernel (`τ a s Set.univ ≤ 1`). -/
  isSubprob : ∀ a : L, IsSubprobabilityKernel (τ a)

section ZigzagMorphisms

variable {L : Type w} {S : Type v₁} {S' : Type v₂} {S'' : Type v₃}
  [MeasurableSpace S] [MeasurableSpace S'] [MeasurableSpace S'']

/-- A map `f : S → S'` between state spaces of labelled Markov processes `M` and `M'` is a
*zigzag morphism* if `f` is measurable, surjective, and satisfies
`M.τ a s (f ⁻¹' Q) = M'.τ a (f s) Q` for all labels `a : L`, states `s : S`, and measurable sets
`Q ⊆ S'`. -/
def IsZigzagMorphism (M : LMP L S) (M' : LMP L S') (f : S → S') : Prop :=
  Measurable f ∧ Function.Surjective f ∧
    ∀ (a : L) (s : S) (Q : Set S'), MeasurableSet Q → M.τ a s (f ⁻¹' Q) = M'.τ a (f s) Q

lemma isZigzagMorphism_def (M : LMP L S) (M' : LMP L S') (f : S → S') :
    IsZigzagMorphism M M' f ↔ Measurable f ∧ Function.Surjective f ∧
      ∀ (a : L) (s : S) (Q : Set S'), MeasurableSet Q → M.τ a s (f ⁻¹' Q) = M'.τ a (f s) Q :=
  Iff.rfl

@[simp, grind =] lemma isZigzagMorphism_iff {M : LMP L S} {M' : LMP L S'} {f : S → S'} :
    IsZigzagMorphism M M' f ↔ Measurable f ∧ Function.Surjective f ∧
      ∀ (a : L) (s : S) (Q : Set S'), MeasurableSet Q → M.τ a s (f ⁻¹' Q) = M'.τ a (f s) Q :=
  Iff.rfl

/-- A zigzag morphism is measurable. -/
lemma IsZigzagMorphism.measurable {M : LMP L S} {M' : LMP L S'} {f : S → S'}
    (hf : IsZigzagMorphism M M' f) : Measurable f := hf.1

/-- A zigzag morphism is surjective. -/
lemma IsZigzagMorphism.surjective {M : LMP L S} {M' : LMP L S'} {f : S → S'}
    (hf : IsZigzagMorphism M M' f) : Function.Surjective f := hf.2.1

/-- Transition preimage invariance of a zigzag morphism. -/
lemma IsZigzagMorphism.measure_preimage {M : LMP L S} {M' : LMP L S'} {f : S → S'}
    (hf : IsZigzagMorphism M M' f) (a : L) (s : S) (Q : Set S') (hQ : MeasurableSet Q) :
    M.τ a s (f ⁻¹' Q) = M'.τ a (f s) Q := hf.2.2 a s Q hQ

/-- The identity map on `S` is a zigzag morphism from `M` to itself. -/
lemma IsZigzagMorphism.id (M : LMP L S) : IsZigzagMorphism M M _root_.id :=
  ⟨measurable_id, Function.surjective_id, fun _ _ _ _ ↦ rfl⟩

/-- Zigzag morphisms are closed under composition. -/
lemma IsZigzagMorphism.comp {M : LMP L S} {M' : LMP L S'} {M'' : LMP L S''}
    {f : S → S'} {g : S' → S''} (hg : IsZigzagMorphism M' M'' g)
    (hf : IsZigzagMorphism M M' f) : IsZigzagMorphism M M'' (g ∘ f) := by
  refine ⟨hg.measurable.comp hf.measurable, hg.surjective.comp hf.surjective, fun a s Q hQ ↦ ?_⟩
  rw [preimage_comp, hf.measure_preimage a s (g ⁻¹' Q) (hg.measurable hQ),
    hg.measure_preimage a (f s) Q hQ, Function.comp_apply]

/-- Pulling back each transition kernel `M.τ a` of an `LMP` along a measurable map `k : X → S`
produces a subprobability kernel from `X` to `S`. -/
lemma LMP.isSubprobabilityKernel_comap {X : Type*} [MeasurableSpace X] (M : LMP L S) (a : L)
    {k : X → S} (hk : Measurable k) : IsSubprobabilityKernel (Kernel.comap (M.τ a) k hk) :=
  (M.isSubprob a).comap hk

/-- **Pullback bridge from zigzag morphisms to kernel morphisms**: if `h : S → S'` is a zigzag
morphism from `M` to `M'` and `k : X → S` is measurable, then `h` is a kernel morphism from
`Kernel.comap (M.τ a) k hk` to `Kernel.comap (M'.τ a) (h ∘ k) (hh.measurable.comp hk)` for every
label `a : L`. -/
theorem IsZigzagMorphism.isKernelMorphism_comap {X : Type*} [MeasurableSpace X]
    {M : LMP L S} {M' : LMP L S'} {h : S → S'} (hh : IsZigzagMorphism M M' h)
    {k : X → S} (hk : Measurable k) (a : L) :
    IsKernelMorphism (Kernel.comap (M.τ a) k hk)
      (Kernel.comap (M'.τ a) (h ∘ k) (hh.measurable.comp hk)) h :=
  ⟨hh.measurable, hh.surjective, fun x Q hQ ↦ hh.2.2 a (k x) Q hQ⟩

/-- **Converse bridge from kernel morphisms back to zigzag morphisms**: if `k : X → S` is
measurable and surjective, `M_X : LMP L X`, and for every `a : L` the map `k` is a kernel
morphism from `M_X.τ a` to `Kernel.comap (M.τ a) k hk`, then `k` is a zigzag morphism from `M_X` to
`M`. -/
theorem isZigzagMorphism_of_isKernelMorphism_comap {X : Type*} [MeasurableSpace X]
    {M_X : LMP L X} {M : LMP L S} {k : X → S} (hk : Measurable k)
    (hkm : ∀ a : L, IsKernelMorphism (M_X.τ a) (Kernel.comap (M.τ a) k hk) k)
    (h_nonempty : Nonempty L ∨ Function.Surjective k) :
    IsZigzagMorphism M_X M k :=
  ⟨hk, h_nonempty.elim (fun ⟨a⟩ ↦ (hkm a).surjective) _root_.id,
    fun a x Q hQ ↦ (hkm a).2.2 x Q hQ⟩

end ZigzagMorphisms

section LMPCategory

/-- An object of the category of labelled Markov processes with label set `L`, bundling a
measurable state space `(carrier, measurableSpace)` and an `LMP L carrier`. -/
structure LMPObj (L : Type w) : Type (max w (v + 1)) where
  /-- The state space of the labelled Markov process. -/
  carrier : Type v
  /-- The σ-algebra on `carrier`. -/
  [measurableSpace : MeasurableSpace carrier]
  /-- The labelled Markov process structure on `carrier`. -/
  lmp : LMP L carrier

instance instMeasurableSpaceLMPObj {L : Type w} (M : LMPObj.{w, v} L) :
    MeasurableSpace M.carrier :=
  M.measurableSpace

/-- A bundled zigzag morphism between labelled Markov processes `M` and `M'`. -/
@[ext] structure ZigzagHom {L : Type w} (M M' : LMPObj.{w, v} L) : Type v where
  /-- The underlying map between state spaces. -/
  toFun : M.carrier → M'.carrier
  /-- Proof that `toFun` is a zigzag morphism from `M.lmp` to `M'.lmp`. -/
  isZigzag : IsZigzagMorphism M.lmp M'.lmp toFun

/-- Coercion of `ZigzagHom` to functions. -/
instance instFunLikeZigzagHom {L : Type w} (M M' : LMPObj.{w, v} L) :
    FunLike (ZigzagHom M M') M.carrier M'.carrier where
  coe := ZigzagHom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Category structure on labelled Markov processes `LMPObj L` with zigzag morphisms. -/
instance instCategoryLMPObj (L : Type w) : Category.{v} (LMPObj.{w, v} L) where
  Hom := ZigzagHom
  id M := ⟨_root_.id, IsZigzagMorphism.id M.lmp⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isZigzag.comp f.isZigzag⟩

@[simp] lemma LMPObj.id_toFun {L : Type w} (M : LMPObj.{w, v} L) :
    (𝟙 M : M ⟶ M).toFun = _root_.id := rfl

@[simp] lemma LMPObj.comp_toFun {L : Type w} {M₁ M₂ M₃ : LMPObj.{w, v} L}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) : (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

end LMPCategory

section BisimilarityAndBehavioralEquivalence

variable {L : Type w}

/-- Two labelled Markov processes `M` and `M'` are *bisimilar* if they are connected by a span
`M ← T → M'` of zigzag morphisms in `LMPObj L`. -/
def AreBisimilar (M M' : LMPObj.{w, v} L) : Prop := HasSpan M M'

lemma areBisimilar_def (M M' : LMPObj.{w, v} L) : AreBisimilar M M' ↔ HasSpan M M' := Iff.rfl

/-- Explicit witness characterization of bisimilarity via a mediating state space `T`, an `LMP`
on `T`, and zigzag morphisms `T → M.carrier` and `T → M'.carrier`. -/
@[simp, grind =] theorem areBisimilar_iff {M M' : LMPObj.{w, v} L} :
    AreBisimilar M M' ↔
      ∃ (T : Type v) (mT : MeasurableSpace T) (N : @LMP L T mT)
        (f : T → M.carrier) (g : T → M'.carrier),
        @IsZigzagMorphism L T M.carrier mT M.measurableSpace N M.lmp f ∧
          @IsZigzagMorphism L T M'.carrier mT M'.measurableSpace N M'.lmp g :=
  ⟨fun ⟨T, f, g, _⟩ ↦ ⟨T.carrier, T.measurableSpace, T.lmp, f.toFun, g.toFun, f.isZigzag,
      g.isZigzag⟩,
    fun ⟨T, mT, N, f, g, hf, hg⟩ ↦ ⟨{ carrier := T, measurableSpace := mT, lmp := N },
      ⟨f, hf⟩, ⟨g, hg⟩, trivial⟩⟩

/-- Bisimilarity of labelled Markov processes is reflexive. -/
lemma AreBisimilar.refl (M : LMPObj.{w, v} L) : AreBisimilar M M := HasSpan.refl M

/-- Bisimilarity of labelled Markov processes is symmetric. -/
lemma AreBisimilar.symm {M M' : LMPObj.{w, v} L} (h : AreBisimilar M M') : AreBisimilar M' M :=
  HasSpan.symm h

/-- Two labelled Markov processes `M` and `M'` are *behaviorally equivalent* if they are connected
by a cospan `M → U ← M'` of zigzag morphisms in `LMPObj L`. -/
def AreBehaviorallyEquivalent (M M' : LMPObj.{w, v} L) : Prop := HasCospan M M'

lemma areBehaviorallyEquivalent_def (M M' : LMPObj.{w, v} L) :
    AreBehaviorallyEquivalent M M' ↔ HasCospan M M' := Iff.rfl

/-- Explicit witness characterization of behavioral equivalence via a target state space `U`, an
`LMP` on `U`, and zigzag morphisms `M.carrier → U` and `M'.carrier → U`. -/
@[simp, grind =] theorem areBehaviorallyEquivalent_iff {M M' : LMPObj.{w, v} L} :
    AreBehaviorallyEquivalent M M' ↔
      ∃ (U : Type v) (mU : MeasurableSpace U) (N : @LMP L U mU)
        (f : M.carrier → U) (g : M'.carrier → U),
        @IsZigzagMorphism L M.carrier U M.measurableSpace mU M.lmp N f ∧
          @IsZigzagMorphism L M'.carrier U M'.measurableSpace mU M'.lmp N g :=
  ⟨fun ⟨U, f, g, _⟩ ↦ ⟨U.carrier, U.measurableSpace, U.lmp, f.toFun, g.toFun, f.isZigzag,
      g.isZigzag⟩,
    fun ⟨U, mU, N, f, g, hf, hg⟩ ↦ ⟨{ carrier := U, measurableSpace := mU, lmp := N },
      ⟨f, hf⟩, ⟨g, hg⟩, trivial⟩⟩

/-- Behavioral equivalence of labelled Markov processes is reflexive. -/
lemma AreBehaviorallyEquivalent.refl (M : LMPObj.{w, v} L) : AreBehaviorallyEquivalent M M :=
  HasCospan.refl M

/-- Behavioral equivalence of labelled Markov processes is symmetric. -/
lemma AreBehaviorallyEquivalent.symm {M M' : LMPObj.{w, v} L}
    (h : AreBehaviorallyEquivalent M M') : AreBehaviorallyEquivalent M' M := HasCospan.symm h

/-! #### Pushout construction showing bisimilar LMPs are behaviorally equivalent -/

private def spanPushoutRel {T S S' : Type v} (f : T → S) (g : T → S') (x y : S ⊕ S') : Prop :=
  ∃ t : T, x = Sum.inl (f t) ∧ y = Sum.inr (g t)

private lemma preimage_inl_eq_preimage_inr_of_quot {T S S' : Type v} (f : T → S) (g : T → S')
    (Q : Set (Quot (spanPushoutRel f g))) :
    f ⁻¹' (Sum.inl ⁻¹' (Quot.mk (spanPushoutRel f g) ⁻¹' Q)) =
      g ⁻¹' (Sum.inr ⁻¹' (Quot.mk (spanPushoutRel f g) ⁻¹' Q)) := by
  ext t; simp only [mem_preimage]
  rw [Quot.sound (r := spanPushoutRel f g) ⟨t, rfl, rfl⟩]

private def spanPushoutMeasure {T S S' : Type v}
    [MeasurableSpace T] [MeasurableSpace S] [MeasurableSpace S']
    {N : LMP L T} {M : LMP L S} {M' : LMP L S'} {f : T → S} {g : T → S'}
    (hf : IsZigzagMorphism N M f) (hg : IsZigzagMorphism N M' g) (a : L) :
    Quot (spanPushoutRel f g) → Measure (Quot (spanPushoutRel f g)) :=
  Quot.lift
    (fun z ↦ match z with
      | Sum.inl s => (M.τ a s).map (Quot.mk (spanPushoutRel f g) ∘ Sum.inl)
      | Sum.inr s' => (M'.τ a s').map (Quot.mk (spanPushoutRel f g) ∘ Sum.inr))
    (by
      rintro _ _ ⟨t, rfl, rfl⟩; ext Q hQ
      have hm_inl : Measurable (Quot.mk (spanPushoutRel f g) ∘ Sum.inl) :=
        measurable_quot_mk.comp measurable_inl
      have hm_inr : Measurable (Quot.mk (spanPushoutRel f g) ∘ Sum.inr) :=
        measurable_quot_mk.comp measurable_inr
      rw [Measure.map_apply hm_inl hQ, Measure.map_apply hm_inr hQ,
        ← hf.measure_preimage a t _ (hm_inl hQ), ← hg.measure_preimage a t _ (hm_inr hQ),
        preimage_comp, preimage_comp, preimage_inl_eq_preimage_inr_of_quot f g Q])

private lemma spanPushoutMeasure_inl_apply {T S S' : Type v}
    [MeasurableSpace T] [MeasurableSpace S] [MeasurableSpace S']
    {N : LMP L T} {M : LMP L S} {M' : LMP L S'} {f : T → S} {g : T → S'}
    (hf : IsZigzagMorphism N M f) (hg : IsZigzagMorphism N M' g) (a : L) (s : S)
    (Q : Set (Quot (spanPushoutRel f g))) (hQ : MeasurableSet Q) :
    spanPushoutMeasure hf hg a (Quot.mk _ (Sum.inl s)) Q =
      M.τ a s ((Quot.mk (spanPushoutRel f g) ∘ Sum.inl) ⁻¹' Q) :=
  Measure.map_apply (measurable_quot_mk.comp measurable_inl) hQ

private lemma spanPushoutMeasure_inr_apply {T S S' : Type v}
    [MeasurableSpace T] [MeasurableSpace S] [MeasurableSpace S']
    {N : LMP L T} {M : LMP L S} {M' : LMP L S'} {f : T → S} {g : T → S'}
    (hf : IsZigzagMorphism N M f) (hg : IsZigzagMorphism N M' g) (a : L) (s' : S')
    (Q : Set (Quot (spanPushoutRel f g))) (hQ : MeasurableSet Q) :
    spanPushoutMeasure hf hg a (Quot.mk _ (Sum.inr s')) Q =
      M'.τ a s' ((Quot.mk (spanPushoutRel f g) ∘ Sum.inr) ⁻¹' Q) :=
  Measure.map_apply (measurable_quot_mk.comp measurable_inr) hQ

private def spanPushoutKernel {T S S' : Type v}
    [MeasurableSpace T] [MeasurableSpace S] [MeasurableSpace S']
    {N : LMP L T} {M : LMP L S} {M' : LMP L S'} {f : T → S} {g : T → S'}
    (hf : IsZigzagMorphism N M f) (hg : IsZigzagMorphism N M' g) (a : L) :
    Kernel (Quot (spanPushoutRel f g)) (Quot (spanPushoutRel f g)) where
  toFun := spanPushoutMeasure hf hg a
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun Q hQ ↦ ?_
    change Measurable ((fun u ↦ spanPushoutMeasure hf hg a u Q) ∘ Quot.mk (spanPushoutRel f g))
    refine measurable_fun_sum ?_ ?_
    · rw [show ((fun u ↦ spanPushoutMeasure hf hg a u Q) ∘ Quot.mk (spanPushoutRel f g)) ∘
          Sum.inl = fun s ↦ M.τ a s ((Quot.mk (spanPushoutRel f g) ∘ Sum.inl) ⁻¹' Q) from
        funext fun s ↦ spanPushoutMeasure_inl_apply hf hg a s Q hQ]
      exact (Measure.measurable_coe ((measurable_quot_mk.comp measurable_inl) hQ)).comp
        (M.τ a).measurable
    · rw [show ((fun u ↦ spanPushoutMeasure hf hg a u Q) ∘ Quot.mk (spanPushoutRel f g)) ∘
          Sum.inr = fun s' ↦ M'.τ a s' ((Quot.mk (spanPushoutRel f g) ∘ Sum.inr) ⁻¹' Q) from
        funext fun s' ↦ spanPushoutMeasure_inr_apply hf hg a s' Q hQ]
      exact (Measure.measurable_coe ((measurable_quot_mk.comp measurable_inr) hQ)).comp
        (M'.τ a).measurable

private lemma isSubprobabilityKernel_spanPushoutKernel {T S S' : Type v}
    [MeasurableSpace T] [MeasurableSpace S] [MeasurableSpace S']
    {N : LMP L T} {M : LMP L S} {M' : LMP L S'} {f : T → S} {g : T → S'}
    (hf : IsZigzagMorphism N M f) (hg : IsZigzagMorphism N M' g) (a : L) :
    IsSubprobabilityKernel (spanPushoutKernel hf hg a) := by
  rintro ⟨s | s'⟩
  · change spanPushoutMeasure hf hg a (Quot.mk _ (Sum.inl s)) Set.univ ≤ 1
    rw [spanPushoutMeasure_inl_apply hf hg a s Set.univ MeasurableSet.univ, preimage_univ]
    exact M.isSubprob a s
  · change spanPushoutMeasure hf hg a (Quot.mk _ (Sum.inr s')) Set.univ ≤ 1
    rw [spanPushoutMeasure_inr_apply hf hg a s' Set.univ MeasurableSet.univ, preimage_univ]
    exact M'.isSubprob a s'

private lemma surjective_quot_inl_of_surjective {T S S' : Type v} {f : T → S} {g : T → S'}
    (hg : Function.Surjective g) :
    Function.Surjective (Quot.mk (spanPushoutRel f g) ∘ Sum.inl) := by
  rintro ⟨s | s'⟩; · exact ⟨s, rfl⟩
  obtain ⟨t, rfl⟩ := hg s'; exact ⟨f t, Quot.sound ⟨t, rfl, rfl⟩⟩

private lemma surjective_quot_inr_of_surjective {T S S' : Type v} {f : T → S} {g : T → S'}
    (hf : Function.Surjective f) :
    Function.Surjective (Quot.mk (spanPushoutRel f g) ∘ Sum.inr) := by
  rintro ⟨s | s'⟩
  · obtain ⟨t, rfl⟩ := hf s; exact ⟨g t, (Quot.sound ⟨t, rfl, rfl⟩).symm⟩
  · exact ⟨s', rfl⟩

/-- **Bisimilarity implies behavioral equivalence**: every span `M ← T → M'` of zigzag morphisms
between labelled Markov processes can be completed to a cospan `M → U ← M'` of zigzag morphisms
(in fact, a commutative pushout square on the coinduced quotient of `M.carrier ⊕ M'.carrier`). -/
theorem AreBisimilar.areBehaviorallyEquivalent {M M' : LMPObj.{w, v} L}
    (h : AreBisimilar M M') : AreBehaviorallyEquivalent M M' := by
  rcases h with ⟨T, f, g, -⟩
  let U := Quot (spanPushoutRel f.toFun g.toFun)
  let NU : LMP L U := ⟨fun a ↦ spanPushoutKernel f.isZigzag g.isZigzag a,
    fun a ↦ isSubprobabilityKernel_spanPushoutKernel f.isZigzag g.isZigzag a⟩
  have h_inl : IsZigzagMorphism M.lmp NU (Quot.mk (spanPushoutRel f.toFun g.toFun) ∘ Sum.inl) :=
    ⟨measurable_quot_mk.comp measurable_inl,
      surjective_quot_inl_of_surjective g.isZigzag.surjective,
      fun a s Q hQ ↦ (spanPushoutMeasure_inl_apply f.isZigzag g.isZigzag a s Q hQ).symm⟩
  have h_inr : IsZigzagMorphism M'.lmp NU (Quot.mk (spanPushoutRel f.toFun g.toFun) ∘ Sum.inr) :=
    ⟨measurable_quot_mk.comp measurable_inr,
      surjective_quot_inr_of_surjective f.isZigzag.surjective,
      fun a s' Q hQ ↦ (spanPushoutMeasure_inr_apply f.isZigzag g.isZigzag a s' Q hQ).symm⟩
  exact ⟨⟨U, NU⟩, ⟨_, h_inl⟩, ⟨_, h_inr⟩, trivial⟩

/-- **Transitivity of behavioral equivalence**: if `M₁` is behaviorally equivalent to `M₂` and
`M₂` is behaviorally equivalent to `M₃`, then `M₁` is behaviorally equivalent to `M₃`. -/
theorem AreBehaviorallyEquivalent.trans {M₁ M₂ M₃ : LMPObj.{w, v} L}
    (h₁₂ : AreBehaviorallyEquivalent M₁ M₂) (h₂₃ : AreBehaviorallyEquivalent M₂ M₃) :
    AreBehaviorallyEquivalent M₁ M₃ := by
  rcases h₁₂, h₂₃ with ⟨⟨U₁, f₁, g₁, -⟩, ⟨U₂, f₂, g₂, -⟩⟩
  rcases AreBisimilar.areBehaviorallyEquivalent ⟨M₂, g₁, f₂, trivial⟩ with ⟨W, p₁, p₂, -⟩
  exact ⟨W, f₁ ≫ p₁, g₂ ≫ p₂, trivial⟩

/-- Behavioral equivalence is an equivalence relation on `LMPObj L`. -/
theorem equivalence_areBehaviorallyEquivalent :
    Equivalence (AreBehaviorallyEquivalent.{w, v} (L := L)) :=
  ⟨AreBehaviorallyEquivalent.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

end BisimilarityAndBehavioralEquivalence

end LabelledMarkovProcesses

end Papers.arxiv_1706_02801
