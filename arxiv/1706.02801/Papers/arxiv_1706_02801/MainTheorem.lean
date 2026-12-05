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

public import Mathlib.MeasureTheory.SetAlgebra
public import Papers.arxiv_1706_02801.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.PiSystem
import Papers.arxiv_1706_02801.FinitelyAdditive
import Papers.arxiv_1706_02801.RadonPreliminaries

/-!
# Semipullbacks of Radon Probability and Subprobability Kernels

This module formalizes the main kernel semipullback construction of Jan Pachl and Pedro Sánchez
Terraf, *"Semipullbacks of labelled Markov processes"* (`arXiv:1706.02801v4`), in Lean with standard
axioms.

Given a measurable space $(X, \Xi)$ and a cospan of Radon (sub)probability kernels
$(S_1, \Sigma_1, \mu_1) \xrightarrow{h_1} (S_0, \Sigma_0, \mu_0) \xleftarrow{h_2}
(S_2, \Sigma_2, \mu_2)$ whose target spaces $S_0, S_1, S_2$ are separable metric Borel spaces, we
establish:

1. **Definability, Borel measurability, and full-measure support of the set pullback**:
   for any Borel-generating set algebra $\mathcal{B}_0$ on a $T_1$ Borel space $S_0$, the
   complement of $S_3 = \{(x_1, x_2) \in S_1 \times S_2 \mid h_1(x_1) = h_2(x_2)\}$ decomposes as
   $\bigcup_{B_0 \in \mathcal{B}_0} h_1^{-1}(B_0) \times h_2^{-1}(S_0 \setminus B_0)$, proving
   $S_3 \in \Sigma_1 \widehat{\otimes} \Sigma_2$ when $S_0$ is separable metrizable (or
   second-countable) and $\widehat{\mu}(S_3) = 1$ whenever $\widehat{\mu}$ vanishes on those
   off-diagonal rectangles.
2. **Semipullbacks of Radon probability kernels**:
   constructing countable Borel-generating set algebras $\mathcal{B}_j$, pulling back the marginal
   probabilities to subalgebras $\mathfrak{A}_1, \mathfrak{A}_2 \subseteq \mathfrak{A}$ on $S_3$,
   verifying Strassen's disjointness bound $\nu_1^x(A_1) + \nu_2^x(A_2) \le 1$, extending
   measurably across $\mathsf{L}(\mathfrak{A})$ via the measurable positive Hahn--Banach theorem,
   extending to a Radon probability measure $\widehat{\mu}^x$ on $S_1 \times S_2$ concentrated on
   $S_3$, and verifying kernel measurability in $x \in X$ via Dynkin's $\pi$-$\lambda$ theorem.
3. **Semipullbacks of Radon subprobability kernels**:
   adjoining an isolated extra point at distance $1$ to each $S_j$ to lift Radon subprobability
   kernels and kernel morphisms to Radon probability kernels, applying the probability-kernel
   semipullback theorem, and restricting the resulting kernel back to $S_3$.

## Main declarations

- `Papers.arxiv_1706_02801.compl_cospanPullbackSet_eq_biUnion`
- `Papers.arxiv_1706_02801.measurableSet_cospanPullbackSet_of_secondCountable`
- `Papers.arxiv_1706_02801.measurableSet_cospanPullbackSet`
- `Papers.arxiv_1706_02801.measure_compl_cospanPullbackSet_eq_zero`
- `Papers.arxiv_1706_02801.measure_cospanPullbackSet_eq_one`
- `Papers.arxiv_1706_02801.exists_radonProbabilityKernel_semipullback`
- `Papers.arxiv_1706_02801.RadonProbSepMetricKernelObj.cospanPullbackObj`
- `Papers.arxiv_1706_02801.exists_cospanPullback_semipullback_radonProbSepMetricKernelObj`
- `Papers.arxiv_1706_02801.hasSemipullbacks_radonProbSepMetricKernelObj`
- `Papers.arxiv_1706_02801.exists_radonSubprobabilityKernel_semipullback`
- `Papers.arxiv_1706_02801.RadonSubprobSepMetricKernelObj.cospanPullbackObj`
- `Papers.arxiv_1706_02801.exists_cospanPullback_semipullback_radonSubprobSepMetricKernelObj`
- `Papers.arxiv_1706_02801.hasSemipullbacks_radonSubprobSepMetricKernelObj`
- `Papers.arxiv_1706_02801.exists_strict_radonSubprobabilityKernel_semipullback_real`

## Source correspondence

Source file: `Semipullback_LMCS.tex`

- Section 2, Theorem 2.2 (`\label{th:main}`, lines 387–398):
  `exists_radonSubprobabilityKernel_semipullback`,
  `exists_cospanPullback_semipullback_radonSubprobSepMetricKernelObj`,
  `hasSemipullbacks_radonSubprobSepMetricKernelObj`.
- Section 4 (`\label{sec:construction}`, lines 681–785):
  `exists_radonProbabilityKernel_semipullback`,
  `exists_cospanPullback_semipullback_radonProbSepMetricKernelObj`,
  `hasSemipullbacks_radonProbSepMetricKernelObj`.
- Section 4, Lemma 4.1 and Equation (4.1) (`\label{lem:definability-S_3}`,
  `\label{eq:definability-S_3}`, lines 750–772):
  `compl_cospanPullbackSet_eq_biUnion`, `measurableSet_cospanPullbackSet`,
  `measure_compl_cospanPullbackSet_eq_zero`, `measure_cospanPullbackSet_eq_one`.
- Section 4, subprobability reduction (lines 786–822): one-point metric extension and restriction
  to `cospanPullbackSet`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open TopologicalSpace
open scoped ENNReal Topology Cardinal

namespace Papers.arxiv_1706_02801

/-! ### Section 1: Definability, measurability, and full measure of `cospanPullbackSet` -/

section DefinabilityS3

/-- Any Borel-generating set algebra `ℬ₀` on a `T₁` Borel space `S₀` separates distinct points:
for `y₁ ≠ y₂`, there exists `B₀ ∈ ℬ₀` with `y₁ ∈ B₀` and `y₂ ∉ B₀`. -/
private lemma exists_mem_of_ne_of_generateFrom_eq
    {S₀ : Type*} [TopologicalSpace S₀] [T1Space S₀] [m₀ : MeasurableSpace S₀] [BorelSpace S₀]
    {ℬ₀ : Set (Set S₀)} (hℬ₀ : IsSetAlgebra ℬ₀)
    (hgen₀ : MeasurableSpace.generateFrom ℬ₀ = m₀)
    {y₁ y₂ : S₀} (hne : y₁ ≠ y₂) :
    ∃ B₀ ∈ ℬ₀, y₁ ∈ B₀ ∧ y₂ ∉ B₀ := by
  have hsing : @MeasurableSet S₀ m₀ {y₁} := isClosed_singleton.measurableSet
  have hnot_iff : ∃ B₀ ∈ ℬ₀, ¬ (y₁ ∈ B₀ ↔ y₂ ∈ B₀) := by
    by_contra! hall
    let mSep : MeasurableSpace S₀ :=
      { MeasurableSet' := fun E ↦ y₁ ∈ E ↔ y₂ ∈ E
        measurableSet_empty := by simp
        measurableSet_compl := fun E hE ↦ not_congr hE
        measurableSet_iUnion := fun f hf ↦ by simp only [mem_iUnion, hf] }
    have hle : m₀ ≤ mSep := by
      rw [← hgen₀]
      exact MeasurableSpace.generateFrom_le fun B₀ hB₀ ↦ hall B₀ hB₀
    have hy₂ : y₂ ∈ ({y₁} : Set S₀) := (hle ({y₁} : Set S₀) hsing).mp (mem_singleton y₁)
    exact hne (mem_singleton_iff.mp hy₂).symm
  obtain ⟨B₀, hB₀, hsep⟩ := hnot_iff
  by_cases hy₁ : y₁ ∈ B₀
  · exact ⟨B₀, hB₀, hy₁, fun hy₂ ↦ hsep ⟨fun _ ↦ hy₂, fun _ ↦ hy₁⟩⟩
  · have hy₂ : y₂ ∈ B₀ := by
      by_contra hy₂
      exact hsep ⟨fun h ↦ (hy₁ h).elim, fun h ↦ (hy₂ h).elim⟩
    exact ⟨B₀ᶜ, hℬ₀.compl_mem hB₀, hy₁, not_not.mpr hy₂⟩

/-- Off-diagonal rectangle decomposition of the complement of `cospanPullbackSet h₁ h₂`:
for any `T₁` Borel space `S₀` and any Borel-generating set algebra `ℬ₀` on `S₀`,
`(cospanPullbackSet h₁ h₂)ᶜ = ⋃ B₀ ∈ ℬ₀, (h₁ ⁻¹' B₀) ×ˢ (h₂ ⁻¹' B₀ᶜ)`. -/
theorem compl_cospanPullbackSet_eq_biUnion
    {S₁ S₀ S₂ : Type*} [TopologicalSpace S₀] [T1Space S₀] [MeasurableSpace S₀] [BorelSpace S₀]
    (h₁ : S₁ → S₀) (h₂ : S₂ → S₀) {ℬ₀ : Set (Set S₀)}
    (hℬ₀ : IsSetAlgebra ℬ₀)
    (hgen₀ : MeasurableSpace.generateFrom ℬ₀ = ‹MeasurableSpace S₀›) :
    (cospanPullbackSet h₁ h₂)ᶜ = ⋃ B₀ ∈ ℬ₀, (h₁ ⁻¹' B₀) ×ˢ (h₂ ⁻¹' B₀ᶜ) := by
  ext ⟨x₁, x₂⟩
  simp only [mem_compl_iff, mem_cospanPullbackSet_iff, mem_iUnion, mem_prod, mem_preimage]
  constructor
  · intro hne
    obtain ⟨B₀, hB₀, hx₁, hx₂⟩ := exists_mem_of_ne_of_generateFrom_eq hℬ₀ hgen₀ hne
    exact ⟨B₀, hB₀, hx₁, hx₂⟩
  · rintro ⟨B₀, -, hx₁, hx₂⟩ heq
    exact hx₂ (heq ▸ hx₁)

/-- Countable Borel-generating set algebra on any second-countable Borel space. -/
private lemma exists_countable_setAlgebra_generateFrom
    (S : Type*) [TopologicalSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] :
    ∃ ℬ : Set (Set S), IsSetAlgebra ℬ ∧ ℬ.Countable ∧
      (∀ B ∈ ℬ, MeasurableSet B) ∧
      MeasurableSpace.generateFrom ℬ = ‹MeasurableSpace S› := by
  obtain ⟨b, hb_count, -, hb_basis⟩ := TopologicalSpace.exists_countable_basis S
  let ℬ : Set (Set S) := generateSetAlgebra b
  refine ⟨ℬ, isSetAlgebra_generateSetAlgebra, countable_generateSetAlgebra hb_count, ?_, ?_⟩
  · exact IsSetAlgebra.generateSetAlgebra_subset
      (fun U hU ↦ (hb_basis.isOpen hU).measurableSet) isSetAlgebra_measurableSet
  · rw [generateFrom_generateSetAlgebra_eq, BorelSpace.measurable_eq (α := S),
      hb_basis.borel_eq_generateFrom]

/-- In any product `S₁ × S₂` of measurable spaces, `cospanPullbackSet h₁ h₂` is measurable whenever
`h₁` and `h₂` are measurable maps into a second-countable `T₁` Borel space `S₀`. -/
theorem measurableSet_cospanPullbackSet_of_secondCountable
    {S₁ S₀ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    [TopologicalSpace S₀] [T1Space S₀] [SecondCountableTopology S₀]
    [MeasurableSpace S₀] [BorelSpace S₀]
    {h₁ : S₁ → S₀} {h₂ : S₂ → S₀} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) :
    MeasurableSet (cospanPullbackSet h₁ h₂) := by
  obtain ⟨ℬ₀, hℬ₀, hcount₀, hmeas₀, hgen₀⟩ := exists_countable_setAlgebra_generateFrom S₀
  rw [← MeasurableSet.compl_iff, compl_cospanPullbackSet_eq_biUnion h₁ h₂ hℬ₀ hgen₀]
  exact MeasurableSet.biUnion hcount₀ fun B₀ hB₀ ↦
    (hh₁ (hmeas₀ B₀ hB₀)).prod (hh₂ (hmeas₀ B₀ hB₀).compl)

/-- In any product `S₁ × S₂` of measurable spaces, `cospanPullbackSet h₁ h₂` is a measurable subset
of `S₁ × S₂` whenever `S₀` is a separable metric Borel space and `h₁`, `h₂` are measurable. -/
theorem measurableSet_cospanPullbackSet
    {S₁ S₀ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    [MetricSpace S₀] [SeparableSpace S₀] [MeasurableSpace S₀] [BorelSpace S₀]
    {h₁ : S₁ → S₀} {h₂ : S₂ → S₀} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) :
    MeasurableSet (cospanPullbackSet h₁ h₂) := by
  have : SecondCountableTopology S₀ := UniformSpace.secondCountable_of_separable S₀
  exact measurableSet_cospanPullbackSet_of_secondCountable hh₁ hh₂

/-- If a measure `μHat` on `S₁ × S₂` vanishes on all off-diagonal rectangles
`(h₁ ⁻¹' B₀) ×ˢ (h₂ ⁻¹' B₀ᶜ)` for `B₀` in a countable Borel-generating set algebra `ℬ₀` on a
`T₁` Borel space `S₀`, then `μHat (cospanPullbackSet h₁ h₂)ᶜ = 0`. -/
theorem measure_compl_cospanPullbackSet_eq_zero
    {S₁ S₀ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    [TopologicalSpace S₀] [T1Space S₀] [MeasurableSpace S₀] [BorelSpace S₀]
    {h₁ : S₁ → S₀} {h₂ : S₂ → S₀} {ℬ₀ : Set (Set S₀)}
    (hℬ₀ : IsSetAlgebra ℬ₀) (hcount₀ : ℬ₀.Countable)
    (hgen₀ : MeasurableSpace.generateFrom ℬ₀ = ‹MeasurableSpace S₀›)
    {μHat : Measure (S₁ × S₂)}
    (hzero : ∀ B₀ ∈ ℬ₀, μHat ((h₁ ⁻¹' B₀) ×ˢ (h₂ ⁻¹' B₀ᶜ)) = 0) :
    μHat (cospanPullbackSet h₁ h₂)ᶜ = 0 := by
  rw [compl_cospanPullbackSet_eq_biUnion h₁ h₂ hℬ₀ hgen₀]
  exact (measure_biUnion_null_iff hcount₀).mpr hzero

/-- Under the hypotheses of `measure_compl_cospanPullbackSet_eq_zero`, if `h₁` and `h₂` are
measurable and `μHat Set.univ = 1`, then `μHat (cospanPullbackSet h₁ h₂) = 1`. -/
theorem measure_cospanPullbackSet_eq_one
    {S₁ S₀ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    [TopologicalSpace S₀] [T1Space S₀] [MeasurableSpace S₀] [BorelSpace S₀]
    {h₁ : S₁ → S₀} {h₂ : S₂ → S₀} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {ℬ₀ : Set (Set S₀)} (hℬ₀ : IsSetAlgebra ℬ₀) (hcount₀ : ℬ₀.Countable)
    (hgen₀ : MeasurableSpace.generateFrom ℬ₀ = ‹MeasurableSpace S₀›)
    {μHat : Measure (S₁ × S₂)} (hμHat_univ : μHat Set.univ = 1)
    (hzero : ∀ B₀ ∈ ℬ₀, μHat ((h₁ ⁻¹' B₀) ×ˢ (h₂ ⁻¹' B₀ᶜ)) = 0) :
    μHat (cospanPullbackSet h₁ h₂) = 1 := by
  have : IsProbabilityMeasure μHat := ⟨hμHat_univ⟩
  have hcompl_meas : MeasurableSet (cospanPullbackSet h₁ h₂)ᶜ := by
    rw [compl_cospanPullbackSet_eq_biUnion h₁ h₂ hℬ₀ hgen₀]
    refine MeasurableSet.biUnion hcount₀ fun B₀ hB₀ ↦ ?_
    have hB₀_meas : MeasurableSet B₀ := by
      rw [← hgen₀]
      exact measurableSet_generateFrom hB₀
    exact (hh₁ hB₀_meas).prod (hh₂ hB₀_meas.compl)
  exact (prob_compl_eq_zero_iff hcompl_meas.of_compl).mp
    (measure_compl_cospanPullbackSet_eq_zero hℬ₀ hcount₀ hgen₀ hzero)

end DefinabilityS3

/-! ### Section 2: Semipullback construction for Radon probability kernels -/

section ProbabilityKernelSemipullback

/-- Preimages of an algebra of sets `ℬ` under any map `g : α → β` form an algebra of sets on `α`. -/
private lemma isSetAlgebra_image_preimage {α β : Type*} {ℬ : Set (Set β)}
    (hℬ : IsSetAlgebra ℬ) (g : α → β) :
    IsSetAlgebra ((g ⁻¹' ·) '' ℬ) where
  empty_mem := ⟨∅, hℬ.empty_mem, preimage_empty⟩
  compl_mem := by
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨Bᶜ, hℬ.compl_mem hB, rfl⟩
  union_mem := by
    rintro _ _ ⟨B₁, hB₁, rfl⟩ ⟨B₂, hB₂, rfl⟩
    exact ⟨B₁ ∪ B₂, hℬ.union_mem hB₁ hB₂, rfl⟩

/-- Trace identity `{B ∩ S₃ | B ∈ ℬ₁ ⊗ ℬ₂} = generateSetAlgebra (𝔄₁ ∪ 𝔄₂)` on any subset
`S₃ ⊆ S₁ × S₂` with coordinate restrictions `k₁ = Prod.fst ∘ Subtype.val` and
`k₂ = Prod.snd ∘ Subtype.val`. -/
private lemma trace_prodSetAlgebra_eq_generateSetAlgebra {S₁ S₂ : Type*}
    {ℬ₁ : Set (Set S₁)} {ℬ₂ : Set (Set S₂)}
    (hℬ₁ : IsSetAlgebra ℬ₁) (hℬ₂ : IsSetAlgebra ℬ₂) (S₃ : Set (S₁ × S₂)) :
    ((Subtype.val : S₃ → S₁ × S₂) ⁻¹' ·) '' prodSetAlgebra ℬ₁ ℬ₂ =
      generateSetAlgebra
        ((((Prod.fst ∘ (Subtype.val : S₃ → S₁ × S₂)) ⁻¹' ·) '' ℬ₁) ∪
          (((Prod.snd ∘ (Subtype.val : S₃ → S₁ × S₂)) ⁻¹' ·) '' ℬ₂)) := by
  let 𝔄₁₂ := (((Prod.fst ∘ (Subtype.val : S₃ → S₁ × S₂)) ⁻¹' ·) '' ℬ₁) ∪
    (((Prod.snd ∘ (Subtype.val : S₃ → S₁ × S₂)) ⁻¹' ·) '' ℬ₂)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨B, hB, rfl⟩
    rw [prodSetAlgebra_eq_generateSetAlgebra hℬ₁ hℬ₂] at hB
    have hpre_alg : IsSetAlgebra
        {C : Set (S₁ × S₂) | (Subtype.val : S₃ → S₁ × S₂) ⁻¹' C ∈ generateSetAlgebra 𝔄₁₂} :=
      isSetAlgebra_generateSetAlgebra.preimage Subtype.val
    refine IsSetAlgebra.generateSetAlgebra_subset ?_ hpre_alg hB
    rintro C (⟨B₁, hB₁, rfl⟩ | ⟨B₂, hB₂, rfl⟩)
    · exact self_subset_generateSetAlgebra (Or.inl ⟨B₁, hB₁, rfl⟩)
    · exact self_subset_generateSetAlgebra (Or.inr ⟨B₂, hB₂, rfl⟩)
  · refine IsSetAlgebra.generateSetAlgebra_subset ?_
      (isSetAlgebra_image_preimage (isSetAlgebra_prodSetAlgebra hℬ₁ hℬ₂) Subtype.val)
    rintro A (⟨B₁, hB₁, rfl⟩ | ⟨B₂, hB₂, rfl⟩)
    · exact ⟨Prod.fst ⁻¹' B₁, fst_preimage_mem_prodSetAlgebra hℬ₂ hB₁, rfl⟩
    · exact ⟨Prod.snd ⁻¹' B₂, snd_preimage_mem_prodSetAlgebra hℬ₁ hB₂, rfl⟩

/-- Transport a probability measure across an equality of `MeasurableSpace` instances while
preserving evaluations on all subsets. -/
private lemma cast_probMeasure_of_eq {α : Type*} {m₁ m₂ : MeasurableSpace α} (hm : m₁ = m₂)
    (μ : @Measure α m₁) (hprob : @IsProbabilityMeasure α m₁ μ) :
    ∃ ν : @Measure α m₂, @IsProbabilityMeasure α m₂ ν ∧ ∀ s : Set α, ν s = μ s := by
  subst hm
  exact ⟨μ, hprob, fun _ ↦ rfl⟩

/-- Two probability measures agreeing on a generating `π`-system are equal. -/
private lemma probMeasure_ext_of_generateFrom {α : Type*} [m : MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {𝒞 : Set (Set α)} (hgen : m = MeasurableSpace.generateFrom 𝒞) (hpi : IsPiSystem 𝒞)
    (heq : ∀ B ∈ 𝒞, μ B = ν B) :
    μ = ν := by
  ext E hE
  refine MeasurableSpace.induction_on_inter hgen hpi (by simp) heq ?_ ?_ E hE
  · intro A hA ih
    rw [prob_compl_eq_one_sub hA, prob_compl_eq_one_sub hA, ih]
  · intro f hdisj hf ih
    rw [measure_iUnion hdisj hf, measure_iUnion hdisj hf]
    simp_rw [ih]

/-- Pullback of a probability kernel's `ℝ`-valued fiber measure along a surjective map `k : S₃ → S`
to a set algebra `(k ⁻¹' ·) '' ℬ` on `S₃`. -/
private def pullbackRealAddContent {S₃ S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    {ℬ : Set (Set S)} (hℬ : IsSetAlgebra ℬ) (hℬ_meas : ∀ B ∈ ℬ, MeasurableSet B)
    {k : S₃ → S} (hk_surj : Function.Surjective k) :
    AddContent ℝ ((k ⁻¹' ·) '' ℬ) :=
  (isSetAlgebra_image_preimage hℬ k).isSetRing.addContent_of_union
    (fun A ↦ (μ (k '' A)).toReal)
    (by simp)
    (by
      rintro _ _ ⟨B₁, hB₁, rfl⟩ ⟨B₂, hB₂, rfl⟩ hdisj
      have hdisjB : Disjoint B₁ B₂ := by
        refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
        obtain ⟨p, rfl⟩ := hk_surj y
        exact Set.disjoint_left.mp hdisj hy₁ hy₂
      rw [image_union, hk_surj.image_preimage, hk_surj.image_preimage,
        measure_union hdisjB (hℬ_meas B₂ hB₂),
        ENNReal.toReal_add (measure_ne_top μ B₁) (measure_ne_top μ B₂)])

private lemma pullbackRealAddContent_preimage {S₃ S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    {ℬ : Set (Set S)} (hℬ : IsSetAlgebra ℬ) (hℬ_meas : ∀ B ∈ ℬ, MeasurableSet B)
    {k : S₃ → S} (hk_surj : Function.Surjective k) (B : Set S) :
    pullbackRealAddContent μ hℬ hℬ_meas hk_surj (k ⁻¹' B) = (μ B).toReal := by
  change (μ (k '' (k ⁻¹' B))).toReal = (μ B).toReal
  rw [hk_surj.image_preimage]

/-- **Semipullback theorem for Radon probability kernels**: given a measurable space `X`, separable
metric Borel spaces `S₀, S₁, S₂`, Radon probability kernels `μ₀, μ₁, μ₂` from `X`, and kernel
morphisms `h₁ : S₁ → S₀`, `h₂ : S₂ → S₀`, the set-theoretic pullback `cospanPullbackSet h₁ h₂` is a
measurable subset of `S₁ × S₂` and carries a Radon probability kernel `μ₃` for which the natural
projections `cospanPullbackFst h₁ h₂` and `cospanPullbackSnd h₁ h₂` are kernel morphisms to `μ₁`
and `μ₂`. -/
theorem exists_radonProbabilityKernel_semipullback
    {X S₀ S₁ S₂ : Type*} [MeasurableSpace X]
    [MetricSpace S₀] [SeparableSpace S₀] [MeasurableSpace S₀] [BorelSpace S₀]
    [MetricSpace S₁] [SeparableSpace S₁] [MeasurableSpace S₁] [BorelSpace S₁]
    [MetricSpace S₂] [SeparableSpace S₂] [MeasurableSpace S₂] [BorelSpace S₂]
    {μ₀ : Kernel X S₀} {μ₁ : Kernel X S₁} {μ₂ : Kernel X S₂}
    (hμ₀ : IsRadonProbabilityKernel μ₀)
    (hμ₁ : IsRadonProbabilityKernel μ₁)
    (hμ₂ : IsRadonProbabilityKernel μ₂)
    {h₁ : S₁ → S₀} {h₂ : S₂ → S₀}
    (hh₁ : IsKernelMorphism μ₁ μ₀ h₁)
    (hh₂ : IsKernelMorphism μ₂ μ₀ h₂) :
    MeasurableSet (cospanPullbackSet h₁ h₂) ∧
      ∃ μ₃ : Kernel X (cospanPullbackSet h₁ h₂),
        IsRadonProbabilityKernel μ₃ ∧
        IsKernelMorphism μ₃ μ₁ (cospanPullbackFst h₁ h₂) ∧
        IsKernelMorphism μ₃ μ₂ (cospanPullbackSnd h₁ h₂) ∧
        h₁ ∘ cospanPullbackFst h₁ h₂ = h₂ ∘ cospanPullbackSnd h₁ h₂ := by
  have hS₃_meas : MeasurableSet (cospanPullbackSet h₁ h₂) :=
    measurableSet_cospanPullbackSet hh₁.measurable hh₂.measurable
  refine ⟨hS₃_meas, ?_⟩
  let S₃ := cospanPullbackSet h₁ h₂
  let k₁ : S₃ → S₁ := cospanPullbackFst h₁ h₂
  let k₂ : S₃ → S₂ := cospanPullbackSnd h₁ h₂
  have hk₁_meas : Measurable k₁ := measurable_cospanPullbackFst h₁ h₂
  have hk₂_meas : Measurable k₂ := measurable_cospanPullbackSnd h₁ h₂
  have hk₁_surj : Function.Surjective k₁ := surjective_cospanPullbackFst hh₂.surjective
  have hk₂_surj : Function.Surjective k₂ := surjective_cospanPullbackSnd hh₁.surjective
  have : SeparableSpace S₃ := separableSpace_cospanPullbackSet h₁ h₂
  have : BorelSpace S₃ := borelSpace_cospanPullbackSet h₁ h₂
  rcases isEmpty_or_nonempty X with hX_empty | hX_ne
  · refine ⟨(0 : Kernel X S₃), ?_, ?_, ?_, cospanPullback_comm h₁ h₂⟩
    · rw [isRadonProbabilityKernel_iff]
      exact ⟨inferInstance, isRadonKernel_zero⟩
    · rw [isKernelMorphism_iff]
      exact ⟨hk₁_meas, hk₁_surj, fun x ↦ hX_empty.elim x⟩
    · rw [isKernelMorphism_iff]
      exact ⟨hk₂_meas, hk₂_surj, fun x ↦ hX_empty.elim x⟩
  · obtain ⟨x₀⟩ := hX_ne
    have hMk₀ : IsMarkovKernel μ₀ := (isRadonProbabilityKernel_iff.mp hμ₀).1
    have hMk₁ : IsMarkovKernel μ₁ := (isRadonProbabilityKernel_iff.mp hμ₁).1
    have hMk₂ : IsMarkovKernel μ₂ := (isRadonProbabilityKernel_iff.mp hμ₂).1
    have hRad₀ : IsRadonKernel μ₀ := (isRadonProbabilityKernel_iff.mp hμ₀).2
    have hRad₁ : IsRadonKernel μ₁ := (isRadonProbabilityKernel_iff.mp hμ₁).2
    have hRad₂ : IsRadonKernel μ₂ := (isRadonProbabilityKernel_iff.mp hμ₂).2
    have hne₀ : Nonempty S₀ := nonempty_of_isProbabilityMeasure (μ₀ x₀)
    have hne₃ : Nonempty S₃ := by
      obtain ⟨y₀⟩ := hne₀
      obtain ⟨s₁, hs₁⟩ := hh₁.surjective y₀
      obtain ⟨s₂, hs₂⟩ := hh₂.surjective y₀
      exact ⟨⟨(s₁, s₂), hs₁.trans hs₂.symm⟩⟩
    have : SecondCountableTopology S₀ := UniformSpace.secondCountable_of_separable S₀
    have : SecondCountableTopology S₁ := UniformSpace.secondCountable_of_separable S₁
    have : SecondCountableTopology S₂ := UniformSpace.secondCountable_of_separable S₂
    -- Step 1: Countable Borel-generating set algebras `ℬ₀`, `ℬ₁`, `ℬ₂`.
    obtain ⟨b₀, hb₀_count, -, hb₀_basis⟩ := TopologicalSpace.exists_countable_basis S₀
    obtain ⟨b₁, hb₁_count, -, hb₁_basis⟩ := TopologicalSpace.exists_countable_basis S₁
    obtain ⟨b₂, hb₂_count, -, hb₂_basis⟩ := TopologicalSpace.exists_countable_basis S₂
    let ℬ₀ : Set (Set S₀) := generateSetAlgebra b₀
    let ℬ₁ : Set (Set S₁) := generateSetAlgebra (b₁ ∪ (h₁ ⁻¹' ·) '' ℬ₀)
    let ℬ₂ : Set (Set S₂) := generateSetAlgebra (b₂ ∪ (h₂ ⁻¹' ·) '' ℬ₀)
    have hℬ₀ : IsSetAlgebra ℬ₀ := isSetAlgebra_generateSetAlgebra
    have hℬ₁ : IsSetAlgebra ℬ₁ := isSetAlgebra_generateSetAlgebra
    have hℬ₂ : IsSetAlgebra ℬ₂ := isSetAlgebra_generateSetAlgebra
    have hℬ₀_count : ℬ₀.Countable := countable_generateSetAlgebra hb₀_count
    have hℬ₁_count : ℬ₁.Countable :=
      countable_generateSetAlgebra (hb₁_count.union (hℬ₀_count.image _))
    have hℬ₂_count : ℬ₂.Countable :=
      countable_generateSetAlgebra (hb₂_count.union (hℬ₀_count.image _))
    have hℬ₀_meas : ∀ B ∈ ℬ₀, MeasurableSet B :=
      IsSetAlgebra.generateSetAlgebra_subset
        (fun U hU ↦ (hb₀_basis.isOpen hU).measurableSet) isSetAlgebra_measurableSet
    have hℬ₁_pre : ∀ B₀ ∈ ℬ₀, h₁ ⁻¹' B₀ ∈ ℬ₁ :=
      fun B₀ hB₀ ↦ self_subset_generateSetAlgebra (Or.inr ⟨B₀, hB₀, rfl⟩)
    have hℬ₂_pre : ∀ B₀ ∈ ℬ₀, h₂ ⁻¹' B₀ ∈ ℬ₂ :=
      fun B₀ hB₀ ↦ self_subset_generateSetAlgebra (Or.inr ⟨B₀, hB₀, rfl⟩)
    have hℬ₁_meas : ∀ B ∈ ℬ₁, MeasurableSet B := by
      refine IsSetAlgebra.generateSetAlgebra_subset ?_ isSetAlgebra_measurableSet
      rintro U (hU | ⟨B₀, hB₀, rfl⟩)
      · exact (hb₁_basis.isOpen hU).measurableSet
      · exact hh₁.measurable (hℬ₀_meas B₀ hB₀)
    have hℬ₂_meas : ∀ B ∈ ℬ₂, MeasurableSet B := by
      refine IsSetAlgebra.generateSetAlgebra_subset ?_ isSetAlgebra_measurableSet
      rintro U (hU | ⟨B₀, hB₀, rfl⟩)
      · exact (hb₂_basis.isOpen hU).measurableSet
      · exact hh₂.measurable (hℬ₀_meas B₀ hB₀)
    have hgen₀ : MeasurableSpace.generateFrom ℬ₀ = ‹MeasurableSpace S₀› := by
      rw [generateFrom_generateSetAlgebra_eq, BorelSpace.measurable_eq (α := S₀),
        hb₀_basis.borel_eq_generateFrom]
    have hgen₁ : MeasurableSpace.generateFrom ℬ₁ = ‹MeasurableSpace S₁› := by
      refine le_antisymm (MeasurableSpace.generateFrom_le hℬ₁_meas) ?_
      rw [BorelSpace.measurable_eq (α := S₁), hb₁_basis.borel_eq_generateFrom,
        generateFrom_generateSetAlgebra_eq]
      exact MeasurableSpace.generateFrom_mono subset_union_left
    have hgen₂ : MeasurableSpace.generateFrom ℬ₂ = ‹MeasurableSpace S₂› := by
      refine le_antisymm (MeasurableSpace.generateFrom_le hℬ₂_meas) ?_
      rw [BorelSpace.measurable_eq (α := S₂), hb₂_basis.borel_eq_generateFrom,
        generateFrom_generateSetAlgebra_eq]
      exact MeasurableSpace.generateFrom_mono subset_union_left
    -- Step 2: Trace set algebras `𝔄₁`, `𝔄₂`, and `𝔄 = generateSetAlgebra (𝔄₁ ∪ 𝔄₂)` on `S₃`.
    let 𝔄₁ : Set (Set S₃) := (k₁ ⁻¹' ·) '' ℬ₁
    let 𝔄₂ : Set (Set S₃) := (k₂ ⁻¹' ·) '' ℬ₂
    let 𝔄 : Set (Set S₃) := ((Subtype.val : S₃ → S₁ × S₂) ⁻¹' ·) '' prodSetAlgebra ℬ₁ ℬ₂
    have h𝔄_eq_gen : 𝔄 = generateSetAlgebra (𝔄₁ ∪ 𝔄₂) :=
      trace_prodSetAlgebra_eq_generateSetAlgebra hℬ₁ hℬ₂ S₃
    have h𝔄₁ : IsSetAlgebra 𝔄₁ := isSetAlgebra_image_preimage hℬ₁ k₁
    have h𝔄₂ : IsSetAlgebra 𝔄₂ := isSetAlgebra_image_preimage hℬ₂ k₂
    have h𝔄 : IsSetAlgebra 𝔄 :=
      isSetAlgebra_image_preimage (isSetAlgebra_prodSetAlgebra hℬ₁ hℬ₂) Subtype.val
    have hsub₁ : 𝔄₁ ⊆ 𝔄 :=
      h𝔄_eq_gen ▸ subset_union_left.trans self_subset_generateSetAlgebra
    have hsub₂ : 𝔄₂ ⊆ 𝔄 :=
      h𝔄_eq_gen ▸ subset_union_right.trans self_subset_generateSetAlgebra
    have h𝔄_count : 𝔄.Countable :=
      (countable_prodSetAlgebra hℬ₁ hℬ₂ hℬ₁_count hℬ₂_count).image _
    have hm_prod : MeasurableSpace.generateFrom (prodSetAlgebra ℬ₁ ℬ₂) =
        Prod.instMeasurableSpace := by
      rw [generateFrom_prodSetAlgebra hℬ₁ hℬ₂, hgen₁, hgen₂]
    have hgen_𝔄 : (inferInstance : MeasurableSpace S₃) = MeasurableSpace.generateFrom 𝔄 := by
      change Prod.instMeasurableSpace.comap (Subtype.val : S₃ → S₁ × S₂) = _
      rw [← hm_prod, MeasurableSpace.comap_generateFrom]
    -- Step 3: Finitely additive contents `ν₁ x` on `𝔄₁` and `ν₂ x` on `𝔄₂`.
    let ν₁ : X → AddContent ℝ 𝔄₁ := fun x ↦
      pullbackRealAddContent (μ₁ x) hℬ₁ hℬ₁_meas hk₁_surj
    let ν₂ : X → AddContent ℝ 𝔄₂ := fun x ↦
      pullbackRealAddContent (μ₂ x) hℬ₂ hℬ₂_meas hk₂_surj
    have hν₁_apply : ∀ (x : X) (B₁ : Set S₁),
        ν₁ x (k₁ ⁻¹' B₁) = (μ₁ x B₁).toReal :=
      fun x B₁ ↦ pullbackRealAddContent_preimage (μ₁ x) hℬ₁ hℬ₁_meas hk₁_surj B₁
    have hν₂_apply : ∀ (x : X) (B₂ : Set S₂),
        ν₂ x (k₂ ⁻¹' B₂) = (μ₂ x B₂).toReal :=
      fun x B₂ ↦ pullbackRealAddContent_preimage (μ₂ x) hℬ₂ hℬ₂_meas hk₂_surj B₂
    have hν₁_nonneg : ∀ (x : X), ∀ A₁ ∈ 𝔄₁, 0 ≤ ν₁ x A₁ := by
      rintro x _ ⟨B₁, -, rfl⟩
      rw [hν₁_apply x B₁]
      exact ENNReal.toReal_nonneg
    have hν₂_nonneg : ∀ (x : X), ∀ A₂ ∈ 𝔄₂, 0 ≤ ν₂ x A₂ := by
      rintro x _ ⟨B₂, -, rfl⟩
      rw [hν₂_apply x B₂]
      exact ENNReal.toReal_nonneg
    have hν₁_univ : ∀ x : X, ν₁ x Set.univ = 1 := fun x ↦ by
      rw [show (Set.univ : Set S₃) = k₁ ⁻¹' Set.univ from rfl, hν₁_apply x Set.univ]
      simp
    have hν₂_univ : ∀ x : X, ν₂ x Set.univ = 1 := fun x ↦ by
      rw [show (Set.univ : Set S₃) = k₂ ⁻¹' Set.univ from rfl, hν₂_apply x Set.univ]
      simp
    have hν₁_meas : ∀ A₁ ∈ 𝔄₁, Measurable fun x ↦ ν₁ x A₁ := by
      rintro _ ⟨B₁, hB₁, rfl⟩
      have hfn : (fun x ↦ ν₁ x (k₁ ⁻¹' B₁)) = fun x ↦ (μ₁ x B₁).toReal :=
        funext fun x ↦ hν₁_apply x B₁
      rw [hfn]
      exact (Kernel.measurable_coe μ₁ (hℬ₁_meas B₁ hB₁)).ennreal_toReal
    have hν₂_meas : ∀ A₂ ∈ 𝔄₂, Measurable fun x ↦ ν₂ x A₂ := by
      rintro _ ⟨B₂, hB₂, rfl⟩
      have hfn : (fun x ↦ ν₂ x (k₂ ⁻¹' B₂)) = fun x ↦ (μ₂ x B₂).toReal :=
        funext fun x ↦ hν₂_apply x B₂
      rw [hfn]
      exact (Kernel.measurable_coe μ₂ (hℬ₂_meas B₂ hB₂)).ennreal_toReal
    -- Step 4: Disjoint bound `ν₁ x A₁ + ν₂ x A₂ ≤ 1` via Borel inner-measure pushforward.
    have hdisj_le : ∀ (x : X), ∀ A₁ ∈ 𝔄₁, ∀ A₂ ∈ 𝔄₂, Disjoint A₁ A₂ →
        ν₁ x A₁ + ν₂ x A₂ ≤ 1 := by
      rintro x _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hdisj
      rw [hν₁_apply x B₁, hν₂_apply x B₂]
      have hdisj_img : Disjoint (h₁ '' B₁) (h₂ '' B₂) := by
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hs₂_eq⟩
        let p : S₃ := ⟨(s₁, s₂), hs₂_eq.symm⟩
        exact (Set.disjoint_left.mp hdisj) (a := p) hs₁ hs₂
      obtain ⟨D₁, hD₁_meas, hD₁_sub, hD₁_ge⟩ :=
        exists_measurableSet_subset_image_measure_ge (hRad₁.isRadonBorelMeasure x)
          (hRad₀.isRadonBorelMeasure x) hh₁.measurable (hh₁.measure_preimage x) (hℬ₁_meas B₁ hB₁)
      obtain ⟨D₂, hD₂_meas, hD₂_sub, hD₂_ge⟩ :=
        exists_measurableSet_subset_image_measure_ge (hRad₂.isRadonBorelMeasure x)
          (hRad₀.isRadonBorelMeasure x) hh₂.measurable (hh₂.measure_preimage x) (hℬ₂_meas B₂ hB₂)
      have hdisjD : Disjoint D₁ D₂ := hdisj_img.mono hD₁_sub hD₂_sub
      have hle_enn : μ₁ x B₁ + μ₂ x B₂ ≤ 1 := by
        calc
          μ₁ x B₁ + μ₂ x B₂ ≤ μ₀ x D₁ + μ₀ x D₂ := add_le_add hD₁_ge hD₂_ge
          _ = μ₀ x (D₁ ∪ D₂) := (measure_union hdisjD hD₂_meas).symm
          _ ≤ μ₀ x Set.univ := measure_mono (subset_univ _)
          _ = 1 := measure_univ
      rw [← ENNReal.toReal_add (measure_ne_top (μ₁ x) B₁) (measure_ne_top (μ₂ x) B₂)]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle_enn
    -- Step 5: Pointwise common extension `ν_choice x` and measurable functional `Ψ` on `W`.
    choose ν_choice hν_choice_bounds hν_choice_ext₁ hν_choice_ext₂ using fun x : X ↦
      exists_addContent_extension_of_disjoint_add_le_one h𝔄 h𝔄₁ h𝔄₂ hsub₁ hsub₂
        (ν₁ x) (ν₂ x) (hν₁_nonneg x) (hν₂_nonneg x) (hν₁_univ x) (hν₂_univ x) (hdisj_le x)
    let V : Submodule ℝ (lp (fun _ : S₃ ↦ ℝ) ∞) := simpleSubmodule 𝔄 h𝔄
    let W₁ : Submodule ℝ (lp (fun _ : S₃ ↦ ℝ) ∞) := simpleSubmodule 𝔄₁ h𝔄₁
    let W₂ : Submodule ℝ (lp (fun _ : S₃ ↦ ℝ) ∞) := simpleSubmodule 𝔄₂ h𝔄₂
    let W : Submodule ℝ (lp (fun _ : S₃ ↦ ℝ) ∞) := W₁ ⊔ W₂
    have hW₁V : W₁ ≤ V := simpleSubmodule_mono h𝔄₁ h𝔄 hsub₁
    have hW₂V : W₂ ≤ V := simpleSubmodule_mono h𝔄₂ h𝔄 hsub₂
    have hWV : W ≤ V := sup_le hW₁V hW₂V
    have h1W : (1 : lp (fun _ : S₃ ↦ ℝ) ∞) ∈ W :=
      Submodule.mem_sup_left (one_mem_simpleSubmodule h𝔄₁)
    let Ψ : X → (W →ₗ[ℝ] ℝ) := fun x ↦
      (finitelyAdditiveIntegral h𝔄 (ν_choice x)).comp (Submodule.inclusion hWV)
    have hΨ_meas : ∀ f : W, Measurable fun x ↦ Ψ x f := by
      intro f
      obtain ⟨f₁, hf₁, f₂, hf₂, hf_eq⟩ := Submodule.mem_sup.mp f.2
      have hdecomp : ∀ x : X, Ψ x f =
          finitelyAdditiveIntegral h𝔄₁ (ν₁ x) ⟨f₁, hf₁⟩ +
            finitelyAdditiveIntegral h𝔄₂ (ν₂ x) ⟨f₂, hf₂⟩ := fun x ↦ by
        have hV_eq : (⟨f.1, hWV f.2⟩ : V) = ⟨f₁, hW₁V hf₁⟩ + ⟨f₂, hW₂V hf₂⟩ :=
          Subtype.ext hf_eq.symm
        change finitelyAdditiveIntegral h𝔄 (ν_choice x) ⟨f.1, hWV f.2⟩ = _
        rw [hV_eq, map_add,
          finitelyAdditiveIntegral_subalgebra h𝔄₁ h𝔄 hsub₁ (ν₁ x) (ν_choice x)
            (hν_choice_ext₁ x) ⟨f₁, hf₁⟩,
          finitelyAdditiveIntegral_subalgebra h𝔄₂ h𝔄 hsub₂ (ν₂ x) (ν_choice x)
            (hν_choice_ext₂ x) ⟨f₂, hf₂⟩]
      rw [funext hdecomp]
      exact (measurable_finitelyAdditiveIntegral h𝔄₁ ν₁ hν₁_meas ⟨f₁, hf₁⟩).add
        (measurable_finitelyAdditiveIntegral h𝔄₂ ν₂ hν₂_meas ⟨f₂, hf₂⟩)
    have hΨ_one : ∀ x : X, Ψ x ⟨1, h1W⟩ = 1 := fun x ↦ by
      change finitelyAdditiveIntegral h𝔄 (ν_choice x) ⟨1, one_mem_simpleSubmodule h𝔄⟩ = 1
      rw [finitelyAdditiveIntegral_one, hν_choice_ext₁ x Set.univ h𝔄₁.univ_mem, hν₁_univ x]
    have hΨ_nonneg : ∀ (x : X) (f : W), f ∈ nonnegCone S₃ W → 0 ≤ Ψ x f := fun x f hf ↦ by
      change 0 ≤ finitelyAdditiveIntegral h𝔄 (ν_choice x) ⟨f.1, hWV f.2⟩
      exact finitelyAdditiveIntegral_nonneg h𝔄 (ν_choice x)
        (fun A hA ↦ (hν_choice_bounds x A hA).1) hf
    -- Step 6: Measurable positive Hahn-Banach extension `Φ` on `V = L(𝔄)`.
    obtain ⟨Φ, hΦ_ext, hΦ_meas, hΦ_nonneg⟩ :=
      exists_measurable_positive_linearMap_extension V W
        (rank_simpleSubmodule_le_aleph0 h𝔄 h𝔄_count) hWV h1W Ψ hΨ_meas hΨ_one hΨ_nonneg
    have hΦ_ind_nonneg : ∀ (x : X) {A : Set S₃} (hA : A ∈ 𝔄),
        0 ≤ Φ x ⟨indicatorLp A, indicatorLp_mem_simpleSubmodule h𝔄 hA⟩ :=
      fun x {A} hA ↦ hΦ_nonneg x _ fun s ↦ indicatorLp_nonneg A s
    have hΦ_ind_A₁ : ∀ (x : X) {B₁ : Set S₁} (hB₁ : B₁ ∈ ℬ₁),
        Φ x ⟨indicatorLp (k₁ ⁻¹' B₁),
          indicatorLp_mem_simpleSubmodule h𝔄 (hsub₁ ⟨B₁, hB₁, rfl⟩)⟩ =
          (μ₁ x B₁).toReal := fun x {B₁} hB₁ ↦ by
      have hA₁ : k₁ ⁻¹' B₁ ∈ 𝔄₁ := ⟨B₁, hB₁, rfl⟩
      have hw : indicatorLp (k₁ ⁻¹' B₁) ∈ W :=
        Submodule.mem_sup_left (indicatorLp_mem_simpleSubmodule h𝔄₁ hA₁)
      rw [hΦ_ext x ⟨indicatorLp (k₁ ⁻¹' B₁), hw⟩]
      change finitelyAdditiveIntegral h𝔄 (ν_choice x)
        ⟨indicatorLp (k₁ ⁻¹' B₁), hW₁V (indicatorLp_mem_simpleSubmodule h𝔄₁ hA₁)⟩ = _
      rw [finitelyAdditiveIntegral_subalgebra h𝔄₁ h𝔄 hsub₁ (ν₁ x) (ν_choice x)
          (hν_choice_ext₁ x) ⟨indicatorLp (k₁ ⁻¹' B₁), indicatorLp_mem_simpleSubmodule h𝔄₁ hA₁⟩,
        finitelyAdditiveIntegral_indicatorLp h𝔄₁ (ν₁ x) hA₁, hν₁_apply x B₁]
    have hΦ_ind_A₂ : ∀ (x : X) {B₂ : Set S₂} (hB₂ : B₂ ∈ ℬ₂),
        Φ x ⟨indicatorLp (k₂ ⁻¹' B₂),
          indicatorLp_mem_simpleSubmodule h𝔄 (hsub₂ ⟨B₂, hB₂, rfl⟩)⟩ =
          (μ₂ x B₂).toReal := fun x {B₂} hB₂ ↦ by
      have hA₂ : k₂ ⁻¹' B₂ ∈ 𝔄₂ := ⟨B₂, hB₂, rfl⟩
      have hw : indicatorLp (k₂ ⁻¹' B₂) ∈ W :=
        Submodule.mem_sup_right (indicatorLp_mem_simpleSubmodule h𝔄₂ hA₂)
      rw [hΦ_ext x ⟨indicatorLp (k₂ ⁻¹' B₂), hw⟩]
      change finitelyAdditiveIntegral h𝔄 (ν_choice x)
        ⟨indicatorLp (k₂ ⁻¹' B₂), hW₂V (indicatorLp_mem_simpleSubmodule h𝔄₂ hA₂)⟩ = _
      rw [finitelyAdditiveIntegral_subalgebra h𝔄₂ h𝔄 hsub₂ (ν₂ x) (ν_choice x)
          (hν_choice_ext₂ x) ⟨indicatorLp (k₂ ⁻¹' B₂), indicatorLp_mem_simpleSubmodule h𝔄₂ hA₂⟩,
        finitelyAdditiveIntegral_indicatorLp h𝔄₂ (ν₂ x) hA₂, hν₂_apply x B₂]
    -- Step 7: Finitely additive product content `μ_prod x` on `prodSetAlgebra ℬ₁ ℬ₂`.
    classical
    let hAlgProd : IsSetAlgebra (prodSetAlgebra ℬ₁ ℬ₂) := isSetAlgebra_prodSetAlgebra hℬ₁ hℬ₂
    let m_prod : X → Set (S₁ × S₂) → ℝ≥0∞ := fun x B ↦
      if hB : B ∈ prodSetAlgebra ℬ₁ ℬ₂ then
        ENNReal.ofReal (Φ x ⟨indicatorLp ((Subtype.val : S₃ → S₁ × S₂) ⁻¹' B),
          indicatorLp_mem_simpleSubmodule h𝔄 ⟨B, hB, rfl⟩⟩)
      else 0
    have hm_prod_empty : ∀ x : X, m_prod x ∅ = 0 := fun x ↦ by
      simp only [m_prod, hAlgProd.empty_mem, ↓reduceDIte, preimage_empty]
      have h0 : (⟨indicatorLp (∅ : Set S₃),
          indicatorLp_mem_simpleSubmodule h𝔄 h𝔄.empty_mem⟩ : V) = 0 := by ext s; simp
      rw [h0, map_zero, ENNReal.ofReal_zero]
    have hm_prod_union : ∀ (x : X) {B C : Set (S₁ × S₂)},
        B ∈ prodSetAlgebra ℬ₁ ℬ₂ → C ∈ prodSetAlgebra ℬ₁ ℬ₂ → Disjoint B C →
        m_prod x (B ∪ C) = m_prod x B + m_prod x C := by
      intro x B C hB hC hBC
      have hBC_mem : B ∪ C ∈ prodSetAlgebra ℬ₁ ℬ₂ := hAlgProd.union_mem hB hC
      simp only [m_prod, hBC_mem, hB, hC, ↓reduceDIte]
      have hdisj_pre : Disjoint ((Subtype.val : S₃ → S₁ × S₂) ⁻¹' B)
          ((Subtype.val : S₃ → S₁ × S₂) ⁻¹' C) := hBC.preimage Subtype.val
      have hsum : (⟨indicatorLp ((Subtype.val : S₃ → S₁ × S₂) ⁻¹' (B ∪ C)),
          indicatorLp_mem_simpleSubmodule h𝔄 ⟨B ∪ C, hBC_mem, rfl⟩⟩ : V) =
          ⟨indicatorLp ((Subtype.val : S₃ → S₁ × S₂) ⁻¹' B),
            indicatorLp_mem_simpleSubmodule h𝔄 ⟨B, hB, rfl⟩⟩ +
          ⟨indicatorLp ((Subtype.val : S₃ → S₁ × S₂) ⁻¹' C),
            indicatorLp_mem_simpleSubmodule h𝔄 ⟨C, hC, rfl⟩⟩ := by
        ext s; simp [preimage_union, indicatorLp_union_disjoint hdisj_pre]
      rw [hsum, map_add, ENNReal.ofReal_add (hΦ_ind_nonneg x ⟨B, hB, rfl⟩)
        (hΦ_ind_nonneg x ⟨C, hC, rfl⟩)]
    let μ_prod : X → AddContent ℝ≥0∞ (prodSetAlgebra ℬ₁ ℬ₂) := fun x ↦
      hAlgProd.isSetRing.addContent_of_union (m_prod x) (hm_prod_empty x) (hm_prod_union x)
    have hμ_prod_apply : ∀ (x : X) {B : Set (S₁ × S₂)} (hB : B ∈ prodSetAlgebra ℬ₁ ℬ₂),
        μ_prod x B = ENNReal.ofReal (Φ x ⟨indicatorLp ((Subtype.val : S₃ → S₁ × S₂) ⁻¹' B),
          indicatorLp_mem_simpleSubmodule h𝔄 ⟨B, hB, rfl⟩⟩) := fun x {B} hB ↦ by
      change m_prod x B = _
      simp [m_prod, hB]
    have hμ_prod_meas : ∀ {B : Set (S₁ × S₂)}, B ∈ prodSetAlgebra ℬ₁ ℬ₂ →
        Measurable fun x ↦ μ_prod x B := fun {B} hB ↦ by
      have hfn : (fun x ↦ μ_prod x B) = fun x ↦
          ENNReal.ofReal (Φ x ⟨indicatorLp ((Subtype.val : S₃ → S₁ × S₂) ⁻¹' B),
            indicatorLp_mem_simpleSubmodule h𝔄 ⟨B, hB, rfl⟩⟩) :=
        funext fun x ↦ hμ_prod_apply x hB
      rw [hfn]
      exact (hΦ_meas _).ennreal_ofReal
    have hμ_prod_fst : ∀ (x : X), ∀ B₁ ∈ ℬ₁, μ_prod x (Prod.fst ⁻¹' B₁) = μ₁ x B₁ :=
      fun x B₁ hB₁ ↦ by
        rw [hμ_prod_apply x (fst_preimage_mem_prodSetAlgebra hℬ₂ hB₁)]
        change ENNReal.ofReal (Φ x ⟨indicatorLp (k₁ ⁻¹' B₁), _⟩) = _
        rw [hΦ_ind_A₁ x hB₁, ENNReal.ofReal_toReal (measure_ne_top (μ₁ x) B₁)]
    have hμ_prod_snd : ∀ (x : X), ∀ B₂ ∈ ℬ₂, μ_prod x (Prod.snd ⁻¹' B₂) = μ₂ x B₂ :=
      fun x B₂ hB₂ ↦ by
        rw [hμ_prod_apply x (snd_preimage_mem_prodSetAlgebra hℬ₁ hB₂)]
        change ENNReal.ofReal (Φ x ⟨indicatorLp (k₂ ⁻¹' B₂), _⟩) = _
        rw [hΦ_ind_A₂ x hB₂, ENNReal.ofReal_toReal (measure_ne_top (μ₂ x) B₂)]
    -- Step 8: Countably additive Radon probability extension `μHat x` on `S₁ × S₂`.
    have hμHat_ex : ∀ x : X, ∃ μHat : Measure (S₁ × S₂),
        IsProbabilityMeasure μHat ∧
        ∀ B ∈ prodSetAlgebra ℬ₁ ℬ₂, μHat B = μ_prod x B := fun x ↦ by
      obtain ⟨μGen, hprobGen, heqGen⟩ :=
        exists_measure_extension_prodSetAlgebra (hRad₁.isRadonBorelMeasure x)
          hℬ₁ hℬ₂ hℬ₁_meas hℬ₂_meas (μ_prod x) (hμ_prod_fst x) (hμ_prod_snd x)
      obtain ⟨μHat, hprobHat, heval⟩ := cast_probMeasure_of_eq hm_prod μGen hprobGen
      exact ⟨μHat, hprobHat, fun B hB ↦ (heval B).trans (heqGen B hB)⟩
    choose μHat hμHat_prob hμHat_eq using hμHat_ex
    have hμHat_fst : ∀ x : X, (μHat x).map Prod.fst = μ₁ x := fun x ↦ by
      have := hμHat_prob x
      refine probMeasure_ext_of_generateFrom hgen₁.symm
        (fun s hs t ht _ ↦ hℬ₁.inter_mem hs ht) fun B₁ hB₁ ↦ ?_
      rw [Measure.map_apply measurable_fst (hℬ₁_meas B₁ hB₁),
        hμHat_eq x _ (fst_preimage_mem_prodSetAlgebra hℬ₂ hB₁), hμ_prod_fst x B₁ hB₁]
    have hμHat_snd : ∀ x : X, (μHat x).map Prod.snd = μ₂ x := fun x ↦ by
      have := hμHat_prob x
      refine probMeasure_ext_of_generateFrom hgen₂.symm
        (fun s hs t ht _ ↦ hℬ₂.inter_mem hs ht) fun B₂ hB₂ ↦ ?_
      rw [Measure.map_apply measurable_snd (hℬ₂_meas B₂ hB₂),
        hμHat_eq x _ (snd_preimage_mem_prodSetAlgebra hℬ₁ hB₂), hμ_prod_snd x B₂ hB₂]
    have hμHat_radon : ∀ x : X, IsRadonBorelMeasure (μHat x) := fun x ↦ by
      have := hμHat_prob x
      refine isRadonBorelMeasure_of_marginals ?_ ?_
      · rw [hμHat_fst x]; exact hRad₁.isRadonBorelMeasure x
      · rw [hμHat_snd x]; exact hRad₂.isRadonBorelMeasure x
    have hμHat_compl : ∀ x : X, μHat x S₃ᶜ = 0 := fun x ↦ by
      refine measure_compl_cospanPullbackSet_eq_zero hℬ₀ hℬ₀_count hgen₀ fun B₀ hB₀ ↦ ?_
      let R : Set (S₁ × S₂) := (h₁ ⁻¹' B₀) ×ˢ (h₂ ⁻¹' B₀ᶜ)
      have hR_mem : R ∈ prodSetAlgebra ℬ₁ ℬ₂ :=
        prod_mem_prodSetAlgebra (hℬ₁_pre B₀ hB₀) (hℬ₂.compl_mem (hℬ₂_pre B₀ hB₀))
      have hR_pre_empty : (Subtype.val : S₃ → S₁ × S₂) ⁻¹' R = ∅ := by
        ext ⟨⟨s₁, s₂⟩, hs⟩
        simp only [R, mem_preimage, mem_prod, mem_compl_iff, mem_empty_iff_false, iff_false,
          not_and]
        intro hs₁ hs₂
        exact hs₂ ((mem_cospanPullbackSet_iff.mp hs) ▸ hs₁)
      rw [hμHat_eq x R hR_mem, hμ_prod_apply x hR_mem]
      have h0 : (⟨indicatorLp ((Subtype.val : S₃ → S₁ × S₂) ⁻¹' R),
          indicatorLp_mem_simpleSubmodule h𝔄 ⟨R, hR_mem, rfl⟩⟩ : V) = 0 := by
        ext s; simp [hR_pre_empty]
      rw [h0, map_zero, ENNReal.ofReal_zero]
    -- Step 9: Subspace restriction `μ₃_fn x := (μHat x).comap Subtype.val` and π-λ measurability.
    have hemb : MeasurableEmbedding (Subtype.val : S₃ → S₁ × S₂) :=
      MeasurableEmbedding.subtype_coe hS₃_meas
    let μ₃_fn : X → Measure S₃ := fun x ↦ (μHat x).comap (Subtype.val : S₃ → S₁ × S₂)
    have hμ₃_pre : ∀ (x : X) (C : Set (S₁ × S₂)),
        μ₃_fn x ((Subtype.val : S₃ → S₁ × S₂) ⁻¹' C) = μHat x C := fun x C ↦ by
      rw [hemb.comap_apply, Subtype.image_preimage_coe]
      refine le_antisymm (measure_mono inter_subset_right) ?_
      have hcov : C ⊆ (S₃ ∩ C) ∪ S₃ᶜ := fun p hp ↦ by
        by_cases hpS : p ∈ S₃
        · exact Or.inl ⟨hpS, hp⟩
        · exact Or.inr hpS
      calc
        μHat x C ≤ μHat x ((S₃ ∩ C) ∪ S₃ᶜ) := measure_mono hcov
        _ ≤ μHat x (S₃ ∩ C) + μHat x S₃ᶜ := measure_union_le _ _
        _ = μHat x (S₃ ∩ C) := by rw [hμHat_compl x, add_zero]
    have hμ₃_prob : ∀ x : X, IsProbabilityMeasure (μ₃_fn x) := fun x ↦ by
      have := hμHat_prob x
      refine ⟨?_⟩
      rw [show (Set.univ : Set S₃) = (Subtype.val : S₃ → S₁ × S₂) ⁻¹' Set.univ from rfl,
        hμ₃_pre x Set.univ, measure_univ]
    have hμ₃_radon : ∀ x : X, IsRadonBorelMeasure (μ₃_fn x) := fun x ↦ by
      have := hμHat_prob x
      exact isRadonBorelMeasure_comap_subtype_of_measurableSet (hμHat_radon x) hS₃_meas
    have hμ₃_meas_coe : ∀ E : Set S₃, MeasurableSet E → Measurable fun x ↦ μ₃_fn x E := by
      intro E hE
      refine MeasurableSpace.induction_on_inter hgen_𝔄
        (fun s hs t ht _ ↦ h𝔄.inter_mem hs ht) ?_ ?_ ?_ ?_ E hE
      · simp only [measure_empty]; exact measurable_const
      · rintro _ ⟨B, hB, rfl⟩
        have hfn : (fun x ↦ μ₃_fn x ((Subtype.val : S₃ → S₁ × S₂) ⁻¹' B)) =
            fun x ↦ μ_prod x B :=
          funext fun x ↦ (hμ₃_pre x B).trans (hμHat_eq x B hB)
        rw [hfn]
        exact hμ_prod_meas hB
      · intro A hA ih
        have hfn : (fun x ↦ μ₃_fn x Aᶜ) = (fun r : ℝ≥0∞ ↦ (1 : ℝ≥0∞) - r) ∘ fun x ↦ μ₃_fn x A :=
          funext fun x ↦ by
            have := hμ₃_prob x
            exact prob_compl_eq_one_sub hA
        rw [hfn]
        exact (Antitone.measurable fun a b hab ↦ tsub_le_tsub_left hab 1).comp ih
      · intro f hdisj hf ih
        have hfn : (fun x ↦ μ₃_fn x (⋃ n, f n)) = fun x ↦ ∑' n, μ₃_fn x (f n) :=
          funext fun x ↦ measure_iUnion hdisj hf
        rw [hfn]
        exact Measurable.tsum ih
    let μ₃ : Kernel X S₃ := ⟨μ₃_fn, Measure.measurable_of_measurable_coe μ₃_fn hμ₃_meas_coe⟩
    have hμ₃_mk : IsMarkovKernel μ₃ := ⟨hμ₃_prob⟩
    refine ⟨μ₃, ?_, ?_, ?_, cospanPullback_comm h₁ h₂⟩
    · rw [isRadonProbabilityKernel_iff, isRadonKernel_iff]
      exact ⟨hμ₃_mk, inferInstance, hμ₃_radon⟩
    · rw [isKernelMorphism_iff]
      refine ⟨hk₁_meas, hk₁_surj, fun x A₁ hA₁ ↦ ?_⟩
      change μ₃_fn x ((Subtype.val : S₃ → S₁ × S₂) ⁻¹' (Prod.fst ⁻¹' A₁)) = μ₁ x A₁
      rw [hμ₃_pre x (Prod.fst ⁻¹' A₁), ← Measure.map_apply measurable_fst hA₁, hμHat_fst x]
    · rw [isKernelMorphism_iff]
      refine ⟨hk₂_meas, hk₂_surj, fun x A₂ hA₂ ↦ ?_⟩
      change μ₃_fn x ((Subtype.val : S₃ → S₁ × S₂) ⁻¹' (Prod.snd ⁻¹' A₂)) = μ₂ x A₂
      rw [hμ₃_pre x (Prod.snd ⁻¹' A₂), ← Measure.map_apply measurable_snd hA₂, hμHat_snd x]

section CategoricalProbSemipullbacks

universe u v

/-- Bundled `RadonProbSepMetricKernelObj` supported on the set-theoretic cospan pullback
`cospanPullbackSet h₁.toFun h₂.toFun` of two morphisms in `RadonProbSepMetricKernelObj.{u, v} X`. -/
def RadonProbSepMetricKernelObj.cospanPullbackObj {X : Type u} [MeasurableSpace X]
    {K₁ K₀ K₂ : RadonProbSepMetricKernelObj.{u, v} X} (h₁ : K₁ ⟶ K₀) (h₂ : K₂ ⟶ K₀)
    (μ₃ : Kernel X (cospanPullbackSet h₁.toFun h₂.toFun))
    [hmk : IsMarkovKernel μ₃] (hrad : IsRadonKernel μ₃) :
    RadonProbSepMetricKernelObj.{u, v} X :=
  @RadonProbSepMetricKernelObj.mk X _ (cospanPullbackSet h₁.toFun h₂.toFun)
    inferInstance (separableSpace_cospanPullbackSet h₁.toFun h₂.toFun)
    inferInstance (borelSpace_cospanPullbackSet h₁.toFun h₂.toFun)
    μ₃ hmk hrad

lemma RadonProbSepMetricKernelObj.cospanPullbackObj_def {X : Type u} [MeasurableSpace X]
    {K₁ K₀ K₂ : RadonProbSepMetricKernelObj.{u, v} X} (h₁ : K₁ ⟶ K₀) (h₂ : K₂ ⟶ K₀)
    (μ₃ : Kernel X (cospanPullbackSet h₁.toFun h₂.toFun))
    [hmk : IsMarkovKernel μ₃] (hrad : IsRadonKernel μ₃) :
    RadonProbSepMetricKernelObj.cospanPullbackObj h₁ h₂ μ₃ hrad =
      @RadonProbSepMetricKernelObj.mk X _ (cospanPullbackSet h₁.toFun h₂.toFun)
        inferInstance (separableSpace_cospanPullbackSet h₁.toFun h₂.toFun)
        inferInstance (borelSpace_cospanPullbackSet h₁.toFun h₂.toFun)
        μ₃ hmk hrad := rfl

@[simp, grind =]
lemma RadonProbSepMetricKernelObj.cospanPullbackObj_carrier {X : Type u} [MeasurableSpace X]
    {K₁ K₀ K₂ : RadonProbSepMetricKernelObj.{u, v} X} (h₁ : K₁ ⟶ K₀) (h₂ : K₂ ⟶ K₀)
    (μ₃ : Kernel X (cospanPullbackSet h₁.toFun h₂.toFun))
    [IsMarkovKernel μ₃] (hrad : IsRadonKernel μ₃) :
    (RadonProbSepMetricKernelObj.cospanPullbackObj h₁ h₂ μ₃ hrad).carrier =
      cospanPullbackSet h₁.toFun h₂.toFun := rfl

@[simp, grind =]
lemma RadonProbSepMetricKernelObj.cospanPullbackObj_kernel {X : Type u} [MeasurableSpace X]
    {K₁ K₀ K₂ : RadonProbSepMetricKernelObj.{u, v} X} (h₁ : K₁ ⟶ K₀) (h₂ : K₂ ⟶ K₀)
    (μ₃ : Kernel X (cospanPullbackSet h₁.toFun h₂.toFun))
    [IsMarkovKernel μ₃] (hrad : IsRadonKernel μ₃) :
    (RadonProbSepMetricKernelObj.cospanPullbackObj h₁ h₂ μ₃ hrad).kernel = μ₃ := rfl

/-- Categorical cospan semipullback theorem for `RadonProbSepMetricKernelObj`: every cospan
`K₁ ⟶ K₀ ⟵ K₂` of Radon probability kernels on separable metric spaces admits a semipullback whose
underlying space is `cospanPullbackSet h₁.toFun h₂.toFun` (which is measurable in
`K₁.carrier × K₂.carrier`) with natural projections `cospanPullbackFst` and `cospanPullbackSnd`. -/
theorem exists_cospanPullback_semipullback_radonProbSepMetricKernelObj
    {X : Type u} [MeasurableSpace X]
    {K₁ K₀ K₂ : RadonProbSepMetricKernelObj.{u, v} X}
    (h₁ : K₁ ⟶ K₀) (h₂ : K₂ ⟶ K₀) :
    MeasurableSet (cospanPullbackSet h₁.toFun h₂.toFun) ∧
      ∃ (μ₃ : Kernel X (cospanPullbackSet h₁.toFun h₂.toFun))
        (_ : IsMarkovKernel μ₃) (hrad : IsRadonKernel μ₃)
        (hk₁ : IsKernelMorphism μ₃ K₁.kernel (cospanPullbackFst h₁.toFun h₂.toFun))
        (hk₂ : IsKernelMorphism μ₃ K₂.kernel (cospanPullbackSnd h₁.toFun h₂.toFun)),
        IsSemipullback h₁ h₂
          (⟨cospanPullbackFst h₁.toFun h₂.toFun, hk₁⟩ :
            RadonProbSepMetricKernelObj.cospanPullbackObj h₁ h₂ μ₃ hrad ⟶ K₁)
          (⟨cospanPullbackSnd h₁.toFun h₂.toFun, hk₂⟩ :
            RadonProbSepMetricKernelObj.cospanPullbackObj h₁ h₂ μ₃ hrad ⟶ K₂) := by
  obtain ⟨hmeas, μ₃, hμ₃_prob, hk₁, hk₂, -⟩ :=
    exists_radonProbabilityKernel_semipullback
      (isRadonProbabilityKernel_iff.mpr ⟨inferInstance, K₀.isRadon⟩)
      (isRadonProbabilityKernel_iff.mpr ⟨inferInstance, K₁.isRadon⟩)
      (isRadonProbabilityKernel_iff.mpr ⟨inferInstance, K₂.isRadon⟩)
      h₁.isKernelMorphism h₂.isKernelMorphism
  obtain ⟨hmk, hrad⟩ := isRadonProbabilityKernel_iff.mp hμ₃_prob
  refine ⟨hmeas, μ₃, hmk, hrad, hk₁, hk₂, ?_⟩
  rw [isSemipullback_iff]
  exact RadonProbSepMetricKernelHom.ext (cospanPullback_comm h₁.toFun h₂.toFun)

/-- The category `RadonProbSepMetricKernelObj.{u, v} X` of Radon probability kernels from `X` to
separable metric spaces has semipullbacks. -/
theorem hasSemipullbacks_radonProbSepMetricKernelObj {X : Type u} [MeasurableSpace X] :
    HasSemipullbacks (RadonProbSepMetricKernelObj.{u, v} X) := by
  rw [hasSemipullbacks_iff]
  intro K₁ K₀ K₂ h₁ h₂
  rw [hasSemipullback_iff]
  obtain ⟨-, μ₃, hmk, hrad, hk₁, hk₂, hsemi⟩ :=
    exists_cospanPullback_semipullback_radonProbSepMetricKernelObj h₁ h₂
  exact ⟨RadonProbSepMetricKernelObj.cospanPullbackObj h₁ h₂ μ₃ hrad,
    ⟨cospanPullbackFst h₁.toFun h₂.toFun, hk₁⟩,
    ⟨cospanPullbackSnd h₁.toFun h₂.toFun, hk₂⟩, hsemi⟩

end CategoricalProbSemipullbacks

end ProbabilityKernelSemipullback

/-! ### Section 3: One-point extension from subprobability kernels to probability kernels -/

section SubprobabilityReduction

/-- File-local one-point extension `S̄ = S ⊕ {⋆}` used to lift Radon subprobability kernels on `S`
to Radon probability kernels without introducing global instances on `Sum`. -/
private inductive OnePointExt (S : Type*) : Type _
  | some (val : S) : OnePointExt S
  | extra : OnePointExt S

/-- Bounded distance on `OnePointExt S`: `min (dist x y) 1` on `S`, distance `1` between `S` and
`extra`, and `0` from `extra` to itself. -/
private def onePointDist {S : Type*} [Dist S] : OnePointExt S → OnePointExt S → ℝ
  | .some x, .some y => min (dist x y) 1
  | .some _, .extra => 1
  | .extra, .some _ => 1
  | .extra, .extra => 0

private lemma min_one_triangle {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w ≤ u + v) :
    min w 1 ≤ min u 1 + min v 1 := by
  simp only [min_def]
  split_ifs <;> linarith

private instance instMetricSpaceOnePointExt {S : Type*} [MetricSpace S] :
    MetricSpace (OnePointExt S) where
  dist := onePointDist
  dist_self a := by cases a <;> simp [onePointDist]
  dist_comm a b := by cases a <;> cases b <;> simp [onePointDist, dist_comm]
  dist_triangle a b c := by
    cases a with
    | some x =>
      cases b with
      | some y =>
        cases c with
        | some z =>
          exact min_one_triangle dist_nonneg dist_nonneg (dist_triangle x y z)
        | extra =>
          have h0 : 0 ≤ min (dist x y) 1 := le_min dist_nonneg zero_le_one
          simp only [onePointDist]
          linarith
      | extra =>
        cases c with
        | some z =>
          simp only [onePointDist]
          linarith [min_le_right (dist x z) 1]
        | extra => simp [onePointDist]
    | extra =>
      cases b with
      | some y =>
        cases c with
        | some z =>
          have h0 : 0 ≤ min (dist y z) 1 := le_min dist_nonneg zero_le_one
          simp only [onePointDist]
          linarith
        | extra => simp [onePointDist]
      | extra =>
        cases c <;> simp [onePointDist]
  eq_of_dist_eq_zero {a b} h := by
    cases a <;> cases b
    · simp only [onePointDist, min_eq_iff, one_ne_zero, false_and, or_false] at h
      exact congr_arg OnePointExt.some (eq_of_dist_eq_zero h.1)
    · simp [onePointDist] at h
    · simp [onePointDist] at h
    · rfl

private instance instMeasurableSpaceOnePointExt {S : Type*} [MetricSpace S] :
    MeasurableSpace (OnePointExt S) :=
  borel (OnePointExt S)

private instance instBorelSpaceOnePointExt {S : Type*} [MetricSpace S] :
    BorelSpace (OnePointExt S) :=
  ⟨rfl⟩

private instance instSeparableSpaceOnePointExt {S : Type*} [MetricSpace S] [SeparableSpace S] :
    SeparableSpace (OnePointExt S) := by
  obtain ⟨D, hD_count, hD_dense⟩ := exists_countable_dense S
  refine ⟨⟨(OnePointExt.some '' D) ∪ {OnePointExt.extra},
    (hD_count.image _).union (countable_singleton _), ?_⟩⟩
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  cases z with
  | extra =>
    exact ⟨OnePointExt.extra, Or.inr (mem_singleton _), by simpa [Dist.dist, onePointDist] using hε⟩
  | some s =>
    obtain ⟨d, hdD, hds⟩ := Metric.mem_closure_iff.mp (hD_dense s) ε hε
    refine ⟨OnePointExt.some d, Or.inl ⟨d, hdD, rfl⟩, ?_⟩
    calc
      dist (OnePointExt.some s) (OnePointExt.some d) = min (dist s d) 1 := rfl
      _ ≤ dist s d := min_le_left _ _
      _ < ε := hds

private lemma isOpen_singleton_extra {S : Type*} [MetricSpace S] :
    IsOpen ({OnePointExt.extra} : Set (OnePointExt S)) := by
  have hball : Metric.ball (OnePointExt.extra : OnePointExt S) (1 / 2) = {OnePointExt.extra} := by
    ext z
    (cases z <;> simp [Metric.mem_ball, Dist.dist, onePointDist]); norm_num
  rw [← hball]
  exact Metric.isOpen_ball

private lemma range_some_eq_compl_extra {S : Type*} :
    Set.range (OnePointExt.some : S → OnePointExt S) = {OnePointExt.extra}ᶜ := by
  ext z
  cases z <;> simp

private lemma isClosed_range_some {S : Type*} [MetricSpace S] :
    IsClosed (Set.range (OnePointExt.some : S → OnePointExt S)) := by
  rw [range_some_eq_compl_extra]
  exact isOpen_singleton_extra.isClosed_compl

private lemma isInducing_onePointSome {S : Type*} [MetricSpace S] :
    Topology.IsInducing (OnePointExt.some : S → OnePointExt S) := by
  rw [Topology.isInducing_iff_nhds]
  intro x
  refine Filter.ext fun U ↦ ?_
  rw [Metric.mem_nhds_iff, Filter.mem_comap]
  constructor
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨Metric.ball (OnePointExt.some x) (min ε (1 / 2)),
      Metric.ball_mem_nhds _ (lt_min hε (by norm_num)), ?_⟩
    intro y hy
    simp only [mem_preimage, Metric.mem_ball, Dist.dist, onePointDist] at hy
    have hlt1 : min (dist y x) 1 < 1 := lt_of_lt_of_le hy ((min_le_right _ _).trans (by norm_num))
    have hdist_eq : min (dist y x) 1 = dist y x := by
      rcases le_total (dist y x) 1 with hle | hle
      · exact min_eq_left hle
      · rw [min_eq_right hle] at hlt1; exact (lt_irrefl 1 hlt1).elim
    rw [hdist_eq] at hy
    exact hsub (Metric.mem_ball.mpr (lt_of_lt_of_le hy (min_le_left _ _)))
  · rintro ⟨V, hV, hsub⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨ε, hε, fun y hy ↦ hsub (hball ?_)⟩
    simp only [Metric.mem_ball, Dist.dist, onePointDist] at hy ⊢
    exact (min_le_left (dist y x) 1).trans_lt hy

private lemma isClosedEmbedding_onePointSome {S : Type*} [MetricSpace S] :
    Topology.IsClosedEmbedding (OnePointExt.some : S → OnePointExt S) :=
  ⟨⟨isInducing_onePointSome, fun _ _ h ↦ OnePointExt.some.inj h⟩, isClosed_range_some⟩

private lemma measurableEmbedding_onePointSome {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    MeasurableEmbedding (OnePointExt.some : S → OnePointExt S) :=
  isClosedEmbedding_onePointSome.measurableEmbedding

/-- A finite scalar multiple `c • Measure.dirac a` (`c ≠ ∞`) on a Borel space is a Radon Borel
measure. -/
private lemma isRadonBorelMeasure_smul_dirac {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] {c : ℝ≥0∞} (hc : c ≠ ∞) (a : α) :
    IsRadonBorelMeasure (c • Measure.dirac a) := by
  have hfin : IsFiniteMeasure (c • Measure.dirac a) := by
    refine ⟨?_⟩
    simp [hc.lt_top]
  have hir : (c • Measure.dirac a).InnerRegular := by
    refine ⟨fun E hE r hr ↦ ?_⟩
    by_cases ha : a ∈ E
    · refine ⟨{a}, singleton_subset_iff.mpr ha, isCompact_singleton, ?_⟩
      simpa [Measure.dirac_apply' a hE, ha] using hr
    · simp [Measure.dirac_apply' a hE, ha] at hr
  rw [isRadonBorelMeasure_iff]
  exact ⟨inferInstance, inferInstance, hir⟩

/-- One-point probability completion `μ̄` of a Radon subprobability kernel `μ`:
`μ̄ x = (μ x).map some + (1 - μ x univ) • dirac extra`. -/
private def liftSubprobKernel {X S : Type*} [MeasurableSpace X]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] (μ : Kernel X S) :
    Kernel X (OnePointExt S) where
  toFun x := (μ x).map OnePointExt.some + (1 - μ x Set.univ) • Measure.dirac OnePointExt.extra
  measurable' := by
    have hsome_meas : Measurable (OnePointExt.some : S → OnePointExt S) :=
      isClosedEmbedding_onePointSome.continuous.measurable
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    have hfn : (fun x : X ↦ (((μ x).map OnePointExt.some +
          (1 - μ x Set.univ) • Measure.dirac OnePointExt.extra : Measure (OnePointExt S)) E)) =
        fun x : X ↦ μ x (OnePointExt.some ⁻¹' E) +
          (1 - μ x Set.univ) * (Measure.dirac OnePointExt.extra E) :=
      funext fun x ↦ by
        rw [add_apply, smul_apply, smul_eq_mul, Measure.map_apply hsome_meas hE]
    rw [hfn]
    have h1 : Measurable fun x ↦ μ x (OnePointExt.some ⁻¹' E) :=
      Kernel.measurable_coe μ (hsome_meas hE)
    have h2 : Measurable fun x ↦ (1 : ℝ≥0∞) - μ x Set.univ :=
      (Antitone.measurable fun a b hab ↦ tsub_le_tsub_left hab 1).comp
        (Kernel.measurable_coe μ MeasurableSet.univ)
    exact h1.add (h2.mul_const _)

private lemma liftSubprobKernel_apply {X S : Type*} [MeasurableSpace X]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Kernel X S) (x : X) {E : Set (OnePointExt S)} (hE : MeasurableSet E) :
    liftSubprobKernel μ x E =
      μ x (OnePointExt.some ⁻¹' E) + (1 - μ x Set.univ) * (Measure.dirac OnePointExt.extra E) := by
  change (((μ x).map OnePointExt.some +
    (1 - μ x Set.univ) • Measure.dirac OnePointExt.extra : Measure (OnePointExt S)) E) = _
  rw [add_apply, smul_apply, smul_eq_mul,
    Measure.map_apply isClosedEmbedding_onePointSome.continuous.measurable hE]

private lemma isRadonProbabilityKernel_liftSubprobKernel {X S : Type*} [MeasurableSpace X]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {μ : Kernel X S} (hμ : IsRadonSubprobabilityKernel μ) :
    IsRadonProbabilityKernel (liftSubprobKernel μ) := by
  obtain ⟨hsub, hrad⟩ := isRadonSubprobabilityKernel_iff.mp hμ
  rw [isRadonProbabilityKernel_iff, isRadonKernel_iff]
  refine ⟨⟨fun x ↦ ⟨?_⟩⟩, inferInstance, fun x ↦ ?_⟩
  · rw [liftSubprobKernel_apply μ x MeasurableSet.univ]
    simp [add_tsub_cancel_of_le (hsub x)]
  · have : IsFiniteMeasure (μ x) := hsub.isFiniteMeasure x
    exact isRadonBorelMeasure_add
      (isRadonBorelMeasure_map_of_continuous (hrad.isRadonBorelMeasure x)
        isClosedEmbedding_onePointSome.continuous)
      (isRadonBorelMeasure_smul_dirac (by finiteness) OnePointExt.extra)

/-- Extension of a map `h : S₁ → S₂` to `OnePointExt S₁ → OnePointExt S₂` sending `extra` to
`extra`. -/
private def liftOnePointMap {S₁ S₂ : Type*} (h : S₁ → S₂) : OnePointExt S₁ → OnePointExt S₂
  | .some s => .some (h s)
  | .extra => .extra

private lemma isKernelMorphism_liftOnePointMap {X S₁ S₀ : Type*} [MeasurableSpace X]
    [MetricSpace S₁] [MeasurableSpace S₁] [BorelSpace S₁]
    [MetricSpace S₀] [MeasurableSpace S₀] [BorelSpace S₀]
    {μ₁ : Kernel X S₁} {μ₀ : Kernel X S₀} {h : S₁ → S₀}
    (hh : IsKernelMorphism μ₁ μ₀ h) :
    IsKernelMorphism (liftSubprobKernel μ₁) (liftSubprobKernel μ₀) (liftOnePointMap h) := by
  classical
  have hemb₁ : MeasurableEmbedding (OnePointExt.some : S₁ → OnePointExt S₁) :=
    measurableEmbedding_onePointSome
  have hemb₀ : MeasurableEmbedding (OnePointExt.some : S₀ → OnePointExt S₀) :=
    measurableEmbedding_onePointSome
  have hpre_eq : ∀ E : Set (OnePointExt S₀),
      liftOnePointMap h ⁻¹' E =
        (OnePointExt.some '' (h ⁻¹' (OnePointExt.some ⁻¹' E))) ∪
          (if OnePointExt.extra ∈ E then {OnePointExt.extra} else ∅) := fun E ↦ by
    ext z
    cases z with
    | some s => simp [liftOnePointMap]
    | extra => by_cases hex : OnePointExt.extra ∈ E <;> simp [liftOnePointMap, hex]
  have hmeas_lift : Measurable (liftOnePointMap h) := fun E hE ↦ by
    rw [hpre_eq E]
    refine (hemb₁.measurableSet_image.mpr (hh.measurable (hemb₀.measurable hE))).union ?_
    split_ifs
    · exact isClosed_singleton.measurableSet
    · exact MeasurableSet.empty
  have hsurj_lift : Function.Surjective (liftOnePointMap h) := fun z ↦ by
    cases z with
    | some y =>
      obtain ⟨s, rfl⟩ := hh.surjective y
      exact ⟨OnePointExt.some s, rfl⟩
    | extra => exact ⟨OnePointExt.extra, rfl⟩
  rw [isKernelMorphism_iff]
  refine ⟨hmeas_lift, hsurj_lift, fun x E hE ↦ ?_⟩
  have huniv_eq : μ₁ x Set.univ = μ₀ x Set.univ := by
    simpa using hh.measure_preimage x Set.univ MeasurableSet.univ
  have hsome_pre : OnePointExt.some ⁻¹' (liftOnePointMap h ⁻¹' E) =
      h ⁻¹' (OnePointExt.some ⁻¹' E) := rfl
  have hextra_mem : OnePointExt.extra ∈ liftOnePointMap h ⁻¹' E ↔ OnePointExt.extra ∈ E := Iff.rfl
  rw [liftSubprobKernel_apply μ₁ x (hmeas_lift hE), liftSubprobKernel_apply μ₀ x hE,
    hsome_pre, hh.measure_preimage x _ (hemb₀.measurable hE), huniv_eq,
    Measure.dirac_apply' _ (hmeas_lift hE), Measure.dirac_apply' _ hE]
  by_cases hex : OnePointExt.extra ∈ E <;> simp [hextra_mem, hex]

/-- Restriction of a finite Radon Borel measure along a closed embedding between Borel spaces is a
Radon Borel measure. -/
private lemma isRadonBorelMeasure_comap_of_isClosedEmbedding
    {Y Z : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ν : Measure Z} [IsFiniteMeasure ν] (hν : IsRadonBorelMeasure ν)
    {e : Y → Z} (he : Topology.IsClosedEmbedding e) :
    IsRadonBorelMeasure (ν.comap e) := by
  have hν_ir : ν.InnerRegular := hν.innerRegular
  have hemb : MeasurableEmbedding e := he.measurableEmbedding
  have hfin : IsFiniteMeasure (ν.comap e) := by
    refine ⟨?_⟩
    rw [hemb.comap_apply]
    exact measure_lt_top ν _
  have hir : (ν.comap e).InnerRegular :=
    ⟨hν_ir.innerRegular.comap hemb
      (fun U hU ↦ hemb.measurableSet_image.mpr hU)
      (fun K hKrange hK ↦ he.isInducing.isCompact_preimage' hK hKrange)⟩
  rw [isRadonBorelMeasure_iff]
  exact ⟨inferInstance, inferInstance, hir⟩

end SubprobabilityReduction

/-! ### Section 4: Main theorem — semipullbacks of Radon subprobability kernels -/

section SubprobabilityKernelSemipullback

/-- **Semipullback theorem for Radon subprobability kernels**: given a measurable space `X`,
separable metric Borel spaces `S₀, S₁, S₂`, Radon subprobability kernels `μ₀, μ₁, μ₂` from `X`,
and kernel morphisms `h₁ : S₁ → S₀`, `h₂ : S₂ → S₀`, the set-theoretic pullback
`cospanPullbackSet h₁ h₂` is a measurable subset of `S₁ × S₂` and carries a Radon subprobability
kernel `μ₃` for which the natural projections `cospanPullbackFst h₁ h₂` and
`cospanPullbackSnd h₁ h₂` are kernel morphisms to `μ₁` and `μ₂`. -/
theorem exists_radonSubprobabilityKernel_semipullback
    {X S₀ S₁ S₂ : Type*} [MeasurableSpace X]
    [MetricSpace S₀] [SeparableSpace S₀] [MeasurableSpace S₀] [BorelSpace S₀]
    [MetricSpace S₁] [SeparableSpace S₁] [MeasurableSpace S₁] [BorelSpace S₁]
    [MetricSpace S₂] [SeparableSpace S₂] [MeasurableSpace S₂] [BorelSpace S₂]
    {μ₀ : Kernel X S₀} {μ₁ : Kernel X S₁} {μ₂ : Kernel X S₂}
    (hμ₀ : IsRadonSubprobabilityKernel μ₀)
    (hμ₁ : IsRadonSubprobabilityKernel μ₁)
    (hμ₂ : IsRadonSubprobabilityKernel μ₂)
    {h₁ : S₁ → S₀} {h₂ : S₂ → S₀}
    (hh₁ : IsKernelMorphism μ₁ μ₀ h₁)
    (hh₂ : IsKernelMorphism μ₂ μ₀ h₂) :
    MeasurableSet (cospanPullbackSet h₁ h₂) ∧
      ∃ μ₃ : Kernel X (cospanPullbackSet h₁ h₂),
        IsRadonSubprobabilityKernel μ₃ ∧
        IsKernelMorphism μ₃ μ₁ (cospanPullbackFst h₁ h₂) ∧
        IsKernelMorphism μ₃ μ₂ (cospanPullbackSnd h₁ h₂) ∧
        h₁ ∘ cospanPullbackFst h₁ h₂ = h₂ ∘ cospanPullbackSnd h₁ h₂ := by
  have hS₃_meas : MeasurableSet (cospanPullbackSet h₁ h₂) :=
    measurableSet_cospanPullbackSet hh₁.measurable hh₂.measurable
  refine ⟨hS₃_meas, ?_⟩
  let S₃ := cospanPullbackSet h₁ h₂
  let SBar₃ := cospanPullbackSet (liftOnePointMap h₁) (liftOnePointMap h₂)
  have : SeparableSpace S₃ := separableSpace_cospanPullbackSet h₁ h₂
  have : BorelSpace S₃ := borelSpace_cospanPullbackSet h₁ h₂
  have : SeparableSpace SBar₃ :=
    separableSpace_cospanPullbackSet (liftOnePointMap h₁) (liftOnePointMap h₂)
  have : BorelSpace SBar₃ :=
    borelSpace_cospanPullbackSet (liftOnePointMap h₁) (liftOnePointMap h₂)
  obtain ⟨-, μBar₃, hμBar₃_prob, hkBar₁, hkBar₂, -⟩ :=
    exists_radonProbabilityKernel_semipullback
      (isRadonProbabilityKernel_liftSubprobKernel hμ₀)
      (isRadonProbabilityKernel_liftSubprobKernel hμ₁)
      (isRadonProbabilityKernel_liftSubprobKernel hμ₂)
      (isKernelMorphism_liftOnePointMap hh₁)
      (isKernelMorphism_liftOnePointMap hh₂)
  obtain ⟨hmkBar₃, hradBar₃⟩ := isRadonProbabilityKernel_iff.mp hμBar₃_prob
  let emb₃ : S₃ → SBar₃ := fun p ↦
    ⟨(OnePointExt.some p.1.1, OnePointExt.some p.1.2),
      congr_arg OnePointExt.some (mem_cospanPullbackSet_iff.mp p.2)⟩
  have hemb₃_closed : Topology.IsClosedEmbedding emb₃ := by
    have hind_prod : Topology.IsInducing
        (Prod.map (OnePointExt.some : S₁ → OnePointExt S₁)
          (OnePointExt.some : S₂ → OnePointExt S₂)) :=
      isInducing_onePointSome.prodMap isInducing_onePointSome
    have hind_comp : Topology.IsInducing ((Subtype.val : SBar₃ → _) ∘ emb₃) :=
      hind_prod.comp Topology.IsInducing.subtypeVal
    have hind₃ : Topology.IsInducing emb₃ := by
      rw [Topology.isInducing_iff]
      calc
        (inferInstance : TopologicalSpace S₃)
          = TopologicalSpace.induced ((Subtype.val : SBar₃ → _) ∘ emb₃) inferInstance :=
            hind_comp.eq_induced
        _ = TopologicalSpace.induced emb₃
              (TopologicalSpace.induced (Subtype.val : SBar₃ → _) inferInstance) :=
            induced_compose.symm
        _ = TopologicalSpace.induced emb₃ inferInstance := by
            rw [← Topology.IsInducing.subtypeVal.eq_induced]
    have hinj₃ : Function.Injective emb₃ := by
      rintro ⟨⟨a₁, a₂⟩, ha⟩ ⟨⟨b₁, b₂⟩, hb⟩ h
      have hval := congr_arg Subtype.val h
      simp only [emb₃, Prod.mk.injEq] at hval
      exact Subtype.ext (Prod.ext (OnePointExt.some.inj hval.1) (OnePointExt.some.inj hval.2))
    have hrange₃ :
        Set.range emb₃ =
          (Prod.fst ∘ (Subtype.val : SBar₃ → _)) ⁻¹'
            Set.range (OnePointExt.some : S₁ → OnePointExt S₁) := by
      ext ⟨⟨u₁, u₂⟩, hu⟩
      simp only [mem_range, mem_preimage, Function.comp_apply]
      cases u₁ with
      | some s₁ =>
        cases u₂ with
        | some s₂ =>
          have hs : h₁ s₁ = h₂ s₂ := OnePointExt.some.inj hu
          exact ⟨fun _ ↦ ⟨s₁, rfl⟩, fun _ ↦ ⟨⟨(s₁, s₂), hs⟩, rfl⟩⟩
        | extra => cases hu
      | extra =>
        refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨s₁, hs₁⟩ ↦ by cases hs₁⟩
        cases congr_arg (Prod.fst ∘ Subtype.val) hp
    refine ⟨⟨hind₃, hinj₃⟩, ?_⟩
    rw [hrange₃]
    exact isClosed_range_some.preimage (continuous_fst.comp continuous_subtype_val)
  have hemb₃ : MeasurableEmbedding emb₃ := hemb₃_closed.measurableEmbedding
  let μ₃_fn : X → Measure S₃ := fun x ↦ (μBar₃ x).comap emb₃
  have hμ₃_meas : Measurable μ₃_fn := by
    refine Measure.measurable_of_measurable_coe μ₃_fn fun E hE ↦ ?_
    have hfn : (fun x ↦ μ₃_fn x E) = fun x ↦ μBar₃ x (emb₃ '' E) :=
      funext fun x ↦ hemb₃.comap_apply (μBar₃ x) E
    rw [hfn]
    exact Kernel.measurable_coe μBar₃ (hemb₃.measurableSet_image.mpr hE)
  let μ₃ : Kernel X S₃ := ⟨μ₃_fn, hμ₃_meas⟩
  refine ⟨μ₃, ?_, ?_, ?_, cospanPullback_comm h₁ h₂⟩
  · rw [isRadonSubprobabilityKernel_iff, isSubprobabilityKernel_iff, isRadonKernel_iff]
    refine ⟨fun x ↦ ?_, inferInstance, fun x ↦
      isRadonBorelMeasure_comap_of_isClosedEmbedding (hradBar₃.isRadonBorelMeasure x) hemb₃_closed⟩
    change μ₃_fn x Set.univ ≤ 1
    rw [hemb₃.comap_apply]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  · rw [isKernelMorphism_iff]
    refine ⟨measurable_cospanPullbackFst h₁ h₂, surjective_cospanPullbackFst hh₂.surjective,
      fun x B₁ hB₁ ↦ ?_⟩
    have himg : emb₃ '' (cospanPullbackFst h₁ h₂ ⁻¹' B₁) =
        cospanPullbackFst (liftOnePointMap h₁) (liftOnePointMap h₂) ⁻¹'
          (OnePointExt.some '' B₁) := by
      ext ⟨⟨u₁, u₂⟩, hu⟩
      simp only [mem_image, mem_preimage, cospanPullbackFst_apply]
      cases u₁ with
      | some s₁ =>
        cases u₂ with
        | some s₂ =>
          have hs : h₁ s₁ = h₂ s₂ := OnePointExt.some.inj hu
          refine ⟨?_, ?_⟩
          · rintro ⟨⟨⟨a₁, a₂⟩, ha⟩, haB, heq⟩
            have hv := congr_arg Subtype.val heq
            simp only [emb₃, Prod.mk.injEq] at hv
            exact ⟨a₁, haB, hv.1⟩
          · rintro ⟨a₁, haB, heq⟩
            have hs₁B : s₁ ∈ B₁ := OnePointExt.some.inj heq ▸ haB
            exact ⟨⟨(s₁, s₂), hs⟩, hs₁B, rfl⟩
        | extra => cases hu
      | extra =>
        simp only [reduceCtorEq, and_false, exists_false, iff_false]
        rintro ⟨⟨⟨a₁, a₂⟩, _⟩, _, heq⟩
        cases congr_arg (Prod.fst ∘ Subtype.val) heq
    have hB₁_some_meas : MeasurableSet (OnePointExt.some '' B₁) :=
      (measurableEmbedding_onePointSome (S := S₁)).measurableSet_image.mpr hB₁
    change μ₃_fn x (cospanPullbackFst h₁ h₂ ⁻¹' B₁) = μ₁ x B₁
    rw [hemb₃.comap_apply, himg, hkBar₁.measure_preimage x _ hB₁_some_meas,
      liftSubprobKernel_apply μ₁ x hB₁_some_meas,
      Function.Injective.preimage_image (fun _ _ h ↦ OnePointExt.some.inj h),
      Measure.dirac_apply' _ hB₁_some_meas]
    simp
  · rw [isKernelMorphism_iff]
    refine ⟨measurable_cospanPullbackSnd h₁ h₂, surjective_cospanPullbackSnd hh₁.surjective,
      fun x B₂ hB₂ ↦ ?_⟩
    have himg : emb₃ '' (cospanPullbackSnd h₁ h₂ ⁻¹' B₂) =
        cospanPullbackSnd (liftOnePointMap h₁) (liftOnePointMap h₂) ⁻¹'
          (OnePointExt.some '' B₂) := by
      ext ⟨⟨u₁, u₂⟩, hu⟩
      simp only [mem_image, mem_preimage, cospanPullbackSnd_apply]
      cases u₂ with
      | some s₂ =>
        cases u₁ with
        | some s₁ =>
          have hs : h₁ s₁ = h₂ s₂ := OnePointExt.some.inj hu
          refine ⟨?_, ?_⟩
          · rintro ⟨⟨⟨a₁, a₂⟩, ha⟩, haB, heq⟩
            have hv := congr_arg Subtype.val heq
            simp only [emb₃, Prod.mk.injEq] at hv
            exact ⟨a₂, haB, hv.2⟩
          · rintro ⟨a₂, haB, heq⟩
            have hs₂B : s₂ ∈ B₂ := OnePointExt.some.inj heq ▸ haB
            exact ⟨⟨(s₁, s₂), hs⟩, hs₂B, rfl⟩
        | extra => cases hu
      | extra =>
        simp only [reduceCtorEq, and_false, exists_false, iff_false]
        rintro ⟨⟨⟨a₁, a₂⟩, _⟩, _, heq⟩
        cases congr_arg (Prod.snd ∘ Subtype.val) heq
    have hB₂_some_meas : MeasurableSet (OnePointExt.some '' B₂) :=
      (measurableEmbedding_onePointSome (S := S₂)).measurableSet_image.mpr hB₂
    change μ₃_fn x (cospanPullbackSnd h₁ h₂ ⁻¹' B₂) = μ₂ x B₂
    rw [hemb₃.comap_apply, himg, hkBar₂.measure_preimage x _ hB₂_some_meas,
      liftSubprobKernel_apply μ₂ x hB₂_some_meas,
      Function.Injective.preimage_image (fun _ _ h ↦ OnePointExt.some.inj h),
      Measure.dirac_apply' _ hB₂_some_meas]
    simp

section CategoricalSubprobSemipullbacks

universe u v

/-- Bundled `RadonSubprobSepMetricKernelObj` supported on the set-theoretic cospan pullback
`cospanPullbackSet h₁.toFun h₂.toFun` of two morphisms in
`RadonSubprobSepMetricKernelObj.{u, v} X`. -/
def RadonSubprobSepMetricKernelObj.cospanPullbackObj {X : Type u} [MeasurableSpace X]
    {K₁ K₀ K₂ : RadonSubprobSepMetricKernelObj.{u, v} X} (h₁ : K₁ ⟶ K₀) (h₂ : K₂ ⟶ K₀)
    (μ₃ : Kernel X (cospanPullbackSet h₁.toFun h₂.toFun))
    (hsub : IsSubprobabilityKernel μ₃) (hrad : IsRadonKernel μ₃) :
    RadonSubprobSepMetricKernelObj.{u, v} X :=
  @RadonSubprobSepMetricKernelObj.mk X _ (cospanPullbackSet h₁.toFun h₂.toFun)
    inferInstance (separableSpace_cospanPullbackSet h₁.toFun h₂.toFun)
    inferInstance (borelSpace_cospanPullbackSet h₁.toFun h₂.toFun)
    μ₃ hsub hrad

lemma RadonSubprobSepMetricKernelObj.cospanPullbackObj_def {X : Type u} [MeasurableSpace X]
    {K₁ K₀ K₂ : RadonSubprobSepMetricKernelObj.{u, v} X} (h₁ : K₁ ⟶ K₀) (h₂ : K₂ ⟶ K₀)
    (μ₃ : Kernel X (cospanPullbackSet h₁.toFun h₂.toFun))
    (hsub : IsSubprobabilityKernel μ₃) (hrad : IsRadonKernel μ₃) :
    RadonSubprobSepMetricKernelObj.cospanPullbackObj h₁ h₂ μ₃ hsub hrad =
      @RadonSubprobSepMetricKernelObj.mk X _ (cospanPullbackSet h₁.toFun h₂.toFun)
        inferInstance (separableSpace_cospanPullbackSet h₁.toFun h₂.toFun)
        inferInstance (borelSpace_cospanPullbackSet h₁.toFun h₂.toFun)
        μ₃ hsub hrad := rfl

@[simp, grind =]
lemma RadonSubprobSepMetricKernelObj.cospanPullbackObj_carrier {X : Type u} [MeasurableSpace X]
    {K₁ K₀ K₂ : RadonSubprobSepMetricKernelObj.{u, v} X} (h₁ : K₁ ⟶ K₀) (h₂ : K₂ ⟶ K₀)
    (μ₃ : Kernel X (cospanPullbackSet h₁.toFun h₂.toFun))
    (hsub : IsSubprobabilityKernel μ₃) (hrad : IsRadonKernel μ₃) :
    (RadonSubprobSepMetricKernelObj.cospanPullbackObj h₁ h₂ μ₃ hsub hrad).carrier =
      cospanPullbackSet h₁.toFun h₂.toFun := rfl

@[simp, grind =]
lemma RadonSubprobSepMetricKernelObj.cospanPullbackObj_kernel {X : Type u} [MeasurableSpace X]
    {K₁ K₀ K₂ : RadonSubprobSepMetricKernelObj.{u, v} X} (h₁ : K₁ ⟶ K₀) (h₂ : K₂ ⟶ K₀)
    (μ₃ : Kernel X (cospanPullbackSet h₁.toFun h₂.toFun))
    (hsub : IsSubprobabilityKernel μ₃) (hrad : IsRadonKernel μ₃) :
    (RadonSubprobSepMetricKernelObj.cospanPullbackObj h₁ h₂ μ₃ hsub hrad).kernel = μ₃ := rfl

/-- Categorical cospan semipullback theorem for `RadonSubprobSepMetricKernelObj`: every cospan
`K₁ ⟶ K₀ ⟵ K₂` of Radon subprobability kernels from `X` to separable metric spaces admits a
semipullback whose underlying space is `cospanPullbackSet h₁.toFun h₂.toFun` (which is a measurable
subset of `K₁.carrier × K₂.carrier`) with natural projections `cospanPullbackFst` and
`cospanPullbackSnd`. -/
theorem exists_cospanPullback_semipullback_radonSubprobSepMetricKernelObj
    {X : Type u} [MeasurableSpace X]
    {K₁ K₀ K₂ : RadonSubprobSepMetricKernelObj.{u, v} X}
    (h₁ : K₁ ⟶ K₀) (h₂ : K₂ ⟶ K₀) :
    MeasurableSet (cospanPullbackSet h₁.toFun h₂.toFun) ∧
      ∃ (μ₃ : Kernel X (cospanPullbackSet h₁.toFun h₂.toFun))
        (hsub : IsSubprobabilityKernel μ₃) (hrad : IsRadonKernel μ₃)
        (hk₁ : IsKernelMorphism μ₃ K₁.kernel (cospanPullbackFst h₁.toFun h₂.toFun))
        (hk₂ : IsKernelMorphism μ₃ K₂.kernel (cospanPullbackSnd h₁.toFun h₂.toFun)),
        IsSemipullback h₁ h₂
          (⟨cospanPullbackFst h₁.toFun h₂.toFun, hk₁⟩ :
            RadonSubprobSepMetricKernelObj.cospanPullbackObj h₁ h₂ μ₃ hsub hrad ⟶ K₁)
          (⟨cospanPullbackSnd h₁.toFun h₂.toFun, hk₂⟩ :
            RadonSubprobSepMetricKernelObj.cospanPullbackObj h₁ h₂ μ₃ hsub hrad ⟶ K₂) := by
  obtain ⟨hmeas, μ₃, hμ₃_subprob, hk₁, hk₂, -⟩ :=
    exists_radonSubprobabilityKernel_semipullback
      (isRadonSubprobabilityKernel_iff.mpr ⟨K₀.isSubprob, K₀.isRadon⟩)
      (isRadonSubprobabilityKernel_iff.mpr ⟨K₁.isSubprob, K₁.isRadon⟩)
      (isRadonSubprobabilityKernel_iff.mpr ⟨K₂.isSubprob, K₂.isRadon⟩)
      h₁.isKernelMorphism h₂.isKernelMorphism
  obtain ⟨hsub, hrad⟩ := isRadonSubprobabilityKernel_iff.mp hμ₃_subprob
  refine ⟨hmeas, μ₃, hsub, hrad, hk₁, hk₂, ?_⟩
  rw [isSemipullback_iff]
  exact RadonSubprobSepMetricKernelHom.ext (cospanPullback_comm h₁.toFun h₂.toFun)

/-- The category `RadonSubprobSepMetricKernelObj.{u, v} X` of Radon subprobability kernels from `X`
to separable metric spaces has semipullbacks. -/
theorem hasSemipullbacks_radonSubprobSepMetricKernelObj {X : Type u} [MeasurableSpace X] :
    HasSemipullbacks (RadonSubprobSepMetricKernelObj.{u, v} X) := by
  rw [hasSemipullbacks_iff]
  intro K₁ K₀ K₂ h₁ h₂
  rw [hasSemipullback_iff]
  obtain ⟨-, μ₃, hsub, hrad, hk₁, hk₂, hsemi⟩ :=
    exists_cospanPullback_semipullback_radonSubprobSepMetricKernelObj h₁ h₂
  exact ⟨RadonSubprobSepMetricKernelObj.cospanPullbackObj h₁ h₂ μ₃ hsub hrad,
    ⟨cospanPullbackFst h₁.toFun h₂.toFun, hk₁⟩,
    ⟨cospanPullbackSnd h₁.toFun h₂.toFun, hk₂⟩, hsemi⟩

end CategoricalSubprobSemipullbacks

/-! ### Non-degenerate continuous-state instantiation on `ℝ` -/

/-- Non-vacuity witness on uncountable separable metric Borel spaces: the strict Radon
subprobability kernels `x ↦ (1 / 2) • δ_x`, `x ↦ (1 / 2) • δ_{2x}`, and
`x ↦ (1 / 2) • δ_{2x - 1}` on `ℝ` connected by the distinct surjective affine maps
`h₁(s) = 2s` and `h₂(s) = s + 1` satisfy all hypotheses of
`exists_radonSubprobabilityKernel_semipullback`, yielding a Radon subprobability kernel `μ₃` on
`{(s₁, s₂) ∈ ℝ × ℝ | 2s₁ = s₂ + 1}` of fiberwise total mass `1 / 2`. -/
theorem exists_strict_radonSubprobabilityKernel_semipullback_real :
    let h₁ : ℝ → ℝ := fun s ↦ 2 * s
    let h₂ : ℝ → ℝ := fun s ↦ s + 1
    ∃ (μ₀ μ₁ μ₂ : Kernel ℝ ℝ) (μ₃ : Kernel ℝ (cospanPullbackSet h₁ h₂)),
      IsRadonSubprobabilityKernel μ₀ ∧
      IsRadonSubprobabilityKernel μ₁ ∧
      IsRadonSubprobabilityKernel μ₂ ∧
      IsKernelMorphism μ₁ μ₀ h₁ ∧
      IsKernelMorphism μ₂ μ₀ h₂ ∧
      IsRadonSubprobabilityKernel μ₃ ∧
      IsKernelMorphism μ₃ μ₁ (cospanPullbackFst h₁ h₂) ∧
      IsKernelMorphism μ₃ μ₂ (cospanPullbackSnd h₁ h₂) ∧
      (∀ x : ℝ, μ₃ x Set.univ = 1 / 2) := by
  intro h₁ h₂
  have mkHalfKernel : ∀ f : ℝ → ℝ, Continuous f →
      { κ : Kernel ℝ ℝ // (∀ x : ℝ, κ x = (1 / 2 : ℝ≥0∞) • Measure.dirac (f x)) ∧
        IsRadonSubprobabilityKernel κ } := fun f hf ↦ by
    let fn : ℝ → Measure ℝ := fun x ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac (f x)
    have hmeas : Measurable fn := by
      refine Measure.measurable_of_measurable_coe fn fun E hE ↦ ?_
      have hfn : (fun x ↦ fn x E) = fun x ↦ (1 / 2 : ℝ≥0∞) * E.indicator 1 (f x) :=
        funext fun x ↦ by simp [fn, Measure.dirac_apply' _ hE]
      rw [hfn]
      exact measurable_const.mul ((measurable_const.indicator hE).comp hf.measurable)
    refine ⟨⟨fn, hmeas⟩, fun _ ↦ rfl, ?_⟩
    rw [isRadonSubprobabilityKernel_iff, isSubprobabilityKernel_iff, isRadonKernel_iff]
    refine ⟨fun x ↦ ?_, inferInstance, fun x ↦ isRadonBorelMeasure_smul_dirac (by norm_num) (f x)⟩
    change fn x Set.univ ≤ 1
    simp [fn]
  obtain ⟨μ₀, hμ₀_eq, hμ₀⟩ := mkHalfKernel h₁ (by fun_prop)
  obtain ⟨μ₁, hμ₁_eq, hμ₁⟩ := mkHalfKernel id continuous_id
  obtain ⟨μ₂, hμ₂_eq, hμ₂⟩ := mkHalfKernel (fun x ↦ 2 * x - 1) (by fun_prop)
  have hh₁ : IsKernelMorphism μ₁ μ₀ h₁ := by
    rw [isKernelMorphism_iff]
    refine ⟨(by fun_prop : Continuous h₁).measurable, fun y ↦ ⟨y / 2, by dsimp [h₁]; ring⟩,
      fun x A hA ↦ ?_⟩
    have hpre : MeasurableSet (h₁ ⁻¹' A) := (by fun_prop : Continuous h₁).measurable hA
    by_cases hx : h₁ x ∈ A <;>
      simp [hμ₁_eq x, hμ₀_eq x, Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hA, hx]
  have hh₂ : IsKernelMorphism μ₂ μ₀ h₂ := by
    rw [isKernelMorphism_iff]
    refine ⟨(by fun_prop : Continuous h₂).measurable, fun y ↦ ⟨y - 1, by dsimp [h₂]; ring⟩,
      fun x A hA ↦ ?_⟩
    have hpre : MeasurableSet (h₂ ⁻¹' A) := (by fun_prop : Continuous h₂).measurable hA
    have heq_pt : h₂ (2 * x - 1) = h₁ x := by dsimp [h₁, h₂]; ring
    by_cases hx : h₂ (2 * x - 1) ∈ A <;>
      simp [hμ₂_eq x, hμ₀_eq x, Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hA,
        ← heq_pt, hx]
  obtain ⟨-, μ₃, hμ₃, hk₁, hk₂, -⟩ :=
    exists_radonSubprobabilityKernel_semipullback hμ₀ hμ₁ hμ₂ hh₁ hh₂
  refine ⟨μ₀, μ₁, μ₂, μ₃, hμ₀, hμ₁, hμ₂, hh₁, hh₂, hμ₃, hk₁, hk₂, fun x ↦ ?_⟩
  have huniv : μ₃ x Set.univ = μ₁ x Set.univ := by
    simpa using hk₁.measure_preimage x Set.univ MeasurableSet.univ
  rw [huniv, hμ₁_eq x]
  simp

end SubprobabilityKernelSemipullback

end Papers.arxiv_1706_02801
