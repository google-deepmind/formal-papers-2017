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

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_1706_02801.Defs

import Mathlib.Analysis.Real.Cardinality

/-!
# Counterexample to Semipullbacks Without the Borel Hypothesis

This module formalizes the counterexample on sub-Borel $\sigma$-algebras of $[0, 1]$ from Jan
Pachl and Pedro Sánchez Terraf, *"Semipullbacks of labelled Markov processes"*
(`arXiv:1706.02801v4`), under standard Lean axioms.

Even on the unit interval $S = [0, 1]$ with point-separating $\sigma$-algebras strictly coarser
than the Borel $\sigma$-algebra, a cospan of labelled Markov processes need not admit a
semipullback:

1. **Countable-cocountable $\sigma$-algebra $\Sigma$ on $[0, 1]$ and $V = [0, 1/2]$**:
   - `Papers.arxiv_1706_02801.countableCocountableMeasurableSpace`: the $\sigma$-algebra of
     countable and cocountable subsets on an arbitrary type, separating points via measurable
     singletons and lying below `borel` on $T_1$ spaces.
   - `Papers.arxiv_1706_02801.lowerHalfInterval`: the closed lower half-interval
     $V = [0, 1/2] \subseteq [0, 1]$, proved Borel-measurable yet neither countable nor
     cocountable in $[0, 1]$.

2. **Dieudonné's $\{0, 1\}$-valued measure $\mu_0$ and extended $\sigma$-algebra $\Sigma_V$**:
   - `Papers.arxiv_1706_02801.cocountableMeasure`: the $\{0, 1\}$-valued probability measure
     $\mu_0$ on $([0, 1], \Sigma)$ satisfying $\mu_0(Q) = 1 \iff Q^c$ is countable.
   - `Papers.arxiv_1706_02801.extendedCocountableMeasurableSpace`: the generated
     $\sigma$-algebra $\Sigma_V = \sigma(\Sigma \cup \{V\})$, characterized explicitly by
     countable/cocountable traces on $V$ and $V^c$, and satisfying the strict inclusions
     $\Sigma < \Sigma_V < \mathcal{B}([0, 1])$.
   - `Papers.arxiv_1706_02801.extendedCocountableMeasure`: for $r \in (0, 1)$ (and $r \in
     [0, 1]$), the probability measure $\mu_r = r\,\nu_V + (1 - r)\,\nu_{V^c}$ on $\Sigma_V$
     extending $\mu_0$ with $\mu_r(V) = r$ and matching the three-branch piecewise formula on
     $\Sigma_V$.

3. **Counterexample cospan of labelled Markov processes**:
   - `Papers.arxiv_1706_02801.counterexampleBaseLMP`, `counterexampleExtLMP`,
     `counterexampleBaseLMPObj`, `counterexampleExtLMPObj`, `counterexampleIdZigzagHom`:
     labelled Markov processes $\mathbf{S}_0$ on $([0, 1], \Sigma)$ and $\mathbf{S}_i$ on
     $([0, 1], \Sigma_V)$ transitioning from a fixed base state $s_0 \in [0, 1]$ via $\mu_0$
     (respectively $\mu_{r_i}$) and from $s \neq s_0$ via $\delta_{s_0}$, together with identity
     zigzag morphisms $\mathrm{Id}_S : \mathbf{S}_i \to \mathbf{S}_0$.
   - `Papers.arxiv_1706_02801.not_exists_semipullback_counterexampleLMP`,
     `not_hasSemipullback_counterexampleIdZigzagHom`, `not_hasSemipullbacks_lmpObj`,
     `not_hasSemipullbacks_lmpObj_unit`: for any $s_0 \in [0, 1]$, any $r_1, r_2 \in (0, 1)$ with
     $r_1 \neq r_2$, and any nonempty label set $L$, the identity zigzag cospan
     $\mathbf{S}_1 \to \mathbf{S}_0 \leftarrow \mathbf{S}_2$ witnesses behavioral equivalence
     between $\mathbf{S}_1$ and $\mathbf{S}_2$ yet admits no semipullback, so the category
     `LMPObj L` does not have semipullbacks.

## Source correspondence

Source file: `Semipullback_LMCS.tex`

- Section 6 (`\label{sec:counterexamples}`, lines 1003–1014), introductory discussion of
  point-separating sub-Borel $\sigma$-algebras on $[0, 1]$: `countableCocountableMeasurableSpace`,
  `separatesPoints_countableCocountable_unitInterval`, `lowerHalfInterval`,
  `countableCocountable_lt_extendedCocountable`, `extendedCocountable_lt_borel`.
- Section 6, Example 6.1 (`\label{exm:1}`, lines 1015–1055), measures $\mu_0$ on $\Sigma$ and
  $\mu_i$ on $\Sigma_V = \sigma(\Sigma \cup \{V\})$: `cocountableMeasure`,
  `isProbabilityMeasure_cocountableMeasure`, `cocountableMeasure_eq_one_iff`,
  `extendedCocountableMeasurableSpace`, `measurableSet_extendedCocountable_iff`,
  `extendedCocountableMeasure`, `isProbabilityMeasure_extendedCocountableMeasure`,
  `extendedCocountableMeasure_eq_cocountableMeasure`,
  `extendedCocountableMeasure_apply_piecewise`.
- Section 6, Example 6.1 (`\label{exm:1}`, lines 1035–1055), labelled Markov processes
  $\mathbf{S}_0, \mathbf{S}_1, \mathbf{S}_2$ and non-existence of a semipullback completing
  $\mathrm{Id}_S : \mathbf{S}_i \to \mathbf{S}_0$: `counterexampleBaseLMP`,
  `counterexampleBaseLMP_apply`, `counterexampleExtLMP`, `counterexampleExtLMP_apply`,
  `counterexampleIdZigzagHom`, `areBehaviorallyEquivalent_counterexampleExtLMPObj`,
  `not_exists_semipullback_counterexampleLMP`,
  `not_exists_semipullback_counterexampleLMP_unit`,
  `not_hasSemipullback_counterexampleIdZigzagHom`,
  `not_hasSemipullbacks_lmpObj`, `not_hasSemipullbacks_lmpObj_unit`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace Papers.arxiv_1706_02801

/-! ### 1. Countable-cocountable σ-algebra and uncountable subintervals of `[0, 1]` -/

section CountableCocountableAndUnitInterval

/-- The *countable-cocountable σ-algebra* on a type `α`, in which a subset `Q ⊆ α` is measurable
if and only if either `Q` is countable or its complement `Qᶜ` is countable. -/
@[instance_reducible]
def countableCocountableMeasurableSpace (α : Type*) : MeasurableSpace α where
  MeasurableSet' Q := Q.Countable ∨ Qᶜ.Countable
  measurableSet_empty := Or.inl countable_empty
  measurableSet_compl Q hQ := by
    rcases hQ with hQc | hQcc
    · exact Or.inr (by simpa using hQc)
    · exact Or.inl hQcc
  measurableSet_iUnion f hf := by
    by_cases h : ∀ i, (f i).Countable
    · exact Or.inl (countable_iUnion h)
    · push Not at h
      rcases h with ⟨i, hi⟩
      exact Or.inr (((hf i).resolve_left hi).mono (compl_subset_compl.mpr (subset_iUnion f i)))

/-- Predicate equation for `countableCocountableMeasurableSpace`. -/
lemma countableCocountableMeasurableSpace_def (α : Type*) :
    (countableCocountableMeasurableSpace α).MeasurableSet' =
      fun Q : Set α ↦ Q.Countable ∨ Qᶜ.Countable :=
  rfl

/-- A set is measurable in `countableCocountableMeasurableSpace α` iff it or its complement is
countable. -/
@[simp, grind =]
lemma measurableSet_countableCocountable_iff {α : Type*} {Q : Set α} :
    MeasurableSet[countableCocountableMeasurableSpace α] Q ↔ Q.Countable ∨ Qᶜ.Countable :=
  Iff.rfl

/-- Every countable set is measurable in the countable-cocountable σ-algebra. -/
lemma measurableSet_countableCocountable_of_countable {α : Type*} {Q : Set α}
    (hQ : Q.Countable) : MeasurableSet[countableCocountableMeasurableSpace α] Q :=
  Or.inl hQ

/-- Every cocountable set is measurable in the countable-cocountable σ-algebra. -/
lemma measurableSet_countableCocountable_of_compl_countable {α : Type*} {Q : Set α}
    (hQc : Qᶜ.Countable) : MeasurableSet[countableCocountableMeasurableSpace α] Q :=
  Or.inr hQc

/-- A set is not measurable in the countable-cocountable σ-algebra if and only if neither it nor
its complement is countable. -/
lemma not_measurableSet_countableCocountable_iff {α : Type*} {Q : Set α} :
    ¬ MeasurableSet[countableCocountableMeasurableSpace α] Q ↔ ¬ Q.Countable ∧ ¬ Qᶜ.Countable := by
  rw [measurableSet_countableCocountable_iff, not_or]

/-- Every singleton `{x}` is measurable in `countableCocountableMeasurableSpace α`. -/
lemma measurableSet_countableCocountable_singleton {α : Type*} (x : α) :
    MeasurableSet[countableCocountableMeasurableSpace α] ({x} : Set α) :=
  Or.inl (countable_singleton x)

/-- Singletons are measurable in `countableCocountableMeasurableSpace α`. -/
theorem measurableSingletonClass_countableCocountable (α : Type*) :
    @MeasurableSingletonClass α (countableCocountableMeasurableSpace α) :=
  let _ : MeasurableSpace α := countableCocountableMeasurableSpace α
  ⟨fun x ↦ Or.inl (countable_singleton x)⟩

/-- The countable-cocountable σ-algebra separates points on any type `α`. -/
theorem separatesPoints_countableCocountable (α : Type*) :
    @MeasurableSpace.SeparatesPoints α (countableCocountableMeasurableSpace α) := by
  let _ : MeasurableSpace α := countableCocountableMeasurableSpace α
  have : MeasurableSingletonClass α := measurableSingletonClass_countableCocountable α
  exact inferInstance

/-- On any `T₁` topological space, the countable-cocountable σ-algebra is coarser than the Borel
σ-algebra `borel X`. -/
theorem countableCocountable_le_borel (X : Type*) [TopologicalSpace X] [T1Space X] :
    countableCocountableMeasurableSpace X ≤ borel X := by
  borelize X
  intro Q hQ
  rcases hQ with hQc | hQcc
  · exact hQc.measurableSet
  · exact MeasurableSet.of_compl hQcc.measurableSet

private lemma not_countable_Ioo_real {a b : ℝ} (hab : a < b) : ¬ (Set.Ioo a b).Countable := by
  intro hc
  have hle : Cardinal.mk (Set.Ioo a b) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr hc
  rw [Cardinal.mk_Ioo_real hab] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

private lemma not_countable_unitInterval_of_Ioo_subset {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) {A : Set (Set.Icc (0 : ℝ) 1)}
    (hsub : ∀ r ∈ Set.Ioo a b, ∀ hr : r ∈ Set.Icc (0 : ℝ) 1, (⟨r, hr⟩ : Set.Icc (0 : ℝ) 1) ∈ A) :
    ¬ A.Countable := by
  intro hAc
  refine not_countable_Ioo_real hab ((hAc.image Subtype.val).mono ?_)
  intro r hr
  have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩
  exact ⟨⟨r, hr_mem⟩, hsub r hr hr_mem, rfl⟩

/-- The full set `Set.univ` in the unit interval `[0, 1]` is uncountable. -/
theorem not_countable_univ_unitInterval :
    ¬ (Set.univ : Set (Set.Icc (0 : ℝ) 1)).Countable :=
  not_countable_unitInterval_of_Ioo_subset le_rfl zero_lt_one le_rfl fun _ _ _ ↦ trivial

/-- The unit interval `Set.Icc (0 : ℝ) 1` is an uncountable type. -/
theorem not_countable_unitInterval : ¬ Countable (Set.Icc (0 : ℝ) 1) :=
  fun _ ↦ not_countable_univ_unitInterval (to_countable Set.univ)

/-- No subset `Q` of `[0, 1]` can have both `Q` and `Qᶜ` countable. -/
private lemma not_countable_and_compl_countable_unitInterval {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : Q.Countable) (hQc : Qᶜ.Countable) : False :=
  not_countable_univ_unitInterval (union_compl_self Q ▸ hQ.union hQc)

/-- The countable-cocountable σ-algebra separates the points of `[0, 1]`. -/
theorem separatesPoints_countableCocountable_unitInterval :
    @MeasurableSpace.SeparatesPoints (Set.Icc (0 : ℝ) 1)
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)) :=
  separatesPoints_countableCocountable (Set.Icc (0 : ℝ) 1)

/-- The closed lower half-interval `V = [0, 1/2]` viewed as a subset of `[0, 1]`. -/
def lowerHalfInterval : Set (Set.Icc (0 : ℝ) 1) :=
  {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ 1 / 2}

/-- Explicit set-builder definition of `lowerHalfInterval`. -/
lemma lowerHalfInterval_def :
    lowerHalfInterval = {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ 1 / 2} :=
  rfl

/-- Membership characterization for `lowerHalfInterval`. -/
@[simp, grind =]
lemma mem_lowerHalfInterval_iff {x : Set.Icc (0 : ℝ) 1} :
    x ∈ lowerHalfInterval ↔ (x : ℝ) ≤ 1 / 2 :=
  Iff.rfl

/-- Membership characterization for the complement `lowerHalfIntervalᶜ = (1/2, 1]`. -/
lemma mem_compl_lowerHalfInterval_iff {x : Set.Icc (0 : ℝ) 1} :
    x ∈ lowerHalfIntervalᶜ ↔ 1 / 2 < (x : ℝ) := by
  rw [mem_compl_iff, mem_lowerHalfInterval_iff, not_le]

/-- The lower half-interval `V = [0, 1/2]` in `[0, 1]` is uncountable. -/
theorem not_countable_lowerHalfInterval : ¬ lowerHalfInterval.Countable :=
  not_countable_unitInterval_of_Ioo_subset le_rfl (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) fun _ hr _ ↦ hr.2.le

/-- The upper half-interval `Vᶜ = (1/2, 1]` in `[0, 1]` is uncountable. -/
theorem not_countable_compl_lowerHalfInterval : ¬ lowerHalfIntervalᶜ.Countable :=
  not_countable_unitInterval_of_Ioo_subset (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) le_rfl fun _ hr _ ↦ mem_compl_lowerHalfInterval_iff.mpr hr.1

/-- The lower half-interval `V = [0, 1/2]` is closed in `[0, 1]`. -/
theorem isClosed_lowerHalfInterval : IsClosed lowerHalfInterval :=
  isClosed_Iic.preimage continuous_subtype_val

/-- The lower half-interval `V = [0, 1/2]` is Borel-measurable in `[0, 1]`. -/
theorem measurableSet_borel_lowerHalfInterval :
    MeasurableSet[borel (Set.Icc (0 : ℝ) 1)] lowerHalfInterval := by
  rw [← BorelSpace.measurable_eq]
  exact isClosed_lowerHalfInterval.measurableSet

/-- The lower half-interval `V = [0, 1/2]` is not measurable in the countable-cocountable
σ-algebra `Σ` on `[0, 1]`. -/
theorem not_measurableSet_countableCocountable_lowerHalfInterval :
    ¬ MeasurableSet[countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)]
        lowerHalfInterval :=
  not_measurableSet_countableCocountable_iff.mpr
    ⟨not_countable_lowerHalfInterval, not_countable_compl_lowerHalfInterval⟩

/-- On `[0, 1]`, the countable-cocountable σ-algebra is strictly coarser than the Borel
σ-algebra. -/
theorem countableCocountable_unitInterval_lt_borel :
    countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1) < borel (Set.Icc (0 : ℝ) 1) :=
  lt_of_le_of_ne (countableCocountable_le_borel _) fun h ↦
    not_measurableSet_countableCocountable_lowerHalfInterval
      (h ▸ measurableSet_borel_lowerHalfInterval)

end CountableCocountableAndUnitInterval

/-! ### 2. Cocountable probability measure `μ₀` and extended σ-algebra `Σ_V` -/

section CocountableMeasureAndExtendedSigmaAlgebra

/-- The `{0, 1}`-valued probability measure `μ₀` on `([0, 1], Σ)` satisfying
`μ₀(Q) = 1 ↔ Qᶜ` is countable for all `Q ∈ Σ`. -/
def cocountableMeasure :
    @Measure (Set.Icc (0 : ℝ) 1)
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)) :=
  @Measure.ofMeasurable (Set.Icc (0 : ℝ) 1)
    (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
    (fun Q _ ↦ @ite ℝ≥0∞ Qᶜ.Countable (Classical.propDecidable _) 1 0)
    (by
      classical
      simp [not_countable_univ_unitInterval])
    (by
      classical
      intro f hf hdisj
      by_cases hall : ∀ n, (f n).Countable
      · have hU : (⋃ n, f n).Countable := countable_iUnion hall
        have hUc : ¬ (⋃ n, f n)ᶜ.Countable :=
          not_countable_and_compl_countable_unitInterval hU
        have hfc : ∀ n, ¬ (f n)ᶜ.Countable :=
          fun n ↦ not_countable_and_compl_countable_unitInterval (hall n)
        rw [ite_eq_right_iff.mpr fun h ↦ (hUc h).elim]
        simp [hfc]
      · push Not at hall
        rcases hall with ⟨n₀, hn₀⟩
        have hn₀c : (f n₀)ᶜ.Countable :=
          (measurableSet_countableCocountable_iff.mp (hf n₀)).resolve_left hn₀
        have hUc : (⋃ n, f n)ᶜ.Countable :=
          hn₀c.mono (compl_subset_compl.mpr (subset_iUnion f n₀))
        have hother : ∀ n, n ≠ n₀ →
            @ite ℝ≥0∞ (f n)ᶜ.Countable (Classical.propDecidable _) 1 0 = 0 := by
          intro n hne
          have hfn : (f n).Countable :=
            hn₀c.mono (Disjoint.subset_compl_right (hdisj hne))
          have hfnc : ¬ (f n)ᶜ.Countable :=
            not_countable_and_compl_countable_unitInterval hfn
          simp [hfnc]
        rw [tsum_eq_single n₀ hother, ite_eq_left_iff.mpr fun h ↦ (h hUc).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hn₀c).elim])

/-- Every countable subset of `[0, 1]` has measure `0` under `cocountableMeasure`. -/
@[simp, grind =]
theorem cocountableMeasure_apply_of_countable {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : Q.Countable) : cocountableMeasure Q = 0 := by
  classical
  let _ : MeasurableSpace (Set.Icc (0 : ℝ) 1) :=
    countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)
  have hQc : ¬ Qᶜ.Countable := not_countable_and_compl_countable_unitInterval hQ
  change Measure.ofMeasurable _ _ _ Q = 0
  rw [Measure.ofMeasurable_apply Q (measurableSet_countableCocountable_of_countable hQ)]
  simp [hQc]

/-- Every cocountable subset of `[0, 1]` has measure `1` under `cocountableMeasure`. -/
@[simp, grind =]
theorem cocountableMeasure_apply_of_compl_countable {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQc : Qᶜ.Countable) : cocountableMeasure Q = 1 := by
  classical
  let _ : MeasurableSpace (Set.Icc (0 : ℝ) 1) :=
    countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)
  change Measure.ofMeasurable _ _ _ Q = 1
  rw [Measure.ofMeasurable_apply Q (measurableSet_countableCocountable_of_compl_countable hQc)]
  simp [hQc]

/-- `cocountableMeasure` (`μ₀`) is a probability measure on `([0, 1], Σ)`. -/
theorem isProbabilityMeasure_cocountableMeasure :
    @IsProbabilityMeasure (Set.Icc (0 : ℝ) 1)
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)) cocountableMeasure :=
  let _ : MeasurableSpace (Set.Icc (0 : ℝ) 1) :=
    countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)
  ⟨cocountableMeasure_apply_of_compl_countable (by simp)⟩

/-- On `Σ`, `cocountableMeasure` takes values strictly in `{0, 1}`. -/
theorem cocountableMeasure_eq_zero_or_one {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : MeasurableSet[countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)] Q) :
    cocountableMeasure Q = 0 ∨ cocountableMeasure Q = 1 :=
  (measurableSet_countableCocountable_iff.mp hQ).imp
    cocountableMeasure_apply_of_countable cocountableMeasure_apply_of_compl_countable

/-- Defining characterization of `μ₀`: for every `Q ∈ Σ`, `μ₀(Q) = 1` if and only if `Q` has
countable complement. -/
theorem cocountableMeasure_eq_one_iff {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : MeasurableSet[countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)] Q) :
    cocountableMeasure Q = 1 ↔ Qᶜ.Countable := by
  refine ⟨fun h1 ↦ ?_, cocountableMeasure_apply_of_compl_countable⟩
  rcases measurableSet_countableCocountable_iff.mp hQ with hQc | hQcc
  · rw [cocountableMeasure_apply_of_countable hQc] at h1
    exact absurd h1 zero_ne_one
  · exact hQcc

/-- Dual characterization of `μ₀`: for every `Q ∈ Σ`, `μ₀(Q) = 0` if and only if `Q` is
countable. -/
theorem cocountableMeasure_eq_zero_iff {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : MeasurableSet[countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)] Q) :
    cocountableMeasure Q = 0 ↔ Q.Countable := by
  refine ⟨fun h0 ↦ ?_, cocountableMeasure_apply_of_countable⟩
  rcases measurableSet_countableCocountable_iff.mp hQ with hQc | hQcc
  · exact hQc
  · rw [cocountableMeasure_apply_of_compl_countable hQcc] at h0
    exact absurd h0 one_ne_zero

/-- Every singleton `{x}` in `[0, 1]` has `cocountableMeasure` equal to `0`. -/
lemma cocountableMeasure_singleton (x : Set.Icc (0 : ℝ) 1) :
    cocountableMeasure ({x} : Set (Set.Icc (0 : ℝ) 1)) = 0 :=
  cocountableMeasure_apply_of_countable (countable_singleton x)

/-- The extended σ-algebra `Σ_V = σ(Σ ∪ {V})` on `[0, 1]` generated by the countable-cocountable
σ-algebra `Σ` together with `V = [0, 1/2]`. -/
@[instance_reducible]
def extendedCocountableMeasurableSpace : MeasurableSpace (Set.Icc (0 : ℝ) 1) :=
  MeasurableSpace.generateFrom
    ({Q : Set (Set.Icc (0 : ℝ) 1) |
        MeasurableSet[countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)] Q} ∪
      {lowerHalfInterval})

/-- Explicit `generateFrom` equation for `extendedCocountableMeasurableSpace`. -/
lemma extendedCocountableMeasurableSpace_def :
    extendedCocountableMeasurableSpace =
      MeasurableSpace.generateFrom
        ({Q : Set (Set.Icc (0 : ℝ) 1) |
            MeasurableSet[countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)] Q} ∪
          {lowerHalfInterval}) :=
  rfl

/-- `Σ_V` coincides with the lattice supremum `Σ ⊔ MeasurableSpace.generateFrom {V}`. -/
theorem extendedCocountableMeasurableSpace_eq_sup :
    extendedCocountableMeasurableSpace =
      countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1) ⊔
        MeasurableSpace.generateFrom {lowerHalfInterval} := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (sup_le ?_ ?_)
  · rintro Q (hQ | rfl)
    · exact (le_sup_left : countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1) ≤ _) Q hQ
    · exact (le_sup_right : MeasurableSpace.generateFrom {lowerHalfInterval} ≤ _) _
        (MeasurableSpace.measurableSet_generateFrom rfl)
  · exact fun Q hQ ↦ MeasurableSpace.measurableSet_generateFrom (Or.inl hQ)
  · exact MeasurableSpace.generateFrom_le fun Q hQ ↦
      MeasurableSpace.measurableSet_generateFrom (Or.inr hQ)

/-- The countable-cocountable σ-algebra `Σ` is coarser than `Σ_V`. -/
theorem countableCocountable_le_extendedCocountable :
    countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1) ≤
      extendedCocountableMeasurableSpace :=
  fun _ hQ ↦ MeasurableSpace.measurableSet_generateFrom (Or.inl hQ)

/-- Every `Σ`-measurable subset of `[0, 1]` is `Σ_V`-measurable. -/
lemma measurableSet_extendedCocountable_of_countableCocountable {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : MeasurableSet[countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)] Q) :
    MeasurableSet[extendedCocountableMeasurableSpace] Q :=
  countableCocountable_le_extendedCocountable Q hQ

/-- The lower half-interval `V = [0, 1/2]` is measurable in `Σ_V`. -/
@[simp]
lemma measurableSet_extendedCocountable_lowerHalfInterval :
    MeasurableSet[extendedCocountableMeasurableSpace] lowerHalfInterval :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr rfl)

/-- Every singleton `{x}` in `[0, 1]` is measurable in `Σ_V`. -/
lemma measurableSet_extendedCocountable_singleton (x : Set.Icc (0 : ℝ) 1) :
    MeasurableSet[extendedCocountableMeasurableSpace] ({x} : Set (Set.Icc (0 : ℝ) 1)) :=
  measurableSet_extendedCocountable_of_countableCocountable
    (measurableSet_countableCocountable_singleton x)

/-- Singletons are measurable in `([0, 1], Σ_V)`. -/
theorem measurableSingletonClass_extendedCocountable :
    @MeasurableSingletonClass (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace :=
  let _ : MeasurableSpace (Set.Icc (0 : ℝ) 1) := extendedCocountableMeasurableSpace
  ⟨measurableSet_extendedCocountable_singleton⟩

/-- The extended σ-algebra `Σ_V` separates the points of `[0, 1]`. -/
theorem separatesPoints_extendedCocountable :
    @MeasurableSpace.SeparatesPoints (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace := by
  let _ : MeasurableSpace (Set.Icc (0 : ℝ) 1) := extendedCocountableMeasurableSpace
  have : MeasurableSingletonClass (Set.Icc (0 : ℝ) 1) :=
    measurableSingletonClass_extendedCocountable
  exact inferInstance

@[instance_reducible]
private def traceCocountableMeasurableSpace : MeasurableSpace (Set.Icc (0 : ℝ) 1) where
  MeasurableSet' Q :=
    ((Q ∩ lowerHalfInterval).Countable ∨ (lowerHalfInterval \ Q).Countable) ∧
      ((Q ∩ lowerHalfIntervalᶜ).Countable ∨ (lowerHalfIntervalᶜ \ Q).Countable)
  measurableSet_empty := ⟨Or.inl (by simp), Or.inl (by simp)⟩
  measurableSet_compl Q hQ := by
    have heq₁ : Qᶜ ∩ lowerHalfInterval = lowerHalfInterval \ Q := inter_comm _ _
    have hsub₁ : lowerHalfInterval \ Qᶜ = Q ∩ lowerHalfInterval := by
      ext x; simp [and_comm]
    have heq₂ : Qᶜ ∩ lowerHalfIntervalᶜ = lowerHalfIntervalᶜ \ Q := inter_comm _ _
    have hsub₂ : lowerHalfIntervalᶜ \ Qᶜ = Q ∩ lowerHalfIntervalᶜ := by
      ext x; simp [and_comm]
    rw [heq₁, hsub₁, heq₂, hsub₂]
    exact ⟨hQ.1.symm, hQ.2.symm⟩
  measurableSet_iUnion f hf := by
    refine ⟨?_, ?_⟩
    · by_cases hV : ∀ n, (f n ∩ lowerHalfInterval).Countable
      · refine Or.inl ?_
        rw [iUnion_inter]
        exact countable_iUnion hV
      · push Not at hV
        rcases hV with ⟨n₀, hn₀⟩
        refine Or.inr (((hf n₀).1.resolve_left hn₀).mono ?_)
        exact sdiff_subset_sdiff_right (subset_iUnion f n₀)
    · by_cases hVc : ∀ n, (f n ∩ lowerHalfIntervalᶜ).Countable
      · refine Or.inl ?_
        rw [iUnion_inter]
        exact countable_iUnion hVc
      · push Not at hVc
        rcases hVc with ⟨n₀, hn₀⟩
        refine Or.inr (((hf n₀).2.resolve_left hn₀).mono ?_)
        exact sdiff_subset_sdiff_right (subset_iUnion f n₀)

/-- **Structural characterization of `Σ_V`**: a subset `Q ⊆ [0, 1]` is `Σ_V`-measurable if and
only if its intersection with `V = [0, 1/2]` is countable or cocountable in `V` and its
intersection with `Vᶜ = (1/2, 1]` is countable or cocountable in `Vᶜ`. -/
theorem measurableSet_extendedCocountable_iff {Q : Set (Set.Icc (0 : ℝ) 1)} :
    MeasurableSet[extendedCocountableMeasurableSpace] Q ↔
      ((Q ∩ lowerHalfInterval).Countable ∨ (lowerHalfInterval \ Q).Countable) ∧
        ((Q ∩ lowerHalfIntervalᶜ).Countable ∨ (lowerHalfIntervalᶜ \ Q).Countable) := by
  refine ⟨fun hQ ↦ ?_, fun ⟨hV, hVc⟩ ↦ ?_⟩
  · refine MeasurableSpace.generateFrom_le (m := traceCocountableMeasurableSpace) ?_ Q hQ
    rintro A (hA | rfl)
    · rcases measurableSet_countableCocountable_iff.mp hA with hAc | hAcc
      · exact ⟨Or.inl (hAc.mono inter_subset_left), Or.inl (hAc.mono inter_subset_left)⟩
      · exact ⟨Or.inr (hAcc.mono fun _ hx ↦ hx.2), Or.inr (hAcc.mono fun _ hx ↦ hx.2)⟩
    · exact ⟨Or.inr (by simp), Or.inl (by simp)⟩
  · let _ : MeasurableSpace (Set.Icc (0 : ℝ) 1) := extendedCocountableMeasurableSpace
    have hm_part : ∀ H : Set (Set.Icc (0 : ℝ) 1), MeasurableSet H →
        ((Q ∩ H).Countable ∨ (H \ Q).Countable) → MeasurableSet (Q ∩ H) := by
      intro H hH hcase
      rcases hcase with h_inter | h_diff
      · exact measurableSet_extendedCocountable_of_countableCocountable (Or.inl h_inter)
      · have h_eq : Q ∩ H = H \ (H \ Q) := by ext x; simp [and_comm]
        rw [h_eq]
        exact hH.diff (measurableSet_extendedCocountable_of_countableCocountable (Or.inl h_diff))
    have h₁ : MeasurableSet (Q ∩ lowerHalfInterval) :=
      hm_part lowerHalfInterval measurableSet_extendedCocountable_lowerHalfInterval hV
    have h₂ : MeasurableSet (Q ∩ lowerHalfIntervalᶜ) :=
      hm_part lowerHalfIntervalᶜ measurableSet_extendedCocountable_lowerHalfInterval.compl hVc
    rw [← inter_union_compl Q lowerHalfInterval]
    exact h₁.union h₂

/-- Strict inclusion `Σ < Σ_V` on `[0, 1]`. -/
theorem countableCocountable_lt_extendedCocountable :
    countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1) <
      extendedCocountableMeasurableSpace :=
  lt_of_le_of_ne countableCocountable_le_extendedCocountable fun h ↦
    not_measurableSet_countableCocountable_lowerHalfInterval
      (h.symm ▸ measurableSet_extendedCocountable_lowerHalfInterval)

/-- The extended σ-algebra `Σ_V` is coarser than the Borel σ-algebra on `[0, 1]`. -/
theorem extendedCocountable_le_borel :
    extendedCocountableMeasurableSpace ≤ borel (Set.Icc (0 : ℝ) 1) := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro Q (hQ | rfl)
  · exact countableCocountable_le_borel _ Q hQ
  · exact measurableSet_borel_lowerHalfInterval

/-- Strict inclusion `Σ_V < borel ([0, 1])`: the closed subinterval `[0, 1/4]` is Borel-measurable
in `[0, 1]` yet neither countable nor cocountable inside `V = [0, 1/2]`, hence not in `Σ_V`. -/
theorem extendedCocountable_lt_borel :
    extendedCocountableMeasurableSpace < borel (Set.Icc (0 : ℝ) 1) := by
  refine lt_of_le_of_ne extendedCocountable_le_borel fun h ↦ ?_
  let W : Set (Set.Icc (0 : ℝ) 1) := {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ 1 / 4}
  have hW_borel : MeasurableSet[borel (Set.Icc (0 : ℝ) 1)] W := by
    rw [← BorelSpace.measurable_eq]
    exact (isClosed_Iic.preimage continuous_subtype_val).measurableSet
  have hW_ext : MeasurableSet[extendedCocountableMeasurableSpace] W := h ▸ hW_borel
  have hW_inter : ¬ (W ∩ lowerHalfInterval).Countable :=
    not_countable_unitInterval_of_Ioo_subset le_rfl (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
      fun _ hr _ ↦ ⟨hr.2.le, hr.2.le.trans (by norm_num)⟩
  have hW_diff : ¬ (lowerHalfInterval \ W).Countable :=
    not_countable_unitInterval_of_Ioo_subset (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      fun _ hr _ ↦ ⟨hr.2.le, not_le.mpr hr.1⟩
  exact ((measurableSet_extendedCocountable_iff.mp hW_ext).1).elim hW_inter hW_diff

end CocountableMeasureAndExtendedSigmaAlgebra

/-! ### 3. Extended probability measures `μ_r` on `([0, 1], Σ_V)` -/

section ExtendedCocountableMeasures

private lemma not_inter_and_diff_countable {H Q : Set (Set.Icc (0 : ℝ) 1)} (hH : ¬ H.Countable)
    (h_inter : (Q ∩ H).Countable) (h_diff : (H \ Q).Countable) : False := by
  refine hH ((h_inter.union h_diff).mono fun x hx ↦ ?_)
  by_cases hxQ : x ∈ Q
  · exact Or.inl ⟨hxQ, hx⟩
  · exact Or.inr ⟨hx, hxQ⟩

private lemma countablyAdditive_relCocountable {H : Set (Set.Icc (0 : ℝ) 1)}
    (hH_uncount : ¬ H.Countable)
    (hH_dichot : ∀ Q, MeasurableSet[extendedCocountableMeasurableSpace] Q →
      (Q ∩ H).Countable ∨ (H \ Q).Countable)
    (f : ℕ → Set (Set.Icc (0 : ℝ) 1))
    (hf : ∀ n, MeasurableSet[extendedCocountableMeasurableSpace] (f n))
    (hdisj : Pairwise (Function.onFun Disjoint f)) :
    (@ite ℝ≥0∞ (H \ ⋃ n, f n).Countable (Classical.propDecidable _) 1 0) =
      ∑' n, @ite ℝ≥0∞ (H \ f n).Countable (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hall : ∀ n, (f n ∩ H).Countable
  · have hU_inter : ((⋃ n, f n) ∩ H).Countable := by
      rw [iUnion_inter]
      exact countable_iUnion hall
    have hU_diff : ¬ (H \ ⋃ n, f n).Countable :=
      not_inter_and_diff_countable hH_uncount hU_inter
    have hf_diff : ∀ n, ¬ (H \ f n).Countable :=
      fun n ↦ not_inter_and_diff_countable hH_uncount (hall n)
    rw [ite_eq_right_iff.mpr fun h ↦ (hU_diff h).elim]
    simp [hf_diff]
  · push Not at hall
    rcases hall with ⟨n₀, hn₀⟩
    have hn₀_diff : (H \ f n₀).Countable :=
      (hH_dichot (f n₀) (hf n₀)).resolve_left hn₀
    have hU_diff : (H \ ⋃ n, f n).Countable :=
      hn₀_diff.mono (sdiff_subset_sdiff_right (subset_iUnion f n₀))
    have hother : ∀ n, n ≠ n₀ →
        @ite ℝ≥0∞ (H \ f n).Countable (Classical.propDecidable _) 1 0 = 0 := by
      intro n hne
      have hfn_inter : (f n ∩ H).Countable := by
        refine hn₀_diff.mono fun x ⟨hxfn, hxH⟩ ↦ ?_
        exact ⟨hxH, Set.disjoint_left.mp (hdisj hne) hxfn⟩
      have hfn_diff : ¬ (H \ f n).Countable :=
        not_inter_and_diff_countable hH_uncount hfn_inter
      simp [hfn_diff]
    rw [tsum_eq_single n₀ hother, ite_eq_left_iff.mpr fun h ↦ (h hU_diff).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hn₀_diff).elim]

/-- The `{0, 1}`-valued probability measure `ν_V` on `([0, 1], Σ_V)` assigning `1` to `Q ∈ Σ_V` if
and only if `V \ Q` is countable. -/
def lowerHalfRelMeasure :
    @Measure (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace :=
  @Measure.ofMeasurable (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace
    (fun Q _ ↦ @ite ℝ≥0∞ (lowerHalfInterval \ Q).Countable (Classical.propDecidable _) 1 0)
    (by
      classical
      simp [not_countable_lowerHalfInterval])
    (by
      exact countablyAdditive_relCocountable not_countable_lowerHalfInterval
        fun _ hQ ↦ (measurableSet_extendedCocountable_iff.mp hQ).1)

/-- The `{0, 1}`-valued probability measure `ν_{Vᶜ}` on `([0, 1], Σ_V)` assigning `1` to
`Q ∈ Σ_V` if and only if `Vᶜ \ Q` is countable. -/
def upperHalfRelMeasure :
    @Measure (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace :=
  @Measure.ofMeasurable (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace
    (fun Q _ ↦ @ite ℝ≥0∞ (lowerHalfIntervalᶜ \ Q).Countable (Classical.propDecidable _) 1 0)
    (by
      classical
      simp [not_countable_compl_lowerHalfInterval])
    (by
      exact countablyAdditive_relCocountable not_countable_compl_lowerHalfInterval
        fun _ hQ ↦ (measurableSet_extendedCocountable_iff.mp hQ).2)

private lemma lowerHalfRelMeasure_apply_of_diff_countable {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : MeasurableSet[extendedCocountableMeasurableSpace] Q)
    (hd : (lowerHalfInterval \ Q).Countable) :
    lowerHalfRelMeasure Q = 1 := by
  classical
  let _ : MeasurableSpace (Set.Icc (0 : ℝ) 1) := extendedCocountableMeasurableSpace
  change Measure.ofMeasurable _ _ _ Q = 1
  rw [Measure.ofMeasurable_apply Q hQ]
  simp [hd]

private lemma lowerHalfRelMeasure_apply_of_inter_countable {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : MeasurableSet[extendedCocountableMeasurableSpace] Q)
    (hi : (Q ∩ lowerHalfInterval).Countable) :
    lowerHalfRelMeasure Q = 0 := by
  classical
  let _ : MeasurableSpace (Set.Icc (0 : ℝ) 1) := extendedCocountableMeasurableSpace
  have hnd : ¬ (lowerHalfInterval \ Q).Countable :=
    not_inter_and_diff_countable not_countable_lowerHalfInterval hi
  change Measure.ofMeasurable _ _ _ Q = 0
  rw [Measure.ofMeasurable_apply Q hQ]
  simp [hnd]

private lemma upperHalfRelMeasure_apply_of_diff_countable {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : MeasurableSet[extendedCocountableMeasurableSpace] Q)
    (hd : (lowerHalfIntervalᶜ \ Q).Countable) :
    upperHalfRelMeasure Q = 1 := by
  classical
  let _ : MeasurableSpace (Set.Icc (0 : ℝ) 1) := extendedCocountableMeasurableSpace
  change Measure.ofMeasurable _ _ _ Q = 1
  rw [Measure.ofMeasurable_apply Q hQ]
  simp [hd]

private lemma upperHalfRelMeasure_apply_of_inter_countable {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : MeasurableSet[extendedCocountableMeasurableSpace] Q)
    (hi : (Q ∩ lowerHalfIntervalᶜ).Countable) :
    upperHalfRelMeasure Q = 0 := by
  classical
  let _ : MeasurableSpace (Set.Icc (0 : ℝ) 1) := extendedCocountableMeasurableSpace
  have hnd : ¬ (lowerHalfIntervalᶜ \ Q).Countable :=
    not_inter_and_diff_countable not_countable_compl_lowerHalfInterval hi
  change Measure.ofMeasurable _ _ _ Q = 0
  rw [Measure.ofMeasurable_apply Q hQ]
  simp [hnd]

/-- For a real parameter `r`, the measure `μ_r = r • ν_V + (1 - r) • ν_{Vᶜ}` on `([0, 1], Σ_V)`.
For `r ∈ [0, 1]` (and in particular `r ∈ (0, 1)`), `μ_r` is a probability measure extending
`cocountableMeasure` (`μ₀`) from `Σ` to `Σ_V` with `μ_r(V) = r`. -/
def extendedCocountableMeasure (r : ℝ) :
    @Measure (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace :=
  ENNReal.ofReal r • lowerHalfRelMeasure + ENNReal.ofReal (1 - r) • upperHalfRelMeasure

/-- Explicit linear-combination equation for `extendedCocountableMeasure`. -/
lemma extendedCocountableMeasure_def (r : ℝ) :
    extendedCocountableMeasure r =
      ENNReal.ofReal r • lowerHalfRelMeasure + ENNReal.ofReal (1 - r) • upperHalfRelMeasure :=
  rfl

private lemma extendedCocountableMeasure_apply_raw (r : ℝ) (Q : Set (Set.Icc (0 : ℝ) 1)) :
    extendedCocountableMeasure r Q =
      ENNReal.ofReal r * lowerHalfRelMeasure Q +
        ENNReal.ofReal (1 - r) * upperHalfRelMeasure Q := by
  let _ : MeasurableSpace (Set.Icc (0 : ℝ) 1) := extendedCocountableMeasurableSpace
  simp [extendedCocountableMeasure_def]

/-- `extendedCocountableMeasure r` assigns measure `ENNReal.ofReal r` to `V = [0, 1/2]`. -/
@[simp, grind =]
theorem extendedCocountableMeasure_lowerHalfInterval (r : ℝ) :
    extendedCocountableMeasure r lowerHalfInterval = ENNReal.ofReal r := by
  rw [extendedCocountableMeasure_apply_raw,
    lowerHalfRelMeasure_apply_of_diff_countable
      measurableSet_extendedCocountable_lowerHalfInterval (by simp),
    upperHalfRelMeasure_apply_of_inter_countable
      measurableSet_extendedCocountable_lowerHalfInterval (by simp)]
  simp

/-- `extendedCocountableMeasure r` assigns measure `ENNReal.ofReal (1 - r)` to `Vᶜ = (1/2, 1]`. -/
theorem extendedCocountableMeasure_compl_lowerHalfInterval (r : ℝ) :
    extendedCocountableMeasure r lowerHalfIntervalᶜ = ENNReal.ofReal (1 - r) := by
  let _ : MeasurableSpace (Set.Icc (0 : ℝ) 1) := extendedCocountableMeasurableSpace
  have hVc : MeasurableSet lowerHalfIntervalᶜ :=
    measurableSet_extendedCocountable_lowerHalfInterval.compl
  rw [extendedCocountableMeasure_apply_raw,
    lowerHalfRelMeasure_apply_of_inter_countable hVc
      (by rw [inter_comm, inter_compl_self]; exact countable_empty),
    upperHalfRelMeasure_apply_of_diff_countable hVc (by simp)]
  simp

/-- For every `r ∈ [0, 1]`, `extendedCocountableMeasure r` is a probability measure on
`([0, 1], Σ_V)`. -/
theorem isProbabilityMeasure_extendedCocountableMeasure_of_mem_Icc {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    @IsProbabilityMeasure (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace
      (extendedCocountableMeasure r) := by
  let _ : MeasurableSpace (Set.Icc (0 : ℝ) 1) := extendedCocountableMeasurableSpace
  refine ⟨?_⟩
  rw [extendedCocountableMeasure_apply_raw,
    lowerHalfRelMeasure_apply_of_diff_countable MeasurableSet.univ (by simp),
    upperHalfRelMeasure_apply_of_diff_countable MeasurableSet.univ (by simp),
    mul_one, mul_one, ← ENNReal.ofReal_add hr.1 (sub_nonneg.mpr hr.2), add_sub_cancel,
    ENNReal.ofReal_one]

/-- For every `r ∈ (0, 1)`, `extendedCocountableMeasure r` is a probability measure on
`([0, 1], Σ_V)`. -/
theorem isProbabilityMeasure_extendedCocountableMeasure {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    @IsProbabilityMeasure (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace
      (extendedCocountableMeasure r) :=
  isProbabilityMeasure_extendedCocountableMeasure_of_mem_Icc (Ioo_subset_Icc_self hr)

/-- For every `r ∈ [0, 1]`, `extendedCocountableMeasure r` extends `cocountableMeasure` (`μ₀`)
from `Σ` to `Σ_V`. -/
theorem extendedCocountableMeasure_eq_cocountableMeasure_of_mem_Icc {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : MeasurableSet[countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)] Q) :
    extendedCocountableMeasure r Q = cocountableMeasure Q := by
  have hQ_ext : MeasurableSet[extendedCocountableMeasurableSpace] Q :=
    measurableSet_extendedCocountable_of_countableCocountable hQ
  rcases measurableSet_countableCocountable_iff.mp hQ with hQc | hQcc
  · rw [cocountableMeasure_apply_of_countable hQc, extendedCocountableMeasure_apply_raw,
      lowerHalfRelMeasure_apply_of_inter_countable hQ_ext (hQc.mono inter_subset_left),
      upperHalfRelMeasure_apply_of_inter_countable hQ_ext (hQc.mono inter_subset_left)]
    simp
  · rw [cocountableMeasure_apply_of_compl_countable hQcc, extendedCocountableMeasure_apply_raw,
      lowerHalfRelMeasure_apply_of_diff_countable hQ_ext (hQcc.mono fun _ hx ↦ hx.2),
      upperHalfRelMeasure_apply_of_diff_countable hQ_ext (hQcc.mono fun _ hx ↦ hx.2),
      mul_one, mul_one, ← ENNReal.ofReal_add hr.1 (sub_nonneg.mpr hr.2), add_sub_cancel,
      ENNReal.ofReal_one]

/-- For every `r ∈ (0, 1)`, `extendedCocountableMeasure r` agrees with `cocountableMeasure` (`μ₀`)
on all `Σ`-measurable sets. -/
theorem extendedCocountableMeasure_eq_cocountableMeasure {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : MeasurableSet[countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)] Q) :
    extendedCocountableMeasure r Q = cocountableMeasure Q :=
  extendedCocountableMeasure_eq_cocountableMeasure_of_mem_Icc (Ioo_subset_Icc_self hr) hQ

/-- Second branch of `μ_r`: if `Q ∈ Σ_V \ Σ` and `Q \ V` is countable, then `μ_r(Q) = r`. -/
theorem extendedCocountableMeasure_eq_ofReal (r : ℝ) {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : MeasurableSet[extendedCocountableMeasurableSpace] Q)
    (hQ_not_cc : ¬ MeasurableSet[countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)] Q)
    (hdiff : (Q \ lowerHalfInterval).Countable) :
    extendedCocountableMeasure r Q = ENNReal.ofReal r := by
  have hinter_Vc : (Q ∩ lowerHalfIntervalᶜ).Countable := hdiff
  have hnot_inter_V : ¬ (Q ∩ lowerHalfInterval).Countable := fun hinter_V ↦ by
    refine hQ_not_cc (Or.inl ?_)
    rw [← inter_union_compl Q lowerHalfInterval]
    exact hinter_V.union hinter_Vc
  have hdiff_V : (lowerHalfInterval \ Q).Countable :=
    ((measurableSet_extendedCocountable_iff.mp hQ).1).resolve_left hnot_inter_V
  rw [extendedCocountableMeasure_apply_raw,
    lowerHalfRelMeasure_apply_of_diff_countable hQ hdiff_V,
    upperHalfRelMeasure_apply_of_inter_countable hQ hinter_Vc]
  simp

/-- Third branch of `μ_r`: if `Q ∈ Σ_V \ Σ` and `Q \ V` is not countable, then
`μ_r(Q) = 1 - r`. -/
theorem extendedCocountableMeasure_eq_ofReal_one_sub (r : ℝ) {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : MeasurableSet[extendedCocountableMeasurableSpace] Q)
    (hQ_not_cc : ¬ MeasurableSet[countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)] Q)
    (hnot_diff : ¬ (Q \ lowerHalfInterval).Countable) :
    extendedCocountableMeasure r Q = ENNReal.ofReal (1 - r) := by
  have hnot_inter_Vc : ¬ (Q ∩ lowerHalfIntervalᶜ).Countable := hnot_diff
  have hdiff_Vc : (lowerHalfIntervalᶜ \ Q).Countable :=
    ((measurableSet_extendedCocountable_iff.mp hQ).2).resolve_left hnot_inter_Vc
  have hnot_diff_V : ¬ (lowerHalfInterval \ Q).Countable := fun hdiff_V ↦ by
    refine hQ_not_cc (Or.inr ?_)
    have hQc_eq : Qᶜ = (lowerHalfInterval \ Q) ∪ (lowerHalfIntervalᶜ \ Q) := by
      ext x; by_cases hx : x ∈ lowerHalfInterval <;> simp [hx]
    rw [hQc_eq]
    exact hdiff_V.union hdiff_Vc
  have hinter_V : (Q ∩ lowerHalfInterval).Countable :=
    ((measurableSet_extendedCocountable_iff.mp hQ).1).resolve_right hnot_diff_V
  rw [extendedCocountableMeasure_apply_raw,
    lowerHalfRelMeasure_apply_of_inter_countable hQ hinter_V,
    upperHalfRelMeasure_apply_of_diff_countable hQ hdiff_Vc]
  simp

/-- **Three-branch piecewise characterization of `μ_r` on `Σ_V`**: for every `r ∈ [0, 1]` and
`Q ∈ Σ_V`, `μ_r(Q)` equals `μ₀(Q)` if `Q ∈ Σ`, `r` if `Q ∈ Σ_V \ Σ` and `Q \ V` is countable,
and `1 - r` otherwise. -/
theorem extendedCocountableMeasure_apply_piecewise_of_mem_Icc {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : MeasurableSet[extendedCocountableMeasurableSpace] Q)
    [Decidable (MeasurableSet[countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)] Q)]
    [Decidable (Q \ lowerHalfInterval).Countable] :
    extendedCocountableMeasure r Q =
      if MeasurableSet[countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)] Q then
        cocountableMeasure Q
      else if (Q \ lowerHalfInterval).Countable then
        ENNReal.ofReal r
      else
        ENNReal.ofReal (1 - r) := by
  split_ifs with hQ_cc hdiff
  · exact extendedCocountableMeasure_eq_cocountableMeasure_of_mem_Icc hr hQ_cc
  · exact extendedCocountableMeasure_eq_ofReal r hQ hQ_cc hdiff
  · exact extendedCocountableMeasure_eq_ofReal_one_sub r hQ hQ_cc hdiff

/-- **Three-branch piecewise characterization of `μ_r` on `Σ_V`** for `r ∈ (0, 1)`. -/
theorem extendedCocountableMeasure_apply_piecewise {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {Q : Set (Set.Icc (0 : ℝ) 1)}
    (hQ : MeasurableSet[extendedCocountableMeasurableSpace] Q)
    [Decidable (MeasurableSet[countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)] Q)]
    [Decidable (Q \ lowerHalfInterval).Countable] :
    extendedCocountableMeasure r Q =
      if MeasurableSet[countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)] Q then
        cocountableMeasure Q
      else if (Q \ lowerHalfInterval).Countable then
        ENNReal.ofReal r
      else
        ENNReal.ofReal (1 - r) :=
  extendedCocountableMeasure_apply_piecewise_of_mem_Icc (Ioo_subset_Icc_self hr) hQ

/-- Distinct parameters `r₁ ≠ r₂` in `(0, 1)` yield distinct probability measures
`μ_{r₁} ≠ μ_{r₂}` on `([0, 1], Σ_V)`. -/
theorem extendedCocountableMeasure_ne_of_ne {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hr₂ : r₂ ∈ Set.Ioo (0 : ℝ) 1) (hne : r₁ ≠ r₂) :
    extendedCocountableMeasure r₁ ≠ extendedCocountableMeasure r₂ := by
  intro heq
  have hV := congrArg (fun μ ↦ μ lowerHalfInterval) heq
  simp only [extendedCocountableMeasure_lowerHalfInterval] at hV
  have hreal := congrArg ENNReal.toReal hV
  rw [ENNReal.toReal_ofReal hr₁.1.le, ENNReal.toReal_ofReal hr₂.1.le] at hreal
  exact hne hreal

end ExtendedCocountableMeasures

/-! ### 4. Counterexample cospan of labelled Markov processes and non-existence of semipullbacks -/

section CounterexampleLMPCospan

universe w u

/-- The base transition kernel `τ₀` on `([0, 1], Σ)` mapping `s₀ ↦ μ₀` and `s ≠ s₀ ↦ δ_{s₀}`. -/
def counterexampleBaseKernel (s₀ : Set.Icc (0 : ℝ) 1) :
    @Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)) :=
  @Kernel.piecewise (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
    (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
    (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
    ({s₀} : Set (Set.Icc (0 : ℝ) 1)) (Classical.decPred _)
    (measurableSet_countableCocountable_singleton s₀)
    (@Kernel.const (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)) cocountableMeasure)
    (@Kernel.const (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
      (@Measure.dirac (Set.Icc (0 : ℝ) 1)
        (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)) s₀))

/-- `counterexampleBaseKernel s₀` is a Markov (probability) kernel on `([0, 1], Σ)`. -/
theorem isMarkovKernel_counterexampleBaseKernel (s₀ : Set.Icc (0 : ℝ) 1) :
    @IsMarkovKernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
      (counterexampleBaseKernel s₀) := by
  refine ⟨fun s ↦ ⟨?_⟩⟩
  change (@ite _ (s ∈ ({s₀} : Set (Set.Icc (0 : ℝ) 1))) (Classical.decPred _ s)
    cocountableMeasure
    (@Measure.dirac (Set.Icc (0 : ℝ) 1)
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)) s₀)) Set.univ = 1
  split_ifs
  · exact @IsProbabilityMeasure.measure_univ _
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)) cocountableMeasure
      isProbabilityMeasure_cocountableMeasure
  · exact @Measure.dirac_apply_of_mem _
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)) Set.univ s₀ trivial

/-- The base labelled Markov process `S₀ = ([0, 1], Σ, τ₀)` with label type `L` and distinguished
state `s₀ ∈ [0, 1]`. -/
def counterexampleBaseLMP (L : Type w) (s₀ : Set.Icc (0 : ℝ) 1) :
    @LMP L (Set.Icc (0 : ℝ) 1) (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)) :=
  @LMP.mk L (Set.Icc (0 : ℝ) 1) (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
    (fun _ ↦ counterexampleBaseKernel s₀)
    (by
      exact fun _ ↦
        @isSubprobabilityKernel_of_isMarkovKernel _ _
          (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
          (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
          (counterexampleBaseKernel s₀) (isMarkovKernel_counterexampleBaseKernel s₀))

/-- Transition of `counterexampleBaseLMP` from the distinguished state `s₀` equals `μ₀`. -/
@[simp, grind =]
lemma counterexampleBaseLMP_apply_self (L : Type w) (s₀ : Set.Icc (0 : ℝ) 1) (a : L)
    (A : Set (Set.Icc (0 : ℝ) 1)) :
    @LMP.τ L (Set.Icc (0 : ℝ) 1) (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
      (counterexampleBaseLMP L s₀) a s₀ A = cocountableMeasure A := by
  change (@ite _ (s₀ ∈ ({s₀} : Set (Set.Icc (0 : ℝ) 1))) (Classical.decPred _ s₀)
    cocountableMeasure
    (@Measure.dirac (Set.Icc (0 : ℝ) 1)
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)) s₀)) A = cocountableMeasure A
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Transition of `counterexampleBaseLMP` from `s ≠ s₀` to a set containing `s₀` has mass `1`. -/
lemma counterexampleBaseLMP_apply_of_ne_of_mem (L : Type w) {s₀ s : Set.Icc (0 : ℝ) 1}
    (hs : s ≠ s₀) (a : L) {A : Set (Set.Icc (0 : ℝ) 1)} (hs₀ : s₀ ∈ A) :
    @LMP.τ L (Set.Icc (0 : ℝ) 1) (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
      (counterexampleBaseLMP L s₀) a s A = 1 := by
  change (@ite _ (s ∈ ({s₀} : Set (Set.Icc (0 : ℝ) 1))) (Classical.decPred _ s)
    cocountableMeasure
    (@Measure.dirac (Set.Icc (0 : ℝ) 1)
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)) s₀)) A = 1
  split_ifs with h
  · exact absurd h hs
  · exact @Measure.dirac_apply_of_mem _
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)) A s₀ hs₀

/-- Transition of `counterexampleBaseLMP` from `s ≠ s₀` to a set avoiding `s₀` has mass `0`. -/
lemma counterexampleBaseLMP_apply_of_ne_of_notMem (L : Type w) {s₀ s : Set.Icc (0 : ℝ) 1}
    (hs : s ≠ s₀) (a : L) {A : Set (Set.Icc (0 : ℝ) 1)} (hs₀ : s₀ ∉ A) :
    @LMP.τ L (Set.Icc (0 : ℝ) 1) (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
      (counterexampleBaseLMP L s₀) a s A = 0 := by
  change (@ite _ (s ∈ ({s₀} : Set (Set.Icc (0 : ℝ) 1))) (Classical.decPred _ s)
    cocountableMeasure
    (@Measure.dirac (Set.Icc (0 : ℝ) 1)
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)) s₀)) A = 0
  split_ifs with h
  · exact absurd h hs
  · rw [@Measure.dirac_apply _ (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
      (measurableSingletonClass_countableCocountable (Set.Icc (0 : ℝ) 1)) s₀ A,
      indicator_of_notMem hs₀]

/-- **Three-branch piecewise evaluation formula for `τ₀`**: `τ₀(s, A)` equals `1` if `s ≠ s₀` and
`s₀ ∈ A`, `μ₀(A)` if `s = s₀`, and `0` otherwise. -/
theorem counterexampleBaseLMP_apply (L : Type w) (s₀ s : Set.Icc (0 : ℝ) 1) (a : L)
    (A : Set (Set.Icc (0 : ℝ) 1)) [Decidable (s = s₀)] [Decidable (s₀ ∈ A)] :
    @LMP.τ L (Set.Icc (0 : ℝ) 1) (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
      (counterexampleBaseLMP L s₀) a s A =
      if s ≠ s₀ ∧ s₀ ∈ A then 1
      else if s = s₀ then cocountableMeasure A
      else 0 := by
  by_cases hs : s = s₀
  · subst hs
    simp
  · by_cases hmem : s₀ ∈ A
    · rw [counterexampleBaseLMP_apply_of_ne_of_mem L hs a hmem]
      simp [hs, hmem]
    · rw [counterexampleBaseLMP_apply_of_ne_of_notMem L hs a hmem]
      simp [hs, hmem]

/-- Bundled object `S₀` in `LMPObj.{w, 0} L` over `([0, 1], Σ)`. -/
def counterexampleBaseLMPObj (L : Type w) (s₀ : Set.Icc (0 : ℝ) 1) : LMPObj.{w, 0} L where
  carrier := Set.Icc (0 : ℝ) 1
  measurableSpace := countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1)
  lmp := counterexampleBaseLMP L s₀

/-- The extended transition kernel `τ_r` on `([0, 1], Σ_V)` mapping `s₀ ↦ μ_r` and
`s ≠ s₀ ↦ δ_{s₀}`. -/
def counterexampleExtKernel (s₀ : Set.Icc (0 : ℝ) 1) (r : ℝ) :
    @Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
      extendedCocountableMeasurableSpace extendedCocountableMeasurableSpace :=
  @Kernel.piecewise (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
    extendedCocountableMeasurableSpace extendedCocountableMeasurableSpace
    ({s₀} : Set (Set.Icc (0 : ℝ) 1)) (Classical.decPred _)
    (measurableSet_extendedCocountable_singleton s₀)
    (@Kernel.const (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
      extendedCocountableMeasurableSpace extendedCocountableMeasurableSpace
      (extendedCocountableMeasure r))
    (@Kernel.const (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
      extendedCocountableMeasurableSpace extendedCocountableMeasurableSpace
      (@Measure.dirac (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace s₀))

/-- For `r ∈ (0, 1)`, `counterexampleExtKernel s₀ r` is a Markov (probability) kernel on
`([0, 1], Σ_V)`. -/
theorem isMarkovKernel_counterexampleExtKernel (s₀ : Set.Icc (0 : ℝ) 1) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    @IsMarkovKernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
      extendedCocountableMeasurableSpace extendedCocountableMeasurableSpace
      (counterexampleExtKernel s₀ r) := by
  refine ⟨fun s ↦ ⟨?_⟩⟩
  change (@ite _ (s ∈ ({s₀} : Set (Set.Icc (0 : ℝ) 1))) (Classical.decPred _ s)
    (extendedCocountableMeasure r)
    (@Measure.dirac (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace s₀)) Set.univ = 1
  split_ifs
  · exact @IsProbabilityMeasure.measure_univ _ extendedCocountableMeasurableSpace
      (extendedCocountableMeasure r) (isProbabilityMeasure_extendedCocountableMeasure hr)
  · exact @Measure.dirac_apply_of_mem _ extendedCocountableMeasurableSpace Set.univ s₀ trivial

/-- The extended labelled Markov process `S_r = ([0, 1], Σ_V, τ_r)` with label type `L`,
distinguished state `s₀ ∈ [0, 1]`, and parameter `r ∈ (0, 1)`. -/
def counterexampleExtLMP (L : Type w) (s₀ : Set.Icc (0 : ℝ) 1) (r : ℝ)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    @LMP L (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace :=
  @LMP.mk L (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace
    (fun _ ↦ counterexampleExtKernel s₀ r)
    (by
      exact fun _ ↦
        @isSubprobabilityKernel_of_isMarkovKernel _ _
          extendedCocountableMeasurableSpace extendedCocountableMeasurableSpace
          (counterexampleExtKernel s₀ r) (isMarkovKernel_counterexampleExtKernel s₀ hr))

/-- Transition of `counterexampleExtLMP` from the distinguished state `s₀` equals `μ_r`. -/
@[simp, grind =]
lemma counterexampleExtLMP_apply_self (L : Type w) (s₀ : Set.Icc (0 : ℝ) 1) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (a : L) (A : Set (Set.Icc (0 : ℝ) 1)) :
    @LMP.τ L (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace
      (counterexampleExtLMP L s₀ r hr) a s₀ A = extendedCocountableMeasure r A := by
  change (@ite _ (s₀ ∈ ({s₀} : Set (Set.Icc (0 : ℝ) 1))) (Classical.decPred _ s₀)
    (extendedCocountableMeasure r)
    (@Measure.dirac (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace s₀)) A =
    extendedCocountableMeasure r A
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Transition of `counterexampleExtLMP` from `s ≠ s₀` to a set containing `s₀` has mass `1`. -/
lemma counterexampleExtLMP_apply_of_ne_of_mem (L : Type w) {s₀ s : Set.Icc (0 : ℝ) 1}
    (hs : s ≠ s₀) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (a : L)
    {A : Set (Set.Icc (0 : ℝ) 1)} (hs₀ : s₀ ∈ A) :
    @LMP.τ L (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace
      (counterexampleExtLMP L s₀ r hr) a s A = 1 := by
  change (@ite _ (s ∈ ({s₀} : Set (Set.Icc (0 : ℝ) 1))) (Classical.decPred _ s)
    (extendedCocountableMeasure r)
    (@Measure.dirac (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace s₀)) A = 1
  split_ifs with h
  · exact absurd h hs
  · exact @Measure.dirac_apply_of_mem _ extendedCocountableMeasurableSpace A s₀ hs₀

/-- Transition of `counterexampleExtLMP` from `s ≠ s₀` to a set avoiding `s₀` has mass `0`. -/
lemma counterexampleExtLMP_apply_of_ne_of_notMem (L : Type w) {s₀ s : Set.Icc (0 : ℝ) 1}
    (hs : s ≠ s₀) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (a : L)
    {A : Set (Set.Icc (0 : ℝ) 1)} (hs₀ : s₀ ∉ A) :
    @LMP.τ L (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace
      (counterexampleExtLMP L s₀ r hr) a s A = 0 := by
  change (@ite _ (s ∈ ({s₀} : Set (Set.Icc (0 : ℝ) 1))) (Classical.decPred _ s)
    (extendedCocountableMeasure r)
    (@Measure.dirac (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace s₀)) A = 0
  split_ifs with h
  · exact absurd h hs
  · rw [@Measure.dirac_apply _ extendedCocountableMeasurableSpace
      measurableSingletonClass_extendedCocountable s₀ A, indicator_of_notMem hs₀]

/-- **Three-branch piecewise evaluation formula for `τ_r`**: `τ_r(s, A)` equals `1` if `s ≠ s₀`
and `s₀ ∈ A`, `μ_r(A)` if `s = s₀`, and `0` otherwise. -/
theorem counterexampleExtLMP_apply (L : Type w) (s₀ s : Set.Icc (0 : ℝ) 1) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (a : L) (A : Set (Set.Icc (0 : ℝ) 1))
    [Decidable (s = s₀)] [Decidable (s₀ ∈ A)] :
    @LMP.τ L (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace
      (counterexampleExtLMP L s₀ r hr) a s A =
      if s ≠ s₀ ∧ s₀ ∈ A then 1
      else if s = s₀ then extendedCocountableMeasure r A
      else 0 := by
  by_cases hs : s = s₀
  · subst hs
    simp
  · by_cases hmem : s₀ ∈ A
    · rw [counterexampleExtLMP_apply_of_ne_of_mem L hs hr a hmem]
      simp [hs, hmem]
    · rw [counterexampleExtLMP_apply_of_ne_of_notMem L hs hr a hmem]
      simp [hs, hmem]

/-- Bundled object `S_r` in `LMPObj.{w, 0} L` over `([0, 1], Σ_V)`. -/
def counterexampleExtLMPObj (L : Type w) (s₀ : Set.Icc (0 : ℝ) 1) (r : ℝ)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) : LMPObj.{w, 0} L where
  carrier := Set.Icc (0 : ℝ) 1
  measurableSpace := extendedCocountableMeasurableSpace
  lmp := counterexampleExtLMP L s₀ r hr

/-- The identity map `_root_.id : [0, 1] → [0, 1]` is a zigzag morphism from `S_r` on
`([0, 1], Σ_V)` to `S₀` on `([0, 1], Σ)`. -/
theorem isZigzagMorphism_id_counterexample (L : Type w) (s₀ : Set.Icc (0 : ℝ) 1) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    @IsZigzagMorphism L (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
      extendedCocountableMeasurableSpace
      (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
      (counterexampleExtLMP L s₀ r hr) (counterexampleBaseLMP L s₀) _root_.id := by
  rw [@isZigzagMorphism_iff L (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
    extendedCocountableMeasurableSpace
    (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))]
  refine ⟨fun _ hQ ↦ countableCocountable_le_extendedCocountable _ hQ,
    Function.surjective_id, fun a s Q hQ ↦ ?_⟩
  change @LMP.τ L (Set.Icc (0 : ℝ) 1) extendedCocountableMeasurableSpace
      (counterexampleExtLMP L s₀ r hr) a s Q =
    @LMP.τ L (Set.Icc (0 : ℝ) 1) (countableCocountableMeasurableSpace (Set.Icc (0 : ℝ) 1))
      (counterexampleBaseLMP L s₀) a s Q
  by_cases hs : s = s₀
  · subst hs
    rw [counterexampleExtLMP_apply_self, counterexampleBaseLMP_apply_self]
    exact extendedCocountableMeasure_eq_cocountableMeasure hr hQ
  · by_cases hmem : s₀ ∈ Q
    · rw [counterexampleExtLMP_apply_of_ne_of_mem L hs hr a hmem,
        counterexampleBaseLMP_apply_of_ne_of_mem L hs a hmem]
    · rw [counterexampleExtLMP_apply_of_ne_of_notMem L hs hr a hmem,
        counterexampleBaseLMP_apply_of_ne_of_notMem L hs a hmem]

/-- Bundled identity zigzag morphism `Id_S : S_r ⟶ S₀` in `LMPObj.{w, 0} L`. -/
def counterexampleIdZigzagHom (L : Type w) (s₀ : Set.Icc (0 : ℝ) 1) (r : ℝ)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    counterexampleExtLMPObj L s₀ r hr ⟶ counterexampleBaseLMPObj L s₀ where
  toFun := _root_.id
  isZigzag := isZigzagMorphism_id_counterexample L s₀ hr

/-- Underlying map of `counterexampleIdZigzagHom` is `_root_.id`. -/
@[simp, grind =]
lemma counterexampleIdZigzagHom_toFun (L : Type w) (s₀ : Set.Icc (0 : ℝ) 1) (r : ℝ)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (counterexampleIdZigzagHom L s₀ r hr).toFun = _root_.id :=
  rfl

/-- For any `r₁, r₂ ∈ (0, 1)`, the labelled Markov processes `S_{r₁}` and `S_{r₂}` are
behaviorally equivalent via the identity zigzag cospan `S_{r₁} → S₀ ← S_{r₂}`. -/
theorem areBehaviorallyEquivalent_counterexampleExtLMPObj (L : Type w) (s₀ : Set.Icc (0 : ℝ) 1)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1) (hr₂ : r₂ ∈ Set.Ioo (0 : ℝ) 1) :
    AreBehaviorallyEquivalent (counterexampleExtLMPObj L s₀ r₁ hr₁)
      (counterexampleExtLMPObj L s₀ r₂ hr₂) := by
  rw [areBehaviorallyEquivalent_def, hasCospan_iff]
  exact ⟨counterexampleBaseLMPObj L s₀, counterexampleIdZigzagHom L s₀ r₁ hr₁,
    counterexampleIdZigzagHom L s₀ r₂ hr₂, trivial⟩

/-- **Non-existence of a semipullback for the sub-Borel LMP cospan (unbundled form)**: for any
nonempty label type `L`, any base state `s₀ ∈ [0, 1]`, and any distinct `r₁, r₂ ∈ (0, 1)`, there
exist no measurable space `(T, mT)`, labelled Markov process `M_T` on `T`, and zigzag morphisms
`h₁ : M_T → S_{r₁}` and `h₂ : M_T → S_{r₂}` such that `_root_.id ∘ h₁ = _root_.id ∘ h₂`. -/
theorem not_exists_semipullback_counterexampleLMP {L : Type w} [Nonempty L]
    (s₀ : Set.Icc (0 : ℝ) 1) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hr₂ : r₂ ∈ Set.Ioo (0 : ℝ) 1) (hne : r₁ ≠ r₂) :
    ¬ ∃ (T : Type u) (mT : MeasurableSpace T) (M_T : @LMP L T mT)
        (h₁ h₂ : T → Set.Icc (0 : ℝ) 1),
        @IsZigzagMorphism L T (Set.Icc (0 : ℝ) 1) mT extendedCocountableMeasurableSpace
          M_T (counterexampleExtLMP L s₀ r₁ hr₁) h₁ ∧
        @IsZigzagMorphism L T (Set.Icc (0 : ℝ) 1) mT extendedCocountableMeasurableSpace
          M_T (counterexampleExtLMP L s₀ r₂ hr₂) h₂ ∧
        _root_.id ∘ h₁ = _root_.id ∘ h₂ := by
  rintro ⟨T, mT, M_T, h₁, h₂, hh₁, hh₂, hcomm⟩
  have hh : h₁ = h₂ := hcomm
  obtain ⟨a⟩ := ‹Nonempty L›
  obtain ⟨t₀, ht₀⟩ :=
    (@IsZigzagMorphism.surjective L T _ mT extendedCocountableMeasurableSpace _ _ _ hh₁) s₀
  have hmeasV : MeasurableSet[extendedCocountableMeasurableSpace] lowerHalfInterval :=
    measurableSet_extendedCocountable_lowerHalfInterval
  have heq₁ : M_T.τ a t₀ (h₁ ⁻¹' lowerHalfInterval) = ENNReal.ofReal r₁ := by
    rw [@IsZigzagMorphism.measure_preimage L T _ mT extendedCocountableMeasurableSpace _ _ _
        hh₁ a t₀ lowerHalfInterval hmeasV,
      ht₀, counterexampleExtLMP_apply_self, extendedCocountableMeasure_lowerHalfInterval]
  have heq₂ : M_T.τ a t₀ (h₁ ⁻¹' lowerHalfInterval) = ENNReal.ofReal r₂ := by
    have hpre : h₁ ⁻¹' lowerHalfInterval = h₂ ⁻¹' lowerHalfInterval := by rw [hh]
    rw [hpre,
      @IsZigzagMorphism.measure_preimage L T _ mT extendedCocountableMeasurableSpace _ _ _
        hh₂ a t₀ lowerHalfInterval hmeasV,
      ← hh, ht₀, counterexampleExtLMP_apply_self, extendedCocountableMeasure_lowerHalfInterval]
  have hofReal : ENNReal.ofReal r₁ = ENNReal.ofReal r₂ := heq₁.symm.trans heq₂
  have hreal := congrArg ENNReal.toReal hofReal
  rw [ENNReal.toReal_ofReal hr₁.1.le, ENNReal.toReal_ofReal hr₂.1.le] at hreal
  exact hne hreal

/-- Specialization of `not_exists_semipullback_counterexampleLMP` to a single unlabelled Markov
transition (`L = Unit`). -/
theorem not_exists_semipullback_counterexampleLMP_unit (s₀ : Set.Icc (0 : ℝ) 1) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1) (hr₂ : r₂ ∈ Set.Ioo (0 : ℝ) 1) (hne : r₁ ≠ r₂) :
    ¬ ∃ (T : Type u) (mT : MeasurableSpace T) (M_T : @LMP Unit T mT)
        (h₁ h₂ : T → Set.Icc (0 : ℝ) 1),
        @IsZigzagMorphism Unit T (Set.Icc (0 : ℝ) 1) mT extendedCocountableMeasurableSpace
          M_T (counterexampleExtLMP Unit s₀ r₁ hr₁) h₁ ∧
        @IsZigzagMorphism Unit T (Set.Icc (0 : ℝ) 1) mT extendedCocountableMeasurableSpace
          M_T (counterexampleExtLMP Unit s₀ r₂ hr₂) h₂ ∧
        _root_.id ∘ h₁ = _root_.id ∘ h₂ :=
  not_exists_semipullback_counterexampleLMP s₀ hr₁ hr₂ hne

/-- **Categorical non-existence of a semipullback for the identity zigzag cospan**: for any
nonempty label type `L`, any `s₀ ∈ [0, 1]`, and any distinct `r₁, r₂ ∈ (0, 1)`, the cospan
`counterexampleIdZigzagHom L s₀ r₁ hr₁` and `counterexampleIdZigzagHom L s₀ r₂ hr₂` in
`LMPObj.{w, 0} L` has no semipullback. -/
theorem not_hasSemipullback_counterexampleIdZigzagHom (L : Type w) [Nonempty L]
    (s₀ : Set.Icc (0 : ℝ) 1) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hr₂ : r₂ ∈ Set.Ioo (0 : ℝ) 1) (hne : r₁ ≠ r₂) :
    ¬ HasSemipullback (counterexampleIdZigzagHom L s₀ r₁ hr₁)
        (counterexampleIdZigzagHom L s₀ r₂ hr₂) := by
  rw [hasSemipullback_iff]
  rintro ⟨P, k₁, k₂, hsp⟩
  rw [isSemipullback_iff] at hsp
  have hcomm : _root_.id ∘ k₁.toFun = _root_.id ∘ k₂.toFun :=
    funext fun p ↦ congrFun (congrArg ZigzagHom.toFun hsp) p
  exact not_exists_semipullback_counterexampleLMP.{w, 0} s₀ hr₁ hr₂ hne
    ⟨P.carrier, P.measurableSpace, P.lmp, k₁.toFun, k₂.toFun, k₁.isZigzag, k₂.isZigzag, hcomm⟩

/-- Behavioral equivalence without semipullback completion: `S_{r₁}` and `S_{r₂}` are behaviorally
equivalent via `S_{r₁} → S₀ ← S_{r₂}`, yet that cospan admits no semipullback in
`LMPObj.{w, 0} L`. -/
theorem behaviorallyEquivalent_and_not_hasSemipullback_counterexample (L : Type w) [Nonempty L]
    (s₀ : Set.Icc (0 : ℝ) 1) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hr₂ : r₂ ∈ Set.Ioo (0 : ℝ) 1) (hne : r₁ ≠ r₂) :
    AreBehaviorallyEquivalent (counterexampleExtLMPObj L s₀ r₁ hr₁)
      (counterexampleExtLMPObj L s₀ r₂ hr₂) ∧
      ¬ HasSemipullback (counterexampleIdZigzagHom L s₀ r₁ hr₁)
          (counterexampleIdZigzagHom L s₀ r₂ hr₂) :=
  ⟨areBehaviorallyEquivalent_counterexampleExtLMPObj L s₀ hr₁ hr₂,
    not_hasSemipullback_counterexampleIdZigzagHom L s₀ hr₁ hr₂ hne⟩

/-- For every nonempty label type `L`, the category `LMPObj.{w, 0} L` of labelled Markov processes
over general measurable state spaces does not have semipullbacks. -/
theorem not_hasSemipullbacks_lmpObj (L : Type w) [Nonempty L] :
    ¬ HasSemipullbacks (LMPObj.{w, 0} L) := by
  rw [hasSemipullbacks_iff]
  intro hall
  let s₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hr₁ : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hr₂ : (2 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hne : (1 / 3 : ℝ) ≠ 2 / 3 := by norm_num
  exact not_hasSemipullback_counterexampleIdZigzagHom L s₀ hr₁ hr₂ hne
    (hall (counterexampleIdZigzagHom L s₀ (1 / 3) hr₁)
      (counterexampleIdZigzagHom L s₀ (2 / 3) hr₂))

/-- Specialization of `not_hasSemipullbacks_lmpObj` to `L = Unit`: the category
`LMPObj.{0, 0} Unit` does not have semipullbacks. -/
theorem not_hasSemipullbacks_lmpObj_unit : ¬ HasSemipullbacks (LMPObj.{0, 0} Unit) :=
  not_hasSemipullbacks_lmpObj Unit

end CounterexampleLMPCospan

end Papers.arxiv_1706_02801
