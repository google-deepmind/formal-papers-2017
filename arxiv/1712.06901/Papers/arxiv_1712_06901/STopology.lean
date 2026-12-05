module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Forti, "A topological interpretation of three Leibnizian Principles within the Functional
Extensions", Logical Methods in Computer Science 14(3:5) (2018), arXiv:1712.06901v5,
https://arxiv.org/abs/1712.06901v5, DOI: 10.23638/LMCS-14(3:5)2018.
Original paper Copyright (c) 2018 Marco Forti, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1712_06901.Transfer
public import PaperLib.Order.Filter.HausdorffUltrafilter
public import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
public import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence
public import Mathlib.Topology.Separation.Regular

/-!
# The $S$-Topology, Leibnizian Principles, and Three-Principle Impossibility

This module studies the $S$-topology on weak and full functional extensions via `WithSTopology`,
establishes its separation and disconnectedness equivalences, formalizes the three Leibnizian
principles (`IsIndExtension`, `IsPossExtension`, `IsTranExtension`) with their topological and
ultrafilter characterizations, characterizes nonstandard enlargements (`IsNonstandardEnlargement`)
and Leibnizian extensions (`IsLeibnizianExtension`) with unconditional existence over every infinite
type via saturated elementary extensions and saturated ultrapowers, characterizes simultaneous
satisfaction of `IsIndExtension` and `IsTranExtension` via Hausdorff ultrafilters
(`Ultrafilter.IsHausdorff`), and proves that no proper extension (and no extension of an infinite
type) satisfies all three Leibnizian principles simultaneously.

## Main declarations

- `WithSTopology`, `iotaWithSTopology`, `starWithSTopology`, `continuous_starWithSTopology`,
  `discreteTopology_range_iota`, `pointMonad`, `closure_singleton_eq_pointMonad`,
  `mem_pointMonad_iff_pointUltrafilter_eq`: $S$-topology carrier synonym, continuous extended maps,
  discreteness of the standard subspace, and point monads $M_\xi$.
- `zeroDimensionalSpace_withSTopology`, `regularSpace_withSTopology`, `r1Space_withSTopology`,
  `totallyDisconnectedSpace_or_not_t0Space_withSTopology`,
  `totallyDisconnectedSpace_withSTopology_iff_t0Space`, `t2Space_withSTopology_iff_t0Space`,
  `t2Space_withSTopology_iff_injective_pointUltrafilter`, `separation_withSTopology_tfae`:
  separation and zero-dimensionality of `WithSTopology`.
- `IsIndExtension`, `IsPossExtension`, `IsTranExtension`, `isIndExtension_iff_t2Space`,
  `isPossExtension_iff_compactSpace`, `isIndExtension_and_isPossExtension_iff_compact_t2`: the
  three Leibnizian principles and their $S$-topological characterizations.
- `IsNonstandardEnlargement`, `IsLeibnizianExtension`, `isNonstandardEnlargement_iff`,
  `isLeibnizianExtension_iff_isNonstandardEnlargement`,
  `isNonstandardEnlargement_of_isLambdaSaturated_succ_set`,
  `isNonstandardEnlargement_kappaSaturatedExtension`, `ultrapowerIota`, `ultrapowerStar`,
  `isNonstandardEnlargement_saturatedUltrapower`, `exists_isLeibnizianExtension`: nonstandard
  enlargements, Leibnizian extensions, $(2^{|X|})^+$-saturation, and ultrapower constructions.
- `isIndExtension_iff_forall_pointUltrafilter_isHausdorff`,
  `isIndExtension_and_isTranExtension_iff_forall_pointUltrafilter_isHausdorff`,
  `not_isIndExtension_and_isPossExtension_of_isFunctionalExtension`,
  `not_isIndExtension_and_isPossExtension_and_isTranExtension`: Hausdorff ultrafilter
  characterization of `IsIndExtension` and three-principle impossibility.

## Source correspondence

- Section 2 (arXiv:1712.06901v5, LMCS 14(3:5) (2018)): `WithSTopology`, `iotaWithSTopology`,
  `starWithSTopology`, `continuous_starWithSTopology`, `pointMonad`,
  `closure_singleton_eq_pointMonad`, `mem_pointMonad_iff_pointUltrafilter_eq`.
- Theorem 2.1 (Section 2): `zeroDimensionalSpace_withSTopology`, `regularSpace_withSTopology`,
  `r1Space_withSTopology`, `totallyDisconnectedSpace_or_not_t0Space_withSTopology`,
  `totallyDisconnectedSpace_withSTopology_iff_t0Space`, `t2Space_withSTopology_iff_t0Space`,
  `t2Space_withSTopology_iff_injective_pointUltrafilter`, `separation_withSTopology_tfae`.
- Corollary 2.2 (Section 2): `IsIndExtension`, `IsPossExtension`, `IsTranExtension`,
  `isIndExtension_iff_t2Space`, `isPossExtension_iff_compactSpace`,
  `isIndExtension_and_isPossExtension_iff_compact_t2`.
- Subsection 2.1, Theorem 2.3: `IsNonstandardEnlargement`, `isNonstandardEnlargement_iff`,
  `isNonstandardEnlargement_iff_isTranExtension_and_isPossExtension`,
  `isNonstandardEnlargement_of_isLambdaSaturated_succ_set`,
  `isNonstandardEnlargement_kappaSaturatedExtension`, `ultrapowerIota`, `ultrapowerStar`,
  `isNonstandardEnlargement_saturatedUltrapower`, `exists_isNonstandardEnlargement`.
- Subsection 2.2, Theorem 2.4, Theorem 2.5:
  `isIndExtension_iff_forall_pointUltrafilter_isHausdorff`,
  `isIndExtension_and_isTranExtension_iff_forall_pointUltrafilter_isHausdorff`,
  `exists_pointUltrafilter_not_isHausdorff_of_isPossExtension`,
  `not_isIndExtension_and_isPossExtension_of_isFunctionalExtension`,
  `not_isIndExtension_and_isPossExtension_and_isTranExtension`,
  `not_isIndExtension_and_isPossExtension_and_isTranExtension_of_infinite`.
- Subsection 3.1: `IsLeibnizianExtension`, `isLeibnizianExtension_iff_isNonstandardEnlargement`,
  `not_isIndExtension_of_isLeibnizianExtension`, `discreteTopology_range_iota`,
  `t2Space_range_iota`, `exists_isLeibnizianExtension`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1712_06901

open scoped Topology FirstOrder Cardinal

section WithSTopologyDefs

variable {X XStar : Type*} (ι : X → XStar) (star : (X → X) → (XStar → XStar))

/-- Type synonym equipping `XStar` with the $S$-topology `sTopology ι star`. -/
abbrev WithSTopology : Type _ := WithTopology XStar (sTopology ι star)

/-- Canonical embedding of `X` into `WithSTopology ι star` along `ι`. -/
def iotaWithSTopology (x : X) : WithSTopology ι star :=
  WithTopology.toTopology (sTopology ι star) (ι x)

lemma iotaWithSTopology_def (x : X) :
    iotaWithSTopology ι star x = WithTopology.toTopology (sTopology ι star) (ι x) := rfl

@[simp, grind =]
lemma ofTopology_iotaWithSTopology (x : X) : (iotaWithSTopology ι star x).ofTopology = ι x := rfl

/-- Action of an extended self-map `star f` on `WithSTopology ι star`. -/
def starWithSTopology (f : X → X) (ξ : WithSTopology ι star) : WithSTopology ι star :=
  WithTopology.toTopology (sTopology ι star) (star f ξ.ofTopology)

lemma starWithSTopology_def (f : X → X) (ξ : WithSTopology ι star) :
    starWithSTopology ι star f ξ =
      WithTopology.toTopology (sTopology ι star) (star f ξ.ofTopology) := rfl

@[simp, grind =]
lemma ofTopology_starWithSTopology (f : X → X) (ξ : WithSTopology ι star) :
    (starWithSTopology ι star f ξ).ofTopology = star f ξ.ofTopology := rfl

@[simp]
lemma starWithSTopology_toTopology (f : X → X) (ξ : XStar) :
    starWithSTopology ι star f (WithTopology.toTopology (sTopology ι star) ξ) =
      WithTopology.toTopology (sTopology ι star) (star f ξ) := rfl

/-- The monad $M_\xi = \bigcap_{\xi \in {}^*A} {}^*A$ of a point `ξ : XStar` in `sTopology`. -/
def pointMonad (ξ : XStar) : Set XStar := ⋂ (A : Set X) (_ : ξ ∈ starSet ι star A), starSet ι star A

lemma pointMonad_def (ξ : XStar) :
    pointMonad ι star ξ = ⋂ (A : Set X) (_ : ξ ∈ starSet ι star A), starSet ι star A := rfl

/-- Every point belongs to its own monad `pointMonad ι star ξ`. -/
theorem self_mem_pointMonad (ξ : XStar) : ξ ∈ pointMonad ι star ξ :=
  Set.mem_iInter₂.mpr fun _ hξ ↦ hξ

end WithSTopologyDefs

@[simp, grind =]
theorem mem_pointMonad_iff {X XStar : Type*} {ι : X → XStar} {star : (X → X) → (XStar → XStar)}
    {ξ η : XStar} :
    η ∈ pointMonad ι star ξ ↔ ∀ A : Set X, ξ ∈ starSet ι star A → η ∈ starSet ι star A :=
  Set.mem_iInter₂

section WithSTopologyAndSeparation

variable {X XStar : Type*} [Nontrivial X] {ι : X → XStar} {star : (X → X) → (XStar → XStar)}
  [IsWeakFunctionalExtension ι star]

/-- Finite intersections of canonical subset extensions commute with `starSet`. -/
theorem starSet_biInter_finset {α : Type*} (s : Finset α) (f : α → Set X) :
    starSet ι star (⋂ a ∈ s, f a) = ⋂ a ∈ s, starSet ι star (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih => rw [Finset.set_biInter_insert, starSet_inter, ih, Finset.set_biInter_insert]

/-- Every extended self-map `starWithSTopology ι star f` is continuous on `WithSTopology ι star`. -/
theorem continuous_starWithSTopology (f : X → X) : Continuous (starWithSTopology ι star f) := by
  let _ : TopologicalSpace XStar := sTopology ι star
  rw [continuous_def]; intro U hU; rw [WithTopology.isOpen_iff] at hU ⊢
  exact (continuous_star (ι := ι) (star := star) f).isOpen_preimage _ hU

/-- Every basic set `WithTopology.ofTopology ⁻¹' starSet ι star A` is clopen in `WithSTopology`. -/
theorem isClopen_preimage_ofTopology_starSet (A : Set X) :
    IsClopen (WithTopology.ofTopology ⁻¹' starSet ι star A : Set (WithSTopology ι star)) :=
  (starSetClopensOrderIso ι star A).isClopen

/-- The preimages `WithTopology.ofTopology ⁻¹' starSet ι star A` form a clopen basis of
`WithSTopology ι star`. -/
theorem isTopologicalBasis_withSTopology :
    TopologicalSpace.IsTopologicalBasis
      (Set.range fun A : Set X ↦
        (WithTopology.ofTopology ⁻¹' starSet ι star A : Set (WithSTopology ι star))) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨A, rfl⟩; exact (isClopen_preimage_ofTopology_starSet A).isOpen
  · intro ξ U hξU hU
    rw [WithTopology.isOpen_iff,
      @TopologicalSpace.IsTopologicalBasis.isOpen_iff XStar (sTopology ι star) _ _
        (isTopologicalBasis_starSet (ι := ι) (star := star))] at hU
    obtain ⟨_, ⟨A, rfl⟩, hξA, hAU⟩ := hU ξ.ofTopology hξU
    exact ⟨WithTopology.ofTopology ⁻¹' starSet ι star A, ⟨A, rfl⟩, hξA, fun _ hη ↦ hAU hη⟩

/-- Clopen subsets of `WithSTopology ι star` are the preimages of `starSet ι star A`. -/
theorem isClopen_withSTopology_iff (W : Set (WithSTopology ι star)) :
    IsClopen W ↔ ∃ A : Set X, W = WithTopology.ofTopology ⁻¹' starSet ι star A := by
  refine ⟨fun hW ↦ ⟨(starSetClopensOrderIso ι star).symm ⟨W, hW⟩, ?_⟩, ?_⟩
  · exact (congrArg SetLike.coe ((starSetClopensOrderIso ι star).apply_symm_apply ⟨W, hW⟩)).symm
  · rintro ⟨A, rfl⟩; exact isClopen_preimage_ofTopology_starSet A

/-- Every standard point `iotaWithSTopology ι star x` is a clopen singleton in `WithSTopology`. -/
theorem isClopen_singleton_iotaWithSTopology (x : X) :
    IsClopen ({iotaWithSTopology ι star x} : Set (WithSTopology ι star)) := by
  have hEq : ({iotaWithSTopology ι star x} : Set (WithSTopology ι star)) =
      WithTopology.ofTopology ⁻¹' starSet ι star {x} := by
    ext ξ; rw [Set.mem_singleton_iff, Set.mem_preimage, starSet_singleton, Set.mem_singleton_iff,
      iotaWithSTopology_def, ← WithTopology.ofTopology_inj (sTopology ι star)]
  exact hEq ▸ isClopen_preimage_ofTopology_starSet {x}

/-- The standard copy `WithTopology.ofTopology ⁻¹' Set.range ι` carries the discrete topology. -/
theorem discreteTopology_range_iota :
    DiscreteTopology ↥(WithTopology.ofTopology ⁻¹' Set.range ι : Set (WithSTopology ι star)) := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨ξ, x, hx⟩
  have hξ : ξ = iotaWithSTopology ι star x := by
    rw [← WithTopology.ofTopology_inj (sTopology ι star), ofTopology_iotaWithSTopology, hx]
  refine isOpen_induced_iff.mpr ⟨{iotaWithSTopology ι star x},
    (isClopen_singleton_iotaWithSTopology x).isOpen, ?_⟩
  ext ⟨η, _⟩; simp [Subtype.ext_iff, hξ]

/-- The standard copy `WithTopology.ofTopology ⁻¹' Set.range ι` is Hausdorff (`T2Space`). -/
theorem t2Space_range_iota :
    T2Space ↥(WithTopology.ofTopology ⁻¹' Set.range ι : Set (WithSTopology ι star)) := by
  have _ := discreteTopology_range_iota (ι := ι) (star := star); infer_instance

/-- `η ∈ pointMonad ι star ξ` holds iff `η` and `ξ` belong to the same sets `starSet ι star A`. -/
theorem mem_pointMonad_iff_forall_iff {ξ η : XStar} :
    η ∈ pointMonad ι star ξ ↔ ∀ A : Set X, η ∈ starSet ι star A ↔ ξ ∈ starSet ι star A := by
  refine ⟨fun h A ↦ ⟨fun hη ↦ ?_, fun hξ ↦ mem_pointMonad_iff.mp h A hξ⟩,
    fun h ↦ mem_pointMonad_iff.mpr fun A hξ ↦ (h A).mpr hξ⟩
  by_contra hξ
  have hηc := mem_pointMonad_iff.mp h Aᶜ (by rwa [starSet_compl, Set.mem_compl_iff])
  rw [starSet_compl, Set.mem_compl_iff] at hηc; exact hηc hη

/-- `η ∈ pointMonad ι star ξ` iff `pointUltrafilter ι star η = pointUltrafilter ι star ξ`. -/
theorem mem_pointMonad_iff_pointUltrafilter_eq {ξ η : XStar} :
    η ∈ pointMonad ι star ξ ↔ pointUltrafilter ι star η = pointUltrafilter ι star ξ := by
  rw [mem_pointMonad_iff_forall_iff, Ultrafilter.ext_iff]; simp only [mem_pointUltrafilter_iff]

/-- Symmetry of point monad membership in a weak functional extension. -/
theorem mem_pointMonad_comm {ξ η : XStar} :
    η ∈ pointMonad ι star ξ ↔ ξ ∈ pointMonad ι star η := by
  rw [mem_pointMonad_iff_pointUltrafilter_eq, mem_pointMonad_iff_pointUltrafilter_eq, eq_comm]

@[simp]
theorem pointMonad_iota (x : X) : pointMonad ι star (ι x) = {ι x} := by
  ext η; rw [mem_pointMonad_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ by simpa using h {x} (by simp), fun hEq _ hmem ↦ hEq ▸ hmem⟩

/-- In `sTopology ι star`, the closure of `{ξ}` equals the monad `pointMonad ι star ξ`. -/
theorem closure_singleton_eq_pointMonad (ξ : XStar) :
    @closure XStar (sTopology ι star) {ξ} = pointMonad ι star ξ := by
  let _ : TopologicalSpace XStar := sTopology ι star
  refine Set.Subset.antisymm ?_ fun η hη ↦ mem_closure_iff.mpr fun U hU hηU ↦ ?_
  · refine closure_minimal (Set.singleton_subset_iff.mpr (self_mem_pointMonad ι star ξ)) ?_
    rw [pointMonad_def]
    exact isClosed_iInter fun A ↦ isClosed_iInter fun _ ↦ isClosed_starSet (ι := ι) (star := star) A
  · obtain ⟨_, ⟨A, rfl⟩, hηA, hAU⟩ :=
      (isTopologicalBasis_starSet (ι := ι) (star := star)).isOpen_iff.mp hU η hηU
    exact ⟨ξ, hAU ((mem_pointMonad_iff_forall_iff.mp hη A).mp hηA), rfl⟩

/-- Two points of `WithSTopology ι star` are inseparable iff their point ultrafilters coincide. -/
theorem inseparable_withSTopology_iff (ξ η : WithSTopology ι star) :
    Inseparable ξ η ↔
      pointUltrafilter ι star ξ.ofTopology = pointUltrafilter ι star η.ofTopology := by
  rw [(isTopologicalBasis_withSTopology (ι := ι) (star := star)).inseparable_iff,
    Ultrafilter.ext_iff]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, Set.mem_preimage,
    mem_pointUltrafilter_iff]

/-- The $S$-topology `WithSTopology ι star` of any weak functional extension is zero-dimensional. -/
theorem zeroDimensionalSpace_withSTopology : ZeroDimensionalSpace (WithSTopology ι star) :=
  ZeroDimensionalSpace.of_isTopologicalBasis
    (by rintro _ ⟨A, rfl⟩; exact isClopen_preimage_ofTopology_starSet A)
    (isTopologicalBasis_withSTopology (ι := ι) (star := star))

/-- The $S$-topology `WithSTopology ι star` of any weak functional extension is regular. -/
theorem regularSpace_withSTopology : RegularSpace (WithSTopology ι star) := by
  have _ := zeroDimensionalSpace_withSTopology (ι := ι) (star := star)
  exact RegularSpace.of_hasBasis nhds_basis_isClopen fun _ _ h ↦ h.1.isClosed

/-- The $S$-topology `WithSTopology ι star` of any weak functional extension is an $R_1$ space. -/
theorem r1Space_withSTopology : R1Space (WithSTopology ι star) := by
  have _ := regularSpace_withSTopology (ι := ι) (star := star); infer_instance

private lemma isPreconnected_pair_of_inseparable {α : Type*} [TopologicalSpace α] {x y : α}
    (h : Inseparable x y) : IsPreconnected ({x, y} : Set α) := by
  intro u v hu hv _ ⟨z₁, hz₁, hzu⟩ ⟨z₂, hz₂, hzv⟩
  have mem_of {z : α} {s : Set α} (hs : IsOpen s) (hz : z ∈ ({x, y} : Set α)) (hzs : z ∈ s) :
      x ∈ s := by
    rcases Set.mem_insert_iff.mp hz with rfl | hzy
    · exact hzs
    · exact (inseparable_iff_forall_isOpen.mp h s hs).mpr (Set.mem_singleton_iff.mp hzy ▸ hzs)
  exact ⟨x, Set.mem_insert x {y}, mem_of hu hz₁ hzu, mem_of hv hz₂ hzv⟩

/-- `WithSTopology ι star` is totally disconnected if and only if it is a $T_0$ space. -/
theorem totallyDisconnectedSpace_withSTopology_iff_t0Space :
    TotallyDisconnectedSpace (WithSTopology ι star) ↔ T0Space (WithSTopology ι star) := by
  have _ := zeroDimensionalSpace_withSTopology (ι := ι) (star := star)
  refine ⟨fun hTD ↦ ⟨fun x y hxy ↦ ?_⟩, fun _ ↦ inferInstance⟩
  exact (hTD.isTotallyDisconnected_univ {x, y} (Set.subset_univ _)
    (isPreconnected_pair_of_inseparable hxy)) (Set.mem_insert x {y}) (Set.mem_insert_of_mem x rfl)

/-- `WithSTopology ι star` is either totally disconnected or not $T_0$. -/
theorem totallyDisconnectedSpace_or_not_t0Space_withSTopology :
    TotallyDisconnectedSpace (WithSTopology ι star) ∨ ¬ T0Space (WithSTopology ι star) :=
  (em (T0Space (WithSTopology ι star))).imp_left
    totallyDisconnectedSpace_withSTopology_iff_t0Space.mpr

/-- `WithSTopology ι star` is Hausdorff (`T2Space`) if and only if it is $T_0$ (`T0Space`). -/
theorem t2Space_withSTopology_iff_t0Space :
    T2Space (WithSTopology ι star) ↔ T0Space (WithSTopology ι star) := by
  have _ := r1Space_withSTopology (ι := ι) (star := star); exact R1Space.t2Space_iff_t0Space

/-- `WithSTopology ι star` is Hausdorff (`T2Space`) if and only if it is $T_1$ (`T1Space`). -/
theorem t2Space_withSTopology_iff_t1Space :
    T2Space (WithSTopology ι star) ↔ T1Space (WithSTopology ι star) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ t2Space_withSTopology_iff_t0Space.mpr inferInstance⟩

/-- `WithSTopology ι star` is $T_3$ (`T3Space`) if and only if it is $T_0$ (`T0Space`). -/
theorem t3Space_withSTopology_iff_t0Space :
    T3Space (WithSTopology ι star) ↔ T0Space (WithSTopology ι star) := by
  have _ := regularSpace_withSTopology (ι := ι) (star := star)
  exact ⟨fun _ ↦ inferInstance, fun hT0 ↦ { toT0Space := hT0, toRegularSpace := ‹_› }⟩

/-- `WithSTopology ι star` is totally separated if and only if it is $T_0$ (`T0Space`). -/
theorem totallySeparatedSpace_withSTopology_iff_t0Space :
    TotallySeparatedSpace (WithSTopology ι star) ↔ T0Space (WithSTopology ι star) := by
  have _ := zeroDimensionalSpace_withSTopology (ι := ι) (star := star)
  exact ⟨fun _ ↦ totallyDisconnectedSpace_withSTopology_iff_t0Space.mp inferInstance,
    fun _ ↦ inferInstance⟩

/-- `WithSTopology ι star` is Hausdorff iff `pointUltrafilter ι star` is injective. -/
theorem t2Space_withSTopology_iff_injective_pointUltrafilter :
    T2Space (WithSTopology ι star) ↔ Function.Injective (pointUltrafilter ι star) := by
  rw [t2Space_withSTopology_iff_t0Space, t0Space_iff_inseparable]
  exact ⟨fun h _ _ hEq ↦ WithTopology.toTopology_injective (sTopology ι star)
      (h _ _ ((inseparable_withSTopology_iff _ _).mpr hEq)),
    fun hinj x y hxy ↦ (WithTopology.ofTopology_inj (sTopology ι star)).mp
      (hinj ((inseparable_withSTopology_iff x y).mp hxy))⟩

/-- `WithSTopology ι star` is Hausdorff iff every monad `pointMonad ι star ξ` equals `{ξ}`. -/
theorem t2Space_withSTopology_iff_forall_pointMonad_eq_singleton :
    T2Space (WithSTopology ι star) ↔ ∀ ξ : XStar, pointMonad ι star ξ = {ξ} := by
  rw [t2Space_withSTopology_iff_injective_pointUltrafilter]
  refine ⟨fun hinj ξ ↦ Set.ext fun η ↦ ?_, fun h ξ η hEq ↦ ?_⟩
  · rw [mem_pointMonad_iff_pointUltrafilter_eq, Set.mem_singleton_iff]
    exact ⟨fun hU ↦ hinj hU, fun hη ↦ hη ▸ rfl⟩
  · simpa [h η] using mem_pointMonad_iff_pointUltrafilter_eq.mpr hEq

/-- Equivalence of separation and disconnectedness properties on `WithSTopology ι star`. -/
theorem separation_withSTopology_tfae :
    List.TFAE [T0Space (WithSTopology ι star), T1Space (WithSTopology ι star),
      T2Space (WithSTopology ι star), T3Space (WithSTopology ι star),
      TotallySeparatedSpace (WithSTopology ι star), TotallyDisconnectedSpace (WithSTopology ι star),
      ∀ ξ : XStar, pointMonad ι star ξ = {ξ}, Function.Injective (pointUltrafilter ι star)] := by
  tfae_have 3 ↔ 1 := t2Space_withSTopology_iff_t0Space
  tfae_have 3 ↔ 2 := t2Space_withSTopology_iff_t1Space
  tfae_have 4 ↔ 1 := t3Space_withSTopology_iff_t0Space
  tfae_have 5 ↔ 1 := totallySeparatedSpace_withSTopology_iff_t0Space
  tfae_have 6 ↔ 1 := totallyDisconnectedSpace_withSTopology_iff_t0Space
  tfae_have 3 ↔ 7 := t2Space_withSTopology_iff_forall_pointMonad_eq_singleton
  tfae_have 3 ↔ 8 := t2Space_withSTopology_iff_injective_pointUltrafilter
  tfae_finish

end WithSTopologyAndSeparation

section LeibnizianPrinciples

universe u v

section PrincipleDefs

variable {X : Type u} {XStar : Type v}

/-- The Leibnizian *Principle of Identity of Indiscernibles*: distinct points of `XStar` are
separated by the $\ast$-extensions of two disjoint subsets of `X`. -/
def IsIndExtension (ι : X → XStar) (star : (X → X) → (XStar → XStar)) : Prop :=
  ∀ ⦃ξ η : XStar⦄, ξ ≠ η → ∃ A B : Set X, Disjoint A B ∧ ξ ∈ starSet ι star A ∧ η ∈ starSet ι star B

lemma isIndExtension_def (ι : X → XStar) (star : (X → X) → (XStar → XStar)) :
    IsIndExtension ι star = ∀ ⦃ξ η : XStar⦄, ξ ≠ η →
      ∃ A B : Set X, Disjoint A B ∧ ξ ∈ starSet ι star A ∧ η ∈ starSet ι star B := rfl

@[simp, grind =]
theorem isIndExtension_iff {ι : X → XStar} {star : (X → X) → (XStar → XStar)} :
    IsIndExtension ι star ↔ ∀ ⦃ξ η : XStar⦄, ξ ≠ η →
      ∃ A B : Set X, Disjoint A B ∧ ξ ∈ starSet ι star A ∧ η ∈ starSet ι star B := Iff.rfl

/-- The Leibnizian *Principle of Non-Contradictory Possibility*: every family `ℱ : Set (Set X)`
with the finite intersection property has nonempty `⋂ A ∈ ℱ, starSet ι star A`. -/
def IsPossExtension (ι : X → XStar) (star : (X → X) → (XStar → XStar)) : Prop :=
  ∀ ℱ : Set (Set X), (∀ s : Finset (Set X), (s : Set (Set X)) ⊆ ℱ → (⋂ A ∈ s, A).Nonempty) →
    (⋂ A ∈ ℱ, starSet ι star A).Nonempty

lemma isPossExtension_def (ι : X → XStar) (star : (X → X) → (XStar → XStar)) :
    IsPossExtension ι star = ∀ ℱ : Set (Set X),
      (∀ s : Finset (Set X), (s : Set (Set X)) ⊆ ℱ → (⋂ A ∈ s, A).Nonempty) →
      (⋂ A ∈ ℱ, starSet ι star A).Nonempty := rfl

@[simp, grind =]
theorem isPossExtension_iff {ι : X → XStar} {star : (X → X) → (XStar → XStar)} :
    IsPossExtension ι star ↔ ∀ ℱ : Set (Set X),
      (∀ s : Finset (Set X), (s : Set (Set X)) ⊆ ℱ → (⋂ A ∈ s, A).Nonempty) →
      (⋂ A ∈ ℱ, starSet ι star A).Nonempty := Iff.rfl

variable {ι : X → XStar} {star : (X → X) → (XStar → XStar)}

/-- Reformulation of `IsPossExtension` using `Ultrafilter.HasFiniteIntersectionProperty`. -/
theorem isPossExtension_iff_hasFiniteIntersectionProperty :
    IsPossExtension ι star ↔ ∀ ℱ : Set (Set X), Ultrafilter.HasFiniteIntersectionProperty ℱ →
      (⋂ A ∈ ℱ, starSet ι star A).Nonempty :=
  forall_congr' fun _ ↦ imp_congr_left Ultrafilter.hasFiniteIntersectionProperty_iff.symm

/-- `IsPossExtension` holds iff every proper filter `F` on `X` has nonempty
`⋂ A ∈ F, starSet ι star A`. -/
theorem isPossExtension_iff_forall_filter_neBot :
    IsPossExtension ι star ↔ ∀ F : Filter X, F.NeBot → (⋂ A ∈ F, starSet ι star A).Nonempty := by
  rw [isPossExtension_iff_hasFiniteIntersectionProperty]
  refine ⟨fun h F hF ↦ h F.sets ?_, fun h ℱ hℱ ↦ ?_⟩
  · exact Ultrafilter.hasFiniteIntersectionProperty_iff.mpr fun s hs ↦
      Filter.nonempty_of_mem ((Filter.biInter_finset_mem s).mpr fun A hA ↦ hs hA)
  · obtain ⟨ξ, hξ⟩ := h (Filter.generate ℱ)
      (Ultrafilter.hasFiniteIntersectionProperty_iff_generate_neBot.mp hℱ)
    exact ⟨ξ, Set.mem_iInter₂.mpr fun A hA ↦
      Set.mem_iInter₂.mp hξ A (Filter.mem_generate_of_mem hA)⟩

/-- The Leibnizian *Transfer Principle*: `XStar` admits a `(completeLanguage X)`-structure making
`ι` an elementary embedding inducing `star`. -/
def IsTranExtension (ι : X → XStar) (star : (X → X) → (XStar → XStar)) : Prop :=
  ∃ (S : (completeLanguage X).Structure XStar)
    (e : @FirstOrder.Language.ElementaryEmbedding (completeLanguage X) X XStar _ S),
    (e : X → XStar) = ι ∧ ∀ f ξ, star f ξ = @starOfCompleteStructure X XStar S f ξ

lemma isTranExtension_def (ι : X → XStar) (star : (X → X) → (XStar → XStar)) :
    IsTranExtension ι star = ∃ (S : (completeLanguage X).Structure XStar)
      (e : @FirstOrder.Language.ElementaryEmbedding (completeLanguage X) X XStar _ S),
      (e : X → XStar) = ι ∧ ∀ f ξ, star f ξ = @starOfCompleteStructure X XStar S f ξ := rfl

@[simp, grind =]
theorem isTranExtension_iff :
    IsTranExtension ι star ↔ ∃ (S : (completeLanguage X).Structure XStar)
      (e : @FirstOrder.Language.ElementaryEmbedding (completeLanguage X) X XStar _ S),
      (e : X → XStar) = ι ∧ ∀ f ξ, star f ξ = @starOfCompleteStructure X XStar S f ξ := Iff.rfl

end PrincipleDefs

section WeakPrincipleEquivalences

variable {X XStar : Type*} [Nontrivial X] {ι : X → XStar} {star : (X → X) → (XStar → XStar)}
  [IsWeakFunctionalExtension ι star]

/-- `IsIndExtension ι star` holds iff distinct elements are separated by some `starSet ι star P`. -/
theorem isIndExtension_iff_exists_starSet_sep :
    IsIndExtension ι star ↔
      ∀ ⦃ξ η : XStar⦄, ξ ≠ η → ∃ P : Set X, ξ ∈ starSet ι star P ∧ η ∉ starSet ι star P := by
  rw [isIndExtension_iff]; refine ⟨fun h ξ η hne ↦ ?_, fun h ξ η hne ↦ ?_⟩
  · obtain ⟨A, B, hAB, hξA, hηB⟩ := h hne
    refine ⟨A, hξA, fun hηA ↦ ?_⟩
    have hmem : η ∈ starSet ι star (A ∩ B) :=
      (starSet_inter (ι := ι) (star := star) A B).symm ▸ ⟨hηA, hηB⟩
    rw [hAB.inter_eq, starSet_empty] at hmem; exact hmem
  · obtain ⟨P, hξP, hηP⟩ := h hne
    exact ⟨P, Pᶜ, disjoint_compl_right, hξP, by rwa [starSet_compl, Set.mem_compl_iff]⟩

/-- `IsIndExtension ι star` holds iff `pointUltrafilter ι star` is injective. -/
theorem isIndExtension_iff_injective_pointUltrafilter :
    IsIndExtension ι star ↔ Function.Injective (pointUltrafilter ι star) := by
  rw [isIndExtension_iff_exists_starSet_sep]; refine ⟨fun h ξ η hEq ↦ ?_, fun hinj ξ η hne ↦ ?_⟩
  · by_contra hne; obtain ⟨P, hξP, hηP⟩ := h hne
    exact hηP ((Ultrafilter.ext_iff.mp hEq P).mp hξP)
  · by_contra! hall
    refine hne (hinj (Ultrafilter.ext fun P ↦ ⟨hall P, fun hηP ↦ ?_⟩))
    by_contra hξP
    have hηPc := hall Pᶜ (by rwa [starSet_compl, Set.mem_compl_iff])
    rw [starSet_compl, Set.mem_compl_iff] at hηPc; exact hηPc hηP

/-- `IsPossExtension ι star` holds iff `pointUltrafilter ι star` is surjective. -/
theorem isPossExtension_iff_surjective_pointUltrafilter :
    IsPossExtension ι star ↔ Function.Surjective (pointUltrafilter ι star) := by
  rw [isPossExtension_iff_forall_filter_neBot]; refine ⟨fun h U ↦ ?_, fun hsurj F hF ↦ ?_⟩
  · obtain ⟨ξ, hξ⟩ := h (U : Filter X) inferInstance
    refine ⟨ξ, Ultrafilter.ext fun A ↦ ⟨fun hξA ↦ ?_, fun hUA ↦ Set.mem_iInter₂.mp hξ A hUA⟩⟩
    by_contra hnotU
    have hξAc := Set.mem_iInter₂.mp hξ Aᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hnotU)
    rw [starSet_compl, Set.mem_compl_iff] at hξAc; exact hξAc hξA
  · obtain ⟨ξ, hξ⟩ := hsurj (Ultrafilter.of F)
    refine ⟨ξ, Set.mem_iInter₂.mpr fun A hAF ↦ ?_⟩
    have hAU : A ∈ Ultrafilter.of F := Ultrafilter.of_le F hAF
    rwa [← hξ, mem_pointUltrafilter_iff] at hAU

/-- `IsIndExtension` holds iff `WithSTopology ι star` is Hausdorff (`T2Space`). -/
theorem isIndExtension_iff_t2Space :
    IsIndExtension ι star ↔ T2Space (WithSTopology ι star) :=
  isIndExtension_iff_injective_pointUltrafilter.trans
    t2Space_withSTopology_iff_injective_pointUltrafilter.symm

/-- In a weak functional extension, `IsPossExtension` holds iff `WithSTopology ι star` is
quasi-compact (`CompactSpace`). -/
theorem isPossExtension_iff_compactSpace :
    IsPossExtension ι star ↔ CompactSpace (WithSTopology ι star) := by
  refine ⟨fun hPoss ↦ ?_, fun _ ↦ isPossExtension_iff.mpr fun ℱ hFIP ↦ ?_⟩
  · let 𝔅 := Set.range fun A : Set X ↦
      (WithTopology.ofTopology ⁻¹' starSet ι star A : Set (WithSTopology ι star))
    refine compactSpace_generateFrom_of_compl_mem 𝔅
      (isTopologicalBasis_withSTopology (ι := ι) (star := star)).eq_generateFrom
      (by rintro _ ⟨A, rfl⟩; exact ⟨Aᶜ, by simp [← Set.preimage_compl]⟩) fun P hP𝔅 hPfin ↦ ?_
    let ℱ := {A | (WithTopology.ofTopology ⁻¹' starSet ι star A : Set (WithSTopology ι star)) ∈ P}
    have hFIP : ∀ s : Finset (Set X), (s : Set (Set X)) ⊆ ℱ → (⋂ A ∈ s, A).Nonempty := fun s hs ↦ by
      obtain ⟨ξ, hξ⟩ := hPfin
        ((fun A ↦ (WithTopology.ofTopology ⁻¹' starSet ι star A : Set (WithSTopology ι star))) ''
          (s : Set (Set X))) (by rintro _ ⟨A, hAs, rfl⟩; exact hs hAs) (s.finite_toSet.image _)
      have hξ_mem : ξ.ofTopology ∈ starSet ι star (⋂ A ∈ s, A) := by
        rw [starSet_biInter_finset]
        exact Set.mem_iInter₂.mpr fun A hAs ↦ Set.mem_sInter.mp hξ _ ⟨A, hAs, rfl⟩
      exact Set.nonempty_iff_ne_empty.mpr fun hE ↦ by rw [hE, starSet_empty] at hξ_mem; exact hξ_mem
    obtain ⟨η, hη⟩ := isPossExtension_iff.mp hPoss ℱ hFIP
    refine ⟨WithTopology.toTopology (sTopology ι star) η, Set.mem_sInter.mpr fun W hWP ↦ ?_⟩
    obtain ⟨A, rfl⟩ := hP𝔅 hWP; exact Set.mem_iInter₂.mp hη A hWP
  · let t : ℱ → Set (WithSTopology ι star) := fun A ↦ WithTopology.ofTopology ⁻¹' starSet ι star A.1
    have hfin : ∀ s : Finset ℱ, (⋂ A ∈ s, t A).Nonempty := fun s ↦ by
      classical
      obtain ⟨x, hx⟩ := hFIP (s.image Subtype.val) fun B hB ↦ by
        obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB); exact A.2
      refine ⟨iotaWithSTopology ι star x, Set.mem_iInter₂.mpr fun A hAs ↦ ?_⟩
      change (iotaWithSTopology ι star x).ofTopology ∈ starSet ι star A.1
      rw [ofTopology_iotaWithSTopology, iota_mem_starSet_iff]
      exact Set.mem_iInter₂.mp hx A.1 (Finset.mem_image_of_mem Subtype.val hAs)
    obtain ⟨ξ, hξ⟩ := CompactSpace.iInter_nonempty (t := t)
      (fun A ↦ (isClopen_preimage_ofTopology_starSet A.1).isClosed) hfin
    exact ⟨ξ.ofTopology, Set.mem_iInter₂.mpr fun A hAℱ ↦ Set.mem_iInter.mp hξ ⟨A, hAℱ⟩⟩

/-- `IsIndExtension` and `IsPossExtension` hold simultaneously iff `WithSTopology ι star` is both
quasi-compact (`CompactSpace`) and Hausdorff (`T2Space`). -/
theorem isIndExtension_and_isPossExtension_iff_compact_t2 :
    (IsIndExtension ι star ∧ IsPossExtension ι star) ↔
      (CompactSpace (WithSTopology ι star) ∧ T2Space (WithSTopology ι star)) := by
  rw [isIndExtension_iff_t2Space, isPossExtension_iff_compactSpace, and_comm]

/-- `IsIndExtension` and `IsPossExtension` hold simultaneously iff `pointUltrafilter ι star` is
bijective. -/
theorem isIndExtension_and_isPossExtension_iff_bijective_pointUltrafilter :
    (IsIndExtension ι star ∧ IsPossExtension ι star) ↔
      Function.Bijective (pointUltrafilter ι star) :=
  and_congr isIndExtension_iff_injective_pointUltrafilter
    isPossExtension_iff_surjective_pointUltrafilter

end WeakPrincipleEquivalences

section TranEquivalences

variable {X : Type u} {XStar : Type v} [Nontrivial X] {ι : X → XStar}
  {star : (X → X) → (XStar → XStar)}

/-- Any extension satisfying `IsTranExtension` over a nontrivial type is a weak functional
extension. -/
theorem isWeakFunctionalExtension_of_isTranExtension (h : IsTranExtension ι star) :
    IsWeakFunctionalExtension ι star := by
  obtain ⟨S, e, rfl, hstar⟩ := isTranExtension_iff.mp h
  rw [show star = @starOfCompleteStructure X XStar S from funext fun f ↦ funext (hstar f)]
  exact @isWeakFunctionalExtension_of_elementaryEmbedding X XStar _ S e

/-- Any proper extension satisfying `IsTranExtension` over a nontrivial type is a functional
extension. -/
theorem isFunctionalExtension_of_isTranExtension (h : IsTranExtension ι star)
    (hproper : ∃ ξ : XStar, ξ ∉ Set.range ι) : IsFunctionalExtension ι star := by
  obtain ⟨S, e, rfl, hstar⟩ := isTranExtension_iff.mp h
  rw [show star = @starOfCompleteStructure X XStar S from funext fun f ↦ funext (hstar f)]
  exact @isFunctionalExtension_of_elementaryEmbedding X XStar _ S e hproper

/-- Every functional extension satisfies `IsTranExtension`. -/
theorem isTranExtension_of_isFunctionalExtension [IsFunctionalExtension ι star] :
    IsTranExtension ι star := by
  refine ⟨completeStructure ι star, toElementaryEmbedding ι star, rfl, fun f ξ ↦ ?_⟩
  let F : (completeLanguage X).Functions 1 := fun v ↦ f (v 0)
  change star f ξ = @FirstOrder.Language.Structure.funMap (completeLanguage X) XStar
    (completeStructure ι star) 1 F (fun _ ↦ ξ)
  rw [completeStructure_funMap, starFun_unary]

/-- For a proper extension `(ι, star)`, `IsTranExtension` is equivalent to `IsFunctionalExtension`.
-/
theorem isTranExtension_iff_isFunctionalExtension (hproper : ∃ ξ : XStar, ξ ∉ Set.range ι) :
    IsTranExtension ι star ↔ IsFunctionalExtension ι star :=
  ⟨fun h ↦ isFunctionalExtension_of_isTranExtension h hproper,
    fun _ ↦ isTranExtension_of_isFunctionalExtension⟩

end TranEquivalences

/-- Any weak functional extension of an infinite type satisfying `IsPossExtension` is proper. -/
theorem proper_of_isPossExtension_of_infinite {X XStar : Type*} [Infinite X] {ι : X → XStar}
    {star : (X → X) → (XStar → XStar)} [IsWeakFunctionalExtension ι star]
    (hPoss : IsPossExtension ι star) : ∃ ξ : XStar, ξ ∉ Set.range ι := by
  obtain ⟨ξ, hξ⟩ := (isPossExtension_iff_surjective_pointUltrafilter (ι := ι) (star := star)).mp
    hPoss (Filter.hyperfilter X)
  exact ⟨ξ, (isFree_pointUltrafilter_iff (ι := ι) (star := star) ξ).mp
    (hξ.symm ▸ Ultrafilter.isFree_hyperfilter X)⟩

end LeibnizianPrinciples

section EnlargementsAndLeibnizianExtensions

universe u v

section DefsAndEquivalences

variable {X XStar : Type*} [Nontrivial X]

/-- An extension `(ι, star)` is a *nonstandard enlargement* if it is a functional extension whose
$S$-topology `WithSTopology ι star` is quasi-compact (`CompactSpace`). -/
def IsNonstandardEnlargement (ι : X → XStar) (star : (X → X) → (XStar → XStar)) : Prop :=
  IsFunctionalExtension ι star ∧ CompactSpace (WithSTopology ι star)

lemma isNonstandardEnlargement_def (ι : X → XStar) (star : (X → X) → (XStar → XStar)) :
    IsNonstandardEnlargement ι star =
      (IsFunctionalExtension ι star ∧ CompactSpace (WithSTopology ι star)) := rfl

/-- An extension `(ι, star)` is a *Leibnizian extension* if it is a functional extension satisfying
`IsPossExtension`. -/
def IsLeibnizianExtension (ι : X → XStar) (star : (X → X) → (XStar → XStar)) : Prop :=
  IsFunctionalExtension ι star ∧ IsPossExtension ι star

lemma isLeibnizianExtension_def (ι : X → XStar) (star : (X → X) → (XStar → XStar)) :
    IsLeibnizianExtension ι star = (IsFunctionalExtension ι star ∧ IsPossExtension ι star) := rfl

variable {ι : X → XStar} {star : (X → X) → (XStar → XStar)}

@[simp, grind =]
theorem isLeibnizianExtension_iff :
    IsLeibnizianExtension ι star ↔ IsFunctionalExtension ι star ∧ IsPossExtension ι star := Iff.rfl

/-- Nonstandard enlargements are the functional extensions satisfying `IsTranExtension` and
`IsPossExtension`. -/
theorem isNonstandardEnlargement_iff :
    IsNonstandardEnlargement ι star ↔
      IsFunctionalExtension ι star ∧ IsTranExtension ι star ∧ IsPossExtension ι star := by
  rw [isNonstandardEnlargement_def]
  exact ⟨fun ⟨hFE, hComp⟩ ↦ ⟨hFE, isTranExtension_of_isFunctionalExtension,
      isPossExtension_iff_compactSpace.mpr hComp⟩,
    fun ⟨hFE, _, hPoss⟩ ↦ ⟨hFE, isPossExtension_iff_compactSpace.mp hPoss⟩⟩

/-- For a proper extension `(ι, star)`, `IsNonstandardEnlargement` holds iff `IsTranExtension` and
`IsPossExtension` both hold. -/
theorem isNonstandardEnlargement_iff_isTranExtension_and_isPossExtension
    (hproper : ∃ ξ : XStar, ξ ∉ Set.range ι) :
    IsNonstandardEnlargement ι star ↔ IsTranExtension ι star ∧ IsPossExtension ι star := by
  rw [isNonstandardEnlargement_iff]
  exact ⟨fun ⟨_, hTran, hPoss⟩ ↦ ⟨hTran, hPoss⟩,
    fun ⟨hTran, hPoss⟩ ↦ ⟨isFunctionalExtension_of_isTranExtension hTran hproper, hTran, hPoss⟩⟩

/-- An extension is Leibnizian if and only if it is a nonstandard enlargement. -/
theorem isLeibnizianExtension_iff_isNonstandardEnlargement :
    IsLeibnizianExtension ι star ↔ IsNonstandardEnlargement ι star := by
  rw [isLeibnizianExtension_iff, isNonstandardEnlargement_iff]
  exact ⟨fun ⟨hFE, hPoss⟩ ↦ ⟨hFE, isTranExtension_of_isFunctionalExtension, hPoss⟩,
    fun ⟨hFE, _, hPoss⟩ ↦ ⟨hFE, hPoss⟩⟩

/-- Every Leibnizian extension satisfies `IsTranExtension`. -/
theorem IsLeibnizianExtension.isTranExtension (h : IsLeibnizianExtension ι star) :
    IsTranExtension ι star := by have _ := h.1; exact isTranExtension_of_isFunctionalExtension

/-- Every Leibnizian extension has quasi-compact $S$-topology (`CompactSpace`). -/
theorem IsLeibnizianExtension.compactSpace (h : IsLeibnizianExtension ι star) :
    CompactSpace (WithSTopology ι star) :=
  (isLeibnizianExtension_iff_isNonstandardEnlargement.mp h).2

end DefsAndEquivalences

private abbrev unarySetRel {X : Type u} (A : Set X) : (completeLanguage X).Relations 1 :=
  fun v ↦ v 0 ∈ A

private def unarySetFormula {X : Type u} {I : Type*} (A : Set X) :
    (completeLanguage X).Formula (I ⊕ Unit) :=
  (unarySetRel A).boundedFormula₁ (FirstOrder.Language.Term.var (Sum.inl (Sum.inr ())))

private lemma realize_unarySetFormula_iff {X : Type u} {XStar : Type*}
    [(completeLanguage X).Structure XStar] {I : Type*} (A : Set X) (a : I → XStar) (ξ : XStar) :
    (unarySetFormula (I := I) A).Realize (Sum.elim a (fun _ : Unit ↦ ξ)) ↔
      FirstOrder.Language.Structure.RelMap (L := completeLanguage X) (n := 1) (unarySetRel A)
        (fun _ ↦ ξ) := by
  simp only [unarySetFormula, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_rel₁, FirstOrder.Language.Term.realize_var,
    Sum.elim_inl, Sum.elim_inr]
  rw [show ![ξ] = (fun _ : Fin 1 ↦ ξ) from funext fun i ↦ by fin_cases i; rfl]

/-- Any elementary embedding `e : X ↪ₑ[completeLanguage X] XStar` into a $\kappa$-saturated
`(completeLanguage X)`-structure with `0 < κ` satisfies `IsPossExtension`. -/
theorem isPossExtension_of_isLambdaSaturated_pos {X : Type u} {XStar : Type v} [Nontrivial X]
    [(completeLanguage X).Structure XStar] (e : X ↪ₑ[completeLanguage X] XStar)
    {κ : Cardinal.{v}} (hκ : 0 < κ) (hsat : (completeLanguage X).IsLambdaSaturated XStar κ) :
    IsPossExtension (e : X → XStar) (starOfCompleteStructure (X := X) (XStar := XStar)) := by
  classical
  rw [isPossExtension_iff]; intro ℱ hFIP
  let a₀ : PEmpty.{v + 1} → X := PEmpty.elim
  let p := (unarySetFormula (I := PEmpty.{v + 1})) '' ℱ
  have hp_X : (completeLanguage X).IsFinitelySatisfiableOver a₀ p := by
    rw [FirstOrder.Language.isFinitelySatisfiableOver_iff]; intro s hs
    have hpre : ∀ ψ : s, ∃ A ∈ ℱ, unarySetFormula (I := PEmpty.{v + 1}) A = ψ.1 :=
      fun ψ ↦ by obtain ⟨A, hA, hEq⟩ := hs ψ.2; exact ⟨A, hA, hEq⟩
    let sA : Finset (Set X) := s.attach.image fun ψ ↦ Classical.choose (hpre ψ)
    obtain ⟨x₀, hx₀⟩ := hFIP sA fun A hA ↦ by
      obtain ⟨ψ, -, rfl⟩ := Finset.mem_image.mp hA; exact (Classical.choose_spec (hpre ψ)).1
    refine ⟨fun _ : Unit ↦ x₀, fun ψ hψ ↦ ?_⟩
    let ψ' : s := ⟨ψ, hψ⟩
    have hEq : unarySetFormula (I := PEmpty.{v + 1}) (Classical.choose (hpre ψ')) = ψ :=
      (Classical.choose_spec (hpre ψ')).2
    rw [← hEq, realize_unarySetFormula_iff, instStructureCompleteLanguageSelf_relMap]
    exact Set.mem_iInter₂.mp hx₀ (Classical.choose (hpre ψ'))
      (Finset.mem_image.mpr ⟨ψ', Finset.mem_attach _ _, rfl⟩)
  obtain ⟨ξ, hξ⟩ :=
    (FirstOrder.Language.isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hsat)
      (by simpa using hκ : #(PEmpty.{v + 1}) < κ) (e ∘ a₀) p
      ((e.isFinitelySatisfiableOver_unit_comp_iff a₀ p).mpr hp_X)
  refine ⟨ξ, Set.mem_iInter₂.mpr fun A hAℱ ↦ ?_⟩
  rw [starSet_of_elementaryEmbedding e A, Set.mem_ofPred_eq,
    ← realize_unarySetFormula_iff A (e ∘ a₀) ξ]
  exact hξ _ ⟨A, hAℱ, rfl⟩

/-- Any elementary embedding of an infinite type `X` into a $\kappa$-saturated
`(completeLanguage X)`-structure with `0 < κ` induces a nonstandard enlargement. -/
theorem isNonstandardEnlargement_of_isLambdaSaturated_pos {X : Type u} {XStar : Type v}
    [Infinite X] [(completeLanguage X).Structure XStar] (e : X ↪ₑ[completeLanguage X] XStar)
    {κ : Cardinal.{v}} (hκ : 0 < κ) (hsat : (completeLanguage X).IsLambdaSaturated XStar κ) :
    IsNonstandardEnlargement (e : X → XStar)
      (starOfCompleteStructure (X := X) (XStar := XStar)) := by
  let _ := isWeakFunctionalExtension_of_elementaryEmbedding e
  have hPoss := isPossExtension_of_isLambdaSaturated_pos e hκ hsat
  exact isLeibnizianExtension_iff_isNonstandardEnlargement.mp
    ⟨isFunctionalExtension_of_elementaryEmbedding e (proper_of_isPossExtension_of_infinite hPoss),
      hPoss⟩

/-- **$(2^{|X|})^+$-Saturation Criterion**: any elementary embedding of an infinite type `X` into
an `(Order.succ #(Set X))`-saturated `(completeLanguage X)`-structure induces a nonstandard
enlargement. -/
theorem isNonstandardEnlargement_of_isLambdaSaturated_succ_set {X XStar : Type u} [Infinite X]
    [(completeLanguage X).Structure XStar] (e : X ↪ₑ[completeLanguage X] XStar)
    (hsat : (completeLanguage X).IsLambdaSaturated XStar (Order.succ #(Set X))) :
    IsNonstandardEnlargement (e : X → XStar) (starOfCompleteStructure (X := X) (XStar := XStar)) :=
  isNonstandardEnlargement_of_isLambdaSaturated_pos e
    (lt_of_le_of_lt zero_le (Order.lt_succ #(Set X))) hsat

/-- Any elementary embedding of an infinite type `X` into an `(Order.succ #(Set X))`-saturated
`(completeLanguage X)`-structure induces a Leibnizian extension. -/
theorem isLeibnizianExtension_of_isLambdaSaturated_succ_set {X XStar : Type u} [Infinite X]
    [(completeLanguage X).Structure XStar] (e : X ↪ₑ[completeLanguage X] XStar)
    (hsat : (completeLanguage X).IsLambdaSaturated XStar (Order.succ #(Set X))) :
    IsLeibnizianExtension (e : X → XStar) (starOfCompleteStructure (X := X) (XStar := XStar)) :=
  isLeibnizianExtension_iff_isNonstandardEnlargement.mpr
    (isNonstandardEnlargement_of_isLambdaSaturated_succ_set e hsat)

/-- Canonical $(2^{|X|})^+$-saturated transfinite-chain elementary extension as a nonstandard
enlargement. -/
theorem isNonstandardEnlargement_kappaSaturatedExtension (X : Type u) [Infinite X] :
    IsNonstandardEnlargement
      (((completeLanguage X).kappaSaturatedEmbedding.{u, u, u} (Order.succ #(Set X)) X) :
        X → (completeLanguage X).KappaSaturatedExtension.{u, u, u} (Order.succ #(Set X)) X)
      (starOfCompleteStructure (X := X) (XStar :=
        (completeLanguage X).KappaSaturatedExtension.{u, u, u} (Order.succ #(Set X)) X)) :=
  isNonstandardEnlargement_of_isLambdaSaturated_succ_set
    ((completeLanguage X).kappaSaturatedEmbedding.{u, u, u} (Order.succ #(Set X)) X)
    ((completeLanguage X).isLambdaSaturated_kappaSaturatedExtension.{u, u, u} (Order.succ #(Set X))
      X)

section Ultrapowers

variable {X : Type u} {I : Type v}

/-- Canonical diagonal embedding `X → FirstOrder.Language.Ultrapower U X`. -/
def ultrapowerIota (U : Ultrafilter I) : X → FirstOrder.Language.Ultrapower U X :=
  FirstOrder.Language.Ultrapower.const U

lemma ultrapowerIota_def (U : Ultrafilter I) :
    ultrapowerIota (X := X) U = FirstOrder.Language.Ultrapower.const U := rfl

/-- Canonical unary extension operator `(X → X) → (Ultrapower U X → Ultrapower U X)`. -/
def ultrapowerStar (U : Ultrafilter I) :
    (X → X) → FirstOrder.Language.Ultrapower U X → FirstOrder.Language.Ultrapower U X :=
  starOfCompleteStructure (X := X) (XStar := FirstOrder.Language.Ultrapower U X)

lemma ultrapowerStar_def (U : Ultrafilter I) :
    ultrapowerStar (X := X) U =
      starOfCompleteStructure (X := X) (XStar := FirstOrder.Language.Ultrapower U X) := rfl

/-- Evaluation of `ultrapowerStar U f` on `(g : I → X)` applies `f` post-compositionally. -/
@[simp, grind =]
theorem ultrapowerStar_coe (U : Ultrafilter I) (f : X → X) (g : I → X) :
    ultrapowerStar U f (g : FirstOrder.Language.Ultrapower U X) =
      ((f ∘ g) : FirstOrder.Language.Ultrapower U X) := by
  let F : (completeLanguage X).Functions 1 := fun v ↦ f (v 0)
  change FirstOrder.Language.Structure.funMap (L := completeLanguage X) (n := 1)
      F (fun _ : Fin 1 ↦ (g : FirstOrder.Language.Ultrapower U X)) =
    ((f ∘ g) : FirstOrder.Language.Ultrapower U X)
  exact FirstOrder.Language.Ultraproduct.funMap_cast (u := U) F (fun _ ↦ g)

/-- `(ultrapowerIota U, ultrapowerStar U)` is a weak functional extension for any `U`. -/
instance instIsWeakFunctionalExtensionUltrapower [Nontrivial X] (U : Ultrafilter I) :
    IsWeakFunctionalExtension (ultrapowerIota (X := X) U) (ultrapowerStar (X := X) U) := by
  rw [ultrapowerIota_def, ultrapowerStar_def]
  exact isWeakFunctionalExtension_of_elementaryEmbedding
    (FirstOrder.Language.Ultrapower.elementaryEmbedding (completeLanguage X) X U)

/-- In `(ultrapowerIota U, ultrapowerStar U)`, the point ultrafilter of `(g : I → X)` is
`U.map g`. -/
@[simp]
theorem pointUltrafilter_ultrapower_coe [Nontrivial X] (U : Ultrafilter I) (g : I → X) :
    pointUltrafilter (ultrapowerIota U) (ultrapowerStar U)
        (g : FirstOrder.Language.Ultrapower U X) = U.map g := by
  obtain ⟨z₀, z₁, hz⟩ := exists_pair_ne X; ext A
  let ξ : FirstOrder.Language.Ultrapower U X := (g : FirstOrder.Language.Ultrapower U X)
  change A ∈ pointUltrafilter (ultrapowerIota U) (ultrapowerStar U) ξ ↔ A ∈ U.map g
  rw [mem_pointUltrafilter_iff, mem_starSet_iff hz, Ultrafilter.mem_map]
  have hstar : ultrapowerStar U (fun x ↦ by classical exact if x ∈ A then z₁ else z₀) ξ =
      (((fun x ↦ by classical exact if x ∈ A then z₁ else z₀) ∘ g) :
        FirstOrder.Language.Ultrapower U X) := ultrapowerStar_coe U _ g
  rw [hstar]
  change ((fun i : I ↦ by classical exact if g i ∈ A then z₁ else z₀) :
      Filter.Germ (U : Filter I) X) =
      ((fun _ : I ↦ z₁) : Filter.Germ (U : Filter I) X) ↔ g ⁻¹' A ∈ U
  rw [Filter.Germ.coe_eq]
  refine ⟨fun h ↦ h.mono fun i hi ↦ ?_, fun h ↦ Filter.Eventually.mono h fun i hi ↦ ?_⟩
  · classical by_contra hnot; simp only [hnot, ↓reduceIte] at hi; exact hz hi
  · classical have hmem : g i ∈ A := hi; simp only [hmem, ↓reduceIte]

/-- Under `Ultrapower.germEquiv`, `starSet` on the ultrapower coincides with `U.starSet`. -/
theorem starSet_ultrapower_eq_preimage_germEquiv [Nontrivial X] (U : Ultrafilter I) (A : Set X) :
    starSet (ultrapowerIota U) (ultrapowerStar U) A =
      FirstOrder.Language.Ultrapower.germEquiv X U ⁻¹' U.starSet A := by
  ext ξ; refine Quotient.inductionOn' ξ fun g ↦ ?_
  let η : FirstOrder.Language.Ultrapower U X := (g : FirstOrder.Language.Ultrapower U X)
  change η ∈ starSet (ultrapowerIota U) (ultrapowerStar U) A ↔
    FirstOrder.Language.Ultrapower.germEquiv X U η ∈ U.starSet A
  rw [← mem_pointUltrafilter_iff,
    show pointUltrafilter (ultrapowerIota U) (ultrapowerStar U) η = U.map g from
      pointUltrafilter_ultrapower_coe U g,
    show FirstOrder.Language.Ultrapower.germEquiv X U η = (g : Filter.Germ (U : Filter I) X) from
      rfl, Ultrafilter.mem_map, Ultrafilter.coe_mem_starSet]; rfl

/-- If `U.IsSaturatedUltrapower X` holds, `(ultrapowerIota U, ultrapowerStar U)` satisfies
`IsPossExtension`. -/
theorem isPossExtension_ultrapower_of_isSaturatedUltrapower [Nontrivial X] {U : Ultrafilter I}
    (hU : U.IsSaturatedUltrapower X) :
    IsPossExtension (ultrapowerIota (X := X) U) (ultrapowerStar (X := X) U) := by
  rw [isPossExtension_iff]; intro ℱ hFIP
  have hFIP' : ∀ s : Finset ℱ, (⋂ A ∈ s, A.1).Nonempty := by
    classical intro s
    obtain ⟨x, hx⟩ := hFIP (s.image Subtype.val) fun B hB ↦ by
      obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB); exact A.2
    exact ⟨x, Set.mem_iInter₂.mpr fun A hAs ↦
      Set.mem_iInter₂.mp hx A.1 (Finset.mem_image_of_mem Subtype.val hAs)⟩
  obtain ⟨ξ, hξ⟩ := hU.iInter_starSet_nonempty (A := fun A : ℱ ↦ A.1) hFIP'
  refine ⟨(FirstOrder.Language.Ultrapower.germEquiv X U).symm ξ,
    Set.mem_iInter₂.mpr fun A hAℱ ↦ ?_⟩
  rw [starSet_ultrapower_eq_preimage_germEquiv, Set.mem_preimage, Equiv.apply_symm_apply]
  exact Set.mem_iInter.mp hξ ⟨A, hAℱ⟩

/-- If `U.IsSaturatedUltrapower X` holds on an infinite type `X`, then
`(ultrapowerIota U, ultrapowerStar U)` is a nonstandard enlargement. -/
theorem isNonstandardEnlargement_ultrapower_of_isSaturatedUltrapower [Infinite X]
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower X) :
    IsNonstandardEnlargement (ultrapowerIota (X := X) U) (ultrapowerStar (X := X) U) := by
  have hPoss := isPossExtension_ultrapower_of_isSaturatedUltrapower hU
  have hTran : IsTranExtension (ultrapowerIota (X := X) U) (ultrapowerStar (X := X) U) :=
    ⟨inferInstance, FirstOrder.Language.Ultrapower.elementaryEmbedding (completeLanguage X) X U,
      rfl, fun _ _ ↦ rfl⟩
  exact isLeibnizianExtension_iff_isNonstandardEnlargement.mp
    ⟨isFunctionalExtension_of_isTranExtension hTran (proper_of_isPossExtension_of_infinite hPoss),
      hPoss⟩

end Ultrapowers

/-- For any free ultrafilter `U : Ultrafilter X` on an infinite type `X`, the ultrapower
`(ultrapowerIota U, ultrapowerStar U)` is a full functional extension. -/
theorem isFunctionalExtension_ultrapower_of_isFree {X : Type u} [Infinite X] {U : Ultrafilter X}
    (hU : U.IsFree) :
    IsFunctionalExtension (ultrapowerIota (X := X) U) (ultrapowerStar (X := X) U) := by
  have hproper :
      ∃ ξ : FirstOrder.Language.Ultrapower U X, ξ ∉ Set.range (ultrapowerIota (X := X) U) := by
    let ξ : FirstOrder.Language.Ultrapower U X :=
      ((id : X → X) : FirstOrder.Language.Ultrapower U X)
    refine ⟨ξ, (isFree_pointUltrafilter_iff
      (ι := ultrapowerIota (X := X) U) (star := ultrapowerStar (X := X) U) ξ).mp ?_⟩
    rwa [show pointUltrafilter (ultrapowerIota (X := X) U) (ultrapowerStar (X := X) U) ξ =
      U.map id from pointUltrafilter_ultrapower_coe U id, Ultrafilter.map_id]
  rw [ultrapowerIota_def, ultrapowerStar_def]
  exact isFunctionalExtension_of_elementaryEmbedding
    (FirstOrder.Language.Ultrapower.elementaryEmbedding (completeLanguage X) X U) hproper

section SaturatedUltrapowerSpecialization

variable (X : Type u) [Infinite X]

/-- The canonical saturated ultrapower is a nonstandard enlargement of `X`. -/
theorem isNonstandardEnlargement_saturatedUltrapower :
    IsNonstandardEnlargement (ultrapowerIota (X := X) (Ultrafilter.saturatedUltrafilter X))
      (ultrapowerStar (X := X) (Ultrafilter.saturatedUltrafilter X)) :=
  isNonstandardEnlargement_ultrapower_of_isSaturatedUltrapower
    (Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter X)

/-- The canonical saturated ultrapower is a Leibnizian extension of `X`. -/
theorem isLeibnizianExtension_saturatedUltrapower :
    IsLeibnizianExtension (ultrapowerIota (X := X) (Ultrafilter.saturatedUltrafilter X))
      (ultrapowerStar (X := X) (Ultrafilter.saturatedUltrafilter X)) :=
  isLeibnizianExtension_iff_isNonstandardEnlargement.mpr
    (isNonstandardEnlargement_saturatedUltrapower X)

/-- Unconditional existence of a same-universe nonstandard enlargement over `X`. -/
theorem exists_isNonstandardEnlargement :
    ∃ (XStar : Type u) (ι : X → XStar) (star : (X → X) → (XStar → XStar)),
      IsNonstandardEnlargement ι star := ⟨_, _, _, isNonstandardEnlargement_saturatedUltrapower X⟩

/-- Unconditional existence of a same-universe Leibnizian extension over `X`. -/
theorem exists_isLeibnizianExtension :
    ∃ (XStar : Type u) (ι : X → XStar) (star : (X → X) → (XStar → XStar)),
      IsLeibnizianExtension ι star := ⟨_, _, _, isLeibnizianExtension_saturatedUltrapower X⟩

end SaturatedUltrapowerSpecialization

end EnlargementsAndLeibnizianExtensions

section HausdorffUltrafiltersAndImpossibility

variable {X XStar : Type*} {ι : X → XStar} {star : (X → X) → (XStar → XStar)}

/-- Every weak functional extension of an infinite type `X` satisfying `IsPossExtension` realizes a
free non-Hausdorff ultrafilter on `X`. -/
theorem exists_pointUltrafilter_not_isHausdorff_of_isPossExtension [Infinite X]
    [IsWeakFunctionalExtension ι star] (hPoss : IsPossExtension ι star) :
    ∃ ξ : XStar,
      (pointUltrafilter ι star ξ).IsFree ∧ ¬ (pointUltrafilter ι star ξ).IsHausdorff := by
  obtain ⟨U, hU_free, hU_notH⟩ := Ultrafilter.exists_isFree_and_not_isHausdorff (α := X)
  obtain ⟨ξ, hξ⟩ :=
    (isPossExtension_iff_surjective_pointUltrafilter (ι := ι) (star := star)).mp hPoss U
  exact ⟨ξ, hξ.symm ▸ hU_free, hξ.symm ▸ hU_notH⟩

section FunctionalHausdorff

variable [Nontrivial X] [IsFunctionalExtension ι star]

/-- `{x : X | f x = g x}` belongs to `pointUltrafilter ι star ξ` iff `star f ξ = star g ξ`. -/
theorem eqOn_mem_pointUltrafilter_iff (f g : X → X) (ξ : XStar) :
    {x : X | f x = g x} ∈ pointUltrafilter ι star ξ ↔ star f ξ = star g ξ := by
  rw [mem_pointUltrafilter_iff, mem_starSet_eq_iff]

/-- A functional extension satisfies `IsIndExtension` iff every `pointUltrafilter ι star ξ` is
Hausdorff (`Ultrafilter.IsHausdorff`). -/
theorem isIndExtension_iff_forall_pointUltrafilter_isHausdorff :
    IsIndExtension ι star ↔ ∀ ξ : XStar, (pointUltrafilter ι star ξ).IsHausdorff := by
  rw [isIndExtension_iff_injective_pointUltrafilter]
  refine ⟨fun hinj ξ ↦ Ultrafilter.isHausdorff_iff_forall_imp.mpr fun f g hmap ↦ ?_,
    fun hH ξ η hEq ↦ ?_⟩
  · rw [← pointUltrafilter_star, ← pointUltrafilter_star] at hmap
    exact (eqOn_mem_pointUltrafilter_iff f g ξ).mpr (hinj hmap)
  · obtain ⟨p₁, p₂, ζ, rfl, rfl⟩ :=
      IsWeakFunctionalExtension.puritz_directed (ι := ι) (star := star) ξ η
    rw [pointUltrafilter_star, pointUltrafilter_star] at hEq
    exact (eqOn_mem_pointUltrafilter_iff p₁ p₂ ζ).mp
      (((Ultrafilter.isHausdorff_iff.mp (hH ζ)) p₁ p₂).mp hEq)

/-- A functional extension satisfies `IsIndExtension` and `IsTranExtension` iff every
`pointUltrafilter ι star ξ` is Hausdorff. -/
theorem isIndExtension_and_isTranExtension_iff_forall_pointUltrafilter_isHausdorff :
    (IsIndExtension ι star ∧ IsTranExtension ι star) ↔
      ∀ ξ : XStar, (pointUltrafilter ι star ξ).IsHausdorff := by
  rw [isIndExtension_iff_forall_pointUltrafilter_isHausdorff]
  exact ⟨And.left, fun h ↦ ⟨h, isTranExtension_of_isFunctionalExtension⟩⟩

/-- No functional extension satisfies both `IsIndExtension` and `IsPossExtension`. -/
theorem not_isIndExtension_and_isPossExtension_of_isFunctionalExtension :
    ¬ (IsIndExtension ι star ∧ IsPossExtension ι star) := by
  rintro ⟨hInd, hPoss⟩; have _ := infinite_of_isFunctionalExtension (ι := ι) (star := star)
  obtain ⟨ξ, -, hnotH⟩ := exists_pointUltrafilter_not_isHausdorff_of_isPossExtension hPoss
  exact hnotH (isIndExtension_iff_forall_pointUltrafilter_isHausdorff.mp hInd ξ)

end FunctionalHausdorff

/-- **Impossibility of Satisfying All Three Leibnizian Principles**: no proper extension `(ι, star)`
of a nontrivial type satisfies `IsIndExtension`, `IsPossExtension`, and `IsTranExtension`. -/
theorem not_isIndExtension_and_isPossExtension_and_isTranExtension [Nontrivial X]
    (hproper : ∃ ξ : XStar, ξ ∉ Set.range ι) :
    ¬ (IsIndExtension ι star ∧ IsPossExtension ι star ∧ IsTranExtension ι star) := by
  rintro ⟨hInd, hPoss, hTran⟩; have _ := isFunctionalExtension_of_isTranExtension hTran hproper
  exact not_isIndExtension_and_isPossExtension_of_isFunctionalExtension ⟨hInd, hPoss⟩

/-- Over any infinite type `X`, no extension `(ι, star)` satisfies `IsIndExtension`,
`IsPossExtension`, and `IsTranExtension` simultaneously. -/
theorem not_isIndExtension_and_isPossExtension_and_isTranExtension_of_infinite [Infinite X] :
    ¬ (IsIndExtension ι star ∧ IsPossExtension ι star ∧ IsTranExtension ι star) := by
  rintro ⟨hInd, hPoss, hTran⟩; have _ := isWeakFunctionalExtension_of_isTranExtension hTran
  exact not_isIndExtension_and_isPossExtension_and_isTranExtension
    (proper_of_isPossExtension_of_infinite hPoss) ⟨hInd, hPoss, hTran⟩

/-- Every Leibnizian extension necessarily violates `IsIndExtension`. -/
theorem not_isIndExtension_of_isLeibnizianExtension [Nontrivial X]
    (h : IsLeibnizianExtension ι star) : ¬ IsIndExtension ι star := by
  intro hInd; have _ := h.1
  exact not_isIndExtension_and_isPossExtension_of_isFunctionalExtension ⟨hInd, h.2⟩

/-- The $S$-topology of any Leibnizian extension is never Hausdorff (`T2Space`). -/
theorem not_t2Space_of_isLeibnizianExtension [Nontrivial X]
    (h : IsLeibnizianExtension ι star) : ¬ T2Space (WithSTopology ι star) := by
  have _ := h.1; rw [← isIndExtension_iff_t2Space]
  exact not_isIndExtension_of_isLeibnizianExtension h

end HausdorffUltrafiltersAndImpossibility

end Papers.arxiv_1712_06901
