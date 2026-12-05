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

public import PaperLib.Order.Filter.UltrafilterRegularity
public import PaperLib.Topology.Compactification.StoneCechChar
public import Papers.arxiv_1712_06901.Defs

/-!
# Stone--Čech Weak Functional Extensions, Compact Uniqueness, and Invariant Subspaces

Formalizes Sections 4 and 5 of Forti's paper: the Stone--Čech weak functional extension
`(Ultrafilter X, pure, stoneCechStar)`, the canonical homeomorphism for compact Hausdorff weak
functional extensions (`pointUltrafilterHomeomorph`, `stoneCechHomeomorph`) and Hausdorff uniqueness
of `star`, invariant subspace restrictions (`subspaceIota`, `subspaceStar`) with sharp weak and full
extension criteria, generated subspaces `generatedInvariantSubspace U` and unions
$Y_{\mathcal{U}} \cup Y_{\mathcal{V}}$, and the four-regime independence of `PreservesEqualizers`
and `IsPuritzDirected` (under standard Lean axioms for the two non-Hausdorff regimes and under
`Cardinal.ContinuumHypothesis` and `Cardinal.MartinsAxiomFull` on $\mathbb{N}$ for the two Hausdorff
regimes).

## Main declarations

- `stoneCechStar`, `isWeakFunctionalExtension_ultrafilter`, `starSet_ultrafilter`,
  `sTopology_ultrafilter_eq`, `pointUltrafilter_ultrafilter`, `ultrafilter_extend_pure_comp`,
  `exists_everywhere_ne_stoneCechStar_eq`, `not_isFunctionalExtension_ultrafilter`.
- `pointUltrafilterHomeomorph`, `stoneCechHomeomorph`, `compactificationEquivStoneCech`,
  `star_unique_of_t2Space_sTopology`, `counterexample_indpos_image_iff_nat`.
- `subspaceIota`, `subspaceStar`, `PreservesEqualizers`, `IsPuritzDirected`,
  `isWeakFunctionalExtension_subspace_iff`, `isFunctionalExtension_subspace_iff`,
  `generatedInvariantSubspace`, `star_equ_generatedInvariantSubspace_iff_isHausdorff`,
  `not_puritz_directed_union_generatedInvariantSubspace`,
  `star_equ_union_generatedInvariantSubspace_iff`.
- `exists_invariantSubspace_dir_and_not_equ`, `exists_invariantSubspace_not_dir_and_not_equ`,
  `counterexample_invariant_subspace_not_weakFunctionalExtension_nat`,
  `exists_invariantSubspace_dir_and_equ_nat_of_continuumHypothesis`,
  `exists_invariantSubspace_not_dir_and_equ_nat_of_continuumHypothesis`.

## Source correspondence

- Section 4, Definition 4.1 (arXiv:1712.06901v5, LMCS 14(3:5) (2018)): `stoneCechStar`,
  `isWeakFunctionalExtension_ultrafilter`, `starSet_ultrafilter`, `sTopology_ultrafilter_eq`,
  `pointUltrafilter_ultrafilter`, `ultrafilter_extend_pure_comp`,
  `exists_everywhere_ne_stoneCechStar_eq`, `not_isFunctionalExtension_ultrafilter`.
- Theorem 4.2 (Section 4): `pointUltrafilterHomeomorph`, `pointUltrafilterHomeomorph_iota`,
  `pointUltrafilterHomeomorph_image_starSet`, `stoneCechStar_comp_pointUltrafilter`,
  `stoneCechHomeomorph`, `stoneCechHomeomorph_iota`, `stoneCechHomeomorph_star`,
  `compactificationEquivStoneCech`, `mem_starSet_preimage_iff`, `mem_pointUltrafilter_star_iff`,
  `star_mem_starSet_image_of_mem`, `mem_starSet_iff_star_mem_starSet_image_of_injective`,
  `counterexample_indpos_image_iff_nat`.
- Section 5: `injective_pointUltrafilter_of_t2Space`,
  `isEmbedding_pointUltrafilter_of_t2Space`, `star_unique_of_t2Space_sTopology`, `subspaceIota`,
  `subspaceStar`, `PreservesEqualizers`, `IsPuritzDirected`,
  `isWeakFunctionalExtension_subspace_iff`, `isFunctionalExtension_subspace_iff`,
  `isInvariantSubspace_image_pointUltrafilter`, `not_isFunctionalExtension_range_iota`,
  `generatedInvariantSubspace`, `isWeakFunctionalExtension_generatedInvariantSubspace`,
  `star_equ_generatedInvariantSubspace_iff_isHausdorff`,
  `isFunctionalExtension_generatedInvariantSubspace_iff`,
  `not_puritz_directed_union_generatedInvariantSubspace`,
  `not_isWeakFunctionalExtension_union_generatedInvariantSubspace`,
  `star_equ_union_generatedInvariantSubspace_iff`, `exists_invariantSubspace_dir_and_not_equ`,
  `exists_invariantSubspace_not_dir_and_not_equ`,
  `counterexample_invariant_subspace_not_weakFunctionalExtension_nat`,
  `exists_invariantSubspace_dir_and_equ_nat_of_continuumHypothesis`,
  `exists_invariantSubspace_dir_and_equ_nat_of_martinsAxiomFull`,
  `exists_invariantSubspace_not_dir_and_equ_nat_of_continuumHypothesis`,
  `exists_invariantSubspace_not_dir_and_equ_nat_of_martinsAxiomFull`.

## Formalization Notes

- **Section 4, proof of Theorem 4.2 (`submission.tex`, lines 1081--1085)**: For non-injective
  $f : X \to X$, $\xi \in {}^*A \Leftrightarrow {}^*f(\xi) \in {}^*(f(A))$ holds only forward
  (`star_mem_starSet_image_of_mem`, `counterexample_indpos_image_iff_nat`), while
  $\overline{f} \circ \upsilon = \upsilon \circ {}^*f$ holds via `mem_starSet_preimage_iff`.
- **Section 5 (`submission.tex`, lines 1110--1112)**: Invariant subspaces need not inherit
  $(\mathsf{dir})$, nonemptiness, or properness (`isWeakFunctionalExtension_subspace_iff`,
  `isFunctionalExtension_subspace_iff`, `not_isFunctionalExtension_range_iota`,
  `counterexample_invariant_subspace_not_weakFunctionalExtension_nat`).
-/

public section

namespace Papers.arxiv_1712_06901

open Cardinal Filter Function Set Topology

/-! ### 1. Stone--Čech weak functional extension on `Ultrafilter X` -/
section StoneCechUltrafilter

/-- Canonical Stone--Čech extension operator `U ↦ U.map f` on `Ultrafilter X`. -/
def stoneCechStar {X : Type*} (f : X → X) (U : Ultrafilter X) : Ultrafilter X := U.map f
lemma stoneCechStar_def {X : Type*} (f : X → X) : stoneCechStar f = Ultrafilter.map f := by rfl
@[simp, grind =] lemma stoneCechStar_apply {X : Type*} (f : X → X) (U : Ultrafilter X) :
    stoneCechStar f U = U.map f := by rfl
lemma stoneCechStar_pure {X : Type*} (f : X → X) (x : X) :
    stoneCechStar f (pure x) = pure (f x) := Ultrafilter.map_pure f x
lemma stoneCechStar_comp {X : Type*} (f g : X → X) :
    stoneCechStar (g ∘ f) = stoneCechStar g ∘ stoneCechStar f :=
  funext fun U ↦ (U.map_map f g).symm

/-- Every `stoneCechStar f` is continuous with respect to `Ultrafilter.topologicalSpace`. -/
@[continuity, fun_prop]
theorem continuous_stoneCechStar {X : Type*} (f : X → X) : Continuous (stoneCechStar f) := by
  rw [continuous_def]; intro W hW; rw [ultrafilterBasis_is_basis.isOpen_iff] at hW ⊢
  intro U hU; obtain ⟨_, ⟨A, rfl⟩, hUA, hAW⟩ := hW (stoneCechStar f U) hU
  exact ⟨{V | f ⁻¹' A ∈ V}, ⟨f ⁻¹' A, rfl⟩, hUA, fun V hV ↦ hAW (Ultrafilter.mem_map.mpr hV)⟩

/-- The continuous extension `Ultrafilter.extend (pure ∘ f)` coincides with `stoneCechStar f`. -/
theorem ultrafilter_extend_pure_comp {X : Type*} (f : X → X) :
    Ultrafilter.extend ((pure : X → Ultrafilter X) ∘ f) = stoneCechStar f :=
  Continuous.ext_on denseRange_pure (continuous_ultrafilter_extend _) (continuous_stoneCechStar f)
    fun _ ⟨x, hx⟩ ↦ hx ▸ (ultrafilter_extend_pure _ x).trans (Ultrafilter.map_pure f x).symm

private lemma eq_pure_of_finite {X : Type*} [Finite X] (U : Ultrafilter X) :
    ∃ x : X, U = pure x :=
  U.le_cofinite_or_eq_pure.elim
    (fun hcof ↦
      (not_finite_iff_infinite.mpr ((Ultrafilter.isFree_iff U).mpr hcof).infinite ‹_›).elim) id

private lemma map_const_ultrafilter {X : Type*} (U : Ultrafilter X) (a : X) :
    U.map (fun _ : X ↦ a) = pure a := by
  ext S; rw [Ultrafilter.mem_map, Ultrafilter.mem_pure]
  by_cases ha : a ∈ S
  · rw [Set.preimage_const_of_mem ha]; exact ⟨fun _ ↦ ha, fun _ ↦ U.univ_mem⟩
  · rw [Set.preimage_const_of_notMem ha]
    exact ⟨fun h ↦ (U.empty_notMem h).elim, fun h ↦ (ha h).elim⟩

private lemma ultrafilter_map_congr {X : Type*} {U : Ultrafilter X} {f g : X → X}
    (h : {x : X | f x = g x} ∈ U) : U.map f = U.map g :=
  Ultrafilter.coe_injective (Filter.map_congr h)

/-- For every nontrivial `X`, `(Ultrafilter X, pure, stoneCechStar)` is a weak extension of `X`. -/
theorem isWeakFunctionalExtension_ultrafilter {X : Type*} [Nontrivial X] :
    IsWeakFunctionalExtension (pure : X → Ultrafilter X) stoneCechStar where
  inj_iota := Ultrafilter.pure_injective
  star_iota := stoneCechStar_pure
  star_comp := stoneCechStar_comp
  star_wequ z₀ z₁ _ f g hfg := by
    funext U
    have hH := Ultrafilter.eqOn_mem_of_map_eq_of_injective_or_finite_range (U := U) hfg
    by_cases hmap : U.map f = U.map g
    · rw [stoneCechStar_apply,
        ultrafilter_map_congr (Filter.mem_of_superset (hH.mp hmap) fun _ hx ↦ charEq_of_eq hx),
        map_const_ultrafilter, charEq_of_eq (by simpa using hmap)]
    · have hcompl : {x : X | f x = g x}ᶜ ∈ U :=
        Ultrafilter.compl_mem_iff_notMem.mpr fun hmem ↦ hmap (hH.mpr hmem)
      rw [stoneCechStar_apply,
        ultrafilter_map_congr (Filter.mem_of_superset hcompl fun _ hx ↦ charEq_of_ne hx),
        map_const_ultrafilter, charEq_of_ne (by simpa using hmap)]
  puritz_directed U V := by
    by_cases hfin : Finite X
    · obtain ⟨x, rfl⟩ := eq_pure_of_finite U; obtain ⟨y, rfl⟩ := eq_pure_of_finite V
      exact ⟨fun _ ↦ x, fun _ ↦ y, pure x, by simp, by simp⟩
    · have : Infinite X := not_finite_iff_infinite.mp hfin
      obtain ⟨δ⟩ := Cardinal.eq.mp (by simp [Cardinal.mk_prod] : #X = #(X × X))
      let ζ : Ultrafilter X := (U.fubiniProd V).map δ.symm
      have hfst : (Prod.fst ∘ δ) ∘ δ.symm = Prod.fst := funext fun p ↦ by simp
      have hsnd : (Prod.snd ∘ δ) ∘ δ.symm = Prod.snd := funext fun p ↦ by simp
      exact ⟨Prod.fst ∘ δ, Prod.snd ∘ δ, ζ,
        by simp [ζ, Ultrafilter.map_map, hfst], by simp [ζ, Ultrafilter.map_map, hsnd]⟩

/-- Canonical `IsWeakFunctionalExtension` instance on `(Ultrafilter X, pure, stoneCechStar)`. -/
instance instIsWeakFunctionalExtensionUltrafilter {X : Type*} [Nontrivial X] :
    IsWeakFunctionalExtension (pure : X → Ultrafilter X) stoneCechStar :=
  isWeakFunctionalExtension_ultrafilter

/-- In `(Ultrafilter X, pure, stoneCechStar)`, `starSet` sends `A` to `{U | A ∈ U}`. -/
theorem starSet_ultrafilter {X : Type*} [Nontrivial X] (A : Set X) :
    starSet (pure : X → Ultrafilter X) stoneCechStar A = {U : Ultrafilter X | A ∈ U} := by
  obtain ⟨z₀, z₁, hz⟩ := exists_pair_ne X
  ext U; rw [mem_starSet_iff hz, Set.mem_ofPred_eq, stoneCechStar_apply]
  let ind : X → X := fun x ↦ by classical exact if x ∈ A then z₁ else z₀
  change U.map ind = pure z₁ ↔ A ∈ U; refine ⟨fun hmap ↦ ?_, fun hA ↦ ?_⟩
  · have hpre : ind ⁻¹' {z₁} ∈ U := by rw [← Ultrafilter.mem_map, hmap, Ultrafilter.mem_pure]; rfl
    refine Filter.mem_of_superset hpre fun x hx ↦ ?_
    by_contra hxA; exact hz ((by classical simp [ind, hxA] : ind x = z₀).symm.trans hx)
  · exact (ultrafilter_map_congr (Filter.mem_of_superset hA fun x hx ↦ by
      classical simp [ind, hx])).trans (map_const_ultrafilter U z₁)

/-- The $S$-topology on `Ultrafilter X` coincides with `Ultrafilter.topologicalSpace`. -/
theorem sTopology_ultrafilter_eq {X : Type*} [Nontrivial X] :
    sTopology (pure : X → Ultrafilter X) stoneCechStar = Ultrafilter.topologicalSpace := by
  have hrange : Set.range (starSet (pure : X → Ultrafilter X) stoneCechStar) =
      ultrafilterBasis X := by ext S; simp [ultrafilterBasis, starSet_ultrafilter]
  have hgen := @TopologicalSpace.IsTopologicalBasis.eq_generateFrom (Ultrafilter X)
    (sTopology (pure : X → Ultrafilter X) stoneCechStar) _
    (isTopologicalBasis_starSet (ι := (pure : X → Ultrafilter X)) (star := stoneCechStar))
  exact hgen.trans ((congrArg TopologicalSpace.generateFrom hrange).trans
    ultrafilterBasis_is_basis.eq_generateFrom.symm)

/-- In `(Ultrafilter X, pure, stoneCechStar)`, `pointUltrafilter` is the identity map. -/
@[simp] theorem pointUltrafilter_ultrafilter {X : Type*} [Nontrivial X] (U : Ultrafilter X) :
    pointUltrafilter (pure : X → Ultrafilter X) stoneCechStar U = U := by
  ext A; rw [mem_pointUltrafilter_iff, starSet_ultrafilter, Set.mem_ofPred_eq]

/-- On any infinite `X`, there exist everywhere-different maps `f, g : X → X` whose Stone--Čech
extensions coincide at a free non-Hausdorff ultrafilter `W : Ultrafilter X`. -/
theorem exists_everywhere_ne_stoneCechStar_eq {X : Type*} [Infinite X] :
    ∃ (f g : X → X) (W : Ultrafilter X),
      W.IsFree ∧ ¬ W.IsHausdorff ∧ (∀ x : X, f x ≠ g x) ∧
        stoneCechStar f W = stoneCechStar g W := by
  classical
  obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne X
  obtain ⟨δ⟩ := Cardinal.eq.mp (by simp [Cardinal.mk_prod] : #X = #(X × X))
  let U : Ultrafilter X := Filter.hyperfilter X
  have hU_free : U.IsFree := Ultrafilter.isFree_hyperfilter X
  let P : Ultrafilter (X × X) := U.fubiniProd U
  have hdiag_not : {p : X × X | p.1 = p.2} ∉ P := fun hdiag ↦ by
    obtain ⟨i₀, hi₀⟩ := Filter.nonempty_of_mem (Ultrafilter.mem_fubiniProd_iff.mp hdiag)
    exact (Ultrafilter.isFree_iff_notMem_of_finite U).mp hU_free {i₀}
      (Set.finite_singleton i₀) (Filter.mem_of_superset hi₀ fun _ hj ↦ hj.symm)
  have hoff : {p : X × X | p.1 ≠ p.2} ∈ P := Ultrafilter.compl_mem_iff_notMem.mpr hdiag_not
  let W : Ultrafilter X := P.map δ.symm
  have hEq : W.RudinKeislerEquiv P := Ultrafilter.RudinKeislerEquiv.of_equiv δ.symm P
  have hW_free : W.IsFree := (Ultrafilter.isFree_iff W).mpr (hEq.rudinKeislerLe_symm.le_cofinite
    (Ultrafilter.fubiniProd_le_cofinite_left ((Ultrafilter.isFree_iff U).mp hU_free)))
  have hW_notH : ¬ W.IsHausdorff := fun hWH ↦ Ultrafilter.not_isHausdorff_fubiniProd_self hU_free
    ((Ultrafilter.isHausdorff_map_equiv_iff δ.symm).mp hWH)
  let f : X → X := fun x ↦ if (δ x).1 = (δ x).2 then a₀ else (δ x).1
  let g : X → X := fun x ↦ if (δ x).1 = (δ x).2 then a₁ else (δ x).2
  have hfg_ne : ∀ x : X, f x ≠ g x := fun x ↦ by
    by_cases h : (δ x).1 = (δ x).2 <;> simp [f, g, h, ha]
  have hoff_W : {x : X | (δ x).1 ≠ (δ x).2} ∈ W :=
    Ultrafilter.mem_map.mpr (Filter.mem_of_superset hoff fun _ hp ↦ by simpa using hp)
  have hf_eq : W.map f = U := by
    have hfst : (Prod.fst ∘ δ) ∘ δ.symm = Prod.fst := funext fun p ↦ by simp
    rw [ultrafilter_map_congr (f := f) (g := Prod.fst ∘ δ)
      (Filter.mem_of_superset hoff_W fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ (hx h).elim)]
    simp [W, Ultrafilter.map_map, hfst, P]
  have hg_eq : W.map g = U := by
    have hsnd : (Prod.snd ∘ δ) ∘ δ.symm = Prod.snd := funext fun p ↦ by simp
    rw [ultrafilter_map_congr (f := g) (g := Prod.snd ∘ δ)
      (Filter.mem_of_superset hoff_W fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ (hx h).elim)]
    simp [W, Ultrafilter.map_map, hsnd, P]
  exact ⟨f, g, W, hW_free, hW_notH, hfg_ne, by simp [hf_eq, hg_eq]⟩

/-- For every nontrivial `X`, `(Ultrafilter X, pure, stoneCechStar)` is not a full functional
extension of `X`. -/
theorem not_isFunctionalExtension_ultrafilter {X : Type*} [Nontrivial X] :
    ¬ IsFunctionalExtension (pure : X → Ultrafilter X) stoneCechStar := by
  intro _
  have : Infinite X :=
    infinite_of_isFunctionalExtension (ι := (pure : X → Ultrafilter X)) (star := stoneCechStar)
  obtain ⟨f, g, W, _, _, hne, heq⟩ := exists_everywhere_ne_stoneCechStar_eq (X := X)
  have hmem : W ∈ starSet (pure : X → Ultrafilter X) stoneCechStar {x : X | f x = g x} :=
    (mem_starSet_eq_iff (ι := (pure : X → Ultrafilter X)) (star := stoneCechStar) f g W).mpr heq
  have hemp : {x : X | f x = g x} = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ hne x hx
  rw [hemp, starSet_empty] at hmem; exact hmem

end StoneCechUltrafilter

/-! ### 2. Stone--Čech characterization of compact Hausdorff weak functional extensions -/
section IndPosGeneral

variable {X XStar : Type*}

private def withTopologyHomeomorph {α : Type*} (t : TopologicalSpace α) :
    @Homeomorph (WithTopology α t) α inferInstance t := by
  let _ : TopologicalSpace α := t
  exact ⟨⟨WithTopology.ofTopology (t := t), WithTopology.toTopology t,
    WithTopology.toTopology_ofTopology t, WithTopology.ofTopology_toTopology t⟩,
    WithTopology.continuous_ofTopology t, WithTopology.continuous_toTopology t⟩
private lemma t2Space_withTopology_sTopology_iff (ι : X → XStar)
    (star : (X → X) → (XStar → XStar)) :
    T2Space (WithTopology XStar (sTopology ι star)) ↔ @T2Space XStar (sTopology ι star) := by
  let _ : TopologicalSpace XStar := sTopology ι star
  exact ⟨fun _ ↦ (withTopologyHomeomorph (sTopology ι star)).symm.isEmbedding.t2Space,
    fun _ ↦ (withTopologyHomeomorph (sTopology ι star)).isEmbedding.t2Space⟩
private lemma compactSpace_withTopology_sTopology_iff (ι : X → XStar)
    (star : (X → X) → (XStar → XStar)) :
    CompactSpace (WithTopology XStar (sTopology ι star)) ↔
      @CompactSpace XStar (sTopology ι star) := by
  let _ : TopologicalSpace XStar := sTopology ι star
  exact ⟨fun _ ↦ (withTopologyHomeomorph (sTopology ι star)).compactSpace,
    fun _ ↦ (withTopologyHomeomorph (sTopology ι star)).symm.compactSpace⟩

variable [Nontrivial X] {ι : X → XStar} {star : (X → X) → (XStar → XStar)}

/-- Intertwining identity between `stoneCechStar f` and `star f` at a point `ξ`. -/
theorem stoneCechStar_pointUltrafilter [IsWeakFunctionalExtension ι star] (f : X → X) (ξ : XStar) :
    stoneCechStar f (pointUltrafilter ι star ξ) = pointUltrafilter ι star (star f ξ) :=
  (pointUltrafilter_star f ξ).symm
/-- Composition form `_f ∘ υ = υ ∘ *f` between `stoneCechStar f` and `star f`. -/
theorem stoneCechStar_comp_pointUltrafilter [IsWeakFunctionalExtension ι star] (f : X → X) :
    stoneCechStar f ∘ pointUltrafilter ι star = pointUltrafilter ι star ∘ star f :=
  funext (stoneCechStar_pointUltrafilter f)

private lemma sTopology_eq_induced_pointUltrafilter [IsWeakFunctionalExtension ι star] :
    sTopology ι star = Ultrafilter.topologicalSpace.induced (pointUltrafilter ι star) := by
  have hgen := @TopologicalSpace.IsTopologicalBasis.eq_generateFrom XStar (sTopology ι star) _
    (isTopologicalBasis_starSet (ι := ι) (star := star))
  rw [hgen, ultrafilterBasis_is_basis.eq_generateFrom, induced_generateFrom_eq]
  congr 1; ext W; refine ⟨?_, ?_⟩
  · rintro ⟨A, rfl⟩
    exact ⟨{U : Ultrafilter X | A ∈ U}, ⟨A, rfl⟩,
      Set.ext fun ξ ↦ (mem_pointUltrafilter_iff ξ A).symm⟩
  · rintro ⟨_, ⟨A, rfl⟩, rfl⟩; exact ⟨A, Set.ext fun ξ ↦ mem_pointUltrafilter_iff ξ A⟩

private lemma isInducing_pointUltrafilter [IsWeakFunctionalExtension ι star] :
    Topology.IsInducing (fun ξ : WithTopology XStar (sTopology ι star) ↦
      pointUltrafilter ι star ξ.ofTopology) := by
  let _ : TopologicalSpace XStar := sTopology ι star
  have hind : Topology.IsInducing (pointUltrafilter ι star) :=
    ⟨sTopology_eq_induced_pointUltrafilter (ι := ι) (star := star)⟩
  exact hind.comp (withTopologyHomeomorph (sTopology ι star)).isInducing

/-- In any Hausdorff weak functional extension, `pointUltrafilter ι star` is injective. -/
theorem injective_pointUltrafilter_of_t2Space [IsWeakFunctionalExtension ι star]
    (hT2 : @T2Space XStar (sTopology ι star)) :
    Function.Injective (pointUltrafilter ι star) := by
  let _ : TopologicalSpace XStar := sTopology ι star
  intro ξ η hEq; by_contra hne
  obtain ⟨U, V, hU, _, hξU, hηV, hdisj⟩ := t2_separation hne
  obtain ⟨_, ⟨A, rfl⟩, hξA, hAU⟩ :=
    (isTopologicalBasis_starSet (ι := ι) (star := star)).isOpen_iff.mp hU ξ hξU
  have hηA : η ∈ starSet ι star A := by
    rw [← mem_pointUltrafilter_iff, ← hEq, mem_pointUltrafilter_iff]; exact hξA
  exact Set.disjoint_left.mp hdisj (hAU hηA) hηV

/-- In any Hausdorff weak functional extension, `pointUltrafilter` is a topological embedding into
`Ultrafilter X`. -/
theorem isEmbedding_pointUltrafilter_of_t2Space [IsWeakFunctionalExtension ι star]
    (hT2 : @T2Space XStar (sTopology ι star)) :
    Topology.IsEmbedding (fun ξ : WithTopology XStar (sTopology ι star) ↦
      pointUltrafilter ι star ξ.ofTopology) :=
  ⟨isInducing_pointUltrafilter,
    (injective_pointUltrafilter_of_t2Space hT2).comp (WithTopology.ofTopology_injective _)⟩

/-- Hausdorff uniqueness of `star`: two weak functional extensions of `ι` sharing the same
Hausdorff $S$-topology coincide. -/
theorem star_unique_of_t2Space_sTopology {star₁ star₂ : (X → X) → (XStar → XStar)}
    [IsWeakFunctionalExtension ι star₁] [IsWeakFunctionalExtension ι star₂]
    (htop : sTopology ι star₁ = sTopology ι star₂)
    (hT2 : @T2Space XStar (sTopology ι star₁)) : star₁ = star₂ := by
  have hpt : pointUltrafilter ι star₁ = pointUltrafilter ι star₂ := by
    funext ξ; ext A
    rw [mem_pointUltrafilter_iff, mem_pointUltrafilter_iff,
      ← closure_iota_image_eq_starSet (ι := ι) (star := star₁),
      ← closure_iota_image_eq_starSet (ι := ι) (star := star₂), htop]
  have hinj := injective_pointUltrafilter_of_t2Space hT2
  funext f ξ; apply hinj
  calc
    pointUltrafilter ι star₁ (star₁ f ξ)
        = stoneCechStar f (pointUltrafilter ι star₁ ξ) := (stoneCechStar_pointUltrafilter f ξ).symm
    _ = stoneCechStar f (pointUltrafilter ι star₂ ξ) := by rw [hpt]
    _ = pointUltrafilter ι star₂ (star₂ f ξ) := stoneCechStar_pointUltrafilter f ξ
    _ = pointUltrafilter ι star₁ (star₂ f ξ) := by rw [hpt]

private lemma surjective_pointUltrafilter_of_compactSpace [IsWeakFunctionalExtension ι star]
    [CompactSpace (WithTopology XStar (sTopology ι star))] :
    Function.Surjective (pointUltrafilter ι star) := by
  let υ : WithTopology XStar (sTopology ι star) → Ultrafilter X :=
    fun ξ ↦ pointUltrafilter ι star ξ.ofTopology
  have hclosed : IsClosed (Set.range υ) :=
    (isCompact_range (isInducing_pointUltrafilter (ι := ι) (star := star)).continuous).isClosed
  have hpure : Set.range (pure : X → Ultrafilter X) ⊆ Set.range υ := fun _ ⟨x, hx⟩ ↦
    ⟨WithTopology.toTopology (sTopology ι star) (ι x), (pointUltrafilter_iota x).trans hx⟩
  have huniv : Set.range υ = Set.univ :=
    Set.univ_subset_iff.mp (denseRange_pure.closure_range ▸ hclosed.closure_subset_iff.mpr hpure)
  intro U; obtain ⟨ξ, hξ⟩ := Set.mem_range.mp (huniv.symm ▸ Set.mem_univ U)
  exact ⟨ξ.ofTopology, hξ⟩

/-- Preimage equivalence: `ξ ∈ starSet ι star (f ⁻¹' B) ↔ star f ξ ∈ starSet ι star B`. -/
theorem mem_starSet_preimage_iff [IsWeakFunctionalExtension ι star] (f : X → X) (B : Set X)
    (ξ : XStar) : ξ ∈ starSet ι star (f ⁻¹' B) ↔ star f ξ ∈ starSet ι star B := by
  rw [← starSet_preimage, Set.mem_preimage]
/-- Ultrafilter preimage equivalence: `B ∈ pointUltrafilter ι star (star f ξ)` iff
`f ⁻¹' B ∈ pointUltrafilter ι star ξ`. -/
theorem mem_pointUltrafilter_star_iff [IsWeakFunctionalExtension ι star] (f : X → X) (B : Set X)
    (ξ : XStar) : B ∈ pointUltrafilter ι star (star f ξ) ↔ f ⁻¹' B ∈ pointUltrafilter ι star ξ := by
  rw [pointUltrafilter_star, Ultrafilter.mem_map]
/-- Forward image implication: `ξ ∈ starSet ι star A → star f ξ ∈ starSet ι star (f '' A)`. -/
theorem star_mem_starSet_image_of_mem [IsWeakFunctionalExtension ι star] (f : X → X) {A : Set X}
    {ξ : XStar} (hξ : ξ ∈ starSet ι star A) : star f ξ ∈ starSet ι star (f '' A) :=
  (mem_starSet_preimage_iff f (f '' A) ξ).mp (starSet_mono (Set.subset_preimage_image f A) hξ)
/-- For injective `f`, `ξ ∈ starSet ι star A ↔ star f ξ ∈ starSet ι star (f '' A)`. -/
theorem mem_starSet_iff_star_mem_starSet_image_of_injective [IsWeakFunctionalExtension ι star]
    {f : X → X} (hf : Function.Injective f) (A : Set X) (ξ : XStar) :
    ξ ∈ starSet ι star A ↔ star f ξ ∈ starSet ι star (f '' A) := by
  rw [← mem_starSet_preimage_iff, hf.preimage_image]
end IndPosGeneral

section IndPosHomeomorph
variable {X XStar : Type*} [Nontrivial X] (ι : X → XStar) (star : (X → X) → (XStar → XStar))
  [IsWeakFunctionalExtension ι star] [T2Space (WithTopology XStar (sTopology ι star))]
  [CompactSpace (WithTopology XStar (sTopology ι star))]

/-- Canonical homeomorphism `WithTopology XStar (sTopology ι star) ≃ₜ Ultrafilter X` given by
`pointUltrafilter` for any compact Hausdorff weak functional extension. -/
noncomputable def pointUltrafilterHomeomorph :
    WithTopology XStar (sTopology ι star) ≃ₜ Ultrafilter X :=
  let hT2 : @T2Space XStar (sTopology ι star) :=
    (t2Space_withTopology_sTopology_iff ι star).mp inferInstance
  have hbij : Function.Bijective (fun ξ : WithTopology XStar (sTopology ι star) ↦
      pointUltrafilter ι star ξ.ofTopology) :=
    ⟨(injective_pointUltrafilter_of_t2Space hT2).comp (WithTopology.ofTopology_injective _),
      (surjective_pointUltrafilter_of_compactSpace (ι := ι) (star := star)).comp
        (WithTopology.ofTopology_surjective _)⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
    (isInducing_pointUltrafilter (ι := ι) (star := star)).continuous

@[simp] theorem pointUltrafilterHomeomorph_apply (ξ : WithTopology XStar (sTopology ι star)) :
    pointUltrafilterHomeomorph ι star ξ = pointUltrafilter ι star ξ.ofTopology := by rfl
/-- `pointUltrafilterHomeomorph` sends every standard point `ι x` to `pure x`. -/
theorem pointUltrafilterHomeomorph_iota (x : X) :
    pointUltrafilterHomeomorph ι star (WithTopology.toTopology (sTopology ι star) (ι x)) =
      pure x := by rw [pointUltrafilterHomeomorph_apply]; exact pointUltrafilter_iota x
@[simp] theorem pointUltrafilterHomeomorph_symm_pure (x : X) :
    (pointUltrafilterHomeomorph ι star).symm (pure x) =
      WithTopology.toTopology (sTopology ι star) (ι x) :=
  (pointUltrafilterHomeomorph ι star).symm_apply_eq.mpr
    (pointUltrafilterHomeomorph_iota ι star x).symm
/-- `pointUltrafilterHomeomorph` maps `starSet ι star A` onto `{U : Ultrafilter X | A ∈ U}`. -/
theorem pointUltrafilterHomeomorph_image_starSet (A : Set X) :
    pointUltrafilterHomeomorph ι star '' (WithTopology.ofTopology ⁻¹' starSet ι star A) =
      {U : Ultrafilter X | A ∈ U} := by
  ext U; refine ⟨fun ⟨ξ, hξ, hU⟩ ↦ hU ▸ (mem_pointUltrafilter_iff ξ.ofTopology A).mpr hξ, fun hAU ↦
    ⟨(pointUltrafilterHomeomorph ι star).symm U, ?_,
      (pointUltrafilterHomeomorph ι star).apply_symm_apply U⟩⟩
  change ((pointUltrafilterHomeomorph ι star).symm U).ofTopology ∈ starSet ι star A
  rw [← mem_pointUltrafilter_iff, ← pointUltrafilterHomeomorph_apply,
    (pointUltrafilterHomeomorph ι star).apply_symm_apply]; exact hAU
/-- In any compact Hausdorff weak functional extension, `pointUltrafilter` yields an isomorphism of
functional extensions onto `(Ultrafilter X, pure, stoneCechStar)`. -/
theorem isFunctionalExtensionIso_pointUltrafilter :
    IsFunctionalExtensionIso ι star (pure : X → Ultrafilter X) stoneCechStar
      ((WithTopology.equiv XStar (sTopology ι star)).symm.trans
        (pointUltrafilterHomeomorph ι star).toEquiv) := by
  rw [isFunctionalExtensionIso_iff]
  exact ⟨fun x ↦ pointUltrafilter_iota x, fun f ξ ↦ pointUltrafilter_star f ξ⟩
end IndPosHomeomorph

section IndPosStoneCech
variable {X XStar : Type*} [TopologicalSpace X] [DiscreteTopology X] [Nontrivial X]
  (ι : X → XStar) (star : (X → X) → (XStar → XStar)) [IsWeakFunctionalExtension ι star]
  [T2Space (WithTopology XStar (sTopology ι star))]
  [CompactSpace (WithTopology XStar (sTopology ι star))]

/-- Canonical homeomorphism `WithTopology XStar (sTopology ι star) ≃ₜ StoneCech X` for a compact
Hausdorff weak functional extension over a discrete nontrivial space `X`. -/
noncomputable def stoneCechHomeomorph : WithTopology XStar (sTopology ι star) ≃ₜ StoneCech X :=
  (pointUltrafilterHomeomorph ι star).trans
    TopologicalSpace.compactificationEquivStoneCechOfDiscrete.toHomeomorph

/-- Compactification equivalence between `(WithTopology XStar (sTopology ι star), toTopology ∘ ι)`
and `(StoneCech X, stoneCechUnit)` for a discrete nontrivial space `X`. -/
noncomputable def compactificationEquivStoneCech :
    TopologicalSpace.CompactificationEquiv
      (WithTopology.toTopology (sTopology ι star) ∘ ι) (stoneCechUnit : X → StoneCech X) where
  toHomeomorph := stoneCechHomeomorph ι star
  comp_eq := funext fun x ↦ by simp [stoneCechHomeomorph, Function.comp_apply]

/-- `stoneCechHomeomorph` intertwines `ι` with `stoneCechUnit`. -/
@[simp] theorem stoneCechHomeomorph_iota (x : X) :
    stoneCechHomeomorph ι star (WithTopology.toTopology (sTopology ι star) (ι x)) =
      stoneCechUnit x := (compactificationEquivStoneCech ι star).apply_iota x

/-- `stoneCechHomeomorph` intertwines `star f` with `stoneCechExtend (stoneCechUnit ∘ f)`. -/
theorem stoneCechHomeomorph_star (f : X → X) (ξ : XStar) :
    stoneCechHomeomorph ι star (WithTopology.toTopology (sTopology ι star) (star f ξ)) =
      stoneCechExtend (continuous_stoneCechUnit.comp (continuous_of_discreteTopology (f := f)))
        (stoneCechHomeomorph ι star (WithTopology.toTopology (sTopology ι star) ξ)) := by
  let starW : WithTopology XStar (sTopology ι star) → WithTopology XStar (sTopology ι star) :=
    WithTopology.toTopology (sTopology ι star) ∘ star f ∘ WithTopology.ofTopology
  have hcont_starW : Continuous starW := by
    let _ : TopologicalSpace XStar := sTopology ι star
    exact (WithTopology.continuous_toTopology (sTopology ι star)).comp
      ((continuous_star (ι := ι) (star := star) f).comp
        (WithTopology.continuous_ofTopology (sTopology ι star)))
  have hdense : DenseRange (WithTopology.toTopology (sTopology ι star) ∘ ι) := by
    let _ : TopologicalSpace XStar := sTopology ι star
    exact (WithTopology.toTopology_surjective (sTopology ι star)).denseRange.comp
      (denseRange_iota (ι := ι) (star := star))
      (WithTopology.continuous_toTopology (sTopology ι star))
  have hEq : stoneCechHomeomorph ι star ∘ starW =
      stoneCechExtend (continuous_stoneCechUnit.comp (continuous_of_discreteTopology (f := f))) ∘
        stoneCechHomeomorph ι star :=
    Continuous.ext_on hdense ((stoneCechHomeomorph ι star).continuous.comp hcont_starW)
      ((continuous_stoneCechExtend _).comp (stoneCechHomeomorph ι star).continuous)
      fun _ ⟨x, hx⟩ ↦ hx ▸ by
        simp [starW, Function.comp_apply,
          IsWeakFunctionalExtension.star_iota (ι := ι) (star := star)]
  exact congrFun hEq (WithTopology.toTopology (sTopology ι star) ξ)

end IndPosStoneCech

/-- Counterexample on `(Ultrafilter ℕ, pure, stoneCechStar)`: for `f = fun _ ↦ 0`, `A = {1}`, and
`ξ = pure 0`, `stoneCechStar f ξ ∈ starSet pure stoneCechStar (f '' A)` holds while
`ξ ∉ starSet pure stoneCechStar A`, refuting the converse of `star_mem_starSet_image_of_mem`. -/
theorem counterexample_indpos_image_iff_nat :
    IsWeakFunctionalExtension (pure : ℕ → Ultrafilter ℕ) stoneCechStar ∧
      T2Space (WithTopology (Ultrafilter ℕ)
        (sTopology (pure : ℕ → Ultrafilter ℕ) stoneCechStar)) ∧
      CompactSpace (WithTopology (Ultrafilter ℕ)
        (sTopology (pure : ℕ → Ultrafilter ℕ) stoneCechStar)) ∧
      stoneCechStar (fun _ : ℕ ↦ 0) (pure 0) ∈
        starSet (pure : ℕ → Ultrafilter ℕ) stoneCechStar ((fun _ : ℕ ↦ 0) '' {1}) ∧
      (pure 0 : Ultrafilter ℕ) ∉ starSet (pure : ℕ → Ultrafilter ℕ) stoneCechStar ({1} : Set ℕ) ∧
      ¬ ((pure 0 : Ultrafilter ℕ) ∈
          starSet (pure : ℕ → Ultrafilter ℕ) stoneCechStar ({1} : Set ℕ) ↔
        stoneCechStar (fun _ : ℕ ↦ 0) (pure 0) ∈
          starSet (pure : ℕ → Ultrafilter ℕ) stoneCechStar ((fun _ : ℕ ↦ 0) '' {1})) := by
  have hmem : stoneCechStar (fun _ : ℕ ↦ 0) (pure 0) ∈
      starSet (pure : ℕ → Ultrafilter ℕ) stoneCechStar ((fun _ : ℕ ↦ 0) '' {1}) := by
    rw [starSet_ultrafilter]; simp
  have hnot : (pure 0 : Ultrafilter ℕ) ∉
      starSet (pure : ℕ → Ultrafilter ℕ) stoneCechStar ({1} : Set ℕ) := by
    rw [starSet_ultrafilter]; simp
  refine ⟨isWeakFunctionalExtension_ultrafilter, ?_, ?_, hmem, hnot, fun h ↦ hnot (h.mpr hmem)⟩
  · rw [t2Space_withTopology_sTopology_iff, sTopology_ultrafilter_eq]; infer_instance
  · rw [compactSpace_withTopology_sTopology_iff, sTopology_ultrafilter_eq]; infer_instance

/-! ### 3. Invariant subspaces and sharp characterizations -/
section InvariantSubspaces
variable {X XStar : Type*}

/-- Full equalizer preservation `$(\mathsf{equ})$` for a pair `(ι, star)`. -/
def PreservesEqualizers (ι : X → XStar) (star : (X → X) → (XStar → XStar)) : Prop :=
  ∀ (z₀ z₁ : X), z₀ ≠ z₁ → ∀ f g : X → X,
    star (charEq z₀ z₁ f g) = charEq (ι z₀) (ι z₁) (star f) (star g)
lemma preservesEqualizers_def (ι : X → XStar) (star : (X → X) → (XStar → XStar)) :
    PreservesEqualizers ι star = ∀ (z₀ z₁ : X), z₀ ≠ z₁ → ∀ f g : X → X,
      star (charEq z₀ z₁ f g) = charEq (ι z₀) (ι z₁) (star f) (star g) := by rfl
@[simp, grind =] lemma preservesEqualizers_iff {ι : X → XStar} {star : (X → X) → (XStar → XStar)} :
    PreservesEqualizers ι star ↔ ∀ (z₀ z₁ : X), z₀ ≠ z₁ → ∀ f g : X → X,
      star (charEq z₀ z₁ f g) = charEq (ι z₀) (ι z₁) (star f) (star g) := by rfl
/-- Puritz directedness `$(\mathsf{dir})$` for an extension operator `star`. -/
def IsPuritzDirected (star : (X → X) → (XStar → XStar)) : Prop :=
  ∀ ξ η : XStar, ∃ p₁ p₂ : X → X, ∃ ζ : XStar, star p₁ ζ = ξ ∧ star p₂ ζ = η
lemma isPuritzDirected_def (star : (X → X) → (XStar → XStar)) :
    IsPuritzDirected star =
      ∀ ξ η : XStar, ∃ p₁ p₂ : X → X, ∃ ζ : XStar, star p₁ ζ = ξ ∧ star p₂ ζ = η := by rfl
@[simp, grind =] lemma isPuritzDirected_iff {star : (X → X) → (XStar → XStar)} :
    IsPuritzDirected star ↔
      ∀ ξ η : XStar, ∃ p₁ p₂ : X → X, ∃ ζ : XStar, star p₁ ζ = ξ ∧ star p₂ ζ = η := by rfl
/-- Binary unions of invariant subspaces are invariant subspaces. -/
theorem IsInvariantSubspace.union {star : (X → X) → (XStar → XStar)} {Y₁ Y₂ : Set XStar}
    (h₁ : IsInvariantSubspace star Y₁) (h₂ : IsInvariantSubspace star Y₂) :
    IsInvariantSubspace star (Y₁ ∪ Y₂) :=
  (isInvariantSubspace_iff _ _).mpr fun f ξ hξ ↦
    hξ.elim (fun h ↦ Or.inl ((isInvariantSubspace_iff _ _).mp h₁ f ξ h))
      (fun h ↦ Or.inr ((isInvariantSubspace_iff _ _).mp h₂ f ξ h))
/-- Restricted extension operator `(X → X) → (Y → Y)` on an invariant subspace `Y`. -/
def subspaceStar {star : (X → X) → (XStar → XStar)} {Y : Set XStar}
    (hY : IsInvariantSubspace star Y) (f : X → X) (ξ : Y) : Y :=
  ⟨star f ξ.1, (isInvariantSubspace_iff star Y).mp hY f ξ.1 ξ.2⟩
lemma subspaceStar_def {star : (X → X) → (XStar → XStar)} {Y : Set XStar}
    (hY : IsInvariantSubspace star Y) (f : X → X) (ξ : Y) :
    subspaceStar hY f ξ = ⟨star f ξ.1, (isInvariantSubspace_iff star Y).mp hY f ξ.1 ξ.2⟩ := by rfl
@[simp, grind =] lemma coe_subspaceStar {star : (X → X) → (XStar → XStar)} {Y : Set XStar}
    (hY : IsInvariantSubspace star Y) (f : X → X) (ξ : Y) :
    (subspaceStar hY f ξ : XStar) = star f ξ.1 := by rfl

variable [Nontrivial X]
/-- Restricted inclusion `X → Y` into a nonempty invariant subspace `Y` of a weak extension. -/
def subspaceIota (ι : X → XStar) {star : (X → X) → (XStar → XStar)}
    [IsWeakFunctionalExtension ι star] {Y : Set XStar}
    (hY : IsInvariantSubspace star Y) (hne : Y.Nonempty) (x : X) : Y :=
  ⟨ι x, hY.image_iota_subset_of_nonempty hne ⟨x, rfl⟩⟩
lemma subspaceIota_def (ι : X → XStar) {star : (X → X) → (XStar → XStar)}
    [IsWeakFunctionalExtension ι star] {Y : Set XStar}
    (hY : IsInvariantSubspace star Y) (hne : Y.Nonempty) (x : X) :
    subspaceIota ι hY hne x = ⟨ι x, hY.image_iota_subset_of_nonempty hne ⟨x, rfl⟩⟩ := by rfl
@[simp, grind =] lemma coe_subspaceIota (ι : X → XStar) {star : (X → X) → (XStar → XStar)}
    [IsWeakFunctionalExtension ι star] {Y : Set XStar}
    (hY : IsInvariantSubspace star Y) (hne : Y.Nonempty) (x : X) :
    (subspaceIota ι hY hne x : XStar) = ι x := by rfl

variable {ι : X → XStar} {star : (X → X) → (XStar → XStar)} {Y : Set XStar}
/-- The image `pointUltrafilter ι star '' Y` of an invariant subspace `Y` is an invariant subspace
of `(Ultrafilter X, stoneCechStar)`. -/
theorem isInvariantSubspace_image_pointUltrafilter [IsWeakFunctionalExtension ι star]
    (hY : IsInvariantSubspace star Y) :
    IsInvariantSubspace stoneCechStar (pointUltrafilter ι star '' Y) := by
  rw [isInvariantSubspace_iff] at hY ⊢
  rintro f _ ⟨ξ, hξ, rfl⟩; exact ⟨star f ξ, hY f ξ hξ, pointUltrafilter_star f ξ⟩
@[simp] theorem subspaceStar_subspaceIota [IsWeakFunctionalExtension ι star]
    (hY : IsInvariantSubspace star Y) (hne : Y.Nonempty) (f : X → X) (x : X) :
    subspaceStar hY f (subspaceIota ι hY hne x) = subspaceIota ι hY hne (f x) :=
  Subtype.ext (IsWeakFunctionalExtension.star_iota (ι := ι) (star := star) f x)

private lemma subspaceStar_charEq_of_eq [IsWeakFunctionalExtension ι star]
    (hY : IsInvariantSubspace star Y) (hne : Y.Nonempty) {z₀ z₁ : X} {f g : X → X}
    (heq_parent : star (charEq z₀ z₁ f g) = charEq (ι z₀) (ι z₁) (star f) (star g)) :
    subspaceStar hY (charEq z₀ z₁ f g) =
      charEq (subspaceIota ι hY hne z₀) (subspaceIota ι hY hne z₁)
        (subspaceStar hY f) (subspaceStar hY g) := by
  funext ξ; apply Subtype.ext; rw [coe_subspaceStar, congrFun heq_parent ξ.1]
  by_cases heq : star f ξ.1 = star g ξ.1
  · rw [charEq_of_eq heq, charEq_of_eq (Subtype.ext heq), coe_subspaceIota]
  · rw [charEq_of_ne heq, charEq_of_ne (fun h ↦ heq (congrArg Subtype.val h)), coe_subspaceIota]

private lemma preservesEqualizers_subspace_iff_forall_isHausdorff [IsWeakFunctionalExtension ι star]
    (hY : IsInvariantSubspace star Y) (hne : Y.Nonempty)
    (hinj : Set.InjOn (pointUltrafilter ι star) Y) :
    PreservesEqualizers (subspaceIota ι hY hne) (subspaceStar hY) ↔
      ∀ ξ ∈ Y, (pointUltrafilter ι star ξ).IsHausdorff := by
  have hval_or : ∀ (z₀ z₁ : X) (f g : X → X) (ξ : XStar),
      star (charEq z₀ z₁ f g) ξ = ι z₀ ∨ star (charEq z₀ z₁ f g) ξ = ι z₁ := fun z₀ z₁ f g ξ ↦ by
    have hfin : (Set.range (charEq z₀ z₁ f g)).Finite :=
      ((Set.finite_singleton z₀).union (Set.finite_singleton z₁)).subset <| by
        rintro _ ⟨x, rfl⟩
        by_cases h : f x = g x
        · rw [charEq_of_eq h]; exact Or.inr rfl
        · rw [charEq_of_ne h]; exact Or.inl rfl
    obtain ⟨_, ⟨x, rfl⟩, hy⟩ := star_mem_image_of_finite (ι := ι) (star := star) hfin ξ
    by_cases h : f x = g x
    · rw [charEq_of_eq h] at hy; exact Or.inr hy.symm
    · rw [charEq_of_ne h] at hy; exact Or.inl hy.symm
  refine ⟨fun hequ ξ hξ ↦ ?_, fun hH ↦ preservesEqualizers_iff.mpr fun z₀ z₁ hz f g ↦ ?_⟩
  · obtain ⟨z₀, z₁, hz⟩ := exists_pair_ne X
    rw [Ultrafilter.isHausdorff_iff_forall_imp]; intro f g hmap
    have hstar_eq : star f ξ = star g ξ := hinj ((isInvariantSubspace_iff star Y).mp hY f ξ hξ)
      ((isInvariantSubspace_iff star Y).mp hY g ξ hξ) (by
        rw [pointUltrafilter_star, pointUltrafilter_star]; exact hmap)
    have happly := congrArg Subtype.val
      (congrFun (preservesEqualizers_iff.mp hequ z₀ z₁ hz f g) ⟨ξ, hξ⟩)
    rw [coe_subspaceStar, charEq_of_eq (Subtype.ext hstar_eq), coe_subspaceIota] at happly
    rw [mem_pointUltrafilter_iff, mem_starSet_iff hz]; exact happly
  · funext ξ; apply Subtype.ext; rw [coe_subspaceStar]
    have hmem_iff : {x : X | f x = g x} ∈ pointUltrafilter ι star ξ.1 ↔
        star (charEq z₀ z₁ f g) ξ.1 = ι z₁ := by
      rw [mem_pointUltrafilter_iff, mem_starSet_iff hz]; rfl
    have hmap_iff : (pointUltrafilter ι star ξ.1).map f =
        (pointUltrafilter ι star ξ.1).map g ↔ star f ξ.1 = star g ξ.1 := by
      rw [← pointUltrafilter_star, ← pointUltrafilter_star]
      exact ⟨fun h ↦ hinj ((isInvariantSubspace_iff star Y).mp hY f ξ.1 ξ.2)
        ((isInvariantSubspace_iff star Y).mp hY g ξ.1 ξ.2) h, congrArg _⟩
    have hfg_iff : star f ξ.1 = star g ξ.1 ↔ star (charEq z₀ z₁ f g) ξ.1 = ι z₁ :=
      hmap_iff.symm.trans ((Ultrafilter.isHausdorff_iff.mp (hH ξ.1 ξ.2) f g).trans hmem_iff)
    by_cases heq : star f ξ.1 = star g ξ.1
    · rw [charEq_of_eq (Subtype.ext heq), coe_subspaceIota]; exact hfg_iff.mp heq
    · rw [charEq_of_ne (fun h ↦ heq (congrArg Subtype.val h)), coe_subspaceIota]
      exact (hval_or z₀ z₁ f g ξ.1).resolve_right fun h1 ↦ heq (hfg_iff.mpr h1)

/-- Sharp characterization of when a nonempty invariant subspace `Y` of a weak functional extension
is itself a weak functional extension: `Y` must be internally Puritz-directed. -/
theorem isWeakFunctionalExtension_subspace_iff [IsWeakFunctionalExtension ι star]
    (hY : IsInvariantSubspace star Y) (hne : Y.Nonempty) :
    IsWeakFunctionalExtension (subspaceIota ι hY hne) (subspaceStar hY) ↔
      ∀ ξ ∈ Y, ∀ η ∈ Y, ∃ p₁ p₂ : X → X, ∃ ζ ∈ Y, star p₁ ζ = ξ ∧ star p₂ ζ = η :=
  ⟨fun h ξ hξ η hη ↦
    let ⟨p₁, p₂, ζ, hp₁, hp₂⟩ := h.puritz_directed ⟨ξ, hξ⟩ ⟨η, hη⟩
    ⟨p₁, p₂, ζ.1, ζ.2, congrArg Subtype.val hp₁, congrArg Subtype.val hp₂⟩,
  fun hdir ↦
    { inj_iota := fun _ _ h ↦
        IsWeakFunctionalExtension.inj_iota (star := star) (congrArg Subtype.val h)
      star_iota := subspaceStar_subspaceIota hY hne
      star_comp := fun f g ↦ funext fun ξ ↦ Subtype.ext
        (congrFun (IsWeakFunctionalExtension.star_comp (ι := ι) (star := star) f g) ξ.1)
      star_wequ := fun z₀ z₁ hz f g hfg ↦ subspaceStar_charEq_of_eq hY hne
        (IsWeakFunctionalExtension.star_wequ (ι := ι) (star := star) z₀ z₁ hz f g hfg)
      puritz_directed := fun ξ η ↦
        let ⟨p₁, p₂, ζ, hζY, hp₁, hp₂⟩ := hdir ξ.1 ξ.2 η.1 η.2
        ⟨p₁, p₂, ⟨ζ, hζY⟩, Subtype.ext hp₁, Subtype.ext hp₂⟩ }⟩
private lemma exists_notMem_range_subspaceIota_iff (ι : X → XStar)
    [IsWeakFunctionalExtension ι star] (hY : IsInvariantSubspace star Y) (hne : Y.Nonempty) :
    (∃ ξ : Y, ξ ∉ Set.range (subspaceIota ι hY hne)) ↔ ∃ ξ ∈ Y, ξ ∉ Set.range ι :=
  ⟨fun ⟨ξ, hξ⟩ ↦ ⟨ξ.1, ξ.2, fun ⟨x, hx⟩ ↦ hξ ⟨x, Subtype.ext hx⟩⟩,
    fun ⟨ξ, hξY, hξ⟩ ↦ ⟨⟨ξ, hξY⟩, fun ⟨x, hx⟩ ↦ hξ ⟨x, congrArg Subtype.val hx⟩⟩⟩

/-- Sharp characterization of when a nonempty invariant subspace `Y` of a full functional extension
is itself a full functional extension: `Y` must contain a nonstandard point and be internally
Puritz-directed. -/
theorem isFunctionalExtension_subspace_iff [IsFunctionalExtension ι star]
    (hY : IsInvariantSubspace star Y) (hne : Y.Nonempty) :
    IsFunctionalExtension (subspaceIota ι hY hne) (subspaceStar hY) ↔
      (∃ ξ ∈ Y, ξ ∉ Set.range ι) ∧
        ∀ ξ ∈ Y, ∀ η ∈ Y, ∃ p₁ p₂ : X → X, ∃ ζ ∈ Y, star p₁ ζ = ξ ∧ star p₂ ζ = η :=
  ⟨fun h ↦ ⟨(exists_notMem_range_subspaceIota_iff ι hY hne).mp h.proper,
      (isWeakFunctionalExtension_subspace_iff hY hne).mp h.toIsWeakFunctionalExtension⟩,
    fun ⟨hprop, hdir⟩ ↦
      { toIsWeakFunctionalExtension := (isWeakFunctionalExtension_subspace_iff hY hne).mpr hdir
        proper := (exists_notMem_range_subspaceIota_iff ι hY hne).mpr hprop
        star_equ := fun z₀ z₁ hz f g ↦ subspaceStar_charEq_of_eq hY hne
          (IsFunctionalExtension.star_equ (ι := ι) (star := star) z₀ z₁ hz f g) }⟩

/-- The standard copy `Set.range ι` is always an invariant subspace. -/
theorem isInvariantSubspace_range_iota [IsWeakFunctionalExtension ι star] :
    IsInvariantSubspace star (Set.range ι) :=
  (isInvariantSubspace_iff _ _).mpr fun f _ ⟨x, hx⟩ ↦
    ⟨f x, hx ▸ (IsWeakFunctionalExtension.star_iota (ι := ι) (star := star) f x).symm⟩

/-- On `Y = Set.range ι`, `(subspaceIota, subspaceStar)` is a weak functional extension yet fails
`IsFunctionalExtension` because properness fails. -/
theorem not_isFunctionalExtension_range_iota [IsWeakFunctionalExtension ι star] :
    let hY := isInvariantSubspace_range_iota (ι := ι) (star := star)
    let hne : (Set.range ι).Nonempty := Set.range_nonempty ι
    IsWeakFunctionalExtension (subspaceIota ι hY hne) (subspaceStar hY) ∧
      ¬ IsFunctionalExtension (subspaceIota ι hY hne) (subspaceStar hY) := by
  dsimp only; let hY := isInvariantSubspace_range_iota (ι := ι) (star := star)
  let hne : (Set.range ι).Nonempty := Set.range_nonempty ι
  refine ⟨(isWeakFunctionalExtension_subspace_iff hY hne).mpr ?_, fun hfe ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨fun _ ↦ x, fun _ ↦ y, ι x, ⟨x, rfl⟩,
      IsWeakFunctionalExtension.star_iota (ι := ι) (star := star) _ x,
      IsWeakFunctionalExtension.star_iota (ι := ι) (star := star) _ x⟩
  · obtain ⟨ξ, hξ⟩ := (exists_notMem_range_subspaceIota_iff ι hY hne).mp hfe.proper
    exact hξ.2 hξ.1

end InvariantSubspaces

/-! ### 4. Generated invariant subspaces in `Ultrafilter X` -/
section GeneratedInvariantSubspaces

variable {X : Type*}

/-- The invariant subspace $Y_{\mathcal{U}} = \{\overline{f}(\mathcal{U}) \mid f : X \to X\}$ of
`Ultrafilter X` generated by `U : Ultrafilter X`. -/
def generatedInvariantSubspace (U : Ultrafilter X) : Set (Ultrafilter X) :=
  {W : Ultrafilter X | ∃ f : X → X, stoneCechStar f U = W}
lemma generatedInvariantSubspace_def (U : Ultrafilter X) :
    generatedInvariantSubspace U =
      {W : Ultrafilter X | ∃ f : X → X, stoneCechStar f U = W} := by rfl
@[simp, grind =] lemma mem_generatedInvariantSubspace_iff {U W : Ultrafilter X} :
    W ∈ generatedInvariantSubspace U ↔ ∃ f : X → X, stoneCechStar f U = W := by rfl

/-- Membership in `generatedInvariantSubspace U` is equivalent to `W.RudinKeislerLe U`. -/
theorem mem_generatedInvariantSubspace_iff_rudinKeislerLe {U W : Ultrafilter X} :
    W ∈ generatedInvariantSubspace U ↔ W.RudinKeislerLe U := by
  simp [Ultrafilter.rudinKeislerLe_iff]
/-- `generatedInvariantSubspace U` is closed under `stoneCechStar f` for all `f : X → X`. -/
theorem isInvariantSubspace_generatedInvariantSubspace (U : Ultrafilter X) :
    IsInvariantSubspace stoneCechStar (generatedInvariantSubspace U) := by
  rw [isInvariantSubspace_iff]; rintro f _ ⟨g, rfl⟩
  exact ⟨f ∘ g, by rw [stoneCechStar_comp, Function.comp_apply]⟩
/-- `generatedInvariantSubspace U` is nonempty (witnessed by `U` itself). -/
theorem nonempty_generatedInvariantSubspace (U : Ultrafilter X) :
    (generatedInvariantSubspace U).Nonempty := ⟨U, id, Ultrafilter.map_id U⟩
/-- `generatedInvariantSubspace U` is Puritz-directed for every `U : Ultrafilter X`. -/
theorem isPuritzDirected_generatedInvariantSubspace (U : Ultrafilter X) :
    IsPuritzDirected (subspaceStar (isInvariantSubspace_generatedInvariantSubspace U)) := by
  rw [isPuritzDirected_iff]; rintro ⟨_, p₁, rfl⟩ ⟨_, p₂, rfl⟩
  exact ⟨p₁, p₂, ⟨U, id, Ultrafilter.map_id U⟩, rfl, rfl⟩
/-- The binary union `generatedInvariantSubspace U ∪ generatedInvariantSubspace V` is invariant. -/
theorem isInvariantSubspace_union_generatedInvariantSubspace (U V : Ultrafilter X) :
    IsInvariantSubspace stoneCechStar
      (generatedInvariantSubspace U ∪ generatedInvariantSubspace V) :=
  (isInvariantSubspace_generatedInvariantSubspace U).union
    (isInvariantSubspace_generatedInvariantSubspace V)
/-- The binary union `generatedInvariantSubspace U ∪ generatedInvariantSubspace V` is nonempty. -/
theorem nonempty_union_generatedInvariantSubspace (U V : Ultrafilter X) :
    (generatedInvariantSubspace U ∪ generatedInvariantSubspace V).Nonempty :=
  ⟨U, Or.inl ⟨id, Ultrafilter.map_id U⟩⟩

/-- If neither `U` nor `V` belongs to the invariant subspace generated by the other, then Puritz
directedness `$(\mathsf{dir})$` fails on
`generatedInvariantSubspace U ∪ generatedInvariantSubspace V`. -/
theorem not_puritz_directed_union_generatedInvariantSubspace {U V : Ultrafilter X}
    (hVU : V ∉ generatedInvariantSubspace U) (hUV : U ∉ generatedInvariantSubspace V) :
    ¬ IsPuritzDirected
      (subspaceStar (isInvariantSubspace_union_generatedInvariantSubspace U V)) := by
  rw [isPuritzDirected_iff]; intro hdir
  obtain ⟨p₁, p₂, ⟨ζ, hζ⟩, hp₁, hp₂⟩ := hdir
    ⟨U, Or.inl ⟨id, Ultrafilter.map_id U⟩⟩ ⟨V, Or.inr ⟨id, Ultrafilter.map_id V⟩⟩
  have hp₁' : stoneCechStar p₁ ζ = U := congrArg Subtype.val hp₁
  have hp₂' : stoneCechStar p₂ ζ = V := congrArg Subtype.val hp₂
  rcases hζ with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · exact hVU ⟨p₂ ∘ g, by rw [stoneCechStar_comp, Function.comp_apply, hp₂']⟩
  · exact hUV ⟨p₁ ∘ g, by rw [stoneCechStar_comp, Function.comp_apply, hp₁']⟩

variable [Nontrivial X]

/-- For every `U : Ultrafilter X`, `generatedInvariantSubspace U` is a weak functional extension. -/
theorem isWeakFunctionalExtension_generatedInvariantSubspace (U : Ultrafilter X) :
    IsWeakFunctionalExtension
      (subspaceIota pure (isInvariantSubspace_generatedInvariantSubspace U)
        (nonempty_generatedInvariantSubspace U))
      (subspaceStar (isInvariantSubspace_generatedInvariantSubspace U)) :=
  (isWeakFunctionalExtension_subspace_iff _ _).mpr fun _ ⟨p₁, hp₁⟩ _ ⟨p₂, hp₂⟩ ↦
    ⟨p₁, p₂, U, ⟨id, Ultrafilter.map_id U⟩, hp₁, hp₂⟩
private lemma proper_generatedInvariantSubspace_iff_isFree (U : Ultrafilter X) :
    (∃ W ∈ generatedInvariantSubspace U, W ∉ Set.range (pure : X → Ultrafilter X)) ↔ U.IsFree := by
  refine ⟨fun ⟨W, hWU, hWpure⟩ ↦ ?_, fun hU ↦ ⟨U, ⟨id, Ultrafilter.map_id U⟩, ?_⟩⟩
  · have h := (isFree_pointUltrafilter_iff (ι := (pure : X → Ultrafilter X))
      (star := stoneCechStar) W).mpr hWpure
    rw [pointUltrafilter_ultrafilter] at h
    exact (Ultrafilter.isFree_iff U).mpr
      ((mem_generatedInvariantSubspace_iff_rudinKeislerLe.mp hWU).le_cofinite
        ((Ultrafilter.isFree_iff W).mp h))
  · have h := (isFree_pointUltrafilter_iff (ι := (pure : X → Ultrafilter X))
      (star := stoneCechStar) U).mp
    rw [pointUltrafilter_ultrafilter] at h; exact h hU

/-- `PreservesEqualizers` holds on `generatedInvariantSubspace U` iff `U` is Hausdorff. -/
theorem star_equ_generatedInvariantSubspace_iff_isHausdorff (U : Ultrafilter X) :
    PreservesEqualizers
      (subspaceIota pure (isInvariantSubspace_generatedInvariantSubspace U)
        (nonempty_generatedInvariantSubspace U))
      (subspaceStar (isInvariantSubspace_generatedInvariantSubspace U)) ↔ U.IsHausdorff := by
  rw [preservesEqualizers_subspace_iff_forall_isHausdorff _ _ fun _ _ _ _ h ↦ by simpa using h]
  exact ⟨fun h ↦ by simpa using h U ⟨id, Ultrafilter.map_id U⟩, fun hU W hWU ↦ by
    rw [pointUltrafilter_ultrafilter]
    exact hU.of_rudinKeislerLe (mem_generatedInvariantSubspace_iff_rudinKeislerLe.mp hWU)⟩

/-- `generatedInvariantSubspace U` is a full functional extension iff `U.IsFree ∧ U.IsHausdorff`. -/
theorem isFunctionalExtension_generatedInvariantSubspace_iff (U : Ultrafilter X) :
    IsFunctionalExtension
      (subspaceIota pure (isInvariantSubspace_generatedInvariantSubspace U)
        (nonempty_generatedInvariantSubspace U))
      (subspaceStar (isInvariantSubspace_generatedInvariantSubspace U)) ↔
        U.IsFree ∧ U.IsHausdorff :=
  ⟨fun hfe ↦ ⟨(proper_generatedInvariantSubspace_iff_isFree U).mp
      ((exists_notMem_range_subspaceIota_iff pure _ _).mp hfe.proper),
      (star_equ_generatedInvariantSubspace_iff_isHausdorff U).mp
        (preservesEqualizers_iff.mpr hfe.star_equ)⟩,
    fun ⟨hfree, hH⟩ ↦
      { toIsWeakFunctionalExtension := isWeakFunctionalExtension_generatedInvariantSubspace U
        proper := (exists_notMem_range_subspaceIota_iff pure _ _).mpr
          ((proper_generatedInvariantSubspace_iff_isFree U).mpr hfree)
        star_equ := preservesEqualizers_iff.mp
          ((star_equ_generatedInvariantSubspace_iff_isHausdorff U).mpr hH) }⟩

/-- If neither `U` nor `V` belongs to the invariant subspace generated by the other, then
`generatedInvariantSubspace U ∪ generatedInvariantSubspace V` is not a weak functional extension. -/
theorem not_isWeakFunctionalExtension_union_generatedInvariantSubspace {U V : Ultrafilter X}
    (hVU : V ∉ generatedInvariantSubspace U) (hUV : U ∉ generatedInvariantSubspace V) :
    ¬ IsWeakFunctionalExtension
      (subspaceIota pure (isInvariantSubspace_union_generatedInvariantSubspace U V)
        (nonempty_union_generatedInvariantSubspace U V))
      (subspaceStar (isInvariantSubspace_union_generatedInvariantSubspace U V)) :=
  fun h ↦ not_puritz_directed_union_generatedInvariantSubspace hVU hUV h.puritz_directed

/-- `PreservesEqualizers` holds on `generatedInvariantSubspace U ∪ generatedInvariantSubspace V`
iff `U.IsHausdorff ∧ V.IsHausdorff`. -/
theorem star_equ_union_generatedInvariantSubspace_iff (U V : Ultrafilter X) :
    PreservesEqualizers
      (subspaceIota pure (isInvariantSubspace_union_generatedInvariantSubspace U V)
        (nonempty_union_generatedInvariantSubspace U V))
      (subspaceStar (isInvariantSubspace_union_generatedInvariantSubspace U V)) ↔
        U.IsHausdorff ∧ V.IsHausdorff := by
  rw [preservesEqualizers_subspace_iff_forall_isHausdorff _ _ fun _ _ _ _ h ↦ by simpa using h]
  refine ⟨fun h ↦ ⟨by simpa using h U (Or.inl ⟨id, Ultrafilter.map_id U⟩),
      by simpa using h V (Or.inr ⟨id, Ultrafilter.map_id V⟩)⟩, fun ⟨hU, hV⟩ W hW ↦ ?_⟩
  rw [pointUltrafilter_ultrafilter]
  exact hW.elim
    (fun h ↦ hU.of_rudinKeislerLe (mem_generatedInvariantSubspace_iff_rudinKeislerLe.mp h))
    (fun h ↦ hV.of_rudinKeislerLe (mem_generatedInvariantSubspace_iff_rudinKeislerLe.mp h))
end GeneratedInvariantSubspaces

/-! ### 5. Four-regime independence and invariant-subspace counterexamples -/
section IndependenceAndCounterexamples

/-- **Regime 1 (`$(\mathsf{dir})$` holds, `$(\mathsf{equ})$` fails)**: on every infinite `X` (under
standard Lean axioms), some proper nonempty invariant subspace `Y ⊆ Ultrafilter X` satisfies
`IsPuritzDirected` and `IsWeakFunctionalExtension` while failing `PreservesEqualizers`. -/
theorem exists_invariantSubspace_dir_and_not_equ {X : Type*} [Infinite X] :
    ∃ (Y : Set (Ultrafilter X)) (hY : IsInvariantSubspace stoneCechStar Y) (hne : Y.Nonempty),
      (∃ W ∈ Y, W ∉ Set.range (pure : X → Ultrafilter X)) ∧ IsPuritzDirected (subspaceStar hY) ∧
        IsWeakFunctionalExtension (subspaceIota pure hY hne) (subspaceStar hY) ∧
        ¬ PreservesEqualizers (subspaceIota pure hY hne) (subspaceStar hY) ∧
        ¬ IsFunctionalExtension (subspaceIota pure hY hne) (subspaceStar hY) := by
  obtain ⟨U, hU_free, hU_notH⟩ := Ultrafilter.exists_isFree_and_not_isHausdorff (α := X)
  exact ⟨generatedInvariantSubspace U, isInvariantSubspace_generatedInvariantSubspace U,
    nonempty_generatedInvariantSubspace U, (proper_generatedInvariantSubspace_iff_isFree U).mpr
    hU_free, isPuritzDirected_generatedInvariantSubspace U,
    isWeakFunctionalExtension_generatedInvariantSubspace U,
    fun heq ↦ hU_notH ((star_equ_generatedInvariantSubspace_iff_isHausdorff U).mp heq),
    fun hfe ↦ hU_notH ((isFunctionalExtension_generatedInvariantSubspace_iff U).mp hfe).2⟩

/-- **Regime 2 (`$(\mathsf{dir})$` fails, `$(\mathsf{equ})$` fails)**: on every infinite `X` (under
standard Lean axioms), some proper nonempty invariant subspace `Y ⊆ Ultrafilter X` fails both
`IsPuritzDirected` (hence `IsWeakFunctionalExtension`) and `PreservesEqualizers`. -/
theorem exists_invariantSubspace_not_dir_and_not_equ {X : Type*} [Infinite X] :
    ∃ (Y : Set (Ultrafilter X)) (hY : IsInvariantSubspace stoneCechStar Y) (hne : Y.Nonempty),
      (∃ W ∈ Y, W ∉ Set.range (pure : X → Ultrafilter X)) ∧ ¬ IsPuritzDirected (subspaceStar hY) ∧
        ¬ IsWeakFunctionalExtension (subspaceIota pure hY hne) (subspaceStar hY) ∧
        ¬ PreservesEqualizers (subspaceIota pure hY hne) (subspaceStar hY) := by
  obtain ⟨U, V, hU_free, _, hUV, hVU, hU_notH, _⟩ :=
    Ultrafilter.exists_not_rudinKeislerLe_and_not_isHausdorff (α := X)
  have hVU_mem : V ∉ generatedInvariantSubspace U :=
    fun h ↦ hVU (mem_generatedInvariantSubspace_iff_rudinKeislerLe.mp h)
  have hUV_mem : U ∉ generatedInvariantSubspace V :=
    fun h ↦ hUV (mem_generatedInvariantSubspace_iff_rudinKeislerLe.mp h)
  obtain ⟨W, hWU, hWpure⟩ := (proper_generatedInvariantSubspace_iff_isFree U).mpr hU_free
  exact ⟨generatedInvariantSubspace U ∪ generatedInvariantSubspace V,
    isInvariantSubspace_union_generatedInvariantSubspace U V,
    nonempty_union_generatedInvariantSubspace U V, ⟨W, Or.inl hWU, hWpure⟩,
    not_puritz_directed_union_generatedInvariantSubspace hVU_mem hUV_mem,
    not_isWeakFunctionalExtension_union_generatedInvariantSubspace hVU_mem hUV_mem,
    fun heq ↦ hU_notH ((star_equ_union_generatedInvariantSubspace_iff U V).mp heq).1⟩

/-- Concrete counterexample on `(Ultrafilter ℕ, pure, stoneCechStar)`: some proper nonempty
invariant subspace `Y ⊆ Ultrafilter ℕ` fails `IsWeakFunctionalExtension`. -/
theorem counterexample_invariant_subspace_not_weakFunctionalExtension_nat :
    IsWeakFunctionalExtension (pure : ℕ → Ultrafilter ℕ) stoneCechStar ∧
      ∃ (Y : Set (Ultrafilter ℕ)) (hY : IsInvariantSubspace stoneCechStar Y) (hne : Y.Nonempty),
        (∃ W ∈ Y, W ∉ Set.range (pure : ℕ → Ultrafilter ℕ)) ∧
          ¬ IsWeakFunctionalExtension (subspaceIota pure hY hne) (subspaceStar hY) :=
  let ⟨Y, hY, hne, hprop, _, hnw, _⟩ := exists_invariantSubspace_not_dir_and_not_equ (X := ℕ)
  ⟨isWeakFunctionalExtension_ultrafilter, Y, hY, hne, hprop, hnw⟩

/-- **Regime 3 (`$(\mathsf{dir})$` holds, `$(\mathsf{equ})$` holds, proper)**: for any free
Hausdorff `U : Ultrafilter X`, `generatedInvariantSubspace U` satisfies `IsPuritzDirected`,
`PreservesEqualizers`, and `IsFunctionalExtension`. -/
theorem invariantSubspace_dir_and_equ_of_isFree_isHausdorff {X : Type*} [Nontrivial X]
    {U : Ultrafilter X} (hfree : U.IsFree) (hH : U.IsHausdorff) :
    let hY := isInvariantSubspace_generatedInvariantSubspace U
    let hne := nonempty_generatedInvariantSubspace U
    (∃ W ∈ generatedInvariantSubspace U, W ∉ Set.range (pure : X → Ultrafilter X)) ∧
      IsPuritzDirected (subspaceStar hY) ∧ PreservesEqualizers (subspaceIota pure hY hne)
        (subspaceStar hY) ∧ IsFunctionalExtension (subspaceIota pure hY hne) (subspaceStar hY) :=
  ⟨(proper_generatedInvariantSubspace_iff_isFree U).mpr hfree,
    isPuritzDirected_generatedInvariantSubspace U,
    (star_equ_generatedInvariantSubspace_iff_isHausdorff U).mpr hH,
    (isFunctionalExtension_generatedInvariantSubspace_iff U).mpr ⟨hfree, hH⟩⟩

/-- **Regime 3 on `ℕ` under Martin's Axiom**: assuming `Cardinal.MartinsAxiomFull.{0}`, some proper
nonempty invariant subspace `Y ⊆ Ultrafilter ℕ` is a full functional extension. -/
theorem exists_invariantSubspace_dir_and_equ_nat_of_martinsAxiomFull
    (hMA : Cardinal.MartinsAxiomFull.{0}) :
    ∃ (Y : Set (Ultrafilter ℕ)) (hY : IsInvariantSubspace stoneCechStar Y) (hne : Y.Nonempty),
      (∃ W ∈ Y, W ∉ Set.range (pure : ℕ → Ultrafilter ℕ)) ∧ IsPuritzDirected (subspaceStar hY) ∧
        PreservesEqualizers (subspaceIota pure hY hne) (subspaceStar hY) ∧
        IsFunctionalExtension (subspaceIota pure hY hne) (subspaceStar hY) := by
  obtain ⟨U, hU, _⟩ :=
    Ultrafilter.exists_nat_pairwise_non_rudinKeislerEquiv_isFree_isHausdorff_of_martinsAxiomFull
      (α := ℕ) hMA
  exact ⟨generatedInvariantSubspace (U 0), isInvariantSubspace_generatedInvariantSubspace (U 0),
    nonempty_generatedInvariantSubspace (U 0),
    invariantSubspace_dir_and_equ_of_isFree_isHausdorff (hU 0).1 (hU 0).2⟩

/-- **Regime 3 on `ℕ` under the Continuum Hypothesis**: assuming `Cardinal.ContinuumHypothesis`,
some proper nonempty invariant subspace `Y ⊆ Ultrafilter ℕ` is a full functional extension. -/
theorem exists_invariantSubspace_dir_and_equ_nat_of_continuumHypothesis
    (hCH : Cardinal.ContinuumHypothesis) :
    ∃ (Y : Set (Ultrafilter ℕ)) (hY : IsInvariantSubspace stoneCechStar Y) (hne : Y.Nonempty),
      (∃ W ∈ Y, W ∉ Set.range (pure : ℕ → Ultrafilter ℕ)) ∧ IsPuritzDirected (subspaceStar hY) ∧
        PreservesEqualizers (subspaceIota pure hY hne) (subspaceStar hY) ∧
        IsFunctionalExtension (subspaceIota pure hY hne) (subspaceStar hY) :=
  exists_invariantSubspace_dir_and_equ_nat_of_martinsAxiomFull hCH.martinsAxiomFull

/-- **Regime 4 (`$(\mathsf{dir})$` fails, `$(\mathsf{equ})$` holds, proper)**: for incomparable
Hausdorff `U, V : Ultrafilter X` with `U` free, `generatedInvariantSubspace U ∪
generatedInvariantSubspace V` satisfies `PreservesEqualizers` while failing `IsPuritzDirected`. -/
theorem invariantSubspace_not_dir_and_equ_of_incomparable_isHausdorff {X : Type*} [Nontrivial X]
    {U V : Ultrafilter X} (hU_free : U.IsFree) (hU_H : U.IsHausdorff) (hV_H : V.IsHausdorff)
    (hUV : ¬ U.RudinKeislerLe V) (hVU : ¬ V.RudinKeislerLe U) :
    let Y := generatedInvariantSubspace U ∪ generatedInvariantSubspace V
    let hY := isInvariantSubspace_union_generatedInvariantSubspace U V
    let hne := nonempty_union_generatedInvariantSubspace U V
    (∃ W ∈ Y, W ∉ Set.range (pure : X → Ultrafilter X)) ∧ ¬ IsPuritzDirected (subspaceStar hY) ∧
      ¬ IsWeakFunctionalExtension (subspaceIota pure hY hne) (subspaceStar hY) ∧
      PreservesEqualizers (subspaceIota pure hY hne) (subspaceStar hY) := by
  dsimp only
  have hVU_mem : V ∉ generatedInvariantSubspace U :=
    fun h ↦ hVU (mem_generatedInvariantSubspace_iff_rudinKeislerLe.mp h)
  have hUV_mem : U ∉ generatedInvariantSubspace V :=
    fun h ↦ hUV (mem_generatedInvariantSubspace_iff_rudinKeislerLe.mp h)
  obtain ⟨W, hWU, hWpure⟩ := (proper_generatedInvariantSubspace_iff_isFree U).mpr hU_free
  exact ⟨⟨W, Or.inl hWU, hWpure⟩, not_puritz_directed_union_generatedInvariantSubspace hVU_mem
    hUV_mem, not_isWeakFunctionalExtension_union_generatedInvariantSubspace hVU_mem hUV_mem,
    (star_equ_union_generatedInvariantSubspace_iff U V).mpr ⟨hU_H, hV_H⟩⟩

/-- **Regime 4 on `ℕ` under Martin's Axiom**: assuming `Cardinal.MartinsAxiomFull.{0}`, some proper
nonempty invariant subspace `Y ⊆ Ultrafilter ℕ` satisfies `PreservesEqualizers` while failing
`IsPuritzDirected`. -/
theorem exists_invariantSubspace_not_dir_and_equ_nat_of_martinsAxiomFull
    (hMA : Cardinal.MartinsAxiomFull.{0}) :
    ∃ (Y : Set (Ultrafilter ℕ)) (hY : IsInvariantSubspace stoneCechStar Y) (hne : Y.Nonempty),
      (∃ W ∈ Y, W ∉ Set.range (pure : ℕ → Ultrafilter ℕ)) ∧ ¬ IsPuritzDirected (subspaceStar hY) ∧
        ¬ IsWeakFunctionalExtension (subspaceIota pure hY hne) (subspaceStar hY) ∧
        PreservesEqualizers (subspaceIota pure hY hne) (subspaceStar hY) := by
  obtain ⟨U, hU_sel, hpair⟩ :=
    Ultrafilter.exists_nat_pairwise_non_rudinKeislerEquiv_isSelective_of_martinsAxiomFull hMA
  have hne01 : ¬ (U 0).RudinKeislerEquiv (U 1) := hpair (by decide)
  have h01 : ¬ (U 0).RudinKeislerLe (U 1) :=
    fun hle ↦ hne01 ((hU_sel 1).rudinKeislerMinimal (hU_sel 0).le_cofinite hle)
  have h10 : ¬ (U 1).RudinKeislerLe (U 0) :=
    fun hle ↦ hne01 ((hU_sel 0).rudinKeislerMinimal (hU_sel 1).le_cofinite hle).symm
  exact ⟨generatedInvariantSubspace (U 0) ∪ generatedInvariantSubspace (U 1),
    isInvariantSubspace_union_generatedInvariantSubspace (U 0) (U 1),
    nonempty_union_generatedInvariantSubspace (U 0) (U 1),
    invariantSubspace_not_dir_and_equ_of_incomparable_isHausdorff
      (hU_sel 0).isFree (hU_sel 0).isHausdorff (hU_sel 1).isHausdorff h01 h10⟩

/-- **Regime 4 on `ℕ` under the Continuum Hypothesis**: assuming `Cardinal.ContinuumHypothesis`,
some proper nonempty invariant subspace `Y ⊆ Ultrafilter ℕ` satisfies `PreservesEqualizers` while
failing `IsPuritzDirected`. -/
theorem exists_invariantSubspace_not_dir_and_equ_nat_of_continuumHypothesis
    (hCH : Cardinal.ContinuumHypothesis) :
    ∃ (Y : Set (Ultrafilter ℕ)) (hY : IsInvariantSubspace stoneCechStar Y) (hne : Y.Nonempty),
      (∃ W ∈ Y, W ∉ Set.range (pure : ℕ → Ultrafilter ℕ)) ∧ ¬ IsPuritzDirected (subspaceStar hY) ∧
        ¬ IsWeakFunctionalExtension (subspaceIota pure hY hne) (subspaceStar hY) ∧
        PreservesEqualizers (subspaceIota pure hY hne) (subspaceStar hY) :=
  exists_invariantSubspace_not_dir_and_equ_nat_of_martinsAxiomFull hCH.martinsAxiomFull
end IndependenceAndCounterexamples
end Papers.arxiv_1712_06901
