module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongsheng Zhao, Luoshan Xu, "Uniqueness of
   directed complete posets based on Scott closed set lattices", arXiv:1709.03700v4,
   https://arxiv.org/abs/1709.03700, DOI: https://doi.org/10.23638/LMCS-14(2:10)2018. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Hom.Bounded
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_1709_03700.Defs

import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Preliminaries, Bounded Sobriety, and Subspace Scott Closed Sets (`arXiv:1709.03700v4`)

This module formalizes Section 2 (Remarks 2.1–2.4, Lemma 2.5, and specialization-order
identifications such as `withScott_specializes_iff` and `hullKernelIrr_specializes_iff`), the
opening results of Section 3 (bounded sobriety, Lemma 3.1 `lemma_3_1_scottSobrifiable_iff_sober`,
and Theorem 3.2 `theorem_3_2_sober_boundedSober_iso`), and Remark 3.7 of Dongsheng Zhao and
Luoshan Xu, *Uniqueness of directed complete posets based on Scott closed set lattices*
(`arXiv:1709.03700v4`, LMCS 14(2:10) 2018), using standard Lean axioms.

It also records a counterexample (`remark_2_2_2_homomorphic_counterexample`) to the literal
"homomorphic" wording of Remark 2.2(2) together with the intended isomorphism statement
(`homeomorph_of_closedsOrderIso_of_sober`).
-/

public section

namespace Papers.arxiv_1709_03700

open Set Topology TopologicalSpace Order

universe u v w

/-! ### Helper coercion `irrToCloseds` and private transport lemmas -/

section Helpers

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- View a nonempty irreducible closed subset `F : IrreducibleCloseds X` as a `Closeds X`. -/
def irrToCloseds (F : IrreducibleCloseds X) : Closeds X := ⟨(F : Set X), F.isClosed⟩

@[simp]
theorem coe_irrToCloseds (F : IrreducibleCloseds X) : (irrToCloseds F : Set X) = (F : Set X) := by
  rfl

theorem irrToCloseds_le_iff {F G : IrreducibleCloseds X} :
    irrToCloseds F ≤ irrToCloseds G ↔ F ≤ G := by
  rfl

theorem irrToCloseds_inj {F G : IrreducibleCloseds X} : irrToCloseds F = irrToCloseds G ↔ F = G :=
  ⟨fun h ↦ IrreducibleCloseds.ext (congrArg (fun C : Closeds X ↦ (C : Set X)) h), (· ▸ rfl)⟩

private def toScottOrderIso (P : Type u) [Preorder P] : P ≃o WithScott P :=
  ⟨WithScott.toScott, Iff.rfl⟩

private theorem homeomorph_specializes_iff (e : X ≃ₜ Y) {x y : X} : e x ⤳ e y ↔ x ⤳ y :=
  ⟨fun h ↦ by simpa using h.map e.symm.continuous, fun h ↦ h.map e.continuous⟩

private theorem t0Space_of_homeomorph (e : X ≃ₜ Y) [T0Space X] : T0Space Y :=
  ⟨fun _ _ h ↦ e.symm.injective (T0Space.t0 (h.map e.symm.continuous))⟩

private theorem quasiSober_of_homeomorph (e : X ≃ₜ Y) [QuasiSober X] : QuasiSober Y :=
  ⟨fun {S} hSirr hScl ↦ by
    have hpre : e ⁻¹' S = e.symm '' S := by
      ext x
      exact ⟨fun h ↦ ⟨e x, h, e.symm_apply_apply x⟩, by rintro ⟨_, hy, rfl⟩; simpa using hy⟩
    obtain ⟨x, hx⟩ := QuasiSober.sober
      (hpre ▸ hSirr.image e.symm e.symm.continuous.continuousOn) (hScl.preimage e.continuous)
    refine ⟨e x, ?_⟩
    change closure ({e x} : Set Y) = S
    have h1 : e '' closure ({x} : Set X) = closure ({e x} : Set Y) := by
      rw [e.image_closure, image_singleton]
    rw [← h1, hx]
    simp⟩

private theorem directedOn_image_orderIso {A : Type u} {B : Type v} [Preorder A] [Preorder B]
    (f : A ≃o B) {D : Set A} (hD : DirectedOn (· ≤ ·) D) : DirectedOn (· ≤ ·) (f '' D) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨c, hc, hac, hbc⟩ := hD a ha b hb
  exact ⟨f c, mem_image_of_mem f hc, f.monotone hac, f.monotone hbc⟩

private theorem isLUB_image_orderIso {A : Type u} {B : Type v} [Preorder A] [Preorder B]
    (f : A ≃o B) {D : Set A} {u : A} (hu : IsLUB D u) : IsLUB (f '' D) (f u) :=
  ⟨by rintro _ ⟨a, ha, rfl⟩; exact f.monotone (hu.1 ha),
    fun _ hw ↦ f.le_symm_apply.mp
      (hu.2 fun _ ha ↦ f.le_symm_apply.mpr (hw (mem_image_of_mem f ha)))⟩

private theorem scottClosed_preimage_orderIso {A : Type u} {B : Type v} [Preorder A] [Preorder B]
    (f : A ≃o B) {S : Set B} (hS : IsLowerSet S ∧ DirSupClosed S) :
    IsLowerSet (f ⁻¹' S) ∧ DirSupClosed (f ⁻¹' S) :=
  ⟨fun _ _ hba ha ↦ hS.1 (f.monotone hba) ha,
    fun _ hDsub hDne hDdir _ hu ↦ hS.2 (image_subset_iff.mpr hDsub) (hDne.image f)
      (directedOn_image_orderIso f hDdir) (isLUB_image_orderIso f hu)⟩

private theorem isClosed_withScott_iff_order {P : Type u} [PartialOrder P] {A : Set P} :
    IsClosed (WithScott.toScott '' A) ↔ IsLowerSet A ∧ DirSupClosed A := by
  rw [Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
  have hpre : (toScottOrderIso P) ⁻¹' (WithScott.toScott '' A) = A := by
    ext x; change WithScott.toScott x ∈ WithScott.toScott '' A ↔ x ∈ A; simp
  have hpre' : (toScottOrderIso P).symm ⁻¹' A = WithScott.toScott '' A := by
    ext z; change WithScott.ofScott z ∈ A ↔ z ∈ WithScott.toScott '' A
    exact ⟨fun h ↦ ⟨WithScott.ofScott z, h, WithScott.toScott_ofScott z⟩,
      by rintro ⟨a, ha, rfl⟩; simpa using ha⟩
  exact ⟨fun h ↦ hpre ▸ scottClosed_preimage_orderIso (toScottOrderIso P) h,
    fun h ↦ hpre' ▸ scottClosed_preimage_orderIso (toScottOrderIso P).symm h⟩

end Helpers

/-! ### Remark 2.1: Irreducible closed sets, directed completeness, and lattice isomorphisms -/

section Remark21

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Remark 2.1(1): every nonempty directed family `D` of nonempty irreducible closed subsets has
supremum `closure (⋃ F ∈ D, F)` in `IrreducibleCloseds X`, coinciding with its supremum in
`Closeds X`. -/
theorem isLUB_irreducibleCloseds_of_directed {D : Set (IrreducibleCloseds X)}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ∃ u : IrreducibleCloseds X, (u : Set X) = closure (⋃ F ∈ D, (F : Set X)) ∧
      IsLUB D u ∧ irrToCloseds u = sSup (irrToCloseds '' D) := by
  have hunion_ne : (⋃ F ∈ D, (F : Set X)).Nonempty :=
    let ⟨F₀, hF₀⟩ := hne; let ⟨x, hx⟩ := F₀.isIrreducible.nonempty; ⟨x, mem_biUnion hF₀ hx⟩
  have hunion_irr : IsIrreducible (⋃ F ∈ D, (F : Set X)) := by
    refine ⟨hunion_ne, fun U V hU hV ⟨x₁, hx₁, hx₁U⟩ ⟨x₂, hx₂, hx₂V⟩ ↦ ?_⟩
    rw [mem_iUnion₂] at hx₁ hx₂
    obtain ⟨F₁, hF₁D, hx₁F₁⟩ := hx₁; obtain ⟨F₂, hF₂D, hx₂F₂⟩ := hx₂
    obtain ⟨F₃, hF₃D, hF₁₃, hF₂₃⟩ := hdir F₁ hF₁D F₂ hF₂D
    obtain ⟨y, hyF₃, hyUV⟩ := F₃.isIrreducible.isPreirreducible U V hU hV
      ⟨x₁, hF₁₃ hx₁F₁, hx₁U⟩ ⟨x₂, hF₂₃ hx₂F₂, hx₂V⟩
    exact ⟨y, mem_biUnion hF₃D hyF₃, hyUV⟩
  let u : IrreducibleCloseds X :=
    ⟨closure (⋃ F ∈ D, (F : Set X)), hunion_irr.closure, isClosed_closure⟩
  have hu_ub : ∀ F ∈ D, F ≤ u := fun _ hFD _ hx ↦ subset_closure (mem_biUnion hFD hx)
  refine ⟨u, rfl,
    ⟨hu_ub, fun G hG ↦ closure_minimal (iUnion₂_subset fun _ hFD ↦ hG hFD) G.isClosed⟩,
    le_antisymm ?_ (sSup_le ?_)⟩
  · exact closure_minimal (iUnion₂_subset fun _ hFD ↦ le_sSup (mem_image_of_mem irrToCloseds hFD))
      (Closeds.isClosed _)
  · rintro _ ⟨F, hFD, rfl⟩; exact hu_ub F hFD

end Remark21

/-- Remark 2.1(1): for any topological space `X`, `IrreducibleCloseds X` is a dcpo. -/
theorem isDirectedComplete_irreducibleCloseds (X : Type u) [TopologicalSpace X] :
    Order.IsDirectedComplete (IrreducibleCloseds X) :=
  ⟨fun _ hne hdir ↦ let ⟨u, _, hlu, _⟩ := isLUB_irreducibleCloseds_of_directed hne hdir; ⟨u, hlu⟩⟩

section Remark21Rest

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The closure of a singleton `{x}` viewed as an element of `IrreducibleCloseds X`. -/
def principalIrreducibleClosed (x : X) : IrreducibleCloseds X :=
  ⟨closure ({x} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩

@[simp]
theorem coe_principalIrreducibleClosed (x : X) :
    (principalIrreducibleClosed x : Set X) = closure ({x} : Set X) := by rfl

theorem principalIrreducibleClosed_le_iff {x y : X} :
    principalIrreducibleClosed x ≤ principalIrreducibleClosed y ↔ y ⤳ x := by
  change closure ({x} : Set X) ⊆ closure ({y} : Set X) ↔ y ⤳ x
  rw [specializes_iff_mem_closure]
  exact ⟨fun h ↦ h (subset_closure (mem_singleton x)),
    fun h ↦ closure_minimal (singleton_subset_iff.mpr h) isClosed_closure⟩

/-- Remark 2.1(2): a space is quasi-sober iff every nonempty irreducible closed set is
`principalIrreducibleClosed x` for some `x`. -/
theorem quasiSober_iff_forall_principalIrreducibleClosed :
    QuasiSober X ↔ ∀ F : IrreducibleCloseds X, ∃ x : X, F = principalIrreducibleClosed x :=
  ⟨fun hS F ↦
      let ⟨x, hx⟩ := hS.sober F.isIrreducible F.isClosed; ⟨x, IrreducibleCloseds.ext hx.symm⟩,
    fun h ↦ ⟨fun {S} hSirr hScl ↦
      let ⟨x, hx⟩ := h ⟨S, hSirr, hScl⟩
      ⟨x, congrArg (fun G : IrreducibleCloseds X ↦ (G : Set X)) hx.symm⟩⟩⟩

/-- Remark 2.1(2): a space is quasi-sober iff the range of `principalIrreducibleClosed` is
`Set.univ`. -/
theorem quasiSober_iff_irreducibleCloseds_eq_range :
    QuasiSober X ↔ Set.range (principalIrreducibleClosed (X := X)) = Set.univ := by
  rw [quasiSober_iff_forall_principalIrreducibleClosed, eq_univ_iff_forall]
  simp [eq_comm]

/-- Remark 2.1(3): an order isomorphism `Opens X ≃o Opens Y` induces `Closeds X ≃o Closeds Y`. -/
def closedsOrderIsoOfOpensOrderIso (e : Opens X ≃o Opens Y) : Closeds X ≃o Closeds Y :=
  (Closeds.complOrderIso (α := X)).trans (e.dual.trans (Closeds.complOrderIso (α := Y)).symm)

/-- Remark 2.1(3): an order isomorphism `Closeds X ≃o Closeds Y` induces `Opens X ≃o Opens Y`. -/
def opensOrderIsoOfClosedsOrderIso (e : Closeds X ≃o Closeds Y) : Opens X ≃o Opens Y :=
  ((Closeds.complOrderIso (α := X)).symm.trans (e.trans (Closeds.complOrderIso (α := Y)))).dual

/-- Lattice characterization of irreducible closed sets in `Closeds X`. -/
theorem isIrreducible_iff_closeds_joinIrreducible (F : Closeds X) :
    IsIrreducible (F : Set X) ↔ F ≠ ⊥ ∧ ∀ A B : Closeds X, F ≤ A ⊔ B → F ≤ A ∨ F ≤ B := by
  constructor
  · intro hF
    refine ⟨fun hbot ↦ hF.nonempty.ne_empty (by simp [hbot]), fun A B hAB ↦ ?_⟩
    by_contra hnot; push Not at hnot
    obtain ⟨x₁, hx₁F, hx₁A⟩ := Set.not_subset.mp hnot.1
    obtain ⟨x₂, hx₂F, hx₂B⟩ := Set.not_subset.mp hnot.2
    obtain ⟨y, hyF, hyA, hyB⟩ := hF.isPreirreducible Aᶜ Bᶜ
      A.isClosed.isOpen_compl B.isClosed.isOpen_compl ⟨x₁, hx₁F, hx₁A⟩ ⟨x₂, hx₂F, hx₂B⟩
    rcases hAB hyF with hy | hy
    · exact hyA hy
    · exact hyB hy
  · rintro ⟨hne, hjoin⟩
    refine ⟨nonempty_iff_ne_empty.mpr fun hemp ↦ hne (Closeds.ext hemp),
      fun U V hU hV ⟨x₁, hx₁F, hx₁U⟩ ⟨x₂, hx₂F, hx₂V⟩ ↦ ?_⟩
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : F ≤ (⟨Uᶜ, hU.isClosed_compl⟩ : Closeds X) ⊔ ⟨Vᶜ, hV.isClosed_compl⟩ := fun z hzF ↦
      by
        change z ∈ Uᶜ ∪ Vᶜ; by_contra hnot
        rw [mem_union, not_or, mem_compl_iff, mem_compl_iff, not_not, not_not] at hnot
        have : z ∈ (F : Set X) ∩ (U ∩ V) := ⟨hzF, hnot.1, hnot.2⟩
        rw [hemp] at this; exact this
    rcases hjoin _ _ hsub with hFA | hFB
    · exact hFA hx₁F hx₁U
    · exact hFB hx₂F hx₂V

/-- Equivalence between topological irreducibility of `F : Closeds X` and
`IsLatticeIrreducible F`. -/
theorem isIrreducible_iff_isLatticeIrreducible (F : Closeds X) :
    IsIrreducible (F : Set X) ↔ IsLatticeIrreducible F := by
  rw [isIrreducible_iff_closeds_joinIrreducible, isLatticeIrreducible_iff]
  constructor
  · rintro ⟨hne, hjoin⟩ S hSfin hSlt
    induction S, hSfin using Set.Finite.induction_on with
    | empty => simpa using hne.symm
    | @insert a s _ _ ih =>
      rw [sSup_insert]; intro heq
      have hs_lt : ∀ b ∈ s, b < F := fun b hb ↦ hSlt b (mem_insert_of_mem a hb)
      rcases hjoin a (sSup s) heq.ge with hFa | hFs
      · exact (hSlt a (mem_insert a s)).not_ge hFa
      · exact ih hs_lt (le_antisymm (sSup_le fun b hb ↦ (hs_lt b hb).le) hFs)
  · intro hlat
    refine ⟨fun hbot ↦ by simpa [hbot] using hlat ∅ finite_empty (fun _ h ↦ False.elim h),
      fun A B hAB ↦ ?_⟩
    by_contra hnot; push Not at hnot
    have h1 : F ⊓ A < F := lt_of_le_of_ne inf_le_left fun heq ↦ hnot.1 (heq ▸ inf_le_right)
    have h2 : F ⊓ B < F := lt_of_le_of_ne inf_le_left fun heq ↦ hnot.2 (heq ▸ inf_le_right)
    apply hlat {F ⊓ A, F ⊓ B} ((finite_singleton _).insert _) (by
      rintro C (rfl | rfl) <;> assumption)
    rw [sSup_pair]
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hxF ↦ ?_
    rcases hAB hxF with hxA | hxB
    · exact Or.inl ⟨hxF, hxA⟩
    · exact Or.inr ⟨hxF, hxB⟩

private theorem isIrreducible_map_closedsOrderIso (e : Closeds X ≃o Closeds Y)
    {F : Closeds X} (hF : IsIrreducible (F : Set X)) : IsIrreducible (e F : Set Y) := by
  rw [isIrreducible_iff_closeds_joinIrreducible] at hF ⊢
  refine ⟨fun hbot ↦ hF.1 (e.injective (hbot.trans (map_bot e).symm)), fun A B hAB ↦ ?_⟩
  have h' : F ≤ e.symm A ⊔ e.symm B := by rw [← map_sup]; exact e.le_symm_apply.mpr hAB
  rcases hF.2 (e.symm A) (e.symm B) h' with h1 | h2
  · exact Or.inl (e.le_symm_apply.mp h1)
  · exact Or.inr (e.le_symm_apply.mp h2)

/-- Remark 2.1(3): an order isomorphism `Closeds X ≃o Closeds Y` restricts to an order isomorphism
`IrreducibleCloseds X ≃o IrreducibleCloseds Y`. -/
def irreducibleClosedsOrderIsoOfClosedsOrderIso (e : Closeds X ≃o Closeds Y) :
    IrreducibleCloseds X ≃o IrreducibleCloseds Y where
  toFun F := ⟨(e (irrToCloseds F) : Set Y),
    isIrreducible_map_closedsOrderIso e F.isIrreducible, (e (irrToCloseds F)).isClosed⟩
  invFun G := ⟨(e.symm (irrToCloseds G) : Set X),
    isIrreducible_map_closedsOrderIso e.symm G.isIrreducible, (e.symm (irrToCloseds G)).isClosed⟩
  left_inv F := IrreducibleCloseds.ext (by
    change (e.symm (e (irrToCloseds F)) : Set X) = (F : Set X); simp [irrToCloseds])
  right_inv G := IrreducibleCloseds.ext (by
    change (e (e.symm (irrToCloseds G)) : Set Y) = (G : Set Y); simp [irrToCloseds])
  map_rel_iff' := fun {_ _} ↦ e.le_iff_le

@[simp]
theorem irrToCloseds_irreducibleClosedsOrderIsoOfClosedsOrderIso (e : Closeds X ≃o Closeds Y)
    (F : IrreducibleCloseds X) :
    irrToCloseds (irreducibleClosedsOrderIsoOfClosedsOrderIso e F) = e (irrToCloseds F) := by rfl

@[simp]
theorem irrToCloseds_irreducibleClosedsOrderIsoOfClosedsOrderIso_symm (e : Closeds X ≃o Closeds Y)
    (G : IrreducibleCloseds Y) :
    irrToCloseds ((irreducibleClosedsOrderIsoOfClosedsOrderIso e).symm G) =
      e.symm (irrToCloseds G) := by rfl

/-- Remark 2.1(3): an order isomorphism `Opens X ≃o Opens Y` induces an order isomorphism
`IrreducibleCloseds X ≃o IrreducibleCloseds Y`. -/
def irreducibleClosedsOrderIsoOfOpensOrderIso (e : Opens X ≃o Opens Y) :
    IrreducibleCloseds X ≃o IrreducibleCloseds Y :=
  irreducibleClosedsOrderIsoOfClosedsOrderIso (closedsOrderIsoOfOpensOrderIso e)

end Remark21Rest

/-! ### Specialization order on `HullKernelIrr` and `WithScott` -/

section SpecializationOrder

variable {X : Type u} [TopologicalSpace X]

theorem hullKernelClosed_subset_iff {A B : Closeds X} :
    hullKernelClosed A ⊆ hullKernelClosed B ↔ A ≤ B :=
  ⟨fun h x hxA ↦ (mem_hullKernelClosed_iff.mp (h (mem_hullKernelClosed_iff.mpr
      (closure_minimal (singleton_subset_iff.mpr hxA) A.isClosed) :
        principalIrreducibleClosed x ∈ hullKernelClosed A))) (subset_closure (mem_singleton x)),
    fun hAB _ hFA ↦ mem_hullKernelClosed_iff.mpr ((mem_hullKernelClosed_iff.mp hFA).trans hAB)⟩

theorem hullKernelClosed_inj {A B : Closeds X} : hullKernelClosed A = hullKernelClosed B ↔ A = B :=
  ⟨fun h ↦ le_antisymm (hullKernelClosed_subset_iff.mp h.subset)
    (hullKernelClosed_subset_iff.mp h.symm.subset), (· ▸ rfl)⟩

/-- The specialization order on `HullKernelIrr X` coincides with inclusion on
`IrreducibleCloseds X`. -/
theorem hullKernelIrr_specializes_iff {F G : HullKernelIrr X} : G ⤳ F ↔ F.ofHull ≤ G.ofHull := by
  rw [specializes_iff_mem_closure]
  constructor
  · intro h
    have hcl := HullKernelIrr.isClosed_iff.mpr ⟨irrToCloseds G.ofHull, rfl⟩
    have hG : G ∈ HullKernelIrr.ofHull ⁻¹' hullKernelClosed (irrToCloseds G.ofHull) :=
      mem_hullKernelClosed_iff.mpr Subset.rfl
    exact mem_hullKernelClosed_iff.mp (closure_minimal (singleton_subset_iff.mpr hG) hcl h)
  · intro hFG
    rw [mem_closure_iff]
    intro U hU hFU
    obtain ⟨A, hA⟩ := HullKernelIrr.isClosed_iff.mp hU.isClosed_compl
    refine ⟨G, ?_, mem_singleton G⟩
    by_contra hGU
    have hGcl : G ∈ Uᶜ := hGU
    rw [hA, mem_preimage, mem_hullKernelClosed_iff] at hGcl
    have hFcl : F ∈ Uᶜ := by
      rw [hA, mem_preimage, mem_hullKernelClosed_iff]; exact Subset.trans hFG hGcl
    exact hFcl hFU

end SpecializationOrder

/-- `HullKernelIrr X` is `T0` for every topological space `X`. -/
theorem hullKernelIrr_t0Space (X : Type u) [TopologicalSpace X] : T0Space (HullKernelIrr X) :=
  ⟨fun _ _ hFG ↦ HullKernelIrr.ext (le_antisymm
    (hullKernelIrr_specializes_iff.mp hFG.symm.specializes)
    (hullKernelIrr_specializes_iff.mp hFG.specializes))⟩

/-- `HullKernelIrr X` is quasi-sober for every topological space `X`. -/
theorem hullKernelIrr_quasiSober (X : Type u) [TopologicalSpace X] :
    QuasiSober (HullKernelIrr X) := by
  refine ⟨fun {𝒮} h𝒮irr h𝒮cl ↦ ?_⟩
  obtain ⟨A, rfl⟩ := HullKernelIrr.isClosed_iff.mp h𝒮cl
  have hAirr : IsIrreducible (A : Set X) := by
    rw [isIrreducible_iff_closeds_joinIrreducible]
    refine ⟨fun hbot ↦ ?_, fun B C hABC ↦ ?_⟩
    · obtain ⟨F, hF⟩ := h𝒮irr.nonempty
      have hsub : (F.ofHull : Set X) ⊆ ∅ := by simpa [hbot] using mem_hullKernelClosed_iff.mp hF
      exact F.ofHull.isIrreducible.nonempty.ne_empty (subset_empty_iff.mp hsub)
    · have hsub : HullKernelIrr.ofHull ⁻¹' hullKernelClosed A ⊆
          (HullKernelIrr.ofHull ⁻¹' hullKernelClosed B) ∪
          (HullKernelIrr.ofHull ⁻¹' hullKernelClosed C) := fun F hFA ↦ by
        rcases ((isIrreducible_iff_closeds_joinIrreducible (irrToCloseds F.ofHull)).mp
          F.ofHull.isIrreducible).2 B C ((mem_hullKernelClosed_iff.mp hFA).trans hABC) with h1 | h2
        · exact Or.inl (mem_hullKernelClosed_iff.mpr h1)
        · exact Or.inr (mem_hullKernelClosed_iff.mpr h2)
      have hB := HullKernelIrr.isClosed_iff.mpr ⟨B, rfl⟩
      have hC := HullKernelIrr.isClosed_iff.mpr ⟨C, rfl⟩
      by_contra hnot; push Not at hnot; simp only [← hullKernelClosed_subset_iff] at hnot
      obtain ⟨F₁, hF₁A, hF₁B⟩ := Set.not_subset.mp hnot.1
      obtain ⟨F₂, hF₂A, hF₂C⟩ := Set.not_subset.mp hnot.2
      obtain ⟨G, hGA, hGB, hGC⟩ := h𝒮irr.isPreirreducible _ _ hB.isOpen_compl hC.isOpen_compl
        ⟨⟨F₁⟩, hF₁A, hF₁B⟩ ⟨⟨F₂⟩, hF₂A, hF₂C⟩
      rcases hsub hGA with hG | hG
      · exact hGB hG
      · exact hGC hG
  refine ⟨⟨⟨(A : Set X), hAirr, A.isClosed⟩⟩, ?_⟩
  rw [isGenericPoint_iff_specializes]; intro F
  rw [hullKernelIrr_specializes_iff, mem_preimage, mem_hullKernelClosed_iff]; rfl

/-- The specialization order on `WithScott P` coincides with the partial order on `P`. -/
theorem withScott_specializes_iff {P : Type u} [PartialOrder P] {x y : WithScott P} :
    y ⤳ x ↔ x ≤ y := by
  rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]

/-- A homeomorphism between Scott spaces induces an order isomorphism of the underlying posets. -/
def orderIsoOfWithScottHomeomorph {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    (e : WithScott P ≃ₜ WithScott Q) : P ≃o Q where
  toEquiv := WithScott.toScott.trans (e.toEquiv.trans WithScott.ofScott)
  map_rel_iff' := fun {a b} ↦ by
    have hspec := homeomorph_specializes_iff e (x := WithScott.toScott b) (y := WithScott.toScott a)
    rwa [withScott_specializes_iff, withScott_specializes_iff] at hspec

private theorem continuous_withScott_of_orderIso {A : Type u} {B : Type v}
    [PartialOrder A] [PartialOrder B] (f : A ≃o B) :
    Continuous (fun x : WithScott A ↦ WithScott.toScott (f (WithScott.ofScott x))) := by
  let f' : WithScott A ≃o WithScott B :=
    (toScottOrderIso A).symm.trans (f.trans (toScottOrderIso B))
  exact continuous_iff_isClosed.mpr fun _ hS ↦
    Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mpr (scottClosed_preimage_orderIso f'
      (Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp hS))

/-- An order isomorphism of posets induces a homeomorphism of their Scott spaces. -/
def withScottHomeomorphOfOrderIso {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : WithScott P ≃ₜ WithScott Q where
  toEquiv := WithScott.ofScott.trans (e.toEquiv.trans WithScott.toScott)
  continuous_toFun := continuous_withScott_of_orderIso e
  continuous_invFun := continuous_withScott_of_orderIso e.symm

/-! ### Remark 2.2: Sobrification, uniqueness, and closed-set lattice isomorphism -/

/-- Canonical continuous map `η_X : X → HullKernelIrr X`, `x ↦ closure {x}` (Remark 2.2(1)). -/
def sobrificationMap (X : Type u) [TopologicalSpace X] : C(X, HullKernelIrr X) where
  toFun x := ⟨principalIrreducibleClosed x⟩
  continuous_toFun := continuous_iff_isClosed.mpr fun S hS ↦ by
    obtain ⟨A, rfl⟩ := HullKernelIrr.isClosed_iff.mp hS
    have hpre : (fun x : X ↦ (⟨principalIrreducibleClosed x⟩ : HullKernelIrr X)) ⁻¹'
        (HullKernelIrr.ofHull ⁻¹' hullKernelClosed A) = (A : Set X) := by
      ext x; simp only [mem_preimage, mem_hullKernelClosed_iff, coe_principalIrreducibleClosed]
      exact ⟨fun h ↦ h (subset_closure (mem_singleton x)),
        fun hx ↦ closure_minimal (singleton_subset_iff.mpr hx) A.isClosed⟩
    exact hpre ▸ A.isClosed

@[simp]
theorem sobrificationMap_apply (X : Type u) [TopologicalSpace X] (x : X) :
    sobrificationMap X x = ⟨principalIrreducibleClosed x⟩ := by rfl

/-- The closed-set lattice of `X` is order-isomorphic to that of `HullKernelIrr X`. -/
def hullKernelIrr_closedsOrderIso (X : Type u) [TopologicalSpace X] :
    Closeds X ≃o Closeds (HullKernelIrr X) where
  toFun A := ⟨HullKernelIrr.ofHull ⁻¹' hullKernelClosed A, HullKernelIrr.isClosed_iff.mpr ⟨A, rfl⟩⟩
  invFun S := ⟨sobrificationMap X ⁻¹' (S : Set (HullKernelIrr X)),
    S.isClosed.preimage (sobrificationMap X).continuous⟩
  left_inv A := by
    ext x
    simp only [Closeds.coe_mk, mem_preimage, sobrificationMap_apply, mem_hullKernelClosed_iff,
      coe_principalIrreducibleClosed]
    exact ⟨fun h ↦ h (subset_closure (mem_singleton x)),
      fun hx ↦ closure_minimal (singleton_subset_iff.mpr hx) A.isClosed⟩
  right_inv S := by
    obtain ⟨A, hA⟩ := HullKernelIrr.isClosed_iff.mp S.isClosed
    have hpre : sobrificationMap X ⁻¹' (S : Set (HullKernelIrr X)) = (A : Set X) := by
      rw [hA]; ext x
      simp only [mem_preimage, sobrificationMap_apply, mem_hullKernelClosed_iff,
        coe_principalIrreducibleClosed]
      exact ⟨fun h ↦ h (subset_closure (mem_singleton x)),
        fun hx ↦ closure_minimal (singleton_subset_iff.mpr hx) A.isClosed⟩
    ext F
    simp only [Closeds.coe_mk, mem_preimage, mem_hullKernelClosed_iff, hpre]
    rw [hA, mem_preimage, mem_hullKernelClosed_iff]
  map_rel_iff' := fun {A B} ↦ by
    change HullKernelIrr.ofHull ⁻¹' hullKernelClosed A ⊆
      HullKernelIrr.ofHull ⁻¹' hullKernelClosed B ↔ A ≤ B
    rw [← hullKernelClosed_subset_iff]
    exact ⟨fun h _ hF ↦ h (a := ⟨_⟩) hF, fun h _ hF ↦ h hF⟩

@[simp]
theorem coe_hullKernelIrr_closedsOrderIso {X : Type u} [TopologicalSpace X] (A : Closeds X) :
    (hullKernelIrr_closedsOrderIso X A : Set (HullKernelIrr X)) =
      HullKernelIrr.ofHull ⁻¹' hullKernelClosed A := by rfl

private theorem existsUnique_lift_hullKernelIrr {X : Type u} {Z : Type v}
    [TopologicalSpace X] [TopologicalSpace Z] [T0Space Z] [QuasiSober Z] (f : C(X, Z)) :
    ∃! g : C(HullKernelIrr X, Z), g.comp (sobrificationMap X) = f := by
  choose gfun hgfun using fun F : HullKernelIrr X ↦
    QuasiSober.sober (F.ofHull.isIrreducible.image f f.continuous.continuousOn).closure
      isClosed_closure
  have hpre_closed : ∀ (B : Set Z) (hB : IsClosed B),
      gfun ⁻¹' B = HullKernelIrr.ofHull ⁻¹'
        hullKernelClosed ⟨f ⁻¹' B, hB.preimage f.continuous⟩ := fun B hB ↦ by
    ext F; simp only [mem_preimage, mem_hullKernelClosed_iff, Closeds.coe_mk]
    have hcl_eq : closure {gfun F} = closure (f '' (F.ofHull : Set X)) := hgfun F
    exact ⟨fun hmem ↦ image_subset_iff.mp (subset_closure.trans
        (hcl_eq ▸ closure_minimal (singleton_subset_iff.mpr hmem) hB)),
      fun hsub ↦ (hcl_eq.symm ▸ closure_minimal (image_subset_iff.mpr hsub) hB)
        (subset_closure (mem_singleton _))⟩
  let g : C(HullKernelIrr X, Z) := ⟨gfun, continuous_iff_isClosed.mpr fun B hB ↦
    hpre_closed B hB ▸ HullKernelIrr.isClosed_iff.mpr ⟨⟨f ⁻¹' B, hB.preimage f.continuous⟩, rfl⟩⟩
  refine ⟨g, ContinuousMap.ext fun x ↦ ?_, fun g' hg' ↦ ?_⟩
  · have hcl : closure {g (sobrificationMap X x)} = closure {f x} := by
      rw [show closure {g (sobrificationMap X x)} = closure (f '' closure ({x} : Set X)) from
        hgfun ⟨principalIrreducibleClosed x⟩]
      refine le_antisymm (closure_minimal ?_ isClosed_closure)
        (closure_mono (singleton_subset_iff.mpr ⟨x, subset_closure (mem_singleton x), rfl⟩))
      simpa [image_singleton] using image_closure_subset_closure_image f.continuous (s := {x})
    exact T0Space.t0 (inseparable_iff_closure_eq.mpr hcl)
  · have hpre_eq : ∀ (B : Set Z), IsClosed B → g' ⁻¹' B = g ⁻¹' B := fun B hB ↦ by
      obtain ⟨A, hA⟩ := HullKernelIrr.isClosed_iff.mp (hB.preimage g'.continuous)
      change g' ⁻¹' B = gfun ⁻¹' B
      rw [hA, hpre_closed B hB]; congr 1; apply congrArg hullKernelClosed; ext x
      have hx : (⟨principalIrreducibleClosed x⟩ : HullKernelIrr X) ∈ g' ⁻¹' B ↔ x ∈ (A : Set X) :=
        by
          rw [hA]
          simp only [mem_preimage, mem_hullKernelClosed_iff, coe_principalIrreducibleClosed]
          exact ⟨fun h ↦ h (subset_closure (mem_singleton x)),
            fun hx ↦ closure_minimal (singleton_subset_iff.mpr hx) A.isClosed⟩
      rw [← hx]
      have hfx : g' ⟨principalIrreducibleClosed x⟩ = f x := DFunLike.congr_fun hg' x
      simp only [mem_preimage, hfx, Closeds.coe_mk]
    refine ContinuousMap.ext fun F ↦ T0Space.t0 (inseparable_iff_closure_eq.mpr (le_antisymm
      (closure_minimal (singleton_subset_iff.mpr ?_) isClosed_closure)
      (closure_minimal (singleton_subset_iff.mpr ?_) isClosed_closure)))
    · have hmem : F ∈ g ⁻¹' closure {g F} := subset_closure (mem_singleton _)
      rwa [← hpre_eq _ isClosed_closure] at hmem
    · have hmem : F ∈ g' ⁻¹' closure {g' F} := subset_closure (mem_singleton _)
      rwa [hpre_eq _ isClosed_closure] at hmem

/-- Remark 2.2(1): `HullKernelIrr X` with `sobrificationMap X` is a sobrification of `X`. -/
theorem isSobrification_hullKernelIrr (X : Type u) [TopologicalSpace X] :
    IsSobrification X (HullKernelIrr X) (sobrificationMap X) :=
  isSobrification_iff.mpr ⟨hullKernelIrr_t0Space X, hullKernelIrr_quasiSober X,
    fun _ _ _ _ f ↦ existsUnique_lift_hullKernelIrr f⟩

/-- For a `T0` sober space `X`, `sobrificationMap X` is a homeomorphism `X ≃ₜ HullKernelIrr X`. -/
noncomputable def sobrificationHomeomorphOfSober (X : Type u) [TopologicalSpace X] [T0Space X]
    [QuasiSober X] : X ≃ₜ HullKernelIrr X := by
  have hbij : Function.Bijective (sobrificationMap X) :=
    ⟨fun _ _ hxy ↦ T0Space.t0 (inseparable_iff_closure_eq.mpr
        (congrArg (fun G : HullKernelIrr X ↦ (G.ofHull : Set X)) hxy)),
      fun F ↦ let ⟨x, hx⟩ := QuasiSober.sober F.ofHull.isIrreducible F.ofHull.isClosed
        ⟨x, HullKernelIrr.ext (IrreducibleCloseds.ext hx)⟩⟩
  let e : X ≃ HullKernelIrr X := Equiv.ofBijective _ hbij
  exact
    { toEquiv := e, continuous_toFun := (sobrificationMap X).continuous,
      continuous_invFun := continuous_iff_isClosed.mpr fun A hA ↦ by
        have hpre : e.invFun ⁻¹' A = HullKernelIrr.ofHull ⁻¹' hullKernelClosed ⟨A, hA⟩ := by
          ext F
          have hEq : sobrificationMap X (e.symm F) = F := e.apply_symm_apply F
          exact ⟨fun hF ↦ hEq ▸ mem_hullKernelClosed_iff.mpr
              (closure_minimal (singleton_subset_iff.mpr hF) hA),
            fun hFA ↦ (mem_hullKernelClosed_iff.mp (hEq.symm ▸ hFA))
              (subset_closure (mem_singleton _))⟩
        exact hpre ▸ HullKernelIrr.isClosed_iff.mpr ⟨⟨A, hA⟩, rfl⟩ }

section Remark22

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Any sobrification `Y` of `X` is homeomorphic to `HullKernelIrr X`. -/
theorem homeomorph_hullKernelIrr_of_isSobrification {η : C(X, Y)} (hY : IsSobrification X Y η) :
    Nonempty (HullKernelIrr X ≃ₜ Y) := by
  obtain ⟨hT0, hSob, huniv⟩ := isSobrification_iff.mp hY
  have : T0Space (HullKernelIrr X) := hullKernelIrr_t0Space X
  have : QuasiSober (HullKernelIrr X) := hullKernelIrr_quasiSober X
  obtain ⟨g₁, hg₁, _⟩ := existsUnique_lift_hullKernelIrr η
  let eH : HullKernelIrr X ≃ₜ ULift.{v} (HullKernelIrr X) := Homeomorph.ulift.symm
  have : T0Space (ULift.{v} (HullKernelIrr X)) := t0Space_of_homeomorph eH
  have : QuasiSober (ULift.{v} (HullKernelIrr X)) := quasiSober_of_homeomorph eH
  let uH : C(HullKernelIrr X, ULift.{v} (HullKernelIrr X)) := ⟨eH, eH.continuous⟩
  let dH : C(ULift.{v} (HullKernelIrr X), HullKernelIrr X) := ⟨eH.symm, eH.symm.continuous⟩
  obtain ⟨g₂', hg₂', _⟩ := huniv (ULift.{v} (HullKernelIrr X)) (uH.comp (sobrificationMap X))
  let g₂ : C(Y, HullKernelIrr X) := dH.comp g₂'
  have hg₂ : g₂.comp η = sobrificationMap X := ContinuousMap.ext fun x ↦ by
    simpa [g₂, dH, uH, eH, Homeomorph.ulift] using congrArg ULift.down (DFunLike.congr_fun hg₂' x)
  have hleft : g₂.comp g₁ = ContinuousMap.id (HullKernelIrr X) :=
    (existsUnique_lift_hullKernelIrr (sobrificationMap X)).unique
      (by rw [ContinuousMap.comp_assoc, hg₁, hg₂]) rfl
  have hright : g₁.comp g₂ = ContinuousMap.id Y := by
    let eY : Y ≃ₜ ULift.{u} Y := Homeomorph.ulift.symm
    have : T0Space (ULift.{u} Y) := t0Space_of_homeomorph eY
    have : QuasiSober (ULift.{u} Y) := quasiSober_of_homeomorph eY
    let uY : C(Y, ULift.{u} Y) := ⟨eY, eY.continuous⟩
    have heq := (huniv (ULift.{u} Y) (uY.comp η)).unique
      (y₁ := uY.comp (g₁.comp g₂)) (y₂ := uY)
      (ContinuousMap.ext fun x ↦ by
        have h1 : g₂ (η x) = sobrificationMap X x := DFunLike.congr_fun hg₂ x
        have h2 : g₁ (sobrificationMap X x) = η x := DFunLike.congr_fun hg₁ x
        simp only [ContinuousMap.comp_apply, h1, h2]) rfl
    exact ContinuousMap.ext fun y ↦ congrArg ULift.down (DFunLike.congr_fun heq y)
  exact ⟨⟨⟨g₁, g₂, DFunLike.congr_fun hleft, DFunLike.congr_fun hright⟩,
    g₁.continuous, g₂.continuous⟩⟩

/-- Uniqueness of sobrification up to homeomorphism (`lmc-zhao-xu_version_3.tex:153`). -/
theorem homeomorph_of_isSobrification {Y₁ : Type v} {Y₂ : Type w} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] {η₁ : C(X, Y₁)} {η₂ : C(X, Y₂)}
    (h₁ : IsSobrification X Y₁ η₁) (h₂ : IsSobrification X Y₂ η₂) : Nonempty (Y₁ ≃ₜ Y₂) :=
  let ⟨e₁⟩ := homeomorph_hullKernelIrr_of_isSobrification h₁
  let ⟨e₂⟩ := homeomorph_hullKernelIrr_of_isSobrification h₂
  ⟨e₁.symm.trans e₂⟩

/-- A `T0` sober space is homeomorphic to any of its sobrifications. -/
theorem homeomorph_of_isSobrification_of_sober [T0Space X] [QuasiSober X] {η : C(X, Y)}
    (hY : IsSobrification X Y η) : Nonempty (X ≃ₜ Y) :=
  let ⟨e⟩ := homeomorph_hullKernelIrr_of_isSobrification hY
  ⟨(sobrificationHomeomorphOfSober X).trans e⟩

/-- An order isomorphism `Closeds X ≃o Closeds Y` induces `HullKernelIrr X ≃ₜ HullKernelIrr Y`. -/
def homeomorphHullKernelIrrOfClosedsOrderIso (e : Closeds X ≃o Closeds Y) :
    HullKernelIrr X ≃ₜ HullKernelIrr Y := by
  let φ := irreducibleClosedsOrderIsoOfClosedsOrderIso e
  let ψ : HullKernelIrr X ≃ HullKernelIrr Y :=
    HullKernelIrr.equiv.symm.trans (φ.toEquiv.trans HullKernelIrr.equiv)
  refine ⟨ψ, continuous_iff_isClosed.mpr fun S hS ↦ ?_, continuous_iff_isClosed.mpr fun S hS ↦ ?_⟩
  · obtain ⟨B, rfl⟩ := HullKernelIrr.isClosed_iff.mp hS
    have hpre : ψ.toFun ⁻¹' (HullKernelIrr.ofHull ⁻¹' hullKernelClosed B) =
        HullKernelIrr.ofHull ⁻¹' hullKernelClosed (e.symm B) := by
      ext F; simp only [mem_preimage, mem_hullKernelClosed_iff]
      rw [show (ψ.toFun F).ofHull = φ F.ofHull by simp [ψ]]
      exact e.le_symm_apply.symm
    exact hpre ▸ HullKernelIrr.isClosed_iff.mpr ⟨e.symm B, rfl⟩
  · obtain ⟨A, rfl⟩ := HullKernelIrr.isClosed_iff.mp hS
    have hpre : ψ.invFun ⁻¹' (HullKernelIrr.ofHull ⁻¹' hullKernelClosed A) =
        HullKernelIrr.ofHull ⁻¹' hullKernelClosed (e A) := by
      ext G; simp only [mem_preimage, mem_hullKernelClosed_iff]
      rw [show (ψ.invFun G).ofHull = φ.symm G.ofHull by simp [ψ]]
      exact e.symm_apply_le
    exact hpre ▸ HullKernelIrr.isClosed_iff.mpr ⟨e A, rfl⟩

/-- Remark 2.2(1): the sobrification `HullKernelIrr X` is determined up to homeomorphism by
`Closeds X`. -/
theorem homeomorph_hullKernelIrr_of_closedsOrderIso (e : Closeds X ≃o Closeds Y) :
    Nonempty (HullKernelIrr X ≃ₜ HullKernelIrr Y) :=
  ⟨homeomorphHullKernelIrrOfClosedsOrderIso e⟩

/-- Counterexample to the literal "homomorphic" typo in Remark 2.2(2)
(`lmc-zhao-xu_version_3.tex:164`): discrete `Fin 1` and `Fin 2` are `T0` sober spaces admitting a
bounded lattice homomorphism `Closeds (Fin 1) → Closeds (Fin 2)` but no homeomorphism. -/
theorem remark_2_2_2_homomorphic_counterexample :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      T0Space X ∧ QuasiSober X ∧ T0Space Y ∧ QuasiSober Y ∧
      Nonempty (BoundedLatticeHom (Closeds X) (Closeds Y)) ∧ IsEmpty (X ≃ₜ Y) := by
  let _ : TopologicalSpace (Fin 1) := ⊥; let _ : TopologicalSpace (Fin 2) := ⊥
  have : DiscreteTopology (Fin 1) := ⟨rfl⟩; have : DiscreteTopology (Fin 2) := ⟨rfl⟩
  classical
  let f : BoundedLatticeHom (Closeds (Fin 1)) (Closeds (Fin 2)) :=
    { toFun := fun A ↦ if (0 : Fin 1) ∈ (A : Set (Fin 1)) then ⊤ else ⊥
      map_sup' := fun A B ↦ by
        by_cases hA : (0 : Fin 1) ∈ (A : Set (Fin 1)) <;>
        by_cases hB : (0 : Fin 1) ∈ (B : Set (Fin 1)) <;> simp [hA, hB]
      map_inf' := fun A B ↦ by
        by_cases hA : (0 : Fin 1) ∈ (A : Set (Fin 1)) <;>
        by_cases hB : (0 : Fin 1) ∈ (B : Set (Fin 1)) <;> simp [hA, hB]
      map_top' := by simp, map_bot' := by simp }
  refine ⟨Fin 1, Fin 2, ⊥, ⊥, inferInstance, TopologicalSpace.quasiSober_of_finite,
    inferInstance, TopologicalSpace.quasiSober_of_finite, ⟨f⟩, ⟨fun e ↦ ?_⟩⟩
  have hcard := Fintype.card_congr e.toEquiv; simp at hcard

/-- Repaired Remark 2.2(2): two `T0` sober spaces with order-isomorphic closed-set lattices are
homeomorphic. -/
theorem homeomorph_of_closedsOrderIso_of_sober [T0Space X] [QuasiSober X]
    [T0Space Y] [QuasiSober Y] (hiso : Nonempty (Closeds X ≃o Closeds Y)) : Nonempty (X ≃ₜ Y) :=
  let ⟨e⟩ := hiso
  ⟨(sobrificationHomeomorphOfSober X).trans
    ((homeomorphHullKernelIrrOfClosedsOrderIso e).trans (sobrificationHomeomorphOfSober Y).symm)⟩

private def closedsOrderIsoOfHomeomorph (e : X ≃ₜ Y) : Closeds X ≃o Closeds Y where
  toFun A := ⟨e '' (A : Set X), e.isClosedMap _ A.isClosed⟩
  invFun B := ⟨e ⁻¹' (B : Set Y), B.isClosed.preimage e.continuous⟩
  left_inv A := Closeds.ext (by simp)
  right_inv B := Closeds.ext (by simp)
  map_rel_iff' := fun {_ _} ↦ Set.image_subset_image_iff e.injective

private theorem isSobrification_of_homeomorph_hullKernelIrr (e : HullKernelIrr X ≃ₜ Y) :
    IsSobrification X Y ((⟨e, e.continuous⟩ : C(HullKernelIrr X, Y)).comp (sobrificationMap X)) :=
  by
    have : T0Space (HullKernelIrr X) := hullKernelIrr_t0Space X
    have : QuasiSober (HullKernelIrr X) := hullKernelIrr_quasiSober X
    let eC : C(HullKernelIrr X, Y) := ⟨e, e.continuous⟩
    let eSC : C(Y, HullKernelIrr X) := ⟨e.symm, e.symm.continuous⟩
    refine isSobrification_iff.mpr
      ⟨t0Space_of_homeomorph e, quasiSober_of_homeomorph e, fun _ _ _ _ f ↦ ?_⟩
    obtain ⟨g, hg, huniq⟩ := existsUnique_lift_hullKernelIrr f
    refine ⟨g.comp eSC, ContinuousMap.ext fun x ↦ by simpa [eC, eSC] using DFunLike.congr_fun hg x,
      fun g' hg' ↦ ?_⟩
    have hcomp := huniq (g'.comp eC)
      (ContinuousMap.ext fun x ↦ by simpa [eC] using DFunLike.congr_fun hg' x)
    exact ContinuousMap.ext fun y ↦ by simpa [eC, eSC] using DFunLike.congr_fun hcomp (e.symm y)

/-- Remark 2.2(3): a `T0` sober space `Y` is a sobrification of `X` iff `Closeds X ≃o Closeds Y`.
-/
theorem exists_isSobrification_iff_closedsOrderIso [T0Space Y] [QuasiSober Y] :
    (∃ η : C(X, Y), IsSobrification X Y η) ↔ Nonempty (Closeds X ≃o Closeds Y) :=
  ⟨fun ⟨_, hη⟩ ↦ let ⟨e⟩ := homeomorph_hullKernelIrr_of_isSobrification hη
      ⟨(hullKernelIrr_closedsOrderIso X).trans (closedsOrderIsoOfHomeomorph e)⟩,
    fun ⟨e⟩ ↦
      let ψ : HullKernelIrr X ≃ₜ Y :=
        (homeomorphHullKernelIrrOfClosedsOrderIso e).trans (sobrificationHomeomorphOfSober Y).symm
      ⟨(⟨ψ, ψ.continuous⟩ : C(HullKernelIrr X, Y)).comp (sobrificationMap X),
        isSobrification_of_homeomorph_hullKernelIrr ψ⟩⟩

/-- Remark 2.2(3) in terms of open-set lattices: a `T0` sober space `Y` is a sobrification of `X`
iff `Opens X ≃o Opens Y`. -/
theorem exists_isSobrification_iff_opensOrderIso [T0Space Y] [QuasiSober Y] :
    (∃ η : C(X, Y), IsSobrification X Y η) ↔ Nonempty (Opens X ≃o Opens Y) := by
  rw [exists_isSobrification_iff_closedsOrderIso]
  exact ⟨fun ⟨e⟩ ↦ ⟨opensOrderIsoOfClosedsOrderIso e⟩,
    fun ⟨e⟩ ↦ ⟨closedsOrderIsoOfOpensOrderIso e⟩⟩

end Remark22

/-! ### Remark 2.3: Characterization of Scott sobrifiability -/

section Remark23

variable {X : Type u} [TopologicalSpace X]

/-- Every hull-kernel closed set `hullKernelClosed A` is Scott closed in `IrreducibleCloseds X`. -/
theorem isScottClosed_hullKernelClosed (A : Closeds X) :
    @IsClosed (IrreducibleCloseds X) (Topology.scott (IrreducibleCloseds X) Set.univ)
      (hullKernelClosed A) := by
  let _ : TopologicalSpace (IrreducibleCloseds X) := Topology.scott (IrreducibleCloseds X) Set.univ
  have : Topology.IsScott (IrreducibleCloseds X) Set.univ := ⟨rfl⟩
  rw [Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
  refine ⟨fun _ _ hGF hFA ↦ mem_hullKernelClosed_iff.mpr
      (Subset.trans hGF (mem_hullKernelClosed_iff.mp hFA)),
    fun _ hDsub hDne hDdir _ hu ↦ ?_⟩
  obtain ⟨v, hv_coe, hv_lub, _⟩ := isLUB_irreducibleCloseds_of_directed hDne hDdir
  rw [hu.unique hv_lub, mem_hullKernelClosed_iff, hv_coe]
  exact closure_minimal (iUnion₂_subset fun _ hFD ↦ mem_hullKernelClosed_iff.mp (hDsub hFD))
    A.isClosed

/-- If `HullKernelIrr X` is homeomorphic to `WithScott P` for some partial order `P` (in any
universe), then every Scott closed subset of `IrreducibleCloseds X` equals `hullKernelClosed A`.
-/
theorem isScottSobrifiable_of_homeomorph_withScott {P : Type v} [PartialOrder P]
    (e : HullKernelIrr X ≃ₜ WithScott P) :
    ∀ ℱ : Set (IrreducibleCloseds X),
      @IsClosed (IrreducibleCloseds X) (Topology.scott (IrreducibleCloseds X) Set.univ) ℱ →
        ∃ A : Closeds X, ℱ = hullKernelClosed A := by
  let φ : IrreducibleCloseds X ≃o WithScott P :=
    { toEquiv := HullKernelIrr.equiv.trans e.toEquiv
      map_rel_iff' := fun {F G} ↦ by
        have hspec := homeomorph_specializes_iff e (x := ⟨G⟩) (y := ⟨F⟩)
        rw [withScott_specializes_iff, hullKernelIrr_specializes_iff] at hspec
        simpa [Equiv.trans_apply, HullKernelIrr.equiv_apply] using hspec }
  intro ℱ hℱ
  let _ : TopologicalSpace (IrreducibleCloseds X) := Topology.scott (IrreducibleCloseds X) Set.univ
  have : Topology.IsScott (IrreducibleCloseds X) Set.univ := ⟨rfl⟩
  have hScl : IsClosed (φ.symm ⁻¹' ℱ) :=
    Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mpr (scottClosed_preimage_orderIso
      φ.symm (Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp hℱ))
  have hpre : e ⁻¹' (φ.symm ⁻¹' ℱ) = HullKernelIrr.ofHull ⁻¹' ℱ := by ext F; simp [φ]
  obtain ⟨A, hA⟩ := HullKernelIrr.isClosed_iff.mp (hpre ▸ hScl.preimage e.continuous)
  exact ⟨A, by ext F; simpa using Set.ext_iff.mp hA ⟨F⟩⟩

/-- Remark 2.3: a topological space `X` is Scott sobrifiable iff every Scott closed subset of
`IrreducibleCloseds X` equals `hullKernelClosed A` for some `A : Closeds X`. -/
theorem isScottSobrifiable_iff_forall_scottClosed :
    IsScottSobrifiable X ↔
      ∀ ℱ : Set (IrreducibleCloseds X),
        @IsClosed (IrreducibleCloseds X) (Topology.scott (IrreducibleCloseds X) Set.univ) ℱ →
          ∃ A : Closeds X, ℱ = hullKernelClosed A := by
  constructor
  · intro hS
    obtain ⟨_, _, _, _, hη⟩ := isScottSobrifiable_iff.mp hS
    obtain ⟨e⟩ := homeomorph_hullKernelIrr_of_isSobrification hη
    exact isScottSobrifiable_of_homeomorph_withScott e
  · intro h
    let _ : Order.IsDirectedComplete (IrreducibleCloseds X) :=
      isDirectedComplete_irreducibleCloseds X
    let eqv : HullKernelIrr X ≃ WithScott (IrreducibleCloseds X) :=
      HullKernelIrr.equiv.symm.trans WithScott.toScott
    let e : HullKernelIrr X ≃ₜ WithScott (IrreducibleCloseds X) :=
      { toEquiv := eqv
        continuous_toFun := continuous_iff_isClosed.mpr fun S hS ↦ by
          let _ : TopologicalSpace (IrreducibleCloseds X) :=
            Topology.scott (IrreducibleCloseds X) Set.univ
          have : Topology.IsScott (IrreducibleCloseds X) Set.univ := ⟨rfl⟩
          have hS' : IsClosed (WithScott.toScott ⁻¹' S) :=
            Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mpr
              (scottClosed_preimage_orderIso (toScottOrderIso (IrreducibleCloseds X))
                (Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp hS))
          obtain ⟨A, hA⟩ := h _ hS'
          have hpre : eqv.toFun ⁻¹' S = HullKernelIrr.ofHull ⁻¹' hullKernelClosed A := by
            ext F; simpa [eqv] using Set.ext_iff.mp hA F.ofHull
          exact hpre ▸ HullKernelIrr.isClosed_iff.mpr ⟨A, rfl⟩
        continuous_invFun := continuous_iff_isClosed.mpr fun T hT ↦ by
          obtain ⟨A, rfl⟩ := HullKernelIrr.isClosed_iff.mp hT
          let _ : TopologicalSpace (IrreducibleCloseds X) :=
            Topology.scott (IrreducibleCloseds X) Set.univ
          have : Topology.IsScott (IrreducibleCloseds X) Set.univ := ⟨rfl⟩
          have hpre : eqv.invFun ⁻¹' (HullKernelIrr.ofHull ⁻¹' hullKernelClosed A) =
              (toScottOrderIso (IrreducibleCloseds X)).symm ⁻¹' hullKernelClosed A := by
            ext F
            change (HullKernelIrr.equiv (WithScott.ofScott F)).ofHull ∈ hullKernelClosed A ↔
              WithScott.ofScott F ∈ hullKernelClosed A
            rw [HullKernelIrr.equiv_apply]
          rw [hpre, Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
          exact scottClosed_preimage_orderIso (toScottOrderIso (IrreducibleCloseds X)).symm
            (Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp
              (isScottClosed_hullKernelClosed A)) }
    exact isScottSobrifiable_iff.mpr ⟨IrreducibleCloseds X, inferInstance, inferInstance,
      (⟨e, e.continuous⟩ : C(HullKernelIrr X, WithScott (IrreducibleCloseds X))).comp
        (sobrificationMap X),
      isSobrification_of_homeomorph_hullKernelIrr e⟩

end Remark23

/-! ### Remark 2.4 & Lemma 2.5: d-spaces and directed suprema of principal closures -/

section Remark24AndLemma25

/-- Remark 2.4(1): every quasi-sober space is a d-space. -/
theorem isDSpace_of_quasiSober (X : Type u) [TopologicalSpace X] [QuasiSober X] :
    TopologicalSpace.IsDSpace X := by
  have : TopologicalSpace.IsWellFilteredSpace X :=
    TopologicalSpace.IsWellFilteredSpace.of_quasiSober
  exact TopologicalSpace.IsDSpace.of_isWellFilteredSpace

/-- Remark 2.4(2): the Scott space `WithScott P` of any dcpo `P` is a d-space. -/
theorem isDSpace_withScott (P : Type u) [PartialOrder P] [Order.IsDirectedComplete P] :
    TopologicalSpace.IsDSpace (WithScott P) := by
  rw [TopologicalSpace.isDSpace_iff]
  intro D hD
  have hDdir : DirectedOn (· ≤ ·) D := fun a ha b hb ↦ by
    obtain ⟨c, hc, hca, hcb⟩ := hD.directedOn a ha b hb
    exact ⟨c, hc, withScott_specializes_iff.mp hca, withScott_specializes_iff.mp hcb⟩
  obtain ⟨x, hx⟩ := Order.IsDirectedComplete.exists_isLUB hD.nonempty hDdir
  refine ⟨x, le_antisymm (closure_minimal (singleton_subset_iff.mpr ?_) isClosed_closure)
    (closure_minimal (fun _ hd ↦ by rw [Topology.IsScott.closure_singleton, mem_Iic]; exact hx.1 hd)
      isClosed_closure)⟩
  exact (Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp
    (isClosed_closure (s := D))).2 subset_closure hD.nonempty hDdir hx

/-- Remark 2.4(3): in a d-space, every closed set is Scott closed in the specialization poset. -/
theorem isScottClosed_of_isClosed_of_isDSpace {X : Type u} [TopologicalSpace X]
    [TopologicalSpace.IsDSpace X] {F : Set X} (hF : IsClosed F) :
    @IsClosed (Specialization X) (Topology.scott (Specialization X) Set.univ)
      (Specialization.ofEquiv ⁻¹' F) := by
  have hopen := (TopologicalSpace.isDSpace_iff_isDirectedComplete_and_isOpen_scott.mp
    ‹TopologicalSpace.IsDSpace X›).2 Fᶜ hF.isOpen_compl
  let _ : TopologicalSpace (Specialization X) := Topology.scott (Specialization X) Set.univ
  exact isOpen_compl_iff.mp hopen

/-- Lemma 2.5: in a d-space `X`, if `D` is a nonempty directed subset of `Specialization X` with
supremum `x`, then `principalIrreducibleClosed (ofEquiv x)` is the supremum of
`{principalIrreducibleClosed (ofEquiv y) | y ∈ D}` in `IrreducibleCloseds X`. -/
theorem lemma_2_5_sup_directed_points {X : Type u} [TopologicalSpace X]
    [TopologicalSpace.IsDSpace X] {D : Set (Specialization X)} {x : Specialization X}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (hlub : IsLUB D x) :
    IsLUB
      ((fun y : Specialization X ↦ principalIrreducibleClosed (Specialization.ofEquiv y)) '' D)
      (principalIrreducibleClosed (Specialization.ofEquiv x)) := by
  refine ⟨?_, fun G hG ↦ ?_⟩
  · rintro _ ⟨_, hyD, rfl⟩
    exact principalIrreducibleClosed_le_iff.mpr
      (Specialization.ofEquiv_specializes_ofEquiv.mpr (hlub.1 hyD))
  let _ : TopologicalSpace (Specialization X) := Topology.scott (Specialization X) Set.univ
  have : Topology.IsScott (Specialization X) Set.univ := ⟨rfl⟩
  have hDsub : D ⊆ Specialization.ofEquiv ⁻¹' (G : Set X) := fun _ hyD ↦
    hG (mem_image_of_mem _ hyD) (subset_closure (mem_singleton _))
  have hxG := (Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp
    (isScottClosed_of_isClosed_of_isDSpace G.isClosed)).2 hDsub hne hdir hlub
  exact closure_minimal (singleton_subset_iff.mpr hxG) G.isClosed

/-- Specialization of Lemma 2.5 to `WithScott P`: if `D ⊆ P` is nonempty and directed with
supremum `x`, then `scottPrincipalClosed x` is the supremum of `scottPrincipalClosed '' D` in
`IrreducibleCloseds (WithScott P)`. -/
theorem isLUB_scottPrincipalClosed_of_directed {P : Type u} [PartialOrder P]
    {D : Set P} {x : P} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (hlub : IsLUB D x) :
    IsLUB (scottPrincipalClosed '' D) (scottPrincipalClosed x) := by
  refine ⟨by rintro _ ⟨_, hyD, rfl⟩; exact scottPrincipalClosed_le_iff.mpr (hlub.1 hyD),
    fun G hG ↦ ?_⟩
  have hGcl := Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp G.isClosed
  have himg_sub : (toScottOrderIso P) '' D ⊆ (G : Set (WithScott P)) := by
    rintro _ ⟨y, hyD, rfl⟩
    have hmem : WithScott.toScott y ∈ (scottPrincipalClosed y : Set (WithScott P)) := by
      rw [coe_scottPrincipalClosed]; exact le_rfl
    exact hG (mem_image_of_mem _ hyD) hmem
  have hxG : WithScott.toScott x ∈ (G : Set (WithScott P)) :=
    hGcl.2 himg_sub (hne.image _) (directedOn_image_orderIso (toScottOrderIso P) hdir)
      (isLUB_image_orderIso (toScottOrderIso P) hlub)
  change (scottPrincipalClosed x : Set (WithScott P)) ⊆ (G : Set (WithScott P))
  rw [coe_scottPrincipalClosed]
  exact fun _ hz ↦ hGcl.1 hz hxG

/-- In `Closeds (WithScott P)`, `irrToCloseds (scottPrincipalClosed x)` is the supremum of
`{irrToCloseds (scottPrincipalClosed y) | y ∈ D}` for a nonempty directed `D` with LUB `x`. -/
theorem irrToCloseds_scottPrincipalClosed_eq_sSup_of_directed {P : Type u} [PartialOrder P]
    {D : Set P} {x : P} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (hlub : IsLUB D x) :
    irrToCloseds (scottPrincipalClosed x) =
      sSup ((fun y : P ↦ irrToCloseds (scottPrincipalClosed y)) '' D) := by
  have hD'dir : DirectedOn (· ≤ ·) (scottPrincipalClosed '' D) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hac, hbc⟩ := hdir a ha b hb
    exact ⟨_, mem_image_of_mem _ hc, scottPrincipalClosed_le_iff.mpr hac,
      scottPrincipalClosed_le_iff.mpr hbc⟩
  obtain ⟨_, _, hulub, husup⟩ := isLUB_irreducibleCloseds_of_directed (hne.image _) hD'dir
  rw [← hulub.unique (isLUB_scottPrincipalClosed_of_directed hne hdir hlub), husup, Set.image_image]

end Remark24AndLemma25

/-! ### Bounded sobriety, Lemma 3.1, Theorem 3.2, and Remark 3.7 -/

section Section3Prelims

/-- Every `T0` sober space is bounded-sober. -/
theorem isBoundedSober_of_quasiSober {X : Type u} [TopologicalSpace X] [T0Space X]
    [QuasiSober X] : IsBoundedSober X :=
  isBoundedSober_iff.mpr ⟨inferInstance, fun F _ ↦
    let ⟨x, hx⟩ := QuasiSober.sober F.isIrreducible F.isClosed; ⟨x, hx.symm⟩⟩

/-- If every proper nonempty irreducible closed subset of a `T0` space `X` is the closure of a
point, then `X` is bounded-sober (`lmc-zhao-xu_version_3.tex:215`). -/
theorem isBoundedSober_of_proper_irreducible {X : Type u} [TopologicalSpace X] [T0Space X]
    (h : ∀ F : IrreducibleCloseds X, (F : Set X) ≠ Set.univ →
      ∃ x : X, (F : Set X) = closure ({x} : Set X)) : IsBoundedSober X :=
  isBoundedSober_iff.mpr ⟨inferInstance, fun F ⟨a, ha⟩ ↦ by
    by_cases huniv : (F : Set X) = Set.univ
    · exact ⟨a, le_antisymm ha (huniv ▸ subset_univ _)⟩
    · exact h F huniv⟩

/-- Lemma 3.1: for a bounded-sober dcpo `P`, `WithScott P` is Scott sobrifiable iff `WithScott P`
is sober. -/
theorem lemma_3_1_scottSobrifiable_iff_sober {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] (hB : IsBoundedSober (WithScott P)) :
    IsScottSobrifiable (WithScott P) ↔ QuasiSober (WithScott P) := by
  constructor
  · intro hS; by_contra hnot
    rw [quasiSober_iff_forall_principalIrreducibleClosed] at hnot; push Not at hnot
    obtain ⟨F, hF⟩ := hnot
    let ℱ : Set (IrreducibleCloseds (WithScott P)) :=
      {G | ∃ x : P, WithScott.toScott x ∈ (F : Set (WithScott P)) ∧ G = scottPrincipalClosed x}
    have hFcl := Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp F.isClosed
    have hℱcl : @IsClosed (IrreducibleCloseds (WithScott P))
        (Topology.scott (IrreducibleCloseds (WithScott P)) Set.univ) ℱ := by
      let _ : TopologicalSpace (IrreducibleCloseds (WithScott P)) :=
        Topology.scott (IrreducibleCloseds (WithScott P)) Set.univ
      have : Topology.IsScott (IrreducibleCloseds (WithScott P)) Set.univ := ⟨rfl⟩
      rw [Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
      refine ⟨?_, ?_⟩
      · rintro _ G₁ hG₁₂ ⟨x, hxF, rfl⟩
        obtain ⟨y, hy⟩ := (isBoundedSober_iff.mp hB).2 G₁ ⟨WithScott.toScott x, by
          rw [Topology.IsScott.closure_singleton, ← coe_scottPrincipalClosed]; exact hG₁₂⟩
        refine ⟨WithScott.ofScott y, ?_, IrreducibleCloseds.ext (by
          rw [hy, coe_scottPrincipalClosed, Topology.IsScott.closure_singleton,
            WithScott.toScott_ofScott])⟩
        have hyG₁ : y ∈ (G₁ : Set (WithScott P)) := hy ▸ subset_closure (mem_singleton y)
        have hmem : y ∈ (scottPrincipalClosed x : Set (WithScott P)) := hG₁₂ hyG₁
        rw [coe_scottPrincipalClosed, mem_Iic] at hmem
        simpa using hFcl.1 hmem hxF
      · intro 𝒟 h𝒟sub h𝒟ne h𝒟dir U hUlub
        let D : Set P := {x : P | scottPrincipalClosed x ∈ 𝒟}
        have himg : scottPrincipalClosed '' D = 𝒟 := by
          ext G; exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
            fun hG ↦ by obtain ⟨x, _, rfl⟩ := h𝒟sub hG; exact ⟨x, hG, rfl⟩⟩
        have hDne : D.Nonempty := by
          obtain ⟨G, hG⟩ := h𝒟ne; obtain ⟨x, _, rfl⟩ := h𝒟sub hG; exact ⟨x, hG⟩
        have hDdir : DirectedOn (· ≤ ·) D := fun _ hx₁ _ hx₂ ↦ by
          obtain ⟨G, hG𝒟, h₁G, h₂G⟩ := h𝒟dir _ hx₁ _ hx₂
          obtain ⟨x₃, _, rfl⟩ := h𝒟sub hG𝒟
          exact ⟨x₃, hG𝒟, scottPrincipalClosed_le_iff.mp h₁G, scottPrincipalClosed_le_iff.mp h₂G⟩
        obtain ⟨u, hulub⟩ := Order.IsDirectedComplete.exists_isLUB hDne hDdir
        have hUeq : U = scottPrincipalClosed u :=
          hUlub.unique (himg ▸ isLUB_scottPrincipalClosed_of_directed hDne hDdir hulub)
        have hsub : (toScottOrderIso P) '' D ⊆ (F : Set (WithScott P)) := by
          rintro _ ⟨_, hxD, rfl⟩; obtain ⟨_, hyF, heq⟩ := h𝒟sub hxD
          rwa [scottPrincipalClosed_inj.mp heq]
        exact ⟨u, hFcl.2 hsub (hDne.image _) (directedOn_image_orderIso (toScottOrderIso P) hDdir)
          (isLUB_image_orderIso (toScottOrderIso P) hulub), hUeq⟩
    obtain ⟨B, hBℱ⟩ := isScottSobrifiable_iff_forall_scottClosed.mp hS ℱ hℱcl
    have hFB : (F : Set (WithScott P)) ⊆ (B : Set (WithScott P)) := fun z hzF ↦ by
      have hmem : scottPrincipalClosed (WithScott.ofScott z) ∈ ℱ :=
        ⟨WithScott.ofScott z, by simpa using hzF, rfl⟩
      rw [hBℱ, mem_hullKernelClosed_iff] at hmem
      exact hmem (by rw [coe_scottPrincipalClosed, WithScott.toScott_ofScott]; exact le_rfl)
    obtain ⟨x, _, hxF⟩ := hBℱ ▸ mem_hullKernelClosed_iff.mpr hFB
    exact hF (WithScott.toScott x) (IrreducibleCloseds.ext (by
      rw [hxF, coe_scottPrincipalClosed, coe_principalIrreducibleClosed,
        Topology.IsScott.closure_singleton]))
  · intro hSob
    have : T0Space (WithScott P) := t0Space_withScott P
    exact isScottSobrifiable_iff.mpr ⟨P, inferInstance, inferInstance, ContinuousMap.id _,
      isSobrification_iff.mpr ⟨inferInstance, hSob,
        fun _ _ _ _ f ↦ ⟨f, rfl, fun _ hg ↦ by simpa using hg⟩⟩⟩

/-- Theorem 3.2: if `P` is a sober poset (automatically a dcpo) and `Q` is a bounded-sober dcpo
with `Closeds (WithScott P) ≃o Closeds (WithScott Q)`, then `P ≃o Q`. -/
theorem theorem_3_2_sober_boundedSober_iso {P : Type u} {Q : Type v}
    [PartialOrder P] [PartialOrder Q] [Order.IsDirectedComplete Q]
    (hP : QuasiSober (WithScott P)) (hQ : IsBoundedSober (WithScott Q))
    (hiso : Nonempty (Closeds (WithScott P) ≃o Closeds (WithScott Q))) : Nonempty (P ≃o Q) := by
  have : T0Space (WithScott P) := t0Space_withScott P
  have : T0Space (WithScott Q) := t0Space_withScott Q
  have : QuasiSober (WithScott P) := hP
  obtain ⟨e⟩ := hiso
  let φ : HullKernelIrr (WithScott Q) ≃ₜ WithScott P :=
    (homeomorphHullKernelIrrOfClosedsOrderIso e.symm).trans
      (sobrificationHomeomorphOfSober (WithScott P)).symm
  have hQscott : IsScottSobrifiable (WithScott Q) :=
    isScottSobrifiable_iff_forall_scottClosed.mpr (isScottSobrifiable_of_homeomorph_withScott φ)
  have : QuasiSober (WithScott Q) := (lemma_3_1_scottSobrifiable_iff_sober hQ).mp hQscott
  obtain ⟨h⟩ := homeomorph_of_closedsOrderIso_of_sober ⟨e⟩
  exact ⟨orderIsoOfWithScottHomeomorph h⟩

/-- Remark 3.7(i): any subset of a dcpo closed under directed suprema is itself a dcpo. -/
theorem isDirectedComplete_subtype_of_dirSupClosed {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] {A : Set P} (hAdir : DirSupClosed A) :
    Order.IsDirectedComplete A := by
  refine ⟨fun D hDne hDdir ↦ ?_⟩
  have hdir' : DirectedOn (· ≤ ·) (Subtype.val '' D) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
    exact ⟨c.1, mem_image_of_mem _ hc, hac, hbc⟩
  obtain ⟨u, hulub⟩ := Order.IsDirectedComplete.exists_isLUB (hDne.image _) hdir'
  have huA : u ∈ A := hAdir (by rintro _ ⟨a, _, rfl⟩; exact a.2) (hDne.image _) hdir' hulub
  exact ⟨⟨u, huA⟩, fun _ ha ↦ hulub.1 (mem_image_of_mem _ ha),
    fun _ hw ↦ hulub.2 (by rintro _ ⟨_, ha, rfl⟩; exact hw ha)⟩

/-- Remark 3.7(i): any Scott closed subset `A` of a dcpo `P` is a dcpo. -/
theorem isDirectedComplete_subtype_of_isClosed {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] {A : Set P} (hA : IsClosed (WithScott.toScott '' A)) :
    Order.IsDirectedComplete A :=
  isDirectedComplete_subtype_of_dirSupClosed (isClosed_withScott_iff_order.mp hA).2

/-- Remark 3.7(ii) (order-theoretic form): for a Scott closed subset `A` of a dcpo `P`, a subset
`B ⊆ A` is Scott closed in `A` iff `Subtype.val '' B` is Scott closed in `P`. -/
theorem isScottClosed_subtype_iff {P : Type u} [PartialOrder P] [Order.IsDirectedComplete P]
    {A : Set P} (hAlow : IsLowerSet A) (hAdir : DirSupClosed A) (B : Set A) :
    (IsLowerSet B ∧ DirSupClosed B) ↔
      (IsLowerSet (Subtype.val '' B) ∧ DirSupClosed (Subtype.val '' B)) := by
  constructor
  · rintro ⟨hBlow, hBdir⟩
    refine ⟨by rintro _ x hxy ⟨b, hbB, rfl⟩; exact ⟨⟨x, hAlow hxy b.2⟩, hBlow hxy hbB, rfl⟩,
      fun D hDsub hDne hDdir u hu ↦ ?_⟩
    have hDA : D ⊆ A := hDsub.trans (by rintro _ ⟨b, _, rfl⟩; exact b.2)
    have huA : u ∈ A := hAdir hDA hDne hDdir hu
    let D' : Set A := Subtype.val ⁻¹' D
    have hD'ne : D'.Nonempty := let ⟨d, hd⟩ := hDne; ⟨⟨d, hDA hd⟩, hd⟩
    have hD'dir : DirectedOn (· ≤ ·) D' := fun a ha b hb ↦ by
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a.1 ha b.1 hb; exact ⟨⟨c, hDA hc⟩, hc, hac, hbc⟩
    have hD'sub : D' ⊆ B := fun _ ha ↦ by
      obtain ⟨_, hbB, hba⟩ := hDsub ha; rwa [Subtype.ext hba.symm]
    exact ⟨⟨u, huA⟩, hBdir hD'sub hD'ne hD'dir
      ⟨fun _ ha ↦ hu.1 ha, fun _ hw ↦ hu.2 fun d hd ↦ hw (a := ⟨d, hDA hd⟩) hd⟩, rfl⟩
  · rintro ⟨hBlow, hBdir⟩
    refine ⟨fun _ _ hab hbB ↦ by
        obtain ⟨_, hcB, hca⟩ := hBlow hab (mem_image_of_mem Subtype.val hbB)
        rwa [Subtype.ext hca.symm],
      fun D hDsub hDne hDdir u hu ↦ ?_⟩
    have hdir' : DirectedOn (· ≤ ·) (Subtype.val '' D) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨c.1, mem_image_of_mem _ hc, hac, hbc⟩
    obtain ⟨v, hvlub⟩ := Order.IsDirectedComplete.exists_isLUB (hDne.image _) hdir'
    have hv_le : v ≤ u.1 := hvlub.2 (by rintro _ ⟨_, ha, rfl⟩; exact hu.1 ha)
    have hu_le : u ≤ ⟨v, hAlow hv_le u.2⟩ := hu.2 fun _ ha ↦ hvlub.1 (mem_image_of_mem _ ha)
    have huv : u.1 = v := le_antisymm hu_le hv_le
    obtain ⟨_, hbB, hbu⟩ := hBdir (image_mono hDsub) (hDne.image _) hdir' (huv ▸ hvlub)
    rwa [Subtype.ext hbu.symm]

/-- Remark 3.7(ii) (topological form): for a Scott closed subset `A` of a dcpo `P`, a subset
`B ⊆ A` is Scott closed in `WithScott A` iff `Subtype.val '' B` is Scott closed in `WithScott P`.
-/
theorem isClosed_withScott_subtype_iff {P : Type u} [PartialOrder P] [Order.IsDirectedComplete P]
    {A : Set P} (hA : IsClosed (WithScott.toScott '' A)) (B : Set A) :
    IsClosed (WithScott.toScott '' B) ↔ IsClosed (WithScott.toScott '' (Subtype.val '' B)) := by
  have ⟨hAlow, hAdir⟩ := isClosed_withScott_iff_order.mp hA
  rw [isClosed_withScott_iff_order, isClosed_withScott_iff_order]
  exact isScottClosed_subtype_iff hAlow hAdir B

/-- Remark 3.7(ii): for any `A : Closeds (WithScott P)` of a dcpo `P`, the Scott closed-set lattice
of the sub-dcpo `A` is order-isomorphic to the principal ideal `Set.Iic A` in
`Closeds (WithScott P)`. -/
def closedsWithScottSubtypeOrderIso {P : Type u} [PartialOrder P] [Order.IsDirectedComplete P]
    (A : Closeds (WithScott P)) :
    Closeds (WithScott {x : P // WithScott.toScott x ∈ (A : Set (WithScott P))}) ≃o
      Set.Iic A := by
  let A₀ : Set P := {x : P | WithScott.toScott x ∈ (A : Set (WithScott P))}
  have hA₀cl : IsClosed (WithScott.toScott '' A₀) := by
    have heq : WithScott.toScott '' A₀ = (A : Set (WithScott P)) := by
      ext z; exact ⟨by rintro ⟨_, hx, rfl⟩; exact hx,
        fun hz ↦ ⟨WithScott.ofScott z, by simpa [A₀] using hz, WithScott.toScott_ofScott z⟩⟩
    exact heq ▸ A.isClosed
  refine
    { toFun := fun B ↦
        ⟨⟨WithScott.toScott '' (Subtype.val '' (WithScott.toScott ⁻¹' (B : Set (WithScott A₀)))),
          (isClosed_withScott_subtype_iff hA₀cl _).mp (by
            rw [WithScott.toScott.image_preimage]; exact B.isClosed)⟩,
          by rintro _ ⟨_, ⟨b, _, rfl⟩, rfl⟩; exact b.2⟩
      invFun := fun C ↦
        ⟨WithScott.toScott '' {a : A₀ | WithScott.toScott a.1 ∈ (C.1 : Set (WithScott P))},
          (isClosed_withScott_subtype_iff hA₀cl _).mpr (by
            have heq : WithScott.toScott ''
                (Subtype.val '' {a : A₀ | WithScott.toScott a.1 ∈ (C.1 : Set (WithScott P))}) =
                (C.1 : Set (WithScott P)) := by
              ext z; refine ⟨by rintro ⟨_, ⟨_, ha, rfl⟩, rfl⟩; exact ha, fun hz ↦ ?_⟩
              have hzA : WithScott.ofScott z ∈ A₀ := by simpa [A₀] using C.2 hz
              exact ⟨WithScott.ofScott z, ⟨⟨WithScott.ofScott z, hzA⟩, by simpa using hz, rfl⟩,
                WithScott.toScott_ofScott z⟩
            rw [heq]; exact C.1.isClosed)⟩
      left_inv := fun B ↦ by
        ext z; simp only [Closeds.coe_mk, mem_image, mem_preimage]
        constructor
        · rintro ⟨_, ⟨_, ⟨_, hb, rfl⟩, hab⟩, rfl⟩
          rwa [Subtype.ext (WithScott.toScott_inj.mp hab.symm)]
        · intro hz
          exact ⟨WithScott.ofScott z, ⟨(WithScott.ofScott z).1,
            ⟨WithScott.ofScott z, by simpa using hz, rfl⟩, rfl⟩, WithScott.toScott_ofScott z⟩
      right_inv := fun C ↦ Subtype.ext (by
        ext z; simp only [Closeds.coe_mk, mem_image, mem_preimage]
        constructor
        · rintro ⟨_, ⟨_, ⟨_, hb, hab⟩, rfl⟩, rfl⟩
          rwa [WithScott.toScott_inj.mp hab.symm]
        · intro hz
          let a : A₀ := ⟨WithScott.ofScott z, by simpa [A₀] using C.2 hz⟩
          have haC : a ∈ {a : A₀ | WithScott.toScott a.1 ∈ (C.1 : Set (WithScott P))} := by
            change WithScott.toScott (WithScott.ofScott z) ∈ (C.1 : Set (WithScott P))
            simpa using hz
          exact ⟨a.1, ⟨a, ⟨a, haC, rfl⟩, rfl⟩, WithScott.toScott_ofScott z⟩)
      map_rel_iff' := fun {B₁ B₂} ↦ by
        change WithScott.toScott ''
            (Subtype.val '' (WithScott.toScott ⁻¹' (B₁ : Set (WithScott A₀)))) ⊆
          WithScott.toScott ''
            (Subtype.val '' (WithScott.toScott ⁻¹' (B₂ : Set (WithScott A₀)))) ↔
          (B₁ : Set (WithScott A₀)) ⊆ (B₂ : Set (WithScott A₀))
        rw [Set.image_subset_image_iff WithScott.toScott.injective,
          Set.image_subset_image_iff Subtype.val_injective]
        exact ⟨fun h z hz ↦ h (a := WithScott.ofScott z) (by simpa using hz), fun h _ ha ↦ h ha⟩ }

/-- Remark 3.7(ii) for a principal lower set `Set.Iic x`: `Closeds (WithScott (Set.Iic x))` is
order-isomorphic to `Set.Iic (irrToCloseds (scottPrincipalClosed x))`. -/
def closedsWithScottIicOrderIso {P : Type u} [PartialOrder P] [Order.IsDirectedComplete P]
    (x : P) :
    Closeds (WithScott (Set.Iic x)) ≃o Set.Iic (irrToCloseds (scottPrincipalClosed x)) := by
  let e : Set.Iic x ≃o {y : P // WithScott.toScott y ∈
      (irrToCloseds (scottPrincipalClosed x) : Set (WithScott P))} :=
    { toFun := fun a ↦ ⟨a.1, by rw [coe_irrToCloseds, coe_scottPrincipalClosed, mem_Iic]; exact a.2⟩
      invFun := fun a ↦ ⟨a.1, by
        have h : WithScott.toScott a.1 ∈ Set.Iic (WithScott.toScott x) := by
          simpa [coe_irrToCloseds, coe_scottPrincipalClosed] using a.2
        exact h⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact (closedsOrderIsoOfHomeomorph (withScottHomeomorphOfOrderIso e)).trans
    (closedsWithScottSubtypeOrderIso (irrToCloseds (scottPrincipalClosed x)))

end Section3Prelims

end Papers.arxiv_1709_03700
