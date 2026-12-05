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

public import Papers.arxiv_1709_03700.Preliminaries

/-!
# Appendix: Drake–Thron Representation Bases, `T_D` Spaces, and Closed-Set Uniqueness

This module formalizes the Appendix of Dongsheng Zhao and Luoshan Xu, *Uniqueness of directed
complete posets based on Scott closed set lattices* (`arXiv:1709.03700v4`, LMCS 14(2:10) 2018),
using standard Lean axioms:

- Lattice irreducibility in `Closeds X` (`isLatticeIrreducible_closeds_iff`), join-primality of
  lattice-irreducible elements in a `C`-lattice (`isLatticeIrreducible_le_sup_iff_of_isCLattice`),
  and representation-base structure (`isRepresentationBase_irr_of_isCLattice`,
  `stronglyIrreducible_subset_of_isRepresentationBase`,
  `isRepresentationBase_erase_of_not_stronglyIrreducible`, `RepBaseSpace`).
- Corollary A.1 (`appendix_cor_unique_representationBase_iff`): a `C`-lattice has a unique
  representation base iff every lattice-irreducible element is strongly irreducible.
- Fact A.2 (`appendix_fact_1_t0_unique_iff`, plus cross-universe
  `homeomorph_of_closedsOrderIso_of_stronglyIrreducible`): a `T0` space is uniquely determined
  among `T0` spaces by its closed-set lattice iff every irreducible closed set is strongly
  irreducible.
- `T_1 → T_D → T_0` (`isTDSpace_of_t1Space`, `t0Space_of_isTDSpace`) and Fact A.3
  (`appendix_fact_2_sober_and_tD_iff`): a `T0` space is sober and `T_D` iff every irreducible
  closed set is strongly irreducible (retaining the `[T0Space X]` hypothesis invoked in the
  source proof).
- Fact A.4 (`appendix_fact_3_unique_iff_sober_and_tD`): an arbitrary topological space `X` is
  uniquely determined among `T0` spaces by its closed-set lattice iff `X` is `T0`, sober, and
  `T_D`.
-/

public section

namespace Papers.arxiv_1709_03700

open Set Topology TopologicalSpace Order

universe u v

/-! ### Private order-isomorphism and homeomorphism transport helpers -/

section PrivateHelpers

private theorem ne_bot_of_isLatticeIrreducible {L : Type u} [CompleteLattice L] {a : L}
    (ha : IsLatticeIrreducible a) : a ≠ ⊥ := by
  intro hbot
  have h := (isLatticeIrreducible_iff.mp ha) ∅ finite_empty (fun _ hb ↦ False.elim hb)
  simp [hbot] at h

private theorem isLatticeIrreducible_of_orderIso {L₁ : Type u} {L₂ : Type v}
    [CompleteLattice L₁] [CompleteLattice L₂] (e : L₁ ≃o L₂) {a : L₁}
    (ha : IsLatticeIrreducible a) : IsLatticeIrreducible (e a) := by
  rw [isLatticeIrreducible_iff] at ha ⊢
  intro F hFfin hFlt hSup
  apply ha (e.symm '' F) (hFfin.image e.symm)
  · rintro _ ⟨b, hbF, rfl⟩
    simpa using e.symm.lt_iff_lt.mpr (hFlt b hbF)
  · rw [← map_sSup e.symm, hSup, e.symm_apply_apply]

private theorem isStronglyIrreducible_of_orderIso {L₁ : Type u} {L₂ : Type v}
    [CompleteLattice L₁] [CompleteLattice L₂] (e : L₁ ≃o L₂) {a : L₁}
    (ha : IsStronglyIrreducible a) : IsStronglyIrreducible (e a) := by
  rw [isStronglyIrreducible_iff] at ha ⊢
  intro S hSlt hSup
  apply ha (e.symm '' S)
  · rintro _ ⟨b, hbS, rfl⟩
    simpa using e.symm.lt_iff_lt.mpr (hSlt b hbS)
  · rw [← map_sSup e.symm, hSup, e.symm_apply_apply]

private theorem mem_irrToCloseds_principal {X : Type u} [TopologicalSpace X] {x y : X} :
    y ∈ irrToCloseds (principalIrreducibleClosed x) ↔ y ∈ closure ({x} : Set X) := by
  rw [← SetLike.mem_coe, coe_irrToCloseds, coe_principalIrreducibleClosed]

private theorem irrToCloseds_principal_le_iff {X : Type u} [TopologicalSpace X] {x : X}
    {A : Closeds X} :
    irrToCloseds (principalIrreducibleClosed x) ≤ A ↔ closure ({x} : Set X) ⊆ (A : Set X) := by
  rw [← SetLike.coe_subset_coe, coe_irrToCloseds, coe_principalIrreducibleClosed]

private theorem isIrreducible_irrToCloseds {X : Type u} [TopologicalSpace X]
    (F : IrreducibleCloseds X) : IsIrreducible (irrToCloseds F : Set X) := by
  rw [coe_irrToCloseds]
  exact F.isIrreducible

private theorem sSup_principalCloseds_eq {X : Type u} [TopologicalSpace X] (A : Closeds X) :
    sSup {C : Closeds X | ∃ x ∈ (A : Set X), C = irrToCloseds (principalIrreducibleClosed x)} =
      A := by
  refine le_antisymm (sSup_le ?_) (fun x hxA ↦ ?_)
  · rintro _ ⟨x, hxA, rfl⟩
    exact irrToCloseds_principal_le_iff.mpr
      (closure_minimal (singleton_subset_iff.mpr hxA) A.isClosed)
  · have hmem : irrToCloseds (principalIrreducibleClosed x) ∈
        {C : Closeds X | ∃ y ∈ (A : Set X), C = irrToCloseds (principalIrreducibleClosed y)} :=
      ⟨x, hxA, rfl⟩
    exact (le_sSup hmem) (mem_irrToCloseds_principal.mpr (subset_closure (mem_singleton x)))

private theorem t0Space_of_homeomorph_app {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) [T0Space X] : T0Space Y :=
  ⟨fun _ _ h ↦ e.symm.injective (T0Space.t0 (h.map e.symm.continuous))⟩

private theorem quasiSober_of_homeomorph_app {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) [QuasiSober X] : QuasiSober Y :=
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

private theorem quasiSober_of_stronglyIrreducible {X : Type u} [TopologicalSpace X]
    (hstrong : ∀ F : Closeds X, IsLatticeIrreducible F → IsStronglyIrreducible F) :
    QuasiSober X := by
  rw [quasiSober_iff_forall_principalIrreducibleClosed]
  intro F
  have hFirr : IsLatticeIrreducible (irrToCloseds F) :=
    (isIrreducible_iff_isLatticeIrreducible (irrToCloseds F)).mp (isIrreducible_irrToCloseds F)
  have hFstrong : IsStronglyIrreducible (irrToCloseds F) := hstrong (irrToCloseds F) hFirr
  let S : Set (Closeds X) :=
    {C : Closeds X | ∃ x ∈ (irrToCloseds F : Set X),
      C = irrToCloseds (principalIrreducibleClosed x)}
  have hSup : sSup S = irrToCloseds F := sSup_principalCloseds_eq (irrToCloseds F)
  have hex : ¬ ∀ C ∈ S, C < irrToCloseds F := fun hlt ↦
    (isStronglyIrreducible_iff.mp hFstrong) S hlt hSup
  push Not at hex
  obtain ⟨C, ⟨x, hxF, rfl⟩, hnotlt⟩ := hex
  have hle : irrToCloseds (principalIrreducibleClosed x) ≤ irrToCloseds F :=
    irrToCloseds_principal_le_iff.mpr
      (closure_minimal (singleton_subset_iff.mpr hxF) (irrToCloseds F).isClosed)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact False.elim (hnotlt hlt)
  · exact ⟨x, (irrToCloseds_inj.mp heq).symm⟩

end PrivateHelpers

/-! ### Lattice irreducibility in `Closeds X`, `C`-lattices, and representation bases -/

section CLatticeAndRepBase

/-- In the closed-set lattice `Closeds X` of a topological space `X`, `IsLatticeIrreducible F` is
equivalent to topological irreducibility `IsIrreducible (F : Set X)`. -/
theorem isLatticeIrreducible_closeds_iff {X : Type u} [TopologicalSpace X] (F : Closeds X) :
    IsLatticeIrreducible F ↔ IsIrreducible (F : Set X) :=
  (isIrreducible_iff_isLatticeIrreducible F).symm

/-- In a `C`-lattice `L`, every lattice-irreducible element `a` is join-prime:
`a ≤ x ⊔ y ↔ a ≤ x ∨ a ≤ y`. -/
theorem isLatticeIrreducible_le_sup_iff_of_isCLattice {L : Type u} [CompleteLattice L]
    (hL : IsCLattice L) {a : L} (ha : IsLatticeIrreducible a) (x y : L) :
    a ≤ x ⊔ y ↔ a ≤ x ∨ a ≤ y := by
  obtain ⟨X, _, ⟨e⟩⟩ := isCLattice_iff.mp hL
  have hea : IsIrreducible (e a : Set X) :=
    (isLatticeIrreducible_closeds_iff (e a)).mp (isLatticeIrreducible_of_orderIso e ha)
  constructor
  · intro h
    have he : e a ≤ e x ⊔ e y := by rw [← map_sup e]; exact e.monotone h
    rcases ((isIrreducible_iff_closeds_joinIrreducible (e a)).mp hea).2 (e x) (e y) he with
      h1 | h2
    · exact Or.inl (e.le_iff_le.mp h1)
    · exact Or.inr (e.le_iff_le.mp h2)
  · rintro (h | h)
    · exact h.trans le_sup_left
    · exact h.trans le_sup_right

/-- In any `C`-lattice `L`, the set of all lattice-irreducible elements forms a representation
base. -/
theorem isRepresentationBase_irr_of_isCLattice {L : Type u} [CompleteLattice L]
    (hL : IsCLattice L) : IsRepresentationBase {a : L | IsLatticeIrreducible a} := by
  rw [isRepresentationBase_iff]
  refine ⟨fun _ hb ↦ hb, fun a ↦ ?_⟩
  obtain ⟨X, _, ⟨e⟩⟩ := isCLattice_iff.mp hL
  let T : Set (Closeds X) :=
    {C : Closeds X | ∃ x ∈ (e a : Set X), C = irrToCloseds (principalIrreducibleClosed x)}
  refine ⟨e.symm '' T, ?_, ?_⟩
  · rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
    exact isLatticeIrreducible_of_orderIso e.symm
      ((isLatticeIrreducible_closeds_iff _).mpr
        (isIrreducible_irrToCloseds (principalIrreducibleClosed x)))
  · rw [← map_sSup e.symm, sSup_principalCloseds_eq (e a), e.symm_apply_apply]

/-- Every strongly irreducible element of a complete lattice belongs to every representation
base. -/
theorem stronglyIrreducible_subset_of_isRepresentationBase {L : Type u} [CompleteLattice L]
    {B : Set L} (hB : IsRepresentationBase B) {a : L} (ha : IsStronglyIrreducible a) : a ∈ B := by
  by_contra haB
  obtain ⟨S, hSB, hSup⟩ := (isRepresentationBase_iff.mp hB).2 a
  refine (isStronglyIrreducible_iff.mp ha) S (fun b hbS ↦ ?_) hSup
  have hle : b ≤ a := hSup ▸ le_sSup hbS
  have hne : b ≠ a := fun heq ↦ haB (heq ▸ hSB hbS)
  exact lt_of_le_of_ne hle hne

/-- Removing a lattice-irreducible element `a` that is not strongly irreducible from the set of
all lattice-irreducible elements of a `C`-lattice `L` still yields a representation base. -/
theorem isRepresentationBase_erase_of_not_stronglyIrreducible {L : Type u} [CompleteLattice L]
    (hL : IsCLattice L) {a : L} (_ha : IsLatticeIrreducible a) (hnot : ¬ IsStronglyIrreducible a) :
    IsRepresentationBase ({b : L | IsLatticeIrreducible b} \ {a}) := by
  have hfull := isRepresentationBase_irr_of_isCLattice hL
  rw [isStronglyIrreducible_iff] at hnot
  push Not at hnot
  obtain ⟨T, hTlt, hTSup⟩ := hnot
  choose S hSsub hSSup using fun t : L ↦ (isRepresentationBase_iff.mp hfull).2 t
  let U : Set L := ⋃ t ∈ T, S t
  have hUsub : U ⊆ {b : L | IsLatticeIrreducible b} \ {a} := by
    rintro b hbU
    rw [mem_iUnion₂] at hbU
    obtain ⟨t, htT, hbSt⟩ := hbU
    have hbt : b ≤ t := hSSup t ▸ le_sSup hbSt
    have hba : b < a := lt_of_le_of_lt hbt (hTlt t htT)
    exact ⟨hSsub t hbSt, hba.ne⟩
  have hUSup : sSup U = a := by
    refine le_antisymm (sSup_le ?_) ?_
    · intro b hbU
      rw [mem_iUnion₂] at hbU
      obtain ⟨t, htT, hbSt⟩ := hbU
      exact (hSSup t ▸ le_sSup hbSt).trans (hTlt t htT).le
    · rw [← hTSup]
      refine sSup_le fun t htT ↦ ?_
      rw [← hSSup t]
      exact sSup_le_sSup fun b hbSt ↦ mem_biUnion htT hbSt
  rw [isRepresentationBase_iff]
  refine ⟨fun _ hb ↦ hb.1, fun c ↦ ?_⟩
  by_cases haSc : a ∈ S c
  · refine ⟨(S c \ {a}) ∪ U, union_subset (fun b hb ↦ ⟨hSsub c hb.1, hb.2⟩) hUsub, ?_⟩
    refine le_antisymm (sSup_le ?_) ?_
    · rintro b (⟨hbSc, _⟩ | hbU)
      · exact hSSup c ▸ le_sSup hbSc
      · exact (hUSup ▸ le_sSup hbU).trans (hSSup c ▸ le_sSup haSc)
    · conv_lhs => rw [← hSSup c]
      refine sSup_le fun b hbSc ↦ ?_
      by_cases hba : b = a
      · rw [hba, ← hUSup]
        exact sSup_le_sSup subset_union_right
      · exact le_sSup (Or.inl ⟨hbSc, hba⟩)
  · exact ⟨S c, fun b hb ↦ ⟨hSsub c hb, fun hba ↦ haSc (hba ▸ hb)⟩, hSSup c⟩

/-! ### Hull-kernel topological space on a representation base -/

/-- The hull-kernel space `RepBaseSpace L B hL hB` associated to a representation base `B` of a
`C`-lattice `L`, whose closed sets are `{b : RepBaseSpace L B hL hB | b.val ≤ a}` for `a : L`. -/
@[ext]
structure RepBaseSpace (L : Type u) [CompleteLattice L] (B : Set L)
    (hL : IsCLattice L) (hB : IsRepresentationBase B) where
  /-- Underlying element of the representation base `B`. -/
  val : L
  /-- Proof of membership in `B`. -/
  mem : val ∈ B

/-- Hull-kernel topology on `RepBaseSpace L B hL hB`. -/
instance RepBaseSpace.instTopologicalSpace {L : Type u} [CompleteLattice L] {B : Set L}
    {hL : IsCLattice L} {hB : IsRepresentationBase B} :
    TopologicalSpace (RepBaseSpace L B hL hB) :=
  TopologicalSpace.ofClosed
    {S : Set (RepBaseSpace L B hL hB) | ∃ a : L, S = {b | b.val ≤ a}}
    (⟨⊥, by
      ext b
      simp only [mem_empty_iff_false, mem_ofPred_eq, le_bot_iff, false_iff]
      exact ne_bot_of_isLatticeIrreducible ((isRepresentationBase_iff.mp hB).1 b.val b.mem)⟩)
    (by
      rintro 𝒮 h𝒮
      choose a ha using h𝒮
      refine ⟨⨅ S : 𝒮, a S.2, ?_⟩
      ext b
      simp only [mem_sInter, mem_ofPred_eq, le_iInf_iff]
      constructor
      · intro hb ⟨S, hS⟩
        have hbS : b ∈ S := hb S hS
        rw [ha hS] at hbS
        exact hbS
      · intro hb S hS
        rw [ha hS]
        exact hb ⟨S, hS⟩)
    (by
      rintro S₁ ⟨a₁, rfl⟩ S₂ ⟨a₂, rfl⟩
      refine ⟨a₁ ⊔ a₂, ?_⟩
      ext b
      simp only [mem_union, mem_ofPred_eq]
      exact (isLatticeIrreducible_le_sup_iff_of_isCLattice hL
        ((isRepresentationBase_iff.mp hB).1 b.val b.mem) a₁ a₂).symm)

/-- Closed sets of `RepBaseSpace L B hL hB` are precisely `{b | b.val ≤ a}` for `a : L`. -/
theorem RepBaseSpace.isClosed_iff {L : Type u} [CompleteLattice L] {B : Set L}
    {hL : IsCLattice L} {hB : IsRepresentationBase B} {S : Set (RepBaseSpace L B hL hB)} :
    IsClosed S ↔ ∃ a : L, S = {b | b.val ≤ a} := by
  rw [← isOpen_compl_iff]
  change (Sᶜ)ᶜ ∈ {T : Set (RepBaseSpace L B hL hB) | ∃ a : L, T = {b | b.val ≤ a}} ↔ _
  simp

/-- The specialization order on `RepBaseSpace L B hL hB` coincides with the lattice order on `L`.
-/
theorem RepBaseSpace.specializes_iff {L : Type u} [CompleteLattice L] {B : Set L}
    {hL : IsCLattice L} {hB : IsRepresentationBase B} {x y : RepBaseSpace L B hL hB} :
    y ⤳ x ↔ x.val ≤ y.val := by
  rw [specializes_iff_mem_closure]
  constructor
  · intro h
    have hcl : IsClosed {b : RepBaseSpace L B hL hB | b.val ≤ y.val} :=
      RepBaseSpace.isClosed_iff.mpr ⟨y.val, rfl⟩
    exact closure_minimal (singleton_subset_iff.mpr le_rfl) hcl h
  · intro hxy
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨a, ha⟩ := RepBaseSpace.isClosed_iff.mp hU.isClosed_compl
    refine ⟨y, ?_, mem_singleton y⟩
    by_contra hyU
    have hycl : y ∈ Uᶜ := hyU
    rw [ha, mem_ofPred_eq] at hycl
    have hxcl : x ∈ Uᶜ := by rw [ha, mem_ofPred_eq]; exact hxy.trans hycl
    exact hxcl hxU

/-- `RepBaseSpace L B hL hB` is a `T0` topological space. -/
theorem RepBaseSpace.t0Space {L : Type u} [CompleteLattice L] (B : Set L)
    (hL : IsCLattice L) (hB : IsRepresentationBase B) :
    T0Space (RepBaseSpace L B hL hB) :=
  ⟨fun _ _ h ↦ RepBaseSpace.ext (le_antisymm
    (RepBaseSpace.specializes_iff.mp h.symm.specializes)
    (RepBaseSpace.specializes_iff.mp h.specializes))⟩

private theorem sSup_val_image_le_eq {L : Type u} [CompleteLattice L] {B : Set L}
    {hL : IsCLattice L} {hB : IsRepresentationBase B} (a : L) :
    sSup (RepBaseSpace.val '' {b : RepBaseSpace L B hL hB | b.val ≤ a}) = a := by
  refine le_antisymm (sSup_le (by rintro _ ⟨b, hb, rfl⟩; exact hb)) ?_
  obtain ⟨T, hTB, hTSup⟩ := (isRepresentationBase_iff.mp hB).2 a
  rw [← hTSup]
  refine sSup_le fun t htT ↦ le_sSup ?_
  exact ⟨⟨t, hTB htT⟩, hTSup ▸ le_sSup htT, rfl⟩

/-- The closed-set lattice of `RepBaseSpace L B hL hB` is order-isomorphic to `L`. -/
noncomputable def RepBaseSpace.closedsOrderIso {L : Type u} [CompleteLattice L] (B : Set L)
    (hL : IsCLattice L) (hB : IsRepresentationBase B) :
    L ≃o Closeds (RepBaseSpace L B hL hB) where
  toFun a := ⟨{b : RepBaseSpace L B hL hB | b.val ≤ a}, RepBaseSpace.isClosed_iff.mpr ⟨a, rfl⟩⟩
  invFun S := sSup (RepBaseSpace.val '' (S : Set (RepBaseSpace L B hL hB)))
  left_inv a := sSup_val_image_le_eq a
  right_inv S := by
    obtain ⟨a, ha⟩ := RepBaseSpace.isClosed_iff.mp S.isClosed
    have hsup : sSup (RepBaseSpace.val '' (S : Set (RepBaseSpace L B hL hB))) = a := by
      rw [ha]; exact sSup_val_image_le_eq a
    refine Closeds.ext ?_
    change {b : RepBaseSpace L B hL hB |
        b.val ≤ sSup (RepBaseSpace.val '' (S : Set (RepBaseSpace L B hL hB)))} =
      (S : Set (RepBaseSpace L B hL hB))
    rw [hsup, ← ha]
  map_rel_iff' := fun {a₁ a₂} ↦ by
    change ({b : RepBaseSpace L B hL hB | b.val ≤ a₁} ⊆
      {b : RepBaseSpace L B hL hB | b.val ≤ a₂}) ↔ a₁ ≤ a₂
    constructor
    · intro h
      rw [← sSup_val_image_le_eq (hL := hL) (hB := hB) a₁,
        ← sSup_val_image_le_eq (hL := hL) (hB := hB) a₂]
      exact sSup_le_sSup (image_mono h)
    · intro h b hb
      exact hb.trans h

@[simp]
theorem RepBaseSpace.coe_closedsOrderIso {L : Type u} [CompleteLattice L] (B : Set L)
    (hL : IsCLattice L) (hB : IsRepresentationBase B) (a : L) :
    (RepBaseSpace.closedsOrderIso B hL hB a : Set (RepBaseSpace L B hL hB)) =
      {b : RepBaseSpace L B hL hB | b.val ≤ a} := by
  rfl

/-- If a lattice-irreducible element `a : L` does not belong to the representation base `B`, then
`RepBaseSpace L B hL hB` is not quasi-sober. -/
theorem RepBaseSpace.not_quasiSober_of_notMem {L : Type u} [CompleteLattice L] {B : Set L}
    {hL : IsCLattice L} {hB : IsRepresentationBase B} {a : L}
    (ha : IsLatticeIrreducible a) (haB : a ∉ B) :
    ¬ QuasiSober (RepBaseSpace L B hL hB) := by
  intro hSob
  let e := RepBaseSpace.closedsOrderIso B hL hB
  have hSirr : IsIrreducible (e a : Set (RepBaseSpace L B hL hB)) :=
    (isLatticeIrreducible_closeds_iff (e a)).mp (isLatticeIrreducible_of_orderIso e ha)
  obtain ⟨b, hb⟩ := hSob.sober hSirr (e a).isClosed
  have hcl : closure ({b} : Set (RepBaseSpace L B hL hB)) =
      (e b.val : Set (RepBaseSpace L B hL hB)) := by
    ext c
    rw [← specializes_iff_mem_closure, RepBaseSpace.specializes_iff]
    rfl
  have heq : e b.val = e a := Closeds.ext (hcl.symm.trans hb)
  have hval : b.val = a := e.injective heq
  exact haB (hval ▸ b.mem)

end CLatticeAndRepBase

/-! ### Corollary A.1: Uniqueness of representation bases (Drake–Thron) -/

section CorollaryA1

/-- Corollary A.1 (Drake–Thron): a `C`-lattice `L` admits a unique representation base iff every
lattice-irreducible element of `L` is strongly irreducible. -/
theorem appendix_cor_unique_representationBase_iff {L : Type u} [CompleteLattice L]
    (hL : IsCLattice L) :
    (∃! B : Set L, IsRepresentationBase B) ↔
      ∀ a : L, IsLatticeIrreducible a → IsStronglyIrreducible a := by
  constructor
  · rintro ⟨B, _, huniq⟩ a ha
    by_contra hnot
    have h1 := huniq _ (isRepresentationBase_irr_of_isCLattice hL)
    have h2 := huniq _ (isRepresentationBase_erase_of_not_stronglyIrreducible hL ha hnot)
    have heq : ({b : L | IsLatticeIrreducible b} : Set L) =
        {b : L | IsLatticeIrreducible b} \ {a} := h1.trans h2.symm
    have hmem : a ∈ ({b : L | IsLatticeIrreducible b} \ {a} : Set L) := heq ▸ ha
    exact hmem.2 rfl
  · intro hstrong
    refine ⟨{b : L | IsLatticeIrreducible b}, isRepresentationBase_irr_of_isCLattice hL,
      fun B' hB' ↦ Subset.antisymm (isRepresentationBase_iff.mp hB').1 fun a ha ↦
        stronglyIrreducible_subset_of_isRepresentationBase hB' (hstrong a ha)⟩

end CorollaryA1

/-! ### Fact A.2: `T0` closed-set uniqueness iff strong irreducibility -/

section Fact1

/-- Cross-universe backward direction of Fact A.2: if `X` and `Y` are `T0` spaces with
`Closeds X ≃o Closeds Y` and every lattice-irreducible element of `Closeds X` is strongly
irreducible, then `X ≃ₜ Y`. -/
theorem homeomorph_of_closedsOrderIso_of_stronglyIrreducible {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T0Space X] [TopologicalSpace Y] [T0Space Y]
    (hX : ∀ F : Closeds X, IsLatticeIrreducible F → IsStronglyIrreducible F)
    (hiso : Nonempty (Closeds X ≃o Closeds Y)) : Nonempty (X ≃ₜ Y) := by
  obtain ⟨e⟩ := hiso
  have : QuasiSober X := quasiSober_of_stronglyIrreducible hX
  have hY : ∀ G : Closeds Y, IsLatticeIrreducible G → IsStronglyIrreducible G := fun G hGirr ↦ by
    have hpre : IsLatticeIrreducible (e.symm G) := isLatticeIrreducible_of_orderIso e.symm hGirr
    have hstr : IsStronglyIrreducible (e (e.symm G)) :=
      isStronglyIrreducible_of_orderIso e (hX (e.symm G) hpre)
    simpa using hstr
  have : QuasiSober Y := quasiSober_of_stronglyIrreducible hY
  exact homeomorph_of_closedsOrderIso_of_sober ⟨e⟩

/-- Fact A.2 (Appendix): a `T0` space `X` is uniquely determined up to homeomorphism among all `T0`
spaces by its closed-set lattice `Closeds X` iff every lattice-irreducible element of `Closeds X`
is strongly irreducible. -/
theorem appendix_fact_1_t0_unique_iff {X : Type u} [TopologicalSpace X] [T0Space X] :
    (∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y],
        Nonempty (Closeds X ≃o Closeds Y) → Nonempty (X ≃ₜ Y)) ↔
      ∀ F : Closeds X, IsLatticeIrreducible F → IsStronglyIrreducible F := by
  constructor
  · intro huniq F hFirr
    have : T0Space (HullKernelIrr X) := hullKernelIrr_t0Space X
    have : QuasiSober (HullKernelIrr X) := hullKernelIrr_quasiSober X
    obtain ⟨eH⟩ := huniq (HullKernelIrr X) ⟨hullKernelIrr_closedsOrderIso X⟩
    have : QuasiSober X := quasiSober_of_homeomorph_app eH.symm
    by_contra hFnot
    have hCL : IsCLattice (Closeds X) := isCLattice_iff.mpr ⟨X, inferInstance, ⟨OrderIso.refl _⟩⟩
    let B : Set (Closeds X) := {G : Closeds X | IsLatticeIrreducible G} \ {F}
    have hB : IsRepresentationBase B :=
      isRepresentationBase_erase_of_not_stronglyIrreducible hCL hFirr hFnot
    have : T0Space (RepBaseSpace (Closeds X) B hCL hB) := RepBaseSpace.t0Space B hCL hB
    obtain ⟨eR⟩ := huniq (RepBaseSpace (Closeds X) B hCL hB)
      ⟨RepBaseSpace.closedsOrderIso B hCL hB⟩
    have hSobR : QuasiSober (RepBaseSpace (Closeds X) B hCL hB) :=
      quasiSober_of_homeomorph_app eR
    have hFnotB : F ∉ B := fun hmem ↦ hmem.2 rfl
    exact RepBaseSpace.not_quasiSober_of_notMem hFirr hFnotB hSobR
  · intro hX Y _ _ hiso
    exact homeomorph_of_closedsOrderIso_of_stronglyIrreducible hX hiso

end Fact1

/-! ### `T_1 → T_D → T_0`, Fact A.3, and Fact A.4 -/

section Fact2AndFact3

/-- Every `T1` space is a `T_D` space. -/
theorem isTDSpace_of_t1Space {X : Type u} [TopologicalSpace X] [T1Space X] : IsTDSpace X := by
  rw [isTDSpace_iff]
  intro x
  rw [isClosed_singleton.closure_eq, sdiff_self]
  exact isClosed_empty

/-- Every `T_D` space is a `T0` space. -/
theorem t0Space_of_isTDSpace {X : Type u} [TopologicalSpace X] (hTD : IsTDSpace X) : T0Space X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  by_contra hne
  have hcl : closure ({x} : Set X) = closure ({y} : Set X) := inseparable_iff_closure_eq.mp hxy
  have hy : y ∈ closure ({x} : Set X) \ {x} :=
    ⟨hcl ▸ subset_closure (mem_singleton y), fun hyx ↦ hne (mem_singleton_iff.mp hyx).symm⟩
  have hsub : closure ({y} : Set X) ⊆ closure ({x} : Set X) \ {x} :=
    closure_minimal (singleton_subset_iff.mpr hy) ((isTDSpace_iff.mp hTD) x)
  have hx : x ∈ closure ({x} : Set X) \ {x} := hsub (hcl ▸ subset_closure (mem_singleton x))
  exact hx.2 rfl

/-- Fact A.3 (Appendix): a `T0` space `X` is both sober and `T_D` iff every lattice-irreducible
closed set in `Closeds X` is strongly irreducible (explicitly including the `[T0Space X]`
hypothesis invoked in the source proof at `lmc-zhao-xu_version_3.tex:563`). -/
theorem appendix_fact_2_sober_and_tD_iff {X : Type u} [TopologicalSpace X] [T0Space X] :
    (QuasiSober X ∧ IsTDSpace X) ↔
      ∀ F : Closeds X, IsLatticeIrreducible F → IsStronglyIrreducible F := by
  constructor
  · rintro ⟨hSob, hTD⟩ F hFirr
    rw [isStronglyIrreducible_iff]
    intro S hSlt hSup
    obtain ⟨x, hx⟩ := hSob.sober ((isLatticeIrreducible_closeds_iff F).mp hFirr) F.isClosed
    have hxcl : closure ({x} : Set X) = (F : Set X) := hx
    let D : Closeds X := ⟨closure ({x} : Set X) \ {x}, (isTDSpace_iff.mp hTD) x⟩
    have hSD : ∀ A ∈ S, A ≤ D := fun A hAS ↦ by
      have hAlt : A < F := hSlt A hAS
      intro y hyA
      refine ⟨hxcl.symm ▸ hAlt.le hyA, fun hyx ↦ ?_⟩
      have hxA : x ∈ (A : Set X) := mem_singleton_iff.mp hyx ▸ hyA
      have hFA : F ≤ A := by
        rw [← SetLike.coe_subset_coe, ← hxcl]
        exact closure_minimal (singleton_subset_iff.mpr hxA) A.isClosed
      exact hAlt.not_ge hFA
    have hFD : F ≤ D := hSup ▸ sSup_le hSD
    have hxF : x ∈ (F : Set X) := hxcl ▸ subset_closure (mem_singleton x)
    exact (hFD hxF).2 rfl
  · intro hstrong
    refine ⟨quasiSober_of_stronglyIrreducible hstrong, isTDSpace_iff.mpr fun x ↦ ?_⟩
    by_contra hnot
    let D : Set X := closure ({x} : Set X) \ {x}
    have hclD_sub : closure D ⊆ closure ({x} : Set X) :=
      closure_minimal sdiff_subset isClosed_closure
    have hx_clD : x ∈ closure D := by
      by_contra hxnot
      have hEq : closure D = D :=
        Subset.antisymm (fun z hz ↦ ⟨hclD_sub hz, fun hzx ↦ hxnot (mem_singleton_iff.mp hzx ▸ hz)⟩)
          subset_closure
      have hDcl : IsClosed D := hEq ▸ isClosed_closure
      exact hnot hDcl
    have hclD_eq : closure D = closure ({x} : Set X) :=
      Subset.antisymm hclD_sub (closure_minimal (singleton_subset_iff.mpr hx_clD) isClosed_closure)
    let Fx : Closeds X := irrToCloseds (principalIrreducibleClosed x)
    let S : Set (Closeds X) :=
      {A : Closeds X | ∃ y ∈ D, A = irrToCloseds (principalIrreducibleClosed y)}
    have hSlt : ∀ A ∈ S, A < Fx := by
      rintro _ ⟨y, ⟨hycl, hyx⟩, rfl⟩
      have hle : irrToCloseds (principalIrreducibleClosed y) ≤ Fx := by
        rw [irrToCloseds_principal_le_iff, coe_irrToCloseds, coe_principalIrreducibleClosed]
        exact closure_minimal (singleton_subset_iff.mpr hycl) isClosed_closure
      refine lt_of_le_of_ne hle fun heq ↦ hyx ?_
      have hceq : closure ({y} : Set X) = closure ({x} : Set X) := by
        have h := congrArg (fun C : Closeds X ↦ (C : Set X)) heq
        simpa [Fx, coe_irrToCloseds, coe_principalIrreducibleClosed] using h
      exact mem_singleton_iff.mpr (T0Space.t0 (inseparable_iff_closure_eq.mpr hceq))
    have hSup : sSup S = Fx := by
      refine le_antisymm (sSup_le fun A hA ↦ (hSlt A hA).le) ?_
      have hDsub : D ⊆ ((sSup S : Closeds X) : Set X) := fun y hyD ↦ by
        have hmem : irrToCloseds (principalIrreducibleClosed y) ∈ S := ⟨y, hyD, rfl⟩
        have hle : irrToCloseds (principalIrreducibleClosed y) ≤ sSup S := le_sSup hmem
        exact hle (mem_irrToCloseds_principal.mpr (subset_closure (mem_singleton y)))
      rw [irrToCloseds_principal_le_iff, ← hclD_eq]
      exact closure_minimal hDsub (sSup S).isClosed
    have hFxirr : IsLatticeIrreducible Fx :=
      (isLatticeIrreducible_closeds_iff Fx).mpr
        (isIrreducible_irrToCloseds (principalIrreducibleClosed x))
    exact (isStronglyIrreducible_iff.mp (hstrong Fx hFxirr)) S hSlt hSup

/-- Fact A.4 (Appendix, Thornton 1973): an arbitrary topological space `X` is uniquely determined up
to homeomorphism among all `T0` spaces by its closed-set lattice `Closeds X` iff `X` is `T0`,
sober, and `T_D`. -/
theorem appendix_fact_3_unique_iff_sober_and_tD {X : Type u} [TopologicalSpace X] :
    (∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y],
        Nonempty (Closeds X ≃o Closeds Y) → Nonempty (X ≃ₜ Y)) ↔
      (T0Space X ∧ QuasiSober X ∧ IsTDSpace X) := by
  constructor
  · intro huniq
    have : T0Space (HullKernelIrr X) := hullKernelIrr_t0Space X
    obtain ⟨e⟩ := huniq (HullKernelIrr X) ⟨hullKernelIrr_closedsOrderIso X⟩
    have hT0 : T0Space X := t0Space_of_homeomorph_app e.symm
    exact ⟨hT0, appendix_fact_2_sober_and_tD_iff.mpr (appendix_fact_1_t0_unique_iff.mp huniq)⟩
  · rintro ⟨hT0, hSob, hTD⟩
    exact appendix_fact_1_t0_unique_iff.mpr (appendix_fact_2_sober_and_tD_iff.mp ⟨hSob, hTD⟩)

end Fact2AndFact3

end Papers.arxiv_1709_03700
