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
# Property M, C-Compact Elements, and $C_\sigma$-Uniqueness (`arXiv:1709.03700v4`)

This module formalizes the property $M$ and $C$-compactness section of Dongsheng Zhao and
Luoshan Xu, *Uniqueness of directed complete posets based on Scott closed set lattices*
(`arXiv:1709.03700v4`, LMCS 14(2:10) 2018), using standard Lean axioms:

- Definition 3.12 API (`isBeneath_iff_beneath`, `isCCompact_bot`, `isCCompact_map_iff_of_orderIso`)
  and Remark 3.13 that every $C$-compact element of a complete lattice is join-irreducible
  (`remark_cCompact_joinIrreducible`).
- Corollary 3.14: a counterexample at `⊥ = ∅` to the literal inclusion `κ(C_σ(P)) ⊆ Irr_σ(P)`
  (`corollary_cCompact_irreducible_counterexample`) together with the sharp nonempty version
  (`corollary_cCompact_nonempty_isIrreducible`).
- Lemma 3.15 (He–Xu): principal Scott closures are $C$-compact (`lemmaC_1_principal_isCCompact`),
  a counterexample at `⊥ = ∅` to the literal biconditional (`lemmaC_2_empty_counterexample`), and
  the sharp nonempty characterization under property $M$ (`lemmaC_2_cCompact_iff_principal`),
  proved via the order-theoretic Rudin lemma (`Order.exists_directedOn_inter_of_filtered_finite`).
- Theorem 3.16 (`theorem_3_15_isCσUnique_of_propertyM_downLinear`): every dcpo satisfying
  property $M$ in which every element is a directed supremum of down-linear elements is
  $C_\sigma$-unique.
-/

public section

namespace Papers.arxiv_1709_03700

open Set Topology TopologicalSpace Order

universe u v

/-! ### Private order-transport helpers -/

section PrivateHelpers

private def toScottIso (P : Type u) [Preorder P] : P ≃o WithScott P :=
  ⟨WithScott.toScott, Iff.rfl⟩

private theorem directedOn_image_iso {A : Type u} {B : Type v} [Preorder A] [Preorder B]
    (e : A ≃o B) {D : Set A} (hD : DirectedOn (· ≤ ·) D) : DirectedOn (· ≤ ·) (e '' D) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨c, hc, hac, hbc⟩ := hD a ha b hb
  exact ⟨e c, mem_image_of_mem e hc, e.monotone hac, e.monotone hbc⟩

private theorem isLUB_image_iso {A : Type u} {B : Type v} [Preorder A] [Preorder B]
    (e : A ≃o B) {D : Set A} {u : A} (hu : IsLUB D u) : IsLUB (e '' D) (e u) :=
  ⟨by rintro _ ⟨a, ha, rfl⟩; exact e.monotone (hu.1 ha),
    fun _ hw ↦ e.le_symm_apply.mp
      (hu.2 fun _ ha ↦ e.le_symm_apply.mpr (hw (mem_image_of_mem e ha)))⟩

private theorem scottClosed_preimage_iso {A : Type u} {B : Type v} [Preorder A] [Preorder B]
    (e : A ≃o B) {S : Set B} (hlow : IsLowerSet S) (hdir : DirSupClosed S) :
    IsLowerSet (e ⁻¹' S) ∧ DirSupClosed (e ⁻¹' S) :=
  ⟨fun _ _ hba ha ↦ hlow (e.monotone hba) ha,
    fun _ hDsub hDne hDdir _ hu ↦ hdir (image_subset_iff.mpr hDsub) (hDne.image e)
      (directedOn_image_iso e hDdir) (isLUB_image_iso e hu)⟩

private theorem isBeneath_of_orderIso {L₁ : Type u} {L₂ : Type v} [PartialOrder L₁]
    [PartialOrder L₂] (e : L₁ ≃o L₂) {x y : L₁} (h : IsBeneath x y) :
    IsBeneath (e x) (e y) := by
  rw [isBeneath_iff] at h ⊢
  intro S u hSne hSlow hSdir hSlub hyu
  have ⟨hpreLow, hpreDir⟩ := scottClosed_preimage_iso e hSlow hSdir
  have hpreNe : (e ⁻¹' S).Nonempty :=
    let ⟨s, hs⟩ := hSne; ⟨e.symm s, by simpa using hs⟩
  have hpreLub : IsLUB (e ⁻¹' S) (e.symm u) :=
    ⟨fun _ ha ↦ e.le_symm_apply.mpr (hSlub.1 ha),
      fun _ hw ↦ e.symm_apply_le.mpr (hSlub.2 fun s hs ↦
        e.symm_apply_le.mp (hw (a := e.symm s) (by simpa using hs)))⟩
  exact h hpreNe hpreLow hpreDir hpreLub (e.le_symm_apply.mpr hyu)

private theorem closed_withScott_to_poset {P : Type u} [PartialOrder P]
    (A : Closeds (WithScott P)) :
    IsLowerSet {x : P | WithScott.toScott x ∈ (A : Set (WithScott P))} ∧
      DirSupClosed {x : P | WithScott.toScott x ∈ (A : Set (WithScott P))} := by
  have hcl := Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp A.isClosed
  exact scottClosed_preimage_iso (toScottIso P) hcl.1 hcl.2

private theorem mem_irrToCloseds_scottPrincipalClosed {P : Type u} [PartialOrder P] {x : P}
    {z : WithScott P} :
    z ∈ irrToCloseds (scottPrincipalClosed x) ↔ z ≤ WithScott.toScott x := by
  rw [← SetLike.mem_coe, coe_irrToCloseds, coe_scottPrincipalClosed, mem_Iic]

private theorem scottPrincipalClosed_le_of_mem {P : Type u} [PartialOrder P]
    {A : Closeds (WithScott P)} {x : P} (hx : WithScott.toScott x ∈ (A : Set (WithScott P))) :
    irrToCloseds (scottPrincipalClosed x) ≤ A := by
  have hlow := (Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp A.isClosed).1
  intro z hz
  exact hlow (mem_irrToCloseds_scottPrincipalClosed.mp hz) hx

private theorem mem_of_scottPrincipalClosed_le {P : Type u} [PartialOrder P]
    {A : Closeds (WithScott P)} {x : P} (h : irrToCloseds (scottPrincipalClosed x) ≤ A) :
    WithScott.toScott x ∈ (A : Set (WithScott P)) :=
  h (mem_irrToCloseds_scottPrincipalClosed.mpr le_rfl)

private theorem nonempty_of_ne_bot_closeds {X : Type u} [TopologicalSpace X] {A : Closeds X}
    (h : A ≠ ⊥) : (A : Set X).Nonempty :=
  nonempty_iff_ne_empty.mpr fun hemp ↦ h (Closeds.ext hemp)

private theorem scottPrincipalClosed_ne_bot {P : Type u} [PartialOrder P] (x : P) :
    irrToCloseds (scottPrincipalClosed x) ≠ ⊥ := by
  intro hbot
  have hmem : WithScott.toScott x ∈ (irrToCloseds (scottPrincipalClosed x) : Set (WithScott P)) :=
    mem_irrToCloseds_scottPrincipalClosed.mpr le_rfl
  rw [hbot, Closeds.coe_bot] at hmem
  exact hmem

end PrivateHelpers

/-! ### Definition 3.12 API and join-irreducibility of C-compact elements -/

section Def312API

/-- On a complete lattice `L`, `IsBeneath x y` coincides with `Order.Beneath x y`. -/
theorem isBeneath_iff_beneath {L : Type u} [CompleteLattice L] {x y : L} :
    IsBeneath x y ↔ Order.Beneath x y := by
  rw [isBeneath_iff, Order.beneath_iff]
  constructor
  · intro h S hne hlow hdir hy
    exact h hne hlow hdir (isLUB_sSup S) hy
  · intro h S u hne hlow hdir hlu hy
    exact h hne hlow hdir (hlu.sSup_eq.symm ▸ hy)

/-- In any complete lattice `L`, the bottom element `⊥` is C-compact. -/
theorem isCCompact_bot {L : Type u} [CompleteLattice L] : IsCCompact (⊥ : L) :=
  isCCompact_iff.mpr (isBeneath_iff_beneath.mpr (Order.bot_beneath ⊥))

/-- An order isomorphism preserves and reflects C-compact elements. -/
theorem isCCompact_map_iff_of_orderIso {L₁ : Type u} {L₂ : Type v} [PartialOrder L₁]
    [PartialOrder L₂] (e : L₁ ≃o L₂) {x : L₁} :
    IsCCompact (e x) ↔ IsCCompact x := by
  rw [isCCompact_iff, isCCompact_iff]
  exact ⟨fun h ↦ by simpa using isBeneath_of_orderIso e.symm h, isBeneath_of_orderIso e⟩

/-- Remark 3.13: every C-compact element `a` of a complete lattice `L` is
join-irreducible, i.e., `a ≤ x ⊔ y` implies `a ≤ x ∨ a ≤ y`. -/
theorem remark_cCompact_joinIrreducible {L : Type u} [CompleteLattice L] {a : L}
    (ha : IsCCompact a) {x y : L} (h : a ≤ x ⊔ y) : a ≤ x ∨ a ≤ y := by
  let S : Set L := Set.Iic x ∪ Set.Iic y
  have hSne : S.Nonempty := ⟨x, Or.inl le_rfl⟩
  have hSlow : IsLowerSet S := by
    rintro u v hvu (hux | huy)
    · exact Or.inl (hvu.trans hux)
    · exact Or.inr (hvu.trans huy)
  have hSdir : DirSupClosed S := by
    intro D hDsub _ hDdir u hu
    by_cases hux : u ≤ x
    · exact Or.inl hux
    · refine Or.inr (hu.2 fun d hd ↦ ?_)
      have hex : ∃ d₁ ∈ D, ¬ d₁ ≤ x := by
        by_contra hall; push Not at hall; exact hux (hu.2 hall)
      obtain ⟨d₁, hd₁D, hd₁x⟩ := hex
      obtain ⟨d₂, hd₂D, hdd₂, hd₁d₂⟩ := hDdir d hd d₁ hd₁D
      rcases hDsub hd₂D with hd₂x | hd₂y
      · exact False.elim (hd₁x (hd₁d₂.trans hd₂x))
      · exact hdd₂.trans hd₂y
  have hSlub : IsLUB S (x ⊔ y) :=
    ⟨fun _ h ↦ h.elim (fun hzx ↦ hzx.trans le_sup_left) (fun hzy ↦ hzy.trans le_sup_right),
      fun _ hw ↦ sup_le (hw (Or.inl le_rfl)) (hw (Or.inr le_rfl))⟩
  exact (isBeneath_iff.mp (isCCompact_iff.mp ha)) hSne hSlow hSdir hSlub h

end Def312API

/-! ### Corollary 3.14: C-compact Scott closed sets and irreducibility -/

section CorollaryCCompact

/-- Counterexample to the literal inclusion `κ(C_σ(P)) ⊆ Irr_σ(P)` of Corollary 3.14: on `PUnit`,
the empty Scott closed set `⊥` is C-compact in `Closeds (WithScott PUnit)` yet not irreducible
(being empty). -/
theorem corollary_cCompact_irreducible_counterexample :
    (⊥ : Closeds (WithScott PUnit)) ∈ cCompactSet (Closeds (WithScott PUnit)) ∧
      ¬ IsIrreducible ((⊥ : Closeds (WithScott PUnit)) : Set (WithScott PUnit)) :=
  ⟨mem_cCompactSet_iff.mpr isCCompact_bot, fun h ↦ h.nonempty.ne_empty rfl⟩

/-- Repaired Corollary 3.14: every nonempty C-compact Scott closed subset of a poset `P` (in
particular, any dcpo) is irreducible. -/
theorem corollary_cCompact_nonempty_isIrreducible {P : Type u} [PartialOrder P]
    {A : Closeds (WithScott P)} (hne : (A : Set (WithScott P)).Nonempty)
    (hA : A ∈ cCompactSet (Closeds (WithScott P))) :
    IsIrreducible (A : Set (WithScott P)) :=
  (isIrreducible_iff_closeds_joinIrreducible A).mpr
    ⟨fun hbot ↦ hne.ne_empty (by simp [hbot]),
      fun _ _ hle ↦ remark_cCompact_joinIrreducible (mem_cCompactSet_iff.mp hA) hle⟩

end CorollaryCCompact

/-! ### Lemma 3.15 (He–Xu): C-compact Scott closed sets under property M -/

section LemmaC

/-- Lemma 3.15(1) (He–Xu): for every element `x` of a poset `P` (in particular, any dcpo), the
principal Scott closure `↓x` is a C-compact element of `Closeds (WithScott P)`. -/
theorem lemmaC_1_principal_isCCompact {P : Type u} [PartialOrder P] (x : P) :
    irrToCloseds (scottPrincipalClosed x) ∈ cCompactSet (Closeds (WithScott P)) := by
  rw [mem_cCompactSet_iff, isCCompact_iff, isBeneath_iff]
  intro 𝒮 u _ h𝒮low h𝒮dir h𝒮lub hxu
  let U : Set (WithScott P) := ⋃ B ∈ 𝒮, (B : Set (WithScott P))
  have hUcl : IsClosed U := by
    rw [Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
    refine ⟨?_, ?_⟩
    · rintro y z hzy hyU
      rw [mem_iUnion₂] at hyU ⊢
      obtain ⟨B, hB𝒮, hyB⟩ := hyU
      have hBlow := (Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp B.isClosed).1
      exact ⟨B, hB𝒮, hBlow hzy hyB⟩
    · intro D hDsub hDne hDdir w hDlub
      let D₀ : Set P := (toScottIso P).symm '' D
      have hD₀ne : D₀.Nonempty := hDne.image _
      have hD₀dir : DirectedOn (· ≤ ·) D₀ := directedOn_image_iso (toScottIso P).symm hDdir
      have hD₀lub : IsLUB D₀ (WithScott.ofScott w) := isLUB_image_iso (toScottIso P).symm hDlub
      let 𝒟 : Set (Closeds (WithScott P)) :=
        (fun y : P ↦ irrToCloseds (scottPrincipalClosed y)) '' D₀
      have h𝒟sub : 𝒟 ⊆ 𝒮 := by
        rintro _ ⟨y, ⟨d, hdD, rfl⟩, rfl⟩
        have hdU : d ∈ U := hDsub hdD
        rw [mem_iUnion₂] at hdU
        obtain ⟨B, hB𝒮, hdB⟩ := hdU
        have hmem : WithScott.toScott ((toScottIso P).symm d) ∈ (B : Set (WithScott P)) := by
          change WithScott.toScott (WithScott.ofScott d) ∈ (B : Set (WithScott P))
          simpa using hdB
        exact h𝒮low (scottPrincipalClosed_le_of_mem hmem) hB𝒮
      have h𝒟ne : 𝒟.Nonempty := hD₀ne.image _
      have h𝒟dir : DirectedOn (· ≤ ·) 𝒟 := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        obtain ⟨c, hc, hac, hbc⟩ := hD₀dir a ha b hb
        exact ⟨_, mem_image_of_mem _ hc,
          irrToCloseds_le_iff.mpr (scottPrincipalClosed_le_iff.mpr hac),
          irrToCloseds_le_iff.mpr (scottPrincipalClosed_le_iff.mpr hbc)⟩
      have h𝒟lub : IsLUB 𝒟 (irrToCloseds (scottPrincipalClosed (WithScott.ofScott w))) := by
        rw [irrToCloseds_scottPrincipalClosed_eq_sSup_of_directed hD₀ne hD₀dir hD₀lub]
        exact isLUB_sSup 𝒟
      have hwmem : irrToCloseds (scottPrincipalClosed (WithScott.ofScott w)) ∈ 𝒮 :=
        h𝒮dir h𝒟sub h𝒟ne h𝒟dir h𝒟lub
      refine mem_biUnion hwmem ?_
      rw [coe_irrToCloseds, coe_scottPrincipalClosed, WithScott.toScott_ofScott, mem_Iic]
  let Ucl : Closeds (WithScott P) := ⟨U, hUcl⟩
  have huU : u ≤ Ucl := h𝒮lub.2 fun B hB𝒮 z hzB ↦ mem_biUnion hB𝒮 hzB
  have hxU : WithScott.toScott x ∈ U := mem_of_scottPrincipalClosed_le (hxu.trans huU)
  rw [mem_iUnion₂] at hxU
  obtain ⟨B, hB𝒮, hxB⟩ := hxU
  exact h𝒮low (scottPrincipalClosed_le_of_mem hxB) hB𝒮

/-- Counterexample to the literal biconditional of Lemma 3.15(2) at `A = ⊥`: `PUnit` satisfies
property `M` and `⊥ ∈ κ(C_σ(PUnit))`, yet `⊥` is not `↓x` for any `x : PUnit`. -/
theorem lemmaC_2_empty_counterexample :
    HasPropertyM PUnit ∧
      (⊥ : Closeds (WithScott PUnit)) ∈ cCompactSet (Closeds (WithScott PUnit)) ∧
      ∀ x : PUnit, ((⊥ : Closeds (WithScott PUnit)) : Set (WithScott PUnit)) ≠
        Set.Iic (WithScott.toScott x) := by
  refine ⟨hasPropertyM_iff.mpr ⟨hasPropertyLittleM_iff.mpr fun A _ ↦ isMubComplete_iff.mpr
      fun _ _ ↦ ⟨PUnit.unit, mem_mubSet_iff.mpr ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩, le_rfl⟩,
      fun A _ ↦ Set.toFinite _⟩,
    mem_cCompactSet_iff.mpr isCCompact_bot, fun x h ↦ ?_⟩
  have hmem : WithScott.toScott x ∈ ((⊥ : Closeds (WithScott PUnit)) : Set (WithScott PUnit)) :=
    h ▸ mem_Iic.mpr le_rfl
  exact hmem

/-- Repaired Lemma 3.15(2) (He–Xu): if a dcpo `P` satisfies property `M`, then a nonempty Scott
closed subset `A` of `P` is C-compact in `Closeds (WithScott P)` iff `A = ↓x` for some `x : P`. -/
theorem lemmaC_2_cCompact_iff_principal {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] (hM : HasPropertyM P) {A : Closeds (WithScott P)}
    (hne : (A : Set (WithScott P)).Nonempty) :
    A ∈ cCompactSet (Closeds (WithScott P)) ↔
      ∃ x : P, A = irrToCloseds (scottPrincipalClosed x) := by
  constructor
  · intro hA
    obtain ⟨hMLittle, hMFin⟩ := hasPropertyM_iff.mp hM
    let A' : Set P := {x : P | WithScott.toScott x ∈ (A : Set (WithScott P))}
    have ⟨hA'low, hA'dir⟩ := closed_withScott_to_poset A
    have hA'ne : A'.Nonempty :=
      let ⟨z, hz⟩ := hne; ⟨WithScott.ofScott z, by simpa [A'] using hz⟩
    let 𝒮 : Set (Closeds (WithScott P)) :=
      {B | ∃ x ∈ A', B ≤ irrToCloseds (scottPrincipalClosed x)}
    have h𝒮ne : 𝒮.Nonempty :=
      let ⟨x₀, hx₀⟩ := hA'ne; ⟨irrToCloseds (scottPrincipalClosed x₀), x₀, hx₀, le_rfl⟩
    have h𝒮low : IsLowerSet 𝒮 := by
      rintro B₂ B₁ hle ⟨x, hxA', hB₂⟩; exact ⟨x, hxA', hle.trans hB₂⟩
    have hAle : A ≤ sSup 𝒮 := fun z hzA ↦ by
      have hmem : irrToCloseds (scottPrincipalClosed (WithScott.ofScott z)) ∈ 𝒮 :=
        ⟨WithScott.ofScott z, by simpa [A'] using hzA, le_rfl⟩
      exact (le_sSup hmem) (mem_irrToCloseds_scottPrincipalClosed.mpr (by simp))
    have h𝒮dir : DirSupClosed 𝒮 := by
      intro 𝒟 h𝒟sub h𝒟ne h𝒟dir W hWlub
      let U : Set P := {a : P | ∃ B ∈ 𝒟, WithScott.toScott a ∈ (B : Set (WithScott P))}
      have hfin_bdd : ∀ F : Set P, F.Finite → F ⊆ U → ∃ x ∈ A', x ∈ upperBounds F := by
        intro F hFfin hFU
        have hexB : ∃ B ∈ 𝒟, ∀ a ∈ F, WithScott.toScott a ∈ (B : Set (WithScott P)) := by
          induction F, hFfin using Set.Finite.induction_on with
          | empty => obtain ⟨B₀, hB₀⟩ := h𝒟ne; exact ⟨B₀, hB₀, fun _ h ↦ False.elim h⟩
          | @insert a s _ _ ih =>
            obtain ⟨B₁, hB₁𝒟, haB₁⟩ := hFU (mem_insert a s)
            obtain ⟨B₂, hB₂𝒟, hsB₂⟩ := ih (subset_trans (subset_insert a s) hFU)
            obtain ⟨B₃, hB₃𝒟, h₁₃, h₂₃⟩ := h𝒟dir B₁ hB₁𝒟 B₂ hB₂𝒟
            refine ⟨B₃, hB₃𝒟, fun b hb ↦ ?_⟩
            rcases mem_insert_iff.mp hb with rfl | hbs
            · exact h₁₃ haB₁
            · exact h₂₃ (hsB₂ b hbs)
        obtain ⟨B, hB𝒟, hFB⟩ := hexB
        obtain ⟨x, hxA', hBx⟩ := h𝒟sub hB𝒟
        refine ⟨x, hxA', fun a haF ↦ ?_⟩
        exact mem_irrToCloseds_scottPrincipalClosed.mp (hBx (hFB a haF))
      let ℱ : Set (Set P) :=
        {K : Set P | ∃ F : Set P, F.Finite ∧ F ⊆ U ∧ K = mubSet F ∩ A'}
      have hℱne : ℱ.Nonempty := ⟨mubSet ∅ ∩ A', ∅, finite_empty, empty_subset U, rfl⟩
      have hℱfin : ∀ K ∈ ℱ, K.Finite := by
        rintro K ⟨F, hFfin, _, rfl⟩
        exact (hMFin F hFfin).inter_of_left A'
      have hℱfilt : ∀ K₁ ∈ ℱ, ∀ K₂ ∈ ℱ, ∃ K₃ ∈ ℱ,
          K₃ ⊆ (upperClosure K₁ : Set P) ∩ (upperClosure K₂ : Set P) := by
        rintro _ ⟨F₁, hF₁fin, hF₁U, rfl⟩ _ ⟨F₂, hF₂fin, hF₂U, rfl⟩
        refine ⟨mubSet (F₁ ∪ F₂) ∩ A', ⟨F₁ ∪ F₂, hF₁fin.union hF₂fin, union_subset hF₁U hF₂U, rfl⟩,
          fun z ⟨hzMub, hzA'⟩ ↦ ?_⟩
        have hzUb : z ∈ upperBounds (F₁ ∪ F₂) := (mem_mubSet_iff.mp hzMub).prop
        have hz₁ : z ∈ upperBounds F₁ := fun a ha ↦ hzUb (Or.inl ha)
        have hz₂ : z ∈ upperBounds F₂ := fun a ha ↦ hzUb (Or.inr ha)
        obtain ⟨y₁, hy₁M, hy₁z⟩ :=
          isMubComplete_iff.mp (hasPropertyLittleM_iff.mp hMLittle F₁ hF₁fin) z hz₁
        obtain ⟨y₂, hy₂M, hy₂z⟩ :=
          isMubComplete_iff.mp (hasPropertyLittleM_iff.mp hMLittle F₂ hF₂fin) z hz₂
        exact ⟨⟨y₁, ⟨hy₁M, hA'low hy₁z hzA'⟩, hy₁z⟩, ⟨y₂, ⟨hy₂M, hA'low hy₂z hzA'⟩, hy₂z⟩⟩
      have hChit : ∀ K ∈ ℱ, (A' ∩ (upperClosure K : Set P)).Nonempty := by
        rintro _ ⟨F, hFfin, hFU, rfl⟩
        obtain ⟨x, hxA', hxUb⟩ := hfin_bdd F hFfin hFU
        obtain ⟨y, hyM, hyx⟩ :=
          isMubComplete_iff.mp (hasPropertyLittleM_iff.mp hMLittle F hFfin) x hxUb
        have hyA' : y ∈ A' := hA'low hyx hxA'
        exact ⟨y, hyA', ⟨y, ⟨hyM, hyA'⟩, le_rfl⟩⟩
      obtain ⟨D, hDne, hDdir, hDsub, hDhit⟩ :=
        Order.exists_directedOn_inter_of_filtered_finite hℱne hℱfin hℱfilt hA'low hChit
      obtain ⟨u, hulub⟩ := Order.IsDirectedComplete.exists_isLUB hDne hDdir
      have huA' : u ∈ A' := hA'dir (hDsub.trans inter_subset_left) hDne hDdir hulub
      refine ⟨u, huA', hWlub.2 fun B hB𝒟 z hzB ↦ ?_⟩
      let a : P := WithScott.ofScott z
      have haU : a ∈ U := ⟨B, hB𝒟, by simpa [a] using hzB⟩
      have hKmem : mubSet {a} ∩ A' ∈ ℱ :=
        ⟨{a}, finite_singleton a, singleton_subset_iff.mpr haU, rfl⟩
      obtain ⟨d, hdD, y, ⟨hyM, _⟩, hyd⟩ := hDhit _ hKmem
      have hay : a ≤ y := (mem_mubSet_iff.mp hyM).prop (mem_singleton a)
      have hdu : d ≤ u := hulub.1 hdD
      have hau : a ≤ u := hay.trans (hyd.trans hdu)
      exact mem_irrToCloseds_scottPrincipalClosed.mpr
        (WithScott.toScott_ofScott z ▸ (toScottIso P).monotone hau)
    have hA𝒮 : A ∈ 𝒮 := (isBeneath_iff.mp (isCCompact_iff.mp (mem_cCompactSet_iff.mp hA)))
      h𝒮ne h𝒮low h𝒮dir (isLUB_sSup 𝒮) hAle
    obtain ⟨x, hxA', hAx⟩ := hA𝒮
    exact ⟨x, le_antisymm hAx (scottPrincipalClosed_le_of_mem hxA')⟩
  · rintro ⟨x, rfl⟩
    exact lemmaC_1_principal_isCCompact x

end LemmaC

/-! ### Theorem 3.16: $C_\sigma$-uniqueness from property M and down-linear directed suprema -/

section Theorem315

/-- Theorem 3.16 (Section 3, property `M` criterion): if `P` is a dcpo satisfying property `M` in
which every element is the supremum of a nonempty directed set of down-linear elements, then `P`
is `C_σ`-unique. -/
theorem theorem_3_15_isCσUnique_of_propertyM_downLinear {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] (hM : HasPropertyM P)
    (hDL : ∀ x : P, ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧
      (∀ d ∈ D, IsDownLinear d) ∧ IsLUB D x) :
    IsCσUnique.{u, v} P := by
  rw [isCσUnique_iff]
  intro Q _ _ ⟨H⟩
  have hQ_to_P : ∀ q : Q,
      ∃ x : P, H.symm (irrToCloseds (scottPrincipalClosed q)) =
        irrToCloseds (scottPrincipalClosed x) := fun q ↦ by
    have hq_c : irrToCloseds (scottPrincipalClosed q) ∈ cCompactSet (Closeds (WithScott Q)) :=
      lemmaC_1_principal_isCCompact q
    have hP_c : H.symm (irrToCloseds (scottPrincipalClosed q)) ∈
        cCompactSet (Closeds (WithScott P)) :=
      mem_cCompactSet_iff.mpr
        ((isCCompact_map_iff_of_orderIso H.symm).mpr (mem_cCompactSet_iff.mp hq_c))
    have hP_ne : (H.symm (irrToCloseds (scottPrincipalClosed q)) : Set (WithScott P)).Nonempty :=
      nonempty_of_ne_bot_closeds fun hbot ↦ scottPrincipalClosed_ne_bot q
        (H.symm.injective (hbot.trans (map_bot H.symm).symm))
    exact (lemmaC_2_cCompact_iff_principal hM hP_ne).mp hP_c
  choose h' hh' using hQ_to_P
  have hh'_le : ∀ q₁ q₂ : Q, h' q₁ ≤ h' q₂ ↔ q₁ ≤ q₂ := fun q₁ q₂ ↦ by
    rw [← scottPrincipalClosed_le_iff, ← irrToCloseds_le_iff, ← hh' q₁, ← hh' q₂,
      H.symm.le_iff_le, irrToCloseds_le_iff, scottPrincipalClosed_le_iff]
  have hdl_step : ∀ x : P, IsDownLinear x →
      ∃ q : Q, H (irrToCloseds (scottPrincipalClosed x)) =
        irrToCloseds (scottPrincipalClosed q) := fun x hxDL ↦ by
    let B : Closeds (WithScott Q) := H (irrToCloseds (scottPrincipalClosed x))
    let B₀ : Set Q := {q : Q | WithScott.toScott q ∈ (B : Set (WithScott Q))}
    have ⟨_, hB₀dir⟩ := closed_withScott_to_poset B
    have hBne : (B : Set (WithScott Q)).Nonempty :=
      nonempty_of_ne_bot_closeds fun hbot ↦ scottPrincipalClosed_ne_bot x
        (H.injective (hbot.trans (map_bot H).symm))
    have hB₀ne : B₀.Nonempty :=
      let ⟨z, hz⟩ := hBne; ⟨WithScott.ofScott z, by simpa [B₀] using hz⟩
    have hB₀_le_x : ∀ q ∈ B₀, h' q ≤ x := fun q hqB₀ ↦ by
      have hqB : irrToCloseds (scottPrincipalClosed q) ≤ B := scottPrincipalClosed_le_of_mem hqB₀
      have hsymm := H.symm.monotone hqB
      rw [hh' q] at hsymm
      change irrToCloseds (scottPrincipalClosed (h' q)) ≤
        H.symm (H (irrToCloseds (scottPrincipalClosed x))) at hsymm
      rw [H.symm_apply_apply, irrToCloseds_le_iff, scottPrincipalClosed_le_iff] at hsymm
      exact hsymm
    have hB₀dirOn : DirectedOn (· ≤ ·) B₀ := fun q₁ hq₁ q₂ hq₂ ↦ by
      have htot : h' q₁ ≤ h' q₂ ∨ h' q₂ ≤ h' q₁ :=
        (isDownLinear_iff.mp hxDL).total (hB₀_le_x q₁ hq₁) (hB₀_le_x q₂ hq₂)
      rcases htot with h12 | h21
      · exact ⟨q₂, hq₂, (hh'_le q₁ q₂).mp h12, le_rfl⟩
      · exact ⟨q₁, hq₁, le_rfl, (hh'_le q₂ q₁).mp h21⟩
    obtain ⟨q, hqlub⟩ := Order.IsDirectedComplete.exists_isLUB hB₀ne hB₀dirOn
    have hqB₀ : q ∈ B₀ := hB₀dir Subset.rfl hB₀ne hB₀dirOn hqlub
    refine ⟨q, le_antisymm ?_ (scottPrincipalClosed_le_of_mem hqB₀)⟩
    intro z hzB
    have hmem : WithScott.ofScott z ∈ B₀ := by simpa [B₀] using hzB
    have hle : WithScott.ofScott z ≤ q := hqlub.1 hmem
    exact mem_irrToCloseds_scottPrincipalClosed.mpr
      (WithScott.toScott_ofScott z ▸ (toScottIso Q).monotone hle)
  have hP_to_Q : ∀ x : P,
      ∃ q : Q, H (irrToCloseds (scottPrincipalClosed x)) =
        irrToCloseds (scottPrincipalClosed q) := fun x ↦ by
    obtain ⟨D, hDne, hDdir, hDdl, hDlub⟩ := hDL x
    let E : Set Q :=
      {q : Q | ∃ d ∈ D, H (irrToCloseds (scottPrincipalClosed d)) =
        irrToCloseds (scottPrincipalClosed q)}
    have hEne : E.Nonempty :=
      let ⟨d₀, hd₀⟩ := hDne
      let ⟨q₀, hq₀⟩ := hdl_step d₀ (hDdl d₀ hd₀)
      ⟨q₀, d₀, hd₀, hq₀⟩
    have hEdir : DirectedOn (· ≤ ·) E := by
      rintro q₁ ⟨d₁, hd₁D, hq₁⟩ q₂ ⟨d₂, hd₂D, hq₂⟩
      obtain ⟨d₃, hd₃D, h₁₃, h₂₃⟩ := hDdir d₁ hd₁D d₂ hd₂D
      obtain ⟨q₃, hq₃⟩ := hdl_step d₃ (hDdl d₃ hd₃D)
      refine ⟨q₃, ⟨d₃, hd₃D, hq₃⟩, ?_, ?_⟩
      · change q₁ ≤ q₃
        rw [← scottPrincipalClosed_le_iff, ← irrToCloseds_le_iff, ← hq₁, ← hq₃]
        exact H.monotone (irrToCloseds_le_iff.mpr (scottPrincipalClosed_le_iff.mpr h₁₃))
      · change q₂ ≤ q₃
        rw [← scottPrincipalClosed_le_iff, ← irrToCloseds_le_iff, ← hq₂, ← hq₃]
        exact H.monotone (irrToCloseds_le_iff.mpr (scottPrincipalClosed_le_iff.mpr h₂₃))
    obtain ⟨q, hqlub⟩ := Order.IsDirectedComplete.exists_isLUB hEne hEdir
    refine ⟨q, ?_⟩
    rw [irrToCloseds_scottPrincipalClosed_eq_sSup_of_directed hDne hDdir hDlub, map_sSup H,
      irrToCloseds_scottPrincipalClosed_eq_sSup_of_directed hEne hEdir hqlub]
    congr 1
    ext C
    constructor
    · rintro ⟨_, ⟨d, hdD, rfl⟩, rfl⟩
      obtain ⟨r, hr⟩ := hdl_step d (hDdl d hdD)
      exact ⟨r, ⟨d, hdD, hr⟩, hr.symm⟩
    · rintro ⟨r, ⟨d, hdD, hr⟩, rfl⟩
      exact ⟨irrToCloseds (scottPrincipalClosed d), ⟨d, hdD, rfl⟩, hr⟩
  choose h hh using hP_to_Q
  refine ⟨⟨⟨h, h', fun x ↦ ?_, fun q ↦ ?_⟩, fun {x₁ x₂} ↦ ?_⟩⟩
  · have heq : irrToCloseds (scottPrincipalClosed (h' (h x))) =
        irrToCloseds (scottPrincipalClosed x) := by
      rw [← hh' (h x), ← hh x, H.symm_apply_apply]
    exact scottPrincipalClosed_inj.mp (irrToCloseds_inj.mp heq)
  · have heq : irrToCloseds (scottPrincipalClosed (h (h' q))) =
        irrToCloseds (scottPrincipalClosed q) := by
      rw [← hh (h' q), ← hh' q, H.apply_symm_apply]
    exact scottPrincipalClosed_inj.mp (irrToCloseds_inj.mp heq)
  · change h x₁ ≤ h x₂ ↔ x₁ ≤ x₂
    rw [← scottPrincipalClosed_le_iff, ← irrToCloseds_le_iff, ← hh x₁, ← hh x₂, H.le_iff_le,
      irrToCloseds_le_iff, scottPrincipalClosed_le_iff]

end Theorem315

end Papers.arxiv_1709_03700
