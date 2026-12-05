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
# Quasicontinuous Dcpos, Hypercontinuous Lattices, and Section 3 (`arXiv:1709.03700v4`)

This module formalizes the quasicontinuous-element criteria for $C_\sigma$-uniqueness from
Section 3 of Dongsheng Zhao and Luoshan Xu, *Uniqueness of directed complete posets based on Scott
closed set lattices* (`arXiv:1709.03700v4`, LMCS 14(2:10) 2018), using standard Lean axioms:

- Sobriety of quasicontinuous dcpos (`quasiSober_withScott_of_isQuasicontinuous`, Proposition
  III-3.7 of Gierz et al. 2003);
- Hypercontinuous complete lattices (`UpperWayBelow`, `IsHypercontinuous`) and the
  characterization `isQuasicontinuous_iff_isHypercontinuous_opens_withScott` (Theorem VII-3.9 of
  Gierz et al. 2003);
- Lemma 3.8 (`lemma_3_8_isCσUnique_of_isQuasicontinuous`);
- Theorem 3.9 (`theorem_3_9_isCσUnique_of_quasicontinuousElements`);
- Down-linear elements are quasicontinuous (`isContinuousPreorder_Iic_of_isDownLinear`,
  `isQuasicontinuousElement_of_isDownLinear`) and Corollary 3.10
  (`corollary_3_10_isCσUnique_of_boundedSober_downLinear`).
-/

public section

namespace Papers.arxiv_1709_03700

open Set Topology TopologicalSpace Order

universe u v

/-! ### Private order-isomorphism transport helpers -/

section TransportHelpers

private def toScottOrderIso' (P : Type u) [Preorder P] : P ≃o WithScott P :=
  ⟨WithScott.toScott, Iff.rfl⟩

private theorem directedOn_image_orderIso' {A : Type u} {B : Type v} [Preorder A] [Preorder B]
    (e : A ≃o B) {D : Set A} (hD : DirectedOn (· ≤ ·) D) : DirectedOn (· ≤ ·) (e '' D) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨c, hc, hac, hbc⟩ := hD a ha b hb
  exact ⟨e c, mem_image_of_mem e hc, e.monotone hac, e.monotone hbc⟩

private theorem isLUB_image_orderIso' {A : Type u} {B : Type v} [Preorder A] [Preorder B]
    (e : A ≃o B) {D : Set A} {u : A} (hu : IsLUB D u) : IsLUB (e '' D) (e u) :=
  ⟨by rintro _ ⟨a, ha, rfl⟩; exact e.monotone (hu.1 ha),
    fun _ hw ↦ e.le_symm_apply.mp
      (hu.2 fun _ ha ↦ e.le_symm_apply.mpr (hw (mem_image_of_mem e ha)))⟩

private theorem upperClosure_image_orderIso {A : Type u} {B : Type v} [Preorder A] [Preorder B]
    (e : A ≃o B) (F : Set A) :
    (upperClosure (e '' F) : Set B) = e '' (upperClosure F : Set A) := by
  ext y
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hay⟩
    exact ⟨e.symm y, ⟨a, ha, e.le_symm_apply.mpr hay⟩, e.apply_symm_apply y⟩
  · rintro ⟨x, ⟨a, ha, hax⟩, rfl⟩
    exact ⟨e a, mem_image_of_mem e ha, e.monotone hax⟩

private theorem setWayBelow_image_orderIso {A : Type u} {B : Type v} [Preorder A] [Preorder B]
    (e : A ≃o B) {F G : Set A} (h : SetWayBelow F G) : SetWayBelow (e '' F) (e '' G) := by
  rw [setWayBelow_iff] at h ⊢
  intro D u hDne hDdir hDu ⟨_, ⟨g, hg, rfl⟩, hgu⟩
  have hD'ne : (e.symm '' D).Nonempty := hDne.image e.symm
  have hD'dir : DirectedOn (· ≤ ·) (e.symm '' D) := directedOn_image_orderIso' e.symm hDdir
  have hD'lub : IsLUB (e.symm '' D) (e.symm u) := isLUB_image_orderIso' e.symm hDu
  obtain ⟨_, ⟨d, hdD, rfl⟩, hdF⟩ :=
    h (e.symm u) hD'ne hD'dir hD'lub ⟨g, hg, e.le_symm_apply.mpr hgu⟩
  refine ⟨d, hdD, ?_⟩
  rw [upperClosure_image_orderIso]
  exact ⟨e.symm d, hdF, e.apply_symm_apply d⟩

private theorem isQuasicontinuous_of_orderIso {A : Type u} {B : Type v} [Preorder A] [Preorder B]
    (e : A ≃o B) [Order.IsQuasicontinuous A] : Order.IsQuasicontinuous B := by
  rw [Order.isQuasicontinuous_iff]
  intro y
  obtain ⟨ℱ, hℱne, hℱprop, hℱfilt, hℱinter⟩ :=
    Order.IsQuasicontinuous.exists_filtered_finite (e.symm y)
  refine ⟨(fun F : Set A ↦ e '' F) '' ℱ, hℱne.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨hFne, hFfin, hFwb⟩ := hℱprop F hF
    refine ⟨hFne.image e, hFfin.image e, ?_⟩
    have hwb := setWayBelow_image_orderIso e hFwb
    simpa [image_singleton] using hwb
  · rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
    obtain ⟨F₃, hF₃, hsub⟩ := hℱfilt F₁ hF₁ F₂ hF₂
    refine ⟨e '' F₃, mem_image_of_mem _ hF₃, ?_⟩
    rw [upperClosure_image_orderIso, upperClosure_image_orderIso]
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨a, (hsub ha).1, rfl⟩, ⟨a, (hsub ha).2, rfl⟩⟩
  · intro z hz
    simp only [mem_iInter, forall_mem_image] at hz
    have hmem : e.symm z ∈ ⋂ F ∈ ℱ, (upperClosure F : Set A) := by
      simp only [mem_iInter]
      intro F hF
      have hFz := hz hF
      rw [upperClosure_image_orderIso] at hFz
      obtain ⟨a, ha, haz⟩ := hFz
      rwa [← haz, e.symm_apply_apply]
    have hle : y ≤ e (e.symm z) := e.symm_apply_le.mp (hℱinter hmem)
    simpa [mem_Ici] using hle

private def specializationWithScottOrderIso (P : Type u) [PartialOrder P] :
    Specialization (WithScott P) ≃o P where
  toEquiv := Specialization.ofEquiv.trans WithScott.ofScott
  map_rel_iff' := fun {a b} ↦ by
    change WithScott.ofScott (Specialization.ofEquiv a) ≤
        WithScott.ofScott (Specialization.ofEquiv b) ↔ a ≤ b
    rw [← Specialization.ofEquiv_specializes_ofEquiv, withScott_specializes_iff]
    rfl

end TransportHelpers

/-! ### Proposition III-3.7 of [comp]: sobriety of quasicontinuous dcpos -/

section QuasicontinuousSober

/-- Every quasicontinuous dcpo has a sober Scott space (Proposition III-3.7 of Gierz et al. 2003,
cited at `lmc-zhao-xu_version_3.tex:328`). -/
theorem quasiSober_withScott_of_isQuasicontinuous {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] [Order.IsQuasicontinuous P] :
    QuasiSober (WithScott P) := by
  have : Order.IsQuasicontinuous (WithScott P) :=
    isQuasicontinuous_of_orderIso (toScottOrderIso' P)
  refine ⟨fun {A} hAirr hAcl ↦ ?_⟩
  have hAord := Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp hAcl
  let M : Set (Set (WithScott P)) :=
    {F | F.Nonempty ∧ F.Finite ∧ ∃ x ∈ A, SetWayBelow F {x}}
  have hMne : M.Nonempty := by
    obtain ⟨x₀, hx₀A⟩ := hAirr.nonempty
    obtain ⟨ℱ, ⟨F₀, hF₀⟩, hℱprop, _, _⟩ := Order.IsQuasicontinuous.exists_filtered_finite x₀
    obtain ⟨hne, hfin, hwb⟩ := hℱprop F₀ hF₀
    exact ⟨F₀, hne, hfin, x₀, hx₀A, hwb⟩
  have hMfin : ∀ F ∈ M, F.Finite := fun _ hF ↦ hF.2.1
  have hMhit : ∀ F ∈ M, (A ∩ (upperClosure F : Set (WithScott P))).Nonempty := by
    rintro F ⟨_, _, x, hxA, hFx⟩
    exact ⟨x, hxA, hFx.subset_upperClosure (mem_singleton x)⟩
  have hMfilt : ∀ F₁ ∈ M, ∀ F₂ ∈ M, ∃ F₃ ∈ M,
      F₃ ⊆ (upperClosure F₁ : Set (WithScott P)) ∩ (upperClosure F₂ : Set (WithScott P)) := by
    rintro F₁ ⟨_, _, x₁, hx₁A, hF₁x₁⟩ F₂ ⟨_, _, x₂, hx₂A, hF₂x₂⟩
    let U₁ : Set (WithScott P) := {z | SetWayBelow F₁ {z}}
    let U₂ : Set (WithScott P) := {z | SetWayBelow F₂ {z}}
    have hU₁ : IsOpen U₁ := by
      rw [Topology.IsScott.topology_eq (α := WithScott P) (D := univ)]
      exact Topology.IsScott.isOpen_setOf_setWayBelow F₁
    have hU₂ : IsOpen U₂ := by
      rw [Topology.IsScott.topology_eq (α := WithScott P) (D := univ)]
      exact Topology.IsScott.isOpen_setOf_setWayBelow F₂
    obtain ⟨z, hzA, hzU₁, hzU₂⟩ := hAirr.isPreirreducible U₁ U₂ hU₁ hU₂
      ⟨x₁, hx₁A, hF₁x₁⟩ ⟨x₂, hx₂A, hF₂x₂⟩
    obtain ⟨ℱ, hℱne, hℱprop, hℱfilt, hℱinter⟩ :=
      Order.IsQuasicontinuous.exists_filtered_finite z
    have hexF₃ : ∃ F₃ ∈ ℱ, F₃ ⊆ U₁ ∩ U₂ := by
      by_contra hnot
      push Not at hnot
      let C : Set (WithScott P) := (U₁ ∩ U₂)ᶜ
      have hCcl : IsClosed C := (hU₁.inter hU₂).isClosed_compl
      have hCord := Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp hCcl
      have hChit : ∀ F ∈ ℱ, (C ∩ (upperClosure F : Set (WithScott P))).Nonempty := by
        intro F hF
        obtain ⟨y, hyF, hyU⟩ := Set.not_subset.mp (hnot F hF)
        exact ⟨y, hyU, subset_upperClosure hyF⟩
      obtain ⟨D, hDne, hDdir, hDsub, hDhit⟩ :=
        Order.exists_directedOn_inter_of_filtered_finite hℱne
          (fun F hF ↦ (hℱprop F hF).2.1) hℱfilt hCord.1 hChit
      obtain ⟨u, hulub⟩ := Order.IsDirectedComplete.exists_isLUB hDne hDdir
      have huC : u ∈ C := hCord.2 (hDsub.trans inter_subset_left) hDne hDdir hulub
      have hzu : z ≤ u := by
        apply hℱinter
        simp only [mem_iInter]
        intro F hF
        obtain ⟨d, hdD, hdF⟩ := hDhit F hF
        exact upperClosure F |>.upper (hulub.1 hdD) hdF
      have hzC : z ∈ C := hCord.1 hzu huC
      exact hzC ⟨hzU₁, hzU₂⟩
    obtain ⟨F₃, hF₃ℱ, hF₃sub⟩ := hexF₃
    obtain ⟨hF₃ne, hF₃fin, hF₃wb⟩ := hℱprop F₃ hF₃ℱ
    refine ⟨F₃, ⟨hF₃ne, hF₃fin, z, hzA, hF₃wb⟩, fun y hyF₃ ↦ ?_⟩
    obtain ⟨hyU₁, hyU₂⟩ := hF₃sub hyF₃
    exact ⟨hyU₁.subset_upperClosure (mem_singleton y),
      hyU₂.subset_upperClosure (mem_singleton y)⟩
  obtain ⟨D, hDne, hDdir, hDsub, hDhit⟩ :=
    Order.exists_directedOn_inter_of_filtered_finite hMne hMfin hMfilt hAord.1 hMhit
  obtain ⟨d, hdlub⟩ := Order.IsDirectedComplete.exists_isLUB hDne hDdir
  have hdA : d ∈ A := hAord.2 (hDsub.trans inter_subset_left) hDne hDdir hdlub
  refine ⟨d, le_antisymm (closure_minimal (singleton_subset_iff.mpr hdA) hAcl) fun x hxA ↦ ?_⟩
  rw [Topology.IsScott.closure_singleton, mem_Iic]
  by_contra hxd
  obtain ⟨F, hFne, hFfin, hFwb, hdF⟩ :=
    Order.IsQuasicontinuous.exists_finite_setWayBelow_notMem hxd
  have hFM : F ∈ M := ⟨hFne, hFfin, x, hxA, hFwb⟩
  obtain ⟨y, hyD, hyF⟩ := hDhit F hFM
  exact hdF ((upperClosure F).upper (hdlub.1 hyD) hyF)

end QuasicontinuousSober

/-! ### Hypercontinuous complete lattices and Theorem VII-3.9 of [comp] -/

section Hypercontinuous

/-- Upper-topology way-below relation on a preorder `L`: `a ≪_u b` iff there exists a finite set
`ℱ ⊆ L` whose elements do not lie above `b`, such that every `u` lying below no element of `ℱ`
satisfies `a ≤ u`. -/
def UpperWayBelow {L : Type u} [Preorder L] (a b : L) : Prop :=
  ∃ ℱ : Set L, ℱ.Finite ∧ (∀ w ∈ ℱ, ¬ b ≤ w) ∧ ∀ u : L, (∀ w ∈ ℱ, ¬ u ≤ w) → a ≤ u

theorem upperWayBelow_def {L : Type u} [Preorder L] (a b : L) :
    UpperWayBelow a b =
      (∃ ℱ : Set L, ℱ.Finite ∧ (∀ w ∈ ℱ, ¬ b ≤ w) ∧ ∀ u : L, (∀ w ∈ ℱ, ¬ u ≤ w) → a ≤ u) := by
  rfl

@[simp]
theorem upperWayBelow_iff {L : Type u} [Preorder L] {a b : L} :
    UpperWayBelow a b ↔
      ∃ ℱ : Set L, ℱ.Finite ∧ (∀ w ∈ ℱ, ¬ b ≤ w) ∧ ∀ u : L, (∀ w ∈ ℱ, ¬ u ≤ w) → a ≤ u := by
  rfl

theorem upperWayBelow_le {L : Type u} [Preorder L] {a b : L} (h : UpperWayBelow a b) : a ≤ b := by
  obtain ⟨_, _, hb, hu⟩ := h
  exact hu b hb

/-- A complete lattice `L` is *hypercontinuous* if every element `b : L` is the supremum of
`{a : L | UpperWayBelow a b}` (Theorem VII-3.9 of Gierz et al. 2003,
`lmc-zhao-xu_version_3.tex:328`). -/
def IsHypercontinuous (L : Type u) [CompleteLattice L] : Prop :=
  ∀ b : L, sSup {a : L | UpperWayBelow a b} = b

theorem isHypercontinuous_def (L : Type u) [CompleteLattice L] :
    IsHypercontinuous L = (∀ b : L, sSup {a : L | UpperWayBelow a b} = b) := by
  rfl

@[simp]
theorem isHypercontinuous_iff {L : Type u} [CompleteLattice L] :
    IsHypercontinuous L ↔ ∀ b : L, sSup {a : L | UpperWayBelow a b} = b := by
  rfl

/-- Hypercontinuity is preserved under order isomorphisms of complete lattices. -/
theorem isHypercontinuous_of_orderIso {L₁ : Type u} {L₂ : Type v}
    [CompleteLattice L₁] [CompleteLattice L₂]
    (h : IsHypercontinuous L₁) (e : L₁ ≃o L₂) : IsHypercontinuous L₂ := by
  rw [isHypercontinuous_iff] at h ⊢
  intro b
  refine le_antisymm (sSup_le fun _ ha ↦ upperWayBelow_le ha) ?_
  have hsub : e '' {a : L₁ | UpperWayBelow a (e.symm b)} ⊆ {c : L₂ | UpperWayBelow c b} := by
    rintro _ ⟨a, ⟨ℱ, hℱfin, hℱb, hℱu⟩, rfl⟩
    refine ⟨e '' ℱ, hℱfin.image e, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩ hbw
      exact hℱb w hw (e.symm_apply_le.mpr hbw)
    · intro u hu
      have h1 : ∀ w ∈ ℱ, ¬ e.symm u ≤ w := fun w hw hle ↦
        hu (e w) (mem_image_of_mem e hw) (e.symm_apply_le.mp hle)
      exact e.le_symm_apply.mp (hℱu (e.symm u) h1)
  calc
    b = e (e.symm b) := (e.apply_symm_apply b).symm
    _ = e (sSup {a : L₁ | UpperWayBelow a (e.symm b)}) := by rw [h (e.symm b)]
    _ = sSup (e '' {a : L₁ | UpperWayBelow a (e.symm b)}) := map_sSup e _
    _ ≤ sSup {c : L₂ | UpperWayBelow c b} := sSup_le_sSup hsub

/-- For any `T0` topological space `X`, `IsHypercontinuous (Opens X)` is equivalent to
`IsLocallyFinitaryCompact X`. -/
theorem isHypercontinuous_opens_iff_isLocallyFinitaryCompact (X : Type u) [TopologicalSpace X]
    [T0Space X] :
    IsHypercontinuous (Opens X) ↔ TopologicalSpace.IsLocallyFinitaryCompact X := by
  rw [isHypercontinuous_iff, TopologicalSpace.isLocallyFinitaryCompact_iff]
  constructor
  · intro hHyp
    refine ⟨inferInstance, fun {y} {V} hV hyV ↦ ?_⟩
    let V₀ : Opens X := ⟨V, hV⟩
    have hySup : y ∈ (sSup {U : Opens X | UpperWayBelow U V₀} : Opens X) := by
      rw [hHyp V₀]; exact hyV
    rw [Opens.mem_sSup] at hySup
    obtain ⟨U, hUV, hyU⟩ := hySup
    obtain ⟨ℱ, hℱfin, hℱV, hℱU⟩ := hUV
    have hchoose : ∀ W : ℱ, ∃ g : X, g ∈ V ∧ g ∉ (W.1 : Set X) := fun W ↦ by
      have hnot : ¬ (V₀ : Set X) ⊆ (W.1 : Set X) := hℱV W.1 W.2
      exact Set.not_subset.mp hnot
    choose g hgV hgW using hchoose
    let G : Set X := Set.range g
    have hGV : G ⊆ V := by rintro _ ⟨W, rfl⟩; exact hgV W
    have : Finite ℱ := hℱfin.to_subtype
    have hGfin : G.Finite := finite_range g
    have hUsub : (U : Set X) ⊆ nhdsKer G := by
      intro z hzU
      rw [nhdsKer_def, mem_sInter]
      rintro U' ⟨hU'open, hGU'⟩
      let U'₀ : Opens X := ⟨U', hU'open⟩
      have hUle : U ≤ U'₀ := hℱU U'₀ fun W hW hle ↦
        hgW ⟨W, hW⟩ (hle (hGU' ⟨⟨W, hW⟩, rfl⟩))
      exact hUle hzU
    exact ⟨G, hGV, hGfin, interior_maximal hUsub U.isOpen hyU⟩
  · rintro ⟨_, hLFC⟩ V
    refine le_antisymm (sSup_le fun _ hUV ↦ upperWayBelow_le hUV) fun x hxV ↦ ?_
    obtain ⟨G, hGV, hGfin, hxint⟩ := hLFC V.isOpen hxV
    let U : Opens X := ⟨interior (nhdsKer G), isOpen_interior⟩
    have hUV : UpperWayBelow U V := by
      let φ : X → Opens X := fun g ↦ ⟨(closure ({g} : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
      refine ⟨φ '' G, hGfin.image φ, ?_, ?_⟩
      · rintro _ ⟨g, hgG, rfl⟩ hle
        exact hle (hGV hgG) (subset_closure (mem_singleton g))
      · intro U' hU'
        have hGU' : G ⊆ (U' : Set X) := by
          intro g hgG
          have hnot : ¬ (U' : Set X) ⊆ (closure ({g} : Set X))ᶜ :=
            hU' (φ g) (mem_image_of_mem φ hgG)
          obtain ⟨y, hyU', hycl⟩ := Set.not_subset.mp hnot
          rw [mem_compl_iff, not_not, ← specializes_iff_mem_closure] at hycl
          exact hycl.mem_open U'.isOpen hyU'
        have hker : nhdsKer G ⊆ (U' : Set X) := by
          intro z hz
          rw [nhdsKer_def, mem_sInter] at hz
          exact hz (U' : Set X) ⟨U'.isOpen, hGU'⟩
        exact interior_subset.trans hker
    rw [Opens.mem_sSup]
    exact ⟨U, hUV, hxint⟩

/-- The Scott open-set lattice of a quasicontinuous dcpo is hypercontinuous. -/
theorem isHypercontinuous_opens_withScott_of_isQuasicontinuous {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] [Order.IsQuasicontinuous P] :
    IsHypercontinuous (Opens (WithScott P)) := by
  have : T0Space (WithScott P) := t0Space_withScott P
  have : Order.IsQuasicontinuous (WithScott P) :=
    isQuasicontinuous_of_orderIso (toScottOrderIso' P)
  have : TopologicalSpace.IsLocallyFinitaryCompact (WithScott P) :=
    TopologicalSpace.IsLocallyFinitaryCompact.of_isScott_isQuasicontinuous (WithScott P)
  exact (isHypercontinuous_opens_iff_isLocallyFinitaryCompact (WithScott P)).mpr inferInstance

/-- If the Scott open-set lattice of a dcpo `P` is hypercontinuous, then `P` is quasicontinuous. -/
theorem isQuasicontinuous_of_isHypercontinuous_opens_withScott {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] (hHyp : IsHypercontinuous (Opens (WithScott P))) :
    Order.IsQuasicontinuous P := by
  have : T0Space (WithScott P) := t0Space_withScott P
  have : TopologicalSpace.IsLocallyFinitaryCompact (WithScott P) :=
    (isHypercontinuous_opens_iff_isLocallyFinitaryCompact (WithScott P)).mp hHyp
  have : TopologicalSpace.IsDSpace (WithScott P) := isDSpace_withScott P
  have : Order.IsQuasicontinuous (Specialization (WithScott P)) :=
    TopologicalSpace.isQuasicontinuous_specialization_of_isLocallyFinitaryCompact (WithScott P)
  exact isQuasicontinuous_of_orderIso (specializationWithScottOrderIso P)

/-- Theorem VII-3.9 of Gierz et al. 2003 (`lmc-zhao-xu_version_3.tex:328`): a dcpo `P` is
quasicontinuous iff its Scott open-set lattice `Opens (WithScott P)` is hypercontinuous. -/
theorem isQuasicontinuous_iff_isHypercontinuous_opens_withScott {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] :
    Order.IsQuasicontinuous P ↔ IsHypercontinuous (Opens (WithScott P)) :=
  ⟨fun _ ↦ isHypercontinuous_opens_withScott_of_isQuasicontinuous,
    isQuasicontinuous_of_isHypercontinuous_opens_withScott⟩

end Hypercontinuous

/-! ### Lemma 3.8 and Theorem 3.9 -/

section Lemma38AndTheorem39

/-- Lemma 3.8 (`lmc-zhao-xu_version_3.tex:333-335`): every quasicontinuous dcpo is
$C_\sigma$-unique. -/
theorem lemma_3_8_isCσUnique_of_isQuasicontinuous {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] [Order.IsQuasicontinuous P] :
    IsCσUnique.{u, v} P := by
  rw [isCσUnique_iff]
  intro Q _ _ ⟨e⟩
  have hHypQ : IsHypercontinuous (Opens (WithScott Q)) :=
    isHypercontinuous_of_orderIso isHypercontinuous_opens_withScott_of_isQuasicontinuous
      (opensOrderIsoOfClosedsOrderIso e)
  have : Order.IsQuasicontinuous Q :=
    isQuasicontinuous_of_isHypercontinuous_opens_withScott hHypQ
  have hSobP : QuasiSober (WithScott P) := quasiSober_withScott_of_isQuasicontinuous
  have : QuasiSober (WithScott Q) := quasiSober_withScott_of_isQuasicontinuous
  have : T0Space (WithScott Q) := t0Space_withScott Q
  exact theorem_3_2_sober_boundedSober_iso hSobP isBoundedSober_of_quasiSober ⟨e⟩

private theorem exists_principal_of_quasicontinuousElement {P : Type u} {Q : Type v}
    [PartialOrder P] [Order.IsDirectedComplete P] [PartialOrder Q] [Order.IsDirectedComplete Q]
    (e : Closeds (WithScott P) ≃o Closeds (WithScott Q)) {x : P}
    (hx : IsQuasicontinuousElement x) :
    ∃ y : Q,
      irreducibleClosedsOrderIsoOfClosedsOrderIso e (scottPrincipalClosed x) =
        scottPrincipalClosed y := by
  have : Order.IsQuasicontinuous (Set.Iic x) := isQuasicontinuousElement_iff.mp hx
  have hIic_dcpo : Order.IsDirectedComplete (Set.Iic x) :=
    isDirectedComplete_subtype_of_dirSupClosed fun D hDsub _ _ _ hu ↦ hu.2 fun _ hd ↦ hDsub hd
  let A : Closeds (WithScott Q) := e (irrToCloseds (scottPrincipalClosed x))
  let A₀ : Set Q := {q : Q | WithScott.toScott q ∈ (A : Set (WithScott Q))}
  have hA₀cl : IsClosed (WithScott.toScott '' A₀) := by
    have heq : WithScott.toScott '' A₀ = (A : Set (WithScott Q)) := by
      ext z
      exact ⟨by rintro ⟨_, hq, rfl⟩; exact hq,
        fun hz ↦ ⟨WithScott.ofScott z, by simpa [A₀] using hz, WithScott.toScott_ofScott z⟩⟩
    exact heq ▸ A.isClosed
  have hA₀_dcpo : Order.IsDirectedComplete A₀ := isDirectedComplete_subtype_of_isClosed hA₀cl
  let eIic : Set.Iic (irrToCloseds (scottPrincipalClosed x)) ≃o Set.Iic A :=
    { toFun := fun B ↦ ⟨e B.1, e.monotone B.2⟩
      invFun := fun C ↦ ⟨e.symm C.1, e.symm_apply_le.mpr C.2⟩
      left_inv := fun B ↦ Subtype.ext (e.symm_apply_apply B.1)
      right_inv := fun C ↦ Subtype.ext (e.apply_symm_apply C.1)
      map_rel_iff' := fun {_ _} ↦ e.le_iff_le }
  let eCloseds : Closeds (WithScott (Set.Iic x)) ≃o Closeds (WithScott A₀) :=
    (closedsWithScottIicOrderIso x).trans (eIic.trans (closedsWithScottSubtypeOrderIso A).symm)
  obtain ⟨φ⟩ := (isCσUnique_iff.mp
    (lemma_3_8_isCσUnique_of_isQuasicontinuous (P := Set.Iic x))) A₀ ⟨eCloseds⟩
  let y : Q := (φ ⟨x, le_rfl⟩).1
  refine ⟨y, irrToCloseds_inj.mp (Closeds.ext ?_)⟩
  rw [irrToCloseds_irreducibleClosedsOrderIsoOfClosedsOrderIso, coe_irrToCloseds,
    coe_scottPrincipalClosed]
  change (A : Set (WithScott Q)) = Set.Iic (WithScott.toScott y)
  ext z
  have hAord := Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp A.isClosed
  constructor
  · intro hzA
    have hmem : WithScott.ofScott z ∈ A₀ := by simpa [A₀] using hzA
    have hle : φ.symm ⟨WithScott.ofScott z, hmem⟩ ≤ ⟨x, le_rfl⟩ :=
      (φ.symm ⟨WithScott.ofScott z, hmem⟩).2
    have hle' : ⟨WithScott.ofScott z, hmem⟩ ≤ φ ⟨x, le_rfl⟩ := φ.symm_apply_le.mp hle
    exact (WithScott.toScott_ofScott z).symm ▸ hle'
  · intro hzy
    exact hAord.1 hzy (φ ⟨x, le_rfl⟩).2

/-- Theorem 3.9 (`lmc-zhao-xu_version_3.tex:340-375`): a bounded-sober dcpo in which every element
is the supremum of a directed set of quasicontinuous elements is $C_\sigma$-unique. -/
theorem theorem_3_9_isCσUnique_of_quasicontinuousElements {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] (hBnd : IsBoundedSober (WithScott P))
    (hQc : ∀ x : P, ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧
      (∀ d ∈ D, IsQuasicontinuousElement d) ∧ IsLUB D x) :
    IsCσUnique.{u, v} P := by
  rw [isCσUnique_iff]
  intro Q _ _ ⟨e⟩
  let eIrr := irreducibleClosedsOrderIsoOfClosedsOrderIso e
  have hex : ∀ x : P, ∃ y : Q, eIrr (scottPrincipalClosed x) = scottPrincipalClosed y := by
    intro x
    obtain ⟨D, hDne, hDdir, hDqc, hDlub⟩ := hQc x
    choose g hg using fun d : D ↦ exists_principal_of_quasicontinuousElement e (hDqc d.1 d.2)
    have hg_mono : ∀ d₁ d₂ : D, d₁.1 ≤ d₂.1 → g d₁ ≤ g d₂ := fun d₁ d₂ hle ↦ by
      rw [← scottPrincipalClosed_le_iff, ← hg d₁, ← hg d₂, eIrr.le_iff_le,
        scottPrincipalClosed_le_iff]
      exact hle
    let E : Set Q := Set.range g
    have hEne : E.Nonempty := let ⟨d, hd⟩ := hDne; ⟨g ⟨d, hd⟩, ⟨d, hd⟩, rfl⟩
    have hEdir : DirectedOn (· ≤ ·) E := by
      rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩
      obtain ⟨d₃, hd₃D, h₁₃, h₂₃⟩ := hDdir d₁.1 d₁.2 d₂.1 d₂.2
      exact ⟨g ⟨d₃, hd₃D⟩, ⟨⟨d₃, hd₃D⟩, rfl⟩, hg_mono d₁ ⟨d₃, hd₃D⟩ h₁₃, hg_mono d₂ ⟨d₃, hd₃D⟩ h₂₃⟩
    obtain ⟨y, hylub⟩ := Order.IsDirectedComplete.exists_isLUB hEne hEdir
    have himg : eIrr '' (scottPrincipalClosed '' D) = scottPrincipalClosed '' E := by
      ext G
      constructor
      · rintro ⟨_, ⟨d, hdD, rfl⟩, rfl⟩
        exact ⟨g ⟨d, hdD⟩, ⟨⟨d, hdD⟩, rfl⟩, (hg ⟨d, hdD⟩).symm⟩
      · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
        exact ⟨scottPrincipalClosed d.1, mem_image_of_mem _ d.2, hg d⟩
    have hlub1 : IsLUB (eIrr '' (scottPrincipalClosed '' D)) (eIrr (scottPrincipalClosed x)) :=
      isLUB_image_orderIso' eIrr (isLUB_scottPrincipalClosed_of_directed hDne hDdir hDlub)
    have hlub2 : IsLUB (scottPrincipalClosed '' E) (scottPrincipalClosed y) :=
      isLUB_scottPrincipalClosed_of_directed hEne hEdir hylub
    exact ⟨y, hlub1.unique (himg ▸ hlub2)⟩
  choose f hf using hex
  have hf_le : ∀ {x₁ x₂ : P}, f x₁ ≤ f x₂ ↔ x₁ ≤ x₂ := fun {x₁ x₂} ↦ by
    rw [← scottPrincipalClosed_le_iff, ← hf x₁, ← hf x₂, eIrr.le_iff_le,
      scottPrincipalClosed_le_iff]
  have hf_inj : Function.Injective f := fun x₁ x₂ h ↦
    le_antisymm (hf_le.mp h.le) (hf_le.mp h.ge)
  have hrange_low : IsLowerSet (Set.range f) := by
    rintro _ y hy ⟨x, rfl⟩
    let H : IrreducibleCloseds (WithScott P) := eIrr.symm (scottPrincipalClosed y)
    have hHle : H ≤ scottPrincipalClosed x := by
      rw [← eIrr.le_iff_le, eIrr.apply_symm_apply, hf x, scottPrincipalClosed_le_iff]
      exact hy
    obtain ⟨z, hz⟩ := (isBoundedSober_iff.mp hBnd).2 H ⟨WithScott.toScott x, by
      rw [Topology.IsScott.closure_singleton, ← coe_scottPrincipalClosed]
      exact hHle⟩
    have hHeq : H = scottPrincipalClosed (WithScott.ofScott z) :=
      IrreducibleCloseds.ext (by
        rw [hz, coe_scottPrincipalClosed, Topology.IsScott.closure_singleton,
          WithScott.toScott_ofScott])
    have hyeq : scottPrincipalClosed y = scottPrincipalClosed (f (WithScott.ofScott z)) := by
      rw [← hf, ← hHeq, eIrr.apply_symm_apply]
    exact ⟨WithScott.ofScott z, (scottPrincipalClosed_inj.mp hyeq).symm⟩
  have hrange_dir : DirSupClosed (Set.range f) := by
    intro E hEsub hEne hEdir u hulub
    let D : Set P := f ⁻¹' E
    have hfD : f '' D = E := Set.image_preimage_eq_of_subset hEsub
    have hDne : D.Nonempty := by
      obtain ⟨y, hyE⟩ := hEne
      obtain ⟨x, rfl⟩ := hEsub hyE
      exact ⟨x, hyE⟩
    have hDdir : DirectedOn (· ≤ ·) D := by
      intro a ha b hb
      obtain ⟨c, hcE, hac, hbc⟩ := hEdir (f a) ha (f b) hb
      obtain ⟨x, rfl⟩ := hEsub hcE
      exact ⟨x, hcE, hf_le.mp hac, hf_le.mp hbc⟩
    obtain ⟨x, hxlub⟩ := Order.IsDirectedComplete.exists_isLUB hDne hDdir
    have himg : eIrr '' (scottPrincipalClosed '' D) = scottPrincipalClosed '' E := by
      rw [← hfD]
      ext G
      constructor
      · rintro ⟨_, ⟨d, hdD, rfl⟩, rfl⟩
        exact ⟨f d, mem_image_of_mem f hdD, (hf d).symm⟩
      · rintro ⟨_, ⟨d, hdD, rfl⟩, rfl⟩
        exact ⟨scottPrincipalClosed d, mem_image_of_mem _ hdD, hf d⟩
    have hlub1 : IsLUB (eIrr '' (scottPrincipalClosed '' D)) (scottPrincipalClosed (f x)) := by
      rw [← hf x]
      exact isLUB_image_orderIso' eIrr (isLUB_scottPrincipalClosed_of_directed hDne hDdir hxlub)
    have hlub2 : IsLUB (scottPrincipalClosed '' E) (scottPrincipalClosed u) :=
      isLUB_scottPrincipalClosed_of_directed hEne hEdir hulub
    exact ⟨x, scottPrincipalClosed_inj.mp (hlub1.unique (himg ▸ hlub2))⟩
  have hCcl : IsClosed (WithScott.toScott '' Set.range f) := by
    rw [Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
    refine ⟨?_, ?_⟩
    · rintro _ z hzy ⟨_, ⟨x, rfl⟩, rfl⟩
      have hle : WithScott.ofScott z ≤ f x := hzy
      obtain ⟨x', hx'⟩ := hrange_low hle ⟨x, rfl⟩
      exact ⟨f x', ⟨x', rfl⟩, by rw [hx', WithScott.toScott_ofScott]⟩
    · intro E hEsub hEne hEdir u hulub
      have hsub' : WithScott.ofScott '' E ⊆ Set.range f := by
        rintro _ ⟨z, hzE, rfl⟩
        obtain ⟨y, hy, rfl⟩ := hEsub hzE
        simpa using hy
      have hu' : WithScott.ofScott u ∈ Set.range f :=
        hrange_dir hsub' (hEne.image _)
          (directedOn_image_orderIso' (toScottOrderIso' Q).symm hEdir)
          (isLUB_image_orderIso' (toScottOrderIso' Q).symm hulub)
      exact ⟨WithScott.ofScott u, hu', WithScott.toScott_ofScott u⟩
  let C : Closeds (WithScott Q) := ⟨WithScott.toScott '' Set.range f, hCcl⟩
  have htop : e.symm C = ⊤ := by
    refine top_unique fun z _ ↦ ?_
    let x := WithScott.ofScott z
    have hleC : e (irrToCloseds (scottPrincipalClosed x)) ≤ C := by
      rw [← irrToCloseds_irreducibleClosedsOrderIsoOfClosedsOrderIso e, hf x]
      intro w hw
      change w ∈ (irrToCloseds (scottPrincipalClosed (f x)) : Set (WithScott Q)) at hw
      rw [coe_irrToCloseds, coe_scottPrincipalClosed] at hw
      have hw' : WithScott.ofScott w ≤ f x := hw
      obtain ⟨x', hx'⟩ := hrange_low hw' ⟨x, rfl⟩
      exact ⟨f x', ⟨x', rfl⟩, by rw [hx', WithScott.toScott_ofScott]⟩
    have hle : irrToCloseds (scottPrincipalClosed x) ≤ e.symm C := e.le_symm_apply.mpr hleC
    have hmem : z ∈ (irrToCloseds (scottPrincipalClosed x) : Set (WithScott P)) := by
      rw [coe_irrToCloseds, coe_scottPrincipalClosed, WithScott.toScott_ofScott]
      exact le_rfl
    exact hle hmem
  have hCtop : C = ⊤ := by rw [← e.apply_symm_apply C, htop, map_top]
  have hf_surj : Function.Surjective f := fun y ↦ by
    have hmem : WithScott.toScott y ∈ (C : Set (WithScott Q)) := by rw [hCtop]; trivial
    obtain ⟨_, ⟨x, rfl⟩, hxy⟩ := hmem
    exact ⟨x, WithScott.toScott_inj.mp hxy⟩
  exact ⟨⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun {_ _} ↦ hf_le⟩⟩

end Lemma38AndTheorem39

/-! ### Down-linear elements and Corollary 3.10 -/

section DownLinearAndCorollary310

/-- The principal lower set `Set.Iic x` of a down-linear element `x` is a continuous poset
(`lmc-zhao-xu_version_3.tex:377`). -/
theorem isContinuousPreorder_Iic_of_isDownLinear {P : Type u} [PartialOrder P]
    {x : P} (hx : IsDownLinear x) : Order.IsContinuousPreorder (Set.Iic x) := by
  have htot : ∀ a b : Set.Iic x, a ≤ b ∨ b ≤ a := fun a b ↦ by
    rcases eq_or_ne a.1 b.1 with heq | hne
    · exact Or.inl (Subtype.ext heq).le
    · exact (isDownLinear_iff.mp hx) a.2 b.2 hne
  have hwb_lt : ∀ {a b : Set.Iic x}, a < b → Order.WayBelow a b := by
    intro a b hab D u _ _ hulub hbu
    by_contra hnot
    push Not at hnot
    have hub : a ∈ upperBounds D := fun d hd ↦ by
      rcases htot a d with had | hda
      · exact (hnot d hd had).elim
      · exact hda
    exact hab.not_ge (hbu.trans (hulub.2 hub))
  have hdir : ∀ b : Set.Iic x, DirectedOn (· ≤ ·) {a : Set.Iic x | Order.WayBelow a b} := by
    intro b a₁ ha₁ a₂ ha₂
    rcases htot a₁ a₂ with hle | hle
    · exact ⟨a₂, ha₂, hle, le_rfl⟩
    · exact ⟨a₁, ha₁, le_rfl, hle⟩
  have hmain : ∀ b : Set.Iic x,
      {a : Set.Iic x | Order.WayBelow a b}.Nonempty ∧
        IsLUB {a : Set.Iic x | Order.WayBelow a b} b := by
    intro b
    by_cases hpred : (∃ c : Set.Iic x, c < b ∧ ∀ a : Set.Iic x, a < b → a ≤ c) ∨
        (∀ a : Set.Iic x, ¬ a < b)
    · have hbb : Order.WayBelow b b := by
        intro D u hDne _ hulub hbu
        by_contra hnot
        push Not at hnot
        have hlt : ∀ d ∈ D, d < b := fun d hd ↦ by
          rcases htot b d with hbd | hdb
          · exact (hnot d hd hbd).elim
          · exact lt_of_le_of_ne hdb fun heq ↦ hnot d hd heq.ge
        rcases hpred with ⟨c, hcb, hcmax⟩ | hmin
        · have huc : u ≤ c := hulub.2 fun d hd ↦ hcmax d (hlt d hd)
          exact hcb.not_ge (hbu.trans huc)
        · obtain ⟨d, hd⟩ := hDne
          exact hmin d (hlt d hd)
      exact ⟨⟨b, hbb⟩,
        ⟨fun _ ha ↦ Order.WayBelow.le_of_preorder ha, fun _ hw ↦ hw hbb⟩⟩
    · push Not at hpred
      obtain ⟨hnomax, a₀, ha₀⟩ := hpred
      refine ⟨⟨a₀, hwb_lt ha₀⟩,
        ⟨fun _ ha ↦ Order.WayBelow.le_of_preorder ha, fun w hw ↦ ?_⟩⟩
      rcases htot b w with hbw | hwb
      · exact hbw
      · rcases eq_or_lt_of_le hwb with rfl | hlt
        · exact le_rfl
        · obtain ⟨a, hab, haw⟩ := hnomax w hlt
          exact (haw (hw (hwb_lt hab))).elim
  exact ⟨fun b ↦ (hmain b).1, hdir, fun b ↦ (hmain b).2⟩

/-- Every down-linear element is a quasicontinuous element (`lmc-zhao-xu_version_3.tex:377`). -/
theorem isQuasicontinuousElement_of_isDownLinear {P : Type u} [PartialOrder P]
    {x : P} (hx : IsDownLinear x) : IsQuasicontinuousElement x := by
  have : Order.IsContinuousPreorder (Set.Iic x) := isContinuousPreorder_Iic_of_isDownLinear hx
  exact isQuasicontinuousElement_iff.mpr inferInstance

/-- Corollary 3.10 (`lmc-zhao-xu_version_3.tex:379-386`): a bounded-sober dcpo in which every
element is the supremum of a directed set of down-linear elements is $C_\sigma$-unique. -/
theorem corollary_3_10_isCσUnique_of_boundedSober_downLinear {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] (hBnd : IsBoundedSober (WithScott P))
    (hDL : ∀ a : P, ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧
      (∀ d ∈ D, IsDownLinear d) ∧ IsLUB D a) :
    IsCσUnique.{u, v} P :=
  theorem_3_9_isCσUnique_of_quasicontinuousElements hBnd fun a ↦
    let ⟨D, hne, hdir, hdl, hlub⟩ := hDL a
    ⟨D, hne, hdir, fun d hd ↦ isQuasicontinuousElement_of_isDownLinear (hdl d hd), hlub⟩

end DownLinearAndCorollary310

end Papers.arxiv_1709_03700
