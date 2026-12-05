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
# Down-Linear Elements, Theorem 3.5, Johnstone's Example, and Remark 4.1(1) (`arXiv:1709.03700v4`)

This module formalizes Lemma 3.4, Theorem 3.5 (the `(DL-sup)` criterion for `C_σ`-uniqueness),
Example 3.6 (Johnstone's non-sober dcpo, including its `C_σ`-uniqueness and the observation that
it fails property `M`), and Remark 4.1(1) (preservation of `C_σ`-uniqueness under adjoining a top
element, showing that a `C_σ`-unique dcpo need not be bounded-sober) from Dongsheng Zhao and
Luoshan Xu, *Uniqueness of directed complete posets based on Scott closed set lattices*
(`arXiv:1709.03700v4`, LMCS 14(2:10) 2018), using standard Lean axioms.
-/

public section

namespace Papers.arxiv_1709_03700

open Set Topology TopologicalSpace Order

universe u v

/-! ### Private order-isomorphism and Scott-closed transport helpers -/

section PrivateHelpers

private theorem isDownLinear_map_orderIso {A : Type u} {B : Type v} [Preorder A] [Preorder B]
    (f : A ≃o B) {a : A} (ha : IsDownLinear a) : IsDownLinear (f a) := by
  rw [isDownLinear_iff] at ha ⊢
  intro b₁ hb₁ b₂ hb₂ hne
  rcases ha (f.symm_apply_le.mpr hb₁) (f.symm_apply_le.mpr hb₂)
    (fun h ↦ hne (f.symm.injective h)) with hle | hle
  · exact Or.inl (by simpa using f.monotone hle)
  · exact Or.inr (by simpa using f.monotone hle)

private theorem directedOn_image_orderIso {A : Type u} {B : Type v} [Preorder A] [Preorder B]
    (f : A ≃o B) {D : Set A} (hD : DirectedOn (· ≤ ·) D) : DirectedOn (· ≤ ·) (f '' D) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨c, hc, hac, hbc⟩ := hD a ha b hb
  exact ⟨f c, mem_image_of_mem f hc, f.monotone hac, f.monotone hbc⟩

private theorem isLUB_image_orderIso {A : Type u} {B : Type v} [Preorder A] [Preorder B]
    (f : A ≃o B) {D : Set A} {a : A} (ha : IsLUB D a) : IsLUB (f '' D) (f a) :=
  ⟨by rintro _ ⟨x, hx, rfl⟩; exact f.monotone (ha.1 hx),
    fun _ hw ↦ f.le_symm_apply.mp
      (ha.2 fun _ hx ↦ f.le_symm_apply.mpr (hw (mem_image_of_mem f hx)))⟩

private def closedsOrderIsoOfHomeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : Closeds X ≃o Closeds Y where
  toFun A := ⟨e '' (A : Set X), e.isClosedMap _ A.isClosed⟩
  invFun B := ⟨e ⁻¹' (B : Set Y), B.isClosed.preimage e.continuous⟩
  left_inv A := Closeds.ext (by simp)
  right_inv B := Closeds.ext (by simp)
  map_rel_iff' := fun {_ _} ↦ Set.image_subset_image_iff e.injective

private theorem isClosed_withScott_image_iff {P : Type u} [PartialOrder P] {S : Set P} :
    IsClosed (WithScott.toScott '' S) ↔ IsLowerSet S ∧ DirSupClosed S := by
  rw [Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
  let e : P ≃o WithScott P := ⟨WithScott.toScott, Iff.rfl⟩
  have hpre : e ⁻¹' (WithScott.toScott '' S) = S := by
    ext x; change WithScott.toScott x ∈ WithScott.toScott '' S ↔ x ∈ S; simp
  have hpre' : e.symm ⁻¹' S = WithScott.toScott '' S := by
    ext z; change WithScott.ofScott z ∈ S ↔ z ∈ WithScott.toScott '' S
    exact ⟨fun h ↦ ⟨WithScott.ofScott z, h, WithScott.toScott_ofScott z⟩,
      by rintro ⟨a, ha, rfl⟩; simpa using ha⟩
  refine ⟨fun ⟨hlow, hdir⟩ ↦ ⟨fun _ _ hba ha ↦ ?_, fun _ hDsub hDne hDdir _ hu ↦ ?_⟩,
    fun ⟨hlow, hdir⟩ ↦ ⟨fun _ _ hba ha ↦ ?_, fun _ hDsub hDne hDdir _ hu ↦ ?_⟩⟩
  · have := hlow (e.monotone hba) (mem_image_of_mem WithScott.toScott ha)
    rwa [← mem_preimage, hpre] at this
  · have := hdir (image_subset_iff.mpr (by simpa [hpre] using hDsub)) (hDne.image e)
      (directedOn_image_orderIso e hDdir) (isLUB_image_orderIso e hu)
    rwa [← mem_preimage, hpre] at this
  · rw [← hpre'] at ha ⊢; exact hlow (e.symm.monotone hba) ha
  · rw [← hpre'] at hDsub ⊢
    exact hdir (image_subset_iff.mpr hDsub) (hDne.image e.symm)
      (directedOn_image_orderIso e.symm hDdir) (isLUB_image_orderIso e.symm hu)

private theorem nat_exists_max_of_bddAbove {S : Set ℕ} (hne : S.Nonempty)
    (hbdd : ∃ N : ℕ, ∀ n ∈ S, n ≤ N) : ∃ m ∈ S, ∀ n ∈ S, n ≤ m := by
  classical
  obtain ⟨N, hN⟩ := hbdd
  induction N generalizing S with
  | zero =>
    obtain ⟨n₀, hn₀⟩ := hne
    exact ⟨0, Nat.le_zero.mp (hN n₀ hn₀) ▸ hn₀, hN⟩
  | succ N ih =>
    by_cases htop : N + 1 ∈ S
    · exact ⟨N + 1, htop, hN⟩
    · exact ih hne fun n hn ↦ Nat.lt_succ_iff.mp
        (lt_of_le_of_ne (hN n hn) fun h ↦ htop (by simpa [h] using hn))

end PrivateHelpers

/-! ### Lemma 3.4: Down-linear irreducible closed sets in a d-space -/

section Lemma34

variable {X : Type u} [TopologicalSpace X] [TopologicalSpace.IsDSpace X]

/-- Lemma 3.4(1): in a d-space `X`, every down-linear element `F` of `IrreducibleCloseds X` is
the closure of a singleton. -/
theorem lemma_3_4_1_of_isDownLinear {F : IrreducibleCloseds X} (hF : IsDownLinear F) :
    ∃ x : X, (F : Set X) = closure ({x} : Set X) := by
  let S : Set (Specialization X) := Specialization.ofEquiv ⁻¹' (F : Set X)
  have hSne : S.Nonempty := by
    obtain ⟨y, hy⟩ := F.isIrreducible.nonempty
    exact ⟨Specialization.ofEquiv.symm y, by simpa [S] using hy⟩
  have hSdir : DirectedOn (· ≤ ·) S := fun a ha b hb ↦ by
    have haF : principalIrreducibleClosed (Specialization.ofEquiv a) ≤ F := by
      change (principalIrreducibleClosed (Specialization.ofEquiv a) : Set X) ⊆ (F : Set X)
      rw [coe_principalIrreducibleClosed]
      exact closure_minimal (singleton_subset_iff.mpr ha) F.isClosed
    have hbF : principalIrreducibleClosed (Specialization.ofEquiv b) ≤ F := by
      change (principalIrreducibleClosed (Specialization.ofEquiv b) : Set X) ⊆ (F : Set X)
      rw [coe_principalIrreducibleClosed]
      exact closure_minimal (singleton_subset_iff.mpr hb) F.isClosed
    rcases (isDownLinear_iff.mp hF).total haF hbF with hab | hba
    · exact ⟨b, hb,
        Specialization.ofEquiv_specializes_ofEquiv.mp (principalIrreducibleClosed_le_iff.mp hab),
        le_rfl⟩
    · exact ⟨a, ha, le_rfl,
        Specialization.ofEquiv_specializes_ofEquiv.mp (principalIrreducibleClosed_le_iff.mp hba)⟩
  have hdcpo : Order.IsDirectedComplete (Specialization X) :=
    (TopologicalSpace.isDSpace_iff_isDirectedComplete_and_isOpen_scott.mp inferInstance).1
  obtain ⟨u, hulub⟩ := hdcpo.exists_isLUB hSne hSdir
  let _ : TopologicalSpace (Specialization X) := Topology.scott (Specialization X) Set.univ
  have : Topology.IsScott (Specialization X) Set.univ := ⟨rfl⟩
  have huS : u ∈ S := (Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp
    (isScottClosed_of_isClosed_of_isDSpace F.isClosed)).2 Subset.rfl hSne hSdir hulub
  refine ⟨Specialization.ofEquiv u, le_antisymm (fun y hyF ↦ ?_)
    (closure_minimal (singleton_subset_iff.mpr huS) F.isClosed)⟩
  have hyS : Specialization.ofEquiv.symm y ∈ S := by simpa [S] using hyF
  have hspec : Specialization.ofEquiv u ⤳ y := by
    simpa using Specialization.ofEquiv_specializes_ofEquiv.mpr (hulub.1 hyS)
  exact specializes_iff_mem_closure.mp hspec

/-- Lemma 3.4(2): in a d-space `X`, if `F : IrreducibleCloseds X` is the supremum of a nonempty
directed set of down-linear elements of `IrreducibleCloseds X`, then `F` is the closure of a
singleton. -/
theorem lemma_3_4_2_of_isLUB_downLinear {F : IrreducibleCloseds X}
    {D : Set (IrreducibleCloseds X)} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D)
    (hdl : ∀ G ∈ D, IsDownLinear G) (hlub : IsLUB D F) :
    ∃ x : X, (F : Set X) = closure ({x} : Set X) := by
  let E : Set (Specialization X) :=
    {y : Specialization X | principalIrreducibleClosed (Specialization.ofEquiv y) ∈ D}
  have hmemE : ∀ G ∈ D, ∃ y ∈ E, principalIrreducibleClosed (Specialization.ofEquiv y) = G := by
    intro G hGD
    obtain ⟨x, hx⟩ := lemma_3_4_1_of_isDownLinear (hdl G hGD)
    have hGeq : principalIrreducibleClosed (Specialization.ofEquiv
        (Specialization.ofEquiv.symm x)) = G :=
      IrreducibleCloseds.ext (by rw [coe_principalIrreducibleClosed, Equiv.apply_symm_apply, hx])
    exact ⟨Specialization.ofEquiv.symm x, show principalIrreducibleClosed _ ∈ D by rwa [hGeq],
      hGeq⟩
  have hEne : E.Nonempty := by
    obtain ⟨G, hGD⟩ := hne
    obtain ⟨y, hyE, _⟩ := hmemE G hGD
    exact ⟨y, hyE⟩
  have hEdir : DirectedOn (· ≤ ·) E := fun a ha b hb ↦ by
    obtain ⟨G, hGD, haG, hbG⟩ := hdir _ ha _ hb
    obtain ⟨c, hcE, hGeq⟩ := hmemE G hGD
    refine ⟨c, hcE, ?_, ?_⟩
    · rw [← hGeq, principalIrreducibleClosed_le_iff] at haG
      exact Specialization.ofEquiv_specializes_ofEquiv.mp haG
    · rw [← hGeq, principalIrreducibleClosed_le_iff] at hbG
      exact Specialization.ofEquiv_specializes_ofEquiv.mp hbG
  have hEimg :
      (fun y : Specialization X ↦ principalIrreducibleClosed (Specialization.ofEquiv y)) '' E = D :=
    by
      ext G
      exact ⟨by rintro ⟨y, hyE, rfl⟩; exact hyE,
        fun hGD ↦ let ⟨y, hyE, hyG⟩ := hmemE G hGD; ⟨y, hyE, hyG⟩⟩
  have hdcpo : Order.IsDirectedComplete (Specialization X) :=
    (TopologicalSpace.isDSpace_iff_isDirectedComplete_and_isOpen_scott.mp inferInstance).1
  obtain ⟨u, hulub⟩ := hdcpo.exists_isLUB hEne hEdir
  have hFeq : F = principalIrreducibleClosed (Specialization.ofEquiv u) :=
    hlub.unique (hEimg ▸ lemma_2_5_sup_directed_points hEne hEdir hulub)
  exact ⟨Specialization.ofEquiv u, by rw [hFeq, coe_principalIrreducibleClosed]⟩

end Lemma34

/-! ### Theorem 3.5: `(DL-sup)` implies `C_σ`-uniqueness -/

section Theorem35

private theorem proper_irreducible_eq_closure_singleton_of_satisfiesDLSup {P : Type u}
    [PartialOrder P] [Order.IsDirectedComplete P] (hP : SatisfiesDLSup P)
    (F : IrreducibleCloseds (WithScott P)) (hF : (F : Set (WithScott P)) ≠ Set.univ) :
    ∃ x : WithScott P, (F : Set (WithScott P)) = closure ({x} : Set (WithScott P)) := by
  have : TopologicalSpace.IsDSpace (WithScott P) := isDSpace_withScott P
  rcases satisfiesDLSup_iff.mp hP F hF with hdl | ⟨D, hDne, hDdir, hDdl, hDlub⟩
  · exact lemma_3_4_1_of_isDownLinear hdl
  · exact lemma_3_4_2_of_isLUB_downLinear hDne hDdir hDdl hDlub

private theorem irrToCloseds_eq_top_iff {X : Type u} [TopologicalSpace X]
    {F : IrreducibleCloseds X} : irrToCloseds F = ⊤ ↔ (F : Set X) = Set.univ :=
  ⟨fun h ↦ by simpa [coe_irrToCloseds] using congrArg (fun C : Closeds X ↦ (C : Set X)) h,
    fun h ↦ Closeds.ext (by simpa [coe_irrToCloseds] using h)⟩

private theorem satisfiesDLSup_of_closedsOrderIso {P : Type u} {Q : Type v}
    [PartialOrder P] [PartialOrder Q]
    (e : Closeds (WithScott P) ≃o Closeds (WithScott Q)) (hP : SatisfiesDLSup P) :
    SatisfiesDLSup Q := by
  rw [satisfiesDLSup_iff] at hP ⊢
  let φ := irreducibleClosedsOrderIsoOfClosedsOrderIso e
  intro G hG
  have hpre_ne : ((φ.symm G : IrreducibleCloseds (WithScott P)) : Set (WithScott P)) ≠ Set.univ :=
    fun huniv ↦ by
      have htop : irrToCloseds (φ.symm G) = ⊤ := irrToCloseds_eq_top_iff.mpr huniv
      rw [irrToCloseds_irreducibleClosedsOrderIsoOfClosedsOrderIso_symm] at htop
      exact hG (irrToCloseds_eq_top_iff.mp (by simpa [map_top] using congrArg e htop))
  rcases hP (φ.symm G) hpre_ne with hdl | ⟨D, hDne, hDdir, hDdl, hDlub⟩
  · exact Or.inl (by simpa using isDownLinear_map_orderIso φ hdl)
  · exact Or.inr ⟨φ '' D, hDne.image φ, directedOn_image_orderIso φ hDdir,
      by rintro _ ⟨F, hFD, rfl⟩; exact isDownLinear_map_orderIso φ (hDdl F hFD),
      by simpa using isLUB_image_orderIso φ hDlub⟩

private noncomputable def orderIsoProperIrrOfNotQuasiSober {P : Type u} [PartialOrder P]
    (hprop : ∀ F : IrreducibleCloseds (WithScott P), (F : Set (WithScott P)) ≠ Set.univ →
      ∃ x : WithScott P, (F : Set (WithScott P)) = closure ({x} : Set (WithScott P)))
    (hnot : ¬ QuasiSober (WithScott P)) :
    P ≃o {F : IrreducibleCloseds (WithScott P) // (F : Set (WithScott P)) ≠ Set.univ} := by
  have hne_univ : ∀ x : P, (scottPrincipalClosed x : Set (WithScott P)) ≠ Set.univ := fun x huniv ↦
    hnot (quasiSober_iff_forall_principalIrreducibleClosed.mpr fun F ↦ by
      by_cases hF : (F : Set (WithScott P)) = Set.univ
      · exact ⟨WithScott.toScott x, IrreducibleCloseds.ext (by
          rw [hF, coe_principalIrreducibleClosed, Topology.IsScott.closure_singleton,
            ← coe_scottPrincipalClosed, huniv])⟩
      · obtain ⟨z, hz⟩ := hprop F hF
        exact ⟨z, IrreducibleCloseds.ext (by rw [hz, coe_principalIrreducibleClosed])⟩)
  let f : P → {F : IrreducibleCloseds (WithScott P) // (F : Set (WithScott P)) ≠ Set.univ} :=
    fun x ↦ ⟨scottPrincipalClosed x, hne_univ x⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ hxy ↦ scottPrincipalClosed_inj.mp (congrArg Subtype.val hxy), fun ⟨F, hF⟩ ↦ by
      obtain ⟨z, hz⟩ := hprop F hF
      exact ⟨WithScott.ofScott z, Subtype.ext (IrreducibleCloseds.ext (by
        rw [coe_scottPrincipalClosed, WithScott.toScott_ofScott,
          ← Topology.IsScott.closure_singleton, hz]))⟩⟩
  exact ⟨Equiv.ofBijective f hbij, fun {_ _} ↦ scottPrincipalClosed_le_iff⟩

/-- Theorem 3.5: every dcpo satisfying `(DL-sup)` is `C_σ`-unique. -/
theorem theorem_3_5_isCσUnique_of_satisfiesDLSup {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] (hP : SatisfiesDLSup P) : IsCσUnique.{u, v} P := by
  rw [isCσUnique_iff]
  intro Q _ _ ⟨e⟩
  have hQ : SatisfiesDLSup Q := satisfiesDLSup_of_closedsOrderIso e hP
  have hP_prop := proper_irreducible_eq_closure_singleton_of_satisfiesDLSup hP
  have hQ_prop := proper_irreducible_eq_closure_singleton_of_satisfiesDLSup hQ
  have : T0Space (WithScott P) := t0Space_withScott P
  have : T0Space (WithScott Q) := t0Space_withScott Q
  have hP_bs : IsBoundedSober (WithScott P) := isBoundedSober_of_proper_irreducible hP_prop
  have hQ_bs : IsBoundedSober (WithScott Q) := isBoundedSober_of_proper_irreducible hQ_prop
  by_cases hPsob : QuasiSober (WithScott P)
  · exact theorem_3_2_sober_boundedSober_iso hPsob hQ_bs ⟨e⟩
  · by_cases hQsob : QuasiSober (WithScott Q)
    · obtain ⟨f⟩ := theorem_3_2_sober_boundedSober_iso hQsob hP_bs ⟨e.symm⟩
      exact ⟨f.symm⟩
    · let φ := irreducibleClosedsOrderIsoOfClosedsOrderIso e
      have hφ_ne : ∀ F : IrreducibleCloseds (WithScott P),
          ((φ F : IrreducibleCloseds (WithScott Q)) : Set (WithScott Q)) ≠ Set.univ ↔
            (F : Set (WithScott P)) ≠ Set.univ := fun F ↦ by
        rw [not_iff_not, ← irrToCloseds_eq_top_iff, ← irrToCloseds_eq_top_iff,
          irrToCloseds_irreducibleClosedsOrderIsoOfClosedsOrderIso]
        exact ⟨fun h ↦ e.injective (h.trans (map_top e).symm), fun h ↦ by rw [h, map_top]⟩
      let ψ : {F : IrreducibleCloseds (WithScott P) // (F : Set (WithScott P)) ≠ Set.univ} ≃o
          {G : IrreducibleCloseds (WithScott Q) // (G : Set (WithScott Q)) ≠ Set.univ} :=
        { toFun := fun F ↦ ⟨φ F.1, (hφ_ne F.1).mpr F.2⟩
          invFun := fun G ↦ ⟨φ.symm G.1, (hφ_ne (φ.symm G.1)).mp (by simpa using G.2)⟩
          left_inv := fun F ↦ Subtype.ext (φ.symm_apply_apply F.1)
          right_inv := fun G ↦ Subtype.ext (φ.apply_symm_apply G.1)
          map_rel_iff' := fun {_ _} ↦ φ.le_iff_le }
      exact ⟨(orderIsoProperIrrOfNotQuasiSober hP_prop hPsob).trans
        (ψ.trans (orderIsoProperIrrOfNotQuasiSober hQ_prop hQsob).symm)⟩

end Theorem35

/-! ### Example 3.6: Johnstone's non-sober dcpo -/

section JohnstoneExample

/-- Johnstone's non-sober dcpo `ℕ × (ℕ ∪ {∞})` (Example 3.6, `lmc-zhao-xu_version_3.tex:295-310`).
-/
@[ext]
structure JohnstoneDcpo where
  /-- Column index `m ∈ ℕ`. -/
  fst : ℕ
  /-- Height coordinate `n ∈ ℕ ∪ {∞}`. -/
  snd : WithTop ℕ

/-- Partial order on Johnstone's dcpo: `(m, n) ≤ (m', n')` iff either `m = m' ∧ n ≤ n'` or
`n' = ⊤ ∧ n ≤ m'`. -/
instance JohnstoneDcpo.instPartialOrder : PartialOrder JohnstoneDcpo where
  le a b := (a.fst = b.fst ∧ a.snd ≤ b.snd) ∨ (b.snd = ⊤ ∧ a.snd ≤ (b.fst : WithTop ℕ))
  le_refl a := Or.inl ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with ⟨hm1, hn1⟩ | ⟨hbtop, hn1⟩ <;> rcases hbc with ⟨hm2, hn2⟩ | ⟨hctop, hn2⟩
    · exact Or.inl ⟨hm1.trans hm2, hn1.trans hn2⟩
    · exact Or.inr ⟨hctop, hn1.trans hn2⟩
    · rw [hbtop, top_le_iff] at hn2
      exact Or.inr ⟨hn2, hm2 ▸ hn1⟩
    · rw [hbtop, top_le_iff] at hn2
      exact absurd hn2 WithTop.coe_ne_top
  le_antisymm a b hab hba := by
    rcases hab with ⟨hm1, hn1⟩ | ⟨hbtop, hn1⟩ <;> rcases hba with ⟨_, hn2⟩ | ⟨hatop, hn2⟩
    · exact JohnstoneDcpo.ext hm1 (le_antisymm hn1 hn2)
    · rw [hatop, top_le_iff] at hn1; rw [hn1, top_le_iff] at hn2
      exact absurd hn2 WithTop.coe_ne_top
    · rw [hbtop, top_le_iff] at hn2; rw [hn2, top_le_iff] at hn1
      exact absurd hn1 WithTop.coe_ne_top
    · rw [hbtop, top_le_iff] at hn2
      exact absurd hn2 WithTop.coe_ne_top

@[simp]
theorem johnstoneDcpo_le_iff {a b : JohnstoneDcpo} :
    a ≤ b ↔ (a.fst = b.fst ∧ a.snd ≤ b.snd) ∨ (b.snd = ⊤ ∧ a.snd ≤ (b.fst : WithTop ℕ)) := by
  rfl

private theorem johnstone_eq_top {x : JohnstoneDcpo} {m : ℕ} (h1 : x.fst = m) (h2 : x.snd = ⊤) :
    x = ⟨m, ⊤⟩ := JohnstoneDcpo.ext h1 h2

private theorem johnstone_eq_coe {x : JohnstoneDcpo} {m k : ℕ} (h1 : x.fst = m)
    (h2 : x.snd = (k : WithTop ℕ)) : x = ⟨m, (k : WithTop ℕ)⟩ := JohnstoneDcpo.ext h1 h2

private theorem johnstone_le_finite_iff {a : JohnstoneDcpo} {m k : ℕ} :
    a ≤ ⟨m, (k : WithTop ℕ)⟩ ↔ a.fst = m ∧ a.snd ≤ (k : WithTop ℕ) := by
  simp

private theorem johnstone_top_le_iff {m : ℕ} {b : JohnstoneDcpo} :
    ⟨m, ⊤⟩ ≤ b ↔ b = ⟨m, ⊤⟩ := by
  refine ⟨?_, by rintro rfl; exact le_rfl⟩
  rintro (⟨hm, htop⟩ | ⟨_, hle⟩)
  · exact JohnstoneDcpo.ext hm.symm (top_le_iff.mp htop)
  · exact absurd (top_le_iff.mp hle) WithTop.coe_ne_top

private theorem johnstone_le_top_iff {a : JohnstoneDcpo} {m : ℕ} :
    a ≤ ⟨m, ⊤⟩ ↔ a.fst = m ∨ a.snd ≤ (m : WithTop ℕ) := by
  simp

private theorem johnstone_isLUB_col_unbounded {m : ℕ} {D : Set JohnstoneDcpo}
    (hcol : ∀ x ∈ D, x.fst = m)
    (hunb : ∀ K : ℕ, ∃ k > K, (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ D) :
    IsLUB D ⟨m, ⊤⟩ := by
  refine ⟨fun x hxD ↦ johnstone_le_top_iff.mpr (Or.inl (hcol x hxD)), fun u hu ↦ ?_⟩
  cases h : u.snd with
  | top =>
    by_cases hm : u.fst = m
    · exact (johnstone_eq_top hm h).symm.le
    · obtain ⟨k, hk, hkD⟩ := hunb u.fst
      rcases johnstoneDcpo_le_iff.mp (hu hkD) with ⟨heq, _⟩ | ⟨_, hkle⟩
      · exact absurd heq.symm hm
      · exact absurd (WithTop.coe_le_coe.mp hkle) (Nat.not_le_of_gt hk)
  | coe K =>
    obtain ⟨k, hk, hkD⟩ := hunb K
    have hle : (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpo) ≤ ⟨u.fst, (K : WithTop ℕ)⟩ :=
      johnstone_eq_coe rfl h ▸ hu hkD
    exact absurd (WithTop.coe_le_coe.mp (johnstone_le_finite_iff.mp hle).2) (Nat.not_le_of_gt hk)

private theorem johnstone_mem_of_isLUB_finite {D : Set JohnstoneDcpo} {m k : ℕ}
    (hne : D.Nonempty) (hlub : IsLUB D ⟨m, (k : WithTop ℕ)⟩) :
    (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ D := by
  let S : Set ℕ := {j : ℕ | (⟨m, (j : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ D}
  have hmemS : ∀ {x : JohnstoneDcpo} {j : ℕ}, x ∈ D → x.fst = m → x.snd = (j : WithTop ℕ) →
      j ∈ S := fun {_ j} hx h1 h2 ↦ show (⟨m, (j : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ D from
    johnstone_eq_coe h1 h2 ▸ hx
  have hSne : S.Nonempty := by
    obtain ⟨x, hxD⟩ := hne
    obtain ⟨hxfst, hxsnd⟩ := johnstone_le_finite_iff.mp (hlub.1 hxD)
    cases h : x.snd with
    | top => rw [h, top_le_iff] at hxsnd; exact absurd hxsnd WithTop.coe_ne_top
    | coe j => exact ⟨j, hmemS hxD hxfst h⟩
  obtain ⟨jmax, hjmaxS, hjmax⟩ := nat_exists_max_of_bddAbove hSne
    ⟨k, fun j hjS ↦ WithTop.coe_le_coe.mp (johnstone_le_finite_iff.mp (hlub.1 hjS)).2⟩
  have hub : (⟨m, (jmax : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ upperBounds D := fun x hxD ↦ by
    obtain ⟨hxfst, hxsnd⟩ := johnstone_le_finite_iff.mp (hlub.1 hxD)
    cases h : x.snd with
    | top => rw [h, top_le_iff] at hxsnd; exact absurd hxsnd WithTop.coe_ne_top
    | coe j =>
      exact johnstone_le_finite_iff.mpr
        ⟨hxfst, h ▸ WithTop.coe_le_coe.mpr (hjmax j (hmemS hxD hxfst h))⟩
  have hkle : k ≤ jmax := WithTop.coe_le_coe.mp (johnstone_le_finite_iff.mp (hlub.2 hub)).2
  have hjk : jmax ≤ k := WithTop.coe_le_coe.mp (johnstone_le_finite_iff.mp (hlub.1 hjmaxS)).2
  exact le_antisymm hjk hkle ▸ hjmaxS

private theorem johnstone_directed_same_col {D : Set JohnstoneDcpo}
    (hdir : DirectedOn (· ≤ ·) D) (hnotop : ∀ x ∈ D, x.snd ≠ ⊤)
    {x y : JohnstoneDcpo} (hx : x ∈ D) (hy : y ∈ D) : x.fst = y.fst := by
  obtain ⟨z, hzD, hxz, hyz⟩ := hdir x hx y hy
  cases h : z.snd with
  | top => exact absurd h (hnotop z hzD)
  | coe k =>
    have hzeq := johnstone_eq_coe rfl h
    exact (johnstone_le_finite_iff.mp (hzeq ▸ hxz)).1.trans
      (johnstone_le_finite_iff.mp (hzeq ▸ hyz)).1.symm

private theorem johnstone_unbounded_of_isLUB_top {D : Set JohnstoneDcpo} {m : ℕ}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (hlub : IsLUB D ⟨m, ⊤⟩)
    (hnot : (⟨m, ⊤⟩ : JohnstoneDcpo) ∉ D) :
    ∀ K : ℕ, ∃ k > K, (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ D := by
  have hnotop : ∀ x ∈ D, x.snd ≠ ⊤ := fun x hxD htop ↦ by
    have hxeq := johnstone_eq_top rfl htop
    have heq : (⟨m, ⊤⟩ : JohnstoneDcpo) = ⟨x.fst, ⊤⟩ := johnstone_top_le_iff.mp (hxeq ▸ hlub.1 hxD)
    exact hnot (heq ▸ hxeq ▸ hxD)
  obtain ⟨x₀, hx₀D⟩ := hne
  have hcol0 : ∀ x ∈ D, x.fst = x₀.fst := fun x hxD ↦
    johnstone_directed_same_col hdir hnotop hxD hx₀D
  have hm0 : x₀.fst = m := by
    by_contra hne_m
    have hub : (⟨x₀.fst, (m : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ upperBounds D := fun x hxD ↦ by
      rcases johnstone_le_top_iff.mp (hlub.1 hxD) with hm | hle
      · exact absurd ((hcol0 x hxD).symm.trans hm) hne_m
      · exact johnstone_le_finite_iff.mpr ⟨hcol0 x hxD, hle⟩
    exact WithTop.coe_ne_top (top_le_iff.mp (johnstone_le_finite_iff.mp (hlub.2 hub)).2)
  have hcol : ∀ x ∈ D, x.fst = m := fun x hxD ↦ (hcol0 x hxD).trans hm0
  intro K; by_contra h; push Not at h
  have hub : (⟨m, (K : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ upperBounds D := fun x hxD ↦ by
    cases hs : x.snd with
    | top => exact absurd hs (hnotop x hxD)
    | coe k =>
      have hk : k ≤ K := by
        by_contra hgt
        exact h k (Nat.lt_of_not_le hgt) (johnstone_eq_coe (hcol x hxD) hs ▸ hxD)
      exact johnstone_le_finite_iff.mpr ⟨hcol x hxD, hs ▸ WithTop.coe_le_coe.mpr hk⟩
  exact WithTop.coe_ne_top (top_le_iff.mp (johnstone_le_finite_iff.mp (hlub.2 hub)).2)

/-- Example 3.6(a): Johnstone's poset is a dcpo. -/
theorem johnstone_isDirectedComplete : Order.IsDirectedComplete JohnstoneDcpo := by
  refine ⟨fun D hne hdir ↦ ?_⟩
  by_cases htop : ∃ x ∈ D, x.snd = ⊤
  · obtain ⟨x, hxD, hxtop⟩ := htop
    have hxeq := johnstone_eq_top rfl hxtop
    refine ⟨x, fun y hyD ↦ ?_, fun u hu ↦ hu hxD⟩
    obtain ⟨z, _, hyz, hxz⟩ := hdir y hyD x hxD
    have hzx : z = ⟨x.fst, ⊤⟩ := johnstone_top_le_iff.mp (hxeq ▸ hxz)
    exact (hzx.trans hxeq.symm) ▸ hyz
  · push Not at htop
    obtain ⟨x₀, hx₀D⟩ := hne
    let m : ℕ := x₀.fst
    have hcol : ∀ x ∈ D, x.fst = m := fun x hxD ↦ johnstone_directed_same_col hdir htop hxD hx₀D
    by_cases hbdd : ∃ K : ℕ, ∀ k : ℕ, (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ D → k ≤ K
    · let S : Set ℕ := {k : ℕ | (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ D}
      have hSne : S.Nonempty := by
        cases h : x₀.snd with
        | top => exact absurd h (htop x₀ hx₀D)
        | coe k => exact ⟨k, show (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ D from
            johnstone_eq_coe rfl h ▸ hx₀D⟩
      obtain ⟨kmax, hkmaxS, hkmax⟩ := nat_exists_max_of_bddAbove hSne hbdd
      refine ⟨⟨m, (kmax : WithTop ℕ)⟩, fun x hxD ↦ ?_, fun u hu ↦ hu hkmaxS⟩
      cases h : x.snd with
      | top => exact absurd h (htop x hxD)
      | coe k =>
        have hkS : k ∈ S := show (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ D from
          johnstone_eq_coe (hcol x hxD) h ▸ hxD
        exact johnstone_le_finite_iff.mpr ⟨hcol x hxD, h ▸ WithTop.coe_le_coe.mpr (hkmax k hkS)⟩
    · push Not at hbdd
      exact ⟨⟨m, ⊤⟩, johnstone_isLUB_col_unbounded hcol fun K ↦
        let ⟨k, hkD, hkgt⟩ := hbdd K; ⟨k, hkgt, hkD⟩⟩

/-- Directed-completeness instance for `JohnstoneDcpo`. -/
instance JohnstoneDcpo.instIsDirectedComplete : Order.IsDirectedComplete JohnstoneDcpo :=
  johnstone_isDirectedComplete

private theorem johnstone_isLUB_range_col (m : ℕ) :
    IsLUB (Set.range fun k : ℕ ↦ (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpo)) ⟨m, ⊤⟩ :=
  johnstone_isLUB_col_unbounded (by rintro _ ⟨k, rfl⟩; rfl)
    (fun K ↦ ⟨K + 1, Nat.lt_succ_self K, ⟨K + 1, rfl⟩⟩)

private theorem johnstone_directedOn_range_col (m : ℕ) :
    DirectedOn (· ≤ ·) (Set.range fun k : ℕ ↦ (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpo)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact ⟨⟨m, (max a b : WithTop ℕ)⟩, ⟨max a b, rfl⟩,
    johnstone_le_finite_iff.mpr ⟨rfl, WithTop.coe_le_coe.mpr (le_max_left a b)⟩,
    johnstone_le_finite_iff.mpr ⟨rfl, WithTop.coe_le_coe.mpr (le_max_right a b)⟩⟩

/-- Example 3.6(a): the whole space `WithScott JohnstoneDcpo` is irreducible. -/
theorem johnstone_isIrreducible_univ :
    IsIrreducible (Set.univ : Set (WithScott JohnstoneDcpo)) := by
  have hopen_tail : ∀ U : Set (WithScott JohnstoneDcpo), IsOpen U → U.Nonempty →
      ∃ K : ℕ, ∀ m ≥ K, WithScott.toScott (⟨m, ⊤⟩ : JohnstoneDcpo) ∈ U := by
    intro U hU ⟨x, hxU⟩
    have hUc := Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp hU.isClosed_compl
    have hUup : IsUpperSet U := fun _ _ hab ha ↦ by_contra fun hb ↦ hUc.1 hab hb ha
    let a : JohnstoneDcpo := WithScott.ofScott x
    have hfin : ∃ k : ℕ, WithScott.toScott (⟨a.fst, (k : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ U := by
      cases hs : a.snd with
      | coe k =>
        have haeq := johnstone_eq_coe rfl hs
        exact ⟨k, by rwa [← haeq, WithScott.toScott_ofScott]⟩
      | top =>
        by_contra hnone; push Not at hnone
        let D : Set (WithScott JohnstoneDcpo) :=
          Set.range fun k : ℕ ↦ WithScott.toScott (⟨a.fst, (k : WithTop ℕ)⟩ : JohnstoneDcpo)
        let e : JohnstoneDcpo ≃o WithScott JohnstoneDcpo := ⟨WithScott.toScott, Iff.rfl⟩
        have hDeq :
            e '' (Set.range fun k : ℕ ↦ (⟨a.fst, (k : WithTop ℕ)⟩ : JohnstoneDcpo)) = D := by
          ext z; simp only [mem_image, mem_range, exists_exists_eq_and]; rfl
        have htop_compl := hUc.2 (by rintro _ ⟨k, rfl⟩; exact hnone k) (Set.range_nonempty _)
          (hDeq ▸ directedOn_image_orderIso e (johnstone_directedOn_range_col a.fst))
          (hDeq ▸ isLUB_image_orderIso e (johnstone_isLUB_range_col a.fst))
        have haeq := johnstone_eq_top rfl hs
        change WithScott.toScott (⟨a.fst, ⊤⟩ : JohnstoneDcpo) ∈ Uᶜ at htop_compl
        exact htop_compl (by rwa [← haeq, WithScott.toScott_ofScott])
    obtain ⟨k, hkU⟩ := hfin
    exact ⟨k, fun m hm ↦ hUup (johnstone_le_top_iff.mpr (Or.inr (WithTop.coe_le_coe.mpr hm))) hkU⟩
  refine ⟨⟨WithScott.toScott ⟨0, 0⟩, trivial⟩, fun U V hU hV ⟨u, _, huU⟩ ⟨v, _, hvV⟩ ↦ ?_⟩
  obtain ⟨K₁, hK₁⟩ := hopen_tail U hU ⟨u, huU⟩
  obtain ⟨K₂, hK₂⟩ := hopen_tail V hV ⟨v, hvV⟩
  exact ⟨WithScott.toScott ⟨max K₁ K₂, ⊤⟩, trivial,
    hK₁ _ (le_max_left K₁ K₂), hK₂ _ (le_max_right K₁ K₂)⟩

/-- Example 3.6(a): `Set.univ` in `WithScott JohnstoneDcpo` is not the closure of any point. -/
theorem johnstone_univ_ne_closure_singleton (x : WithScott JohnstoneDcpo) :
    (Set.univ : Set (WithScott JohnstoneDcpo)) ≠ closure ({x} : Set (WithScott JohnstoneDcpo)) := by
  intro heq
  rw [Topology.IsScott.closure_singleton] at heq
  let a : JohnstoneDcpo := WithScott.ofScott x
  have hmem : WithScott.toScott (⟨a.fst + 1, ⊤⟩ : JohnstoneDcpo) ∈ Set.Iic x := by
    rw [← heq]; trivial
  have hle : (⟨a.fst + 1, ⊤⟩ : JohnstoneDcpo) ≤ a := hmem
  have hfst : a.fst = a.fst + 1 := congrArg JohnstoneDcpo.fst (johnstone_top_le_iff.mp hle)
  omega

/-- Example 3.6(a): the Scott space of Johnstone's dcpo is not sober. -/
theorem johnstone_not_quasiSober : ¬ QuasiSober (WithScott JohnstoneDcpo) := fun hsob ↦
  let ⟨x, hx⟩ := hsob.sober johnstone_isIrreducible_univ isClosed_univ
  johnstone_univ_ne_closure_singleton x hx.symm

private theorem johnstone_scottClosed_col_trunc {S : Set JohnstoneDcpo}
    (hSlow : IsLowerSet S) (hSdir : DirSupClosed S)
    {M : ℕ} (hM : ∀ m : ℕ, (⟨m, ⊤⟩ : JohnstoneDcpo) ∈ S → m < M) (m₁ : ℕ) :
    IsLowerSet {x ∈ S | x.fst ≠ m₁ ∨ x.snd < (M : WithTop ℕ)} ∧
      DirSupClosed {x ∈ S | x.fst ≠ m₁ ∨ x.snd < (M : WithTop ℕ)} := by
  refine ⟨fun y x hxy ⟨hyS, hy⟩ ↦ ⟨hSlow hxy hyS, ?_⟩,
    fun D hDsub hDne hDdir u hu ↦ ⟨hSdir (hDsub.trans (sep_subset _ _)) hDne hDdir hu, ?_⟩⟩
  · by_contra hnot; push Not at hnot; obtain ⟨hxfst, hxge⟩ := hnot
    rcases johnstoneDcpo_le_iff.mp hxy with ⟨hm, hn⟩ | ⟨hytop, hle⟩
    · rcases hy with hyfst | hysnd
      · exact hyfst (hm.symm.trans hxfst)
      · exact not_lt_of_ge (hxge.trans hn) hysnd
    · have hyin : (⟨y.fst, ⊤⟩ : JohnstoneDcpo) ∈ S := johnstone_eq_top rfl hytop ▸ hyS
      exact not_lt_of_ge hxge (lt_of_le_of_lt hle (WithTop.coe_lt_coe.mpr (hM y.fst hyin)))
  · by_contra hnot; push Not at hnot; obtain ⟨hufst, huge⟩ := hnot
    cases hs : u.snd with
    | coe k =>
      have hueq := johnstone_eq_coe hufst hs
      rcases (hDsub (hueq ▸ johnstone_mem_of_isLUB_finite hDne (hueq ▸ hu))).2 with hne | hlt
      · exact hne hufst
      · exact not_lt_of_ge huge hlt
    | top =>
      have hueq := johnstone_eq_top hufst hs
      by_cases huD : (⟨m₁, ⊤⟩ : JohnstoneDcpo) ∈ D
      · rcases (hDsub huD).2 with hne | hlt
        · exact hne rfl
        · exact not_lt_of_ge le_top hlt
      · obtain ⟨k, hk, hkD⟩ := johnstone_unbounded_of_isLUB_top hDne hDdir (hueq ▸ hu) huD M
        rcases (hDsub hkD).2 with hne | hlt
        · exact hne rfl
        · exact Nat.not_lt_of_ge hk.le (WithTop.coe_lt_coe.mp hlt)

/-- Example 3.6(b): every proper nonempty irreducible Scott closed subset of Johnstone's dcpo is
a principal lower set `scottPrincipalClosed x`. -/
theorem johnstone_proper_irreducible_eq_principal
    (F : IrreducibleCloseds (WithScott JohnstoneDcpo))
    (hF : (F : Set (WithScott JohnstoneDcpo)) ≠ Set.univ) :
    ∃ x : JohnstoneDcpo, F = scottPrincipalClosed x := by
  let S : Set JohnstoneDcpo := WithScott.toScott ⁻¹' (F : Set (WithScott JohnstoneDcpo))
  have hSimg : WithScott.toScott '' S = (F : Set (WithScott JohnstoneDcpo)) :=
    WithScott.toScott.image_preimage _
  have ⟨hSlow, hSdir⟩ := isClosed_withScott_image_iff.mp (hSimg ▸ F.isClosed)
  have hSne : S.Nonempty :=
    let ⟨z, hz⟩ := F.isIrreducible.nonempty; ⟨WithScott.ofScott z, by simpa [S] using hz⟩
  have hSjoin : ∀ A B : Set JohnstoneDcpo,
      (IsLowerSet A ∧ DirSupClosed A) → (IsLowerSet B ∧ DirSupClosed B) →
      S ⊆ A ∪ B → S ⊆ A ∨ S ⊆ B := fun A B hA hB hsub ↦ by
    have hFjoin := (isIrreducible_iff_closeds_joinIrreducible (irrToCloseds F)).mp
      (by rw [coe_irrToCloseds]; exact F.isIrreducible)
    let CA : Closeds (WithScott JohnstoneDcpo) :=
      ⟨WithScott.toScott '' A, isClosed_withScott_image_iff.mpr hA⟩
    let CB : Closeds (WithScott JohnstoneDcpo) :=
      ⟨WithScott.toScott '' B, isClosed_withScott_image_iff.mpr hB⟩
    have hFsub : irrToCloseds F ≤ CA ⊔ CB := fun z hz ↦ by
      change z ∈ (irrToCloseds F : Set _) at hz; rw [coe_irrToCloseds, ← hSimg] at hz
      obtain ⟨x, hxS, rfl⟩ := hz
      rcases hsub hxS with hxA | hxB
      · exact Or.inl (mem_image_of_mem WithScott.toScott hxA)
      · exact Or.inr (mem_image_of_mem WithScott.toScott hxB)
    rcases hFjoin.2 CA CB hFsub with hFA | hFB
    · left; intro x hxS
      exact WithScott.toScott.injective.mem_set_image.mp (hFA (show WithScott.toScott x ∈
        (irrToCloseds F : Set _) by rw [coe_irrToCloseds, ← hSimg]; exact mem_image_of_mem _ hxS))
    · right; intro x hxS
      exact WithScott.toScott.injective.mem_set_image.mp (hFB (show WithScott.toScott x ∈
        (irrToCloseds F : Set _) by rw [coe_irrToCloseds, ← hSimg]; exact mem_image_of_mem _ hxS))
  have hIic_cl : ∀ x : JohnstoneDcpo, IsLowerSet (Set.Iic x) ∧ DirSupClosed (Set.Iic x) := fun x ↦
    ⟨fun _ _ hba ha ↦ hba.trans ha, fun _ hDsub _ _ _ hu ↦ hu.2 fun _ hd ↦ hDsub hd⟩
  have hfinish : ∀ x ∈ S, S ⊆ Set.Iic x → ∃ y : JohnstoneDcpo, F = scottPrincipalClosed y :=
    fun x hxS hsub ↦ ⟨x, IrreducibleCloseds.ext (by
      rw [coe_scottPrincipalClosed, ← hSimg]; ext z
      exact ⟨by rintro ⟨y, hyS, rfl⟩; exact hsub hyS,
        fun hz ↦ ⟨WithScott.ofScott z, hSlow hz hxS, WithScott.toScott_ofScott z⟩⟩)⟩
  let Stop : Set ℕ := {m : ℕ | (⟨m, ⊤⟩ : JohnstoneDcpo) ∈ S}
  have hStop_bdd : ∃ N : ℕ, ∀ m ∈ Stop, m ≤ N := by
    by_contra hnot; push Not at hnot
    have hall_fin : ∀ m' k : ℕ, (⟨m', (k : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ S := fun m' k ↦
      let ⟨m, hmS, hmk⟩ := hnot k
      hSlow (johnstone_le_top_iff.mpr (Or.inr (WithTop.coe_le_coe.mpr hmk.le))) hmS
    have hall_top : ∀ m' : ℕ, (⟨m', ⊤⟩ : JohnstoneDcpo) ∈ S := fun m' ↦
      hSdir (by rintro _ ⟨k, rfl⟩; exact hall_fin m' k) (Set.range_nonempty _)
        (johnstone_directedOn_range_col m') (johnstone_isLUB_range_col m')
    apply hF; rw [← hSimg]; ext z; simp only [mem_univ, iff_true]
    refine ⟨WithScott.ofScott z, ?_, WithScott.toScott_ofScott z⟩
    cases hs : (WithScott.ofScott z).snd with
    | top => exact (johnstone_eq_top rfl hs).symm ▸ hall_top (WithScott.ofScott z).fst
    | coe k => exact (johnstone_eq_coe rfl hs).symm ▸ hall_fin (WithScott.ofScott z).fst k
  have hcol_bdd : ∀ m : ℕ, m ∉ Stop → ∃ K : ℕ, ∀ k : ℕ,
      (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ S → k ≤ K := fun m hmnot ↦ by
    by_contra hnot; push Not at hnot
    let D : Set JohnstoneDcpo := {x ∈ S | x.fst = m ∧ x.snd ≠ ⊤}
    have hDne : D.Nonempty := let ⟨k, hkS, _⟩ := hnot 0; ⟨⟨m, k⟩, hkS, rfl, WithTop.coe_ne_top⟩
    have hDdir : DirectedOn (· ≤ ·) D := fun a ha b hb ↦ by
      cases hsa : a.snd with
      | top => exact absurd hsa ha.2.2
      | coe ka =>
        cases hsb : b.snd with
        | top => exact absurd hsb hb.2.2
        | coe kb =>
          obtain ⟨k, hkS, hkgt⟩ := hnot (max ka kb)
          exact ⟨⟨m, k⟩, ⟨hkS, rfl, WithTop.coe_ne_top⟩,
            johnstone_le_finite_iff.mpr ⟨ha.2.1,
              hsa ▸ WithTop.coe_le_coe.mpr ((le_max_left ka kb).trans hkgt.le)⟩,
            johnstone_le_finite_iff.mpr ⟨hb.2.1,
              hsb ▸ WithTop.coe_le_coe.mpr ((le_max_right ka kb).trans hkgt.le)⟩⟩
    exact hmnot (hSdir (fun _ (hx : _ ∈ D) ↦ hx.1) hDne hDdir
      (johnstone_isLUB_col_unbounded (fun _ hx ↦ hx.2.1)
        (fun K ↦ let ⟨k, hkS, hkgt⟩ := hnot K; ⟨k, hkgt, hkS, rfl, WithTop.coe_ne_top⟩)))
  have hcol_case : ∀ {M : ℕ}, (∀ m : ℕ, (⟨m, ⊤⟩ : JohnstoneDcpo) ∈ S → m < M) →
      ∀ m₁ k₁ : ℕ, m₁ ∉ Stop → M ≤ k₁ → (⟨m₁, (k₁ : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ S →
      ∃ y : JohnstoneDcpo, F = scottPrincipalClosed y := fun {M} hM m₁ k₁ hm₁not hk₁ge hk₁S ↦ by
    obtain ⟨kstar, hkstarS, hkstarmax⟩ := nat_exists_max_of_bddAbove
      (S := {k : ℕ | (⟨m₁, (k : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ S}) ⟨k₁, hk₁S⟩ (hcol_bdd m₁ hm₁not)
    have hkstar_ge : M ≤ kstar := hk₁ge.trans (hkstarmax k₁ hk₁S)
    let A₁ : Set JohnstoneDcpo := Set.Iic ⟨m₁, (kstar : WithTop ℕ)⟩
    let A₂ : Set JohnstoneDcpo := {x ∈ S | x.fst ≠ m₁ ∨ x.snd < (M : WithTop ℕ)}
    have hsub : S ⊆ A₁ ∪ A₂ := fun x hxS ↦ by
      by_cases hm : x.fst = m₁
      · left; cases hs : x.snd with
        | top => exact absurd (show (⟨m₁, ⊤⟩ : JohnstoneDcpo) ∈ S from
            johnstone_eq_top hm hs ▸ hxS) hm₁not
        | coe k => exact johnstone_le_finite_iff.mpr ⟨hm, hs ▸ WithTop.coe_le_coe.mpr
            (hkstarmax k (show (⟨m₁, (k : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ S from
              johnstone_eq_coe hm hs ▸ hxS))⟩
      · exact Or.inr ⟨hxS, Or.inl hm⟩
    rcases hSjoin A₁ A₂ (hIic_cl _) (johnstone_scottClosed_col_trunc hSlow hSdir hM m₁) hsub
      with h1 | h2
    · exact hfinish ⟨m₁, (kstar : WithTop ℕ)⟩ hkstarS h1
    · rcases (h2 hkstarS).2 with hne | hlt
      · exact absurd rfl hne
      · exact absurd (WithTop.coe_lt_coe.mp hlt) (Nat.not_lt_of_ge hkstar_ge)
  by_cases hStop_ne : Stop.Nonempty
  · obtain ⟨N, hNStop, hNmax⟩ := nat_exists_max_of_bddAbove hStop_ne hStop_bdd
    have hM : ∀ m : ℕ, (⟨m, ⊤⟩ : JohnstoneDcpo) ∈ S → m < N + 1 := fun m hm ↦
      Nat.lt_succ_of_le (hNmax m hm)
    by_cases hex : ∃ m₁ k₁ : ℕ, m₁ ∉ Stop ∧ N + 1 ≤ k₁ ∧
        (⟨m₁, (k₁ : WithTop ℕ)⟩ : JohnstoneDcpo) ∈ S
    · obtain ⟨m₁, k₁, hm₁not, hk₁ge, hk₁S⟩ := hex
      exact hcol_case hM m₁ k₁ hm₁not hk₁ge hk₁S
    · by_cases hlt : ∃ m₁ ∈ Stop, m₁ < N
      · obtain ⟨m₁, hm₁Stop, hm₁lt⟩ := hlt
        let B₁ : Set JohnstoneDcpo := Set.Iic ⟨m₁, ⊤⟩
        let B₂ : Set JohnstoneDcpo := {x ∈ S | x.fst ≠ m₁ ∨ x.snd < (N + 1 : WithTop ℕ)}
        have hsub : S ⊆ B₁ ∪ B₂ := fun x hxS ↦ by
          by_cases hm : x.fst = m₁
          · exact Or.inl (johnstone_le_top_iff.mpr (Or.inl hm))
          · exact Or.inr ⟨hxS, Or.inl hm⟩
        rcases hSjoin B₁ B₂ (hIic_cl _) (johnstone_scottClosed_col_trunc hSlow hSdir hM m₁) hsub
          with h1 | h2
        · have hNeq : N = m₁ :=
            (congrArg JohnstoneDcpo.fst (johnstone_top_le_iff.mp (h1 hNStop))).symm
          exact absurd hNeq (Nat.ne_of_gt hm₁lt)
        · rcases (h2 hm₁Stop).2 with hne | hlt'
          · exact absurd rfl hne
          · exact absurd hlt' (not_lt_of_ge le_top)
      · push Not at hex hlt
        refine hfinish ⟨N, ⊤⟩ hNStop fun x hxS ↦ ?_
        by_cases hxfst : x.fst = N
        · exact johnstone_le_top_iff.mpr (Or.inl hxfst)
        · have hxnot : x.fst ∉ Stop := fun hxStop ↦
            hxfst (le_antisymm (hNmax x.fst hxStop) (hlt x.fst hxStop))
          cases hs : x.snd with
          | top => exact absurd (show (⟨x.fst, ⊤⟩ : JohnstoneDcpo) ∈ S from
              johnstone_eq_top rfl hs ▸ hxS) hxnot
          | coe k =>
            have hkN : k ≤ N := Nat.lt_succ_iff.mp (by_contra fun hgt ↦
              hex x.fst k hxnot (Nat.le_of_not_lt hgt) (johnstone_eq_coe rfl hs ▸ hxS))
            exact johnstone_le_top_iff.mpr (Or.inr (hs ▸ WithTop.coe_le_coe.mpr hkN))
  · rw [Set.not_nonempty_iff_eq_empty] at hStop_ne
    have hnotop : ∀ m : ℕ, m ∉ Stop := fun m hm ↦ by rw [hStop_ne] at hm; exact hm
    obtain ⟨x₀, hx₀S⟩ := hSne
    cases hs : x₀.snd with
    | top => exact absurd (show (⟨x₀.fst, ⊤⟩ : JohnstoneDcpo) ∈ S from
        johnstone_eq_top rfl hs ▸ hx₀S) (hnotop x₀.fst)
    | coe k₀ =>
      exact hcol_case (M := 0) (fun m hm ↦ absurd hm (hnotop m)) x₀.fst k₀
        (hnotop x₀.fst) (Nat.zero_le k₀) (johnstone_eq_coe rfl hs ▸ hx₀S)

/-- Example 3.6(c): for finite height `k`, `scottPrincipalClosed ⟨m, k⟩` is down-linear in
`IrreducibleCloseds (WithScott JohnstoneDcpo)`. -/
theorem johnstone_downLinear_finite (m k : ℕ) :
    IsDownLinear (scottPrincipalClosed (JohnstoneDcpo.mk m (k : WithTop ℕ))) := by
  rw [isDownLinear_iff]
  intro F₁ hF₁ F₂ hF₂ _
  have hne : ∀ F : IrreducibleCloseds (WithScott JohnstoneDcpo),
      F ≤ scottPrincipalClosed (JohnstoneDcpo.mk m (k : WithTop ℕ)) →
      (F : Set (WithScott JohnstoneDcpo)) ≠ Set.univ := fun F hF huniv ↦ by
    have hmem : WithScott.toScott (⟨m + 1, ⊤⟩ : JohnstoneDcpo) ∈
        (scottPrincipalClosed (JohnstoneDcpo.mk m (k : WithTop ℕ)) :
          Set (WithScott JohnstoneDcpo)) :=
      hF (show WithScott.toScott (⟨m + 1, ⊤⟩ : JohnstoneDcpo) ∈ (F : Set _) by rw [huniv]; trivial)
    rw [coe_scottPrincipalClosed, mem_Iic] at hmem
    have hle : (⟨m + 1, ⊤⟩ : JohnstoneDcpo) ≤ ⟨m, (k : WithTop ℕ)⟩ := hmem
    exact WithTop.coe_ne_top (top_le_iff.mp (johnstone_le_finite_iff.mp hle).2)
  obtain ⟨x₁, rfl⟩ := johnstone_proper_irreducible_eq_principal F₁ (hne F₁ hF₁)
  obtain ⟨x₂, rfl⟩ := johnstone_proper_irreducible_eq_principal F₂ (hne F₂ hF₂)
  have h1 := johnstone_le_finite_iff.mp (scottPrincipalClosed_le_iff.mp hF₁)
  have h2 := johnstone_le_finite_iff.mp (scottPrincipalClosed_le_iff.mp hF₂)
  rcases le_total x₁.snd x₂.snd with hle | hle
  · exact Or.inl (scottPrincipalClosed_le_iff.mpr
      (johnstoneDcpo_le_iff.mpr (Or.inl ⟨h1.1.trans h2.1.symm, hle⟩)))
  · exact Or.inr (scottPrincipalClosed_le_iff.mpr
      (johnstoneDcpo_le_iff.mpr (Or.inl ⟨h2.1.trans h1.1.symm, hle⟩)))

/-- Example 3.6(c): for each `m : ℕ`, `scottPrincipalClosed ⟨m, ⊤⟩` is the supremum of the
nonempty chain of down-linear elements `{scottPrincipalClosed ⟨m, k⟩ | k : ℕ}`. -/
theorem johnstone_isLUB_top (m : ℕ) :
    IsLUB (Set.range fun k : ℕ ↦ scottPrincipalClosed (JohnstoneDcpo.mk m (k : WithTop ℕ)))
      (scottPrincipalClosed (JohnstoneDcpo.mk m ⊤)) := by
  have himg : scottPrincipalClosed ''
      (Set.range fun k : ℕ ↦ (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpo)) =
      Set.range fun k : ℕ ↦ scottPrincipalClosed (JohnstoneDcpo.mk m (k : WithTop ℕ)) := by
    ext G; simp
  rw [← himg]
  exact isLUB_scottPrincipalClosed_of_directed (Set.range_nonempty _)
    (johnstone_directedOn_range_col m) (johnstone_isLUB_range_col m)

/-- Example 3.6: Johnstone's dcpo satisfies condition `(DL-sup)`. -/
theorem johnstone_satisfiesDLSup : SatisfiesDLSup JohnstoneDcpo := by
  rw [satisfiesDLSup_iff]
  intro F hF
  obtain ⟨x, rfl⟩ := johnstone_proper_irreducible_eq_principal F hF
  cases hs : x.snd with
  | coe k => exact Or.inl (johnstone_eq_coe rfl hs ▸ johnstone_downLinear_finite x.fst k)
  | top =>
    refine Or.inr ⟨Set.range fun k : ℕ ↦ scottPrincipalClosed ⟨x.fst, (k : WithTop ℕ)⟩,
      Set.range_nonempty _, ?_, ?_, johnstone_eq_top rfl hs ▸ johnstone_isLUB_top x.fst⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨scottPrincipalClosed ⟨x.fst, (max a b : WithTop ℕ)⟩, ⟨max a b, rfl⟩,
        scottPrincipalClosed_le_iff.mpr
          (johnstone_le_finite_iff.mpr ⟨rfl, WithTop.coe_le_coe.mpr (le_max_left a b)⟩),
        scottPrincipalClosed_le_iff.mpr
          (johnstone_le_finite_iff.mpr ⟨rfl, WithTop.coe_le_coe.mpr (le_max_right a b)⟩)⟩
    · rintro _ ⟨k, rfl⟩; exact johnstone_downLinear_finite x.fst k

/-- Example 3.6: Johnstone's non-sober dcpo is `C_σ`-unique. -/
theorem johnstone_isCσUnique : IsCσUnique.{0, u} JohnstoneDcpo :=
  theorem_3_5_isCσUnique_of_satisfiesDLSup johnstone_satisfiesDLSup

/-- Example 3.6: a `C_σ`-unique dcpo need not be sober. -/
theorem exists_isCσUnique_not_quasiSober :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Order.IsDirectedComplete P),
      IsCσUnique.{0, u} P ∧ ¬ QuasiSober (WithScott P) :=
  ⟨JohnstoneDcpo, inferInstance, inferInstance, johnstone_isCσUnique, johnstone_not_quasiSober⟩

/-- Observation after Theorem 3.16 (`lmc-zhao-xu_version_3.tex:472`): Johnstone's dcpo does not
have property `M` (the pair `{(0, 0), (1, 0)}` has infinitely many minimal upper bounds
`(m, ⊤)`). -/
theorem johnstone_not_hasPropertyM : ¬ HasPropertyM JohnstoneDcpo := by
  intro hM
  let A : Set JohnstoneDcpo := {⟨0, (0 : WithTop ℕ)⟩, ⟨1, (0 : WithTop ℕ)⟩}
  have hfin : (mubSet A).Finite := (hasPropertyM_iff.mp hM).2 A ((Set.finite_singleton _).insert _)
  have hub_iff : ∀ y : JohnstoneDcpo, y ∈ upperBounds A ↔ y.snd = ⊤ := fun y ↦ by
    refine ⟨fun hy ↦ ?_, fun hytop x hxA ↦ ?_⟩
    · cases hs : y.snd with
      | top => rfl
      | coe k =>
        have hyeq := johnstone_eq_coe rfl hs
        have h0' := (johnstone_le_finite_iff.mp (hyeq ▸ hy (Or.inl rfl))).1
        have h1' := (johnstone_le_finite_iff.mp (hyeq ▸ hy (Or.inr rfl))).1
        exact absurd (h0'.trans h1'.symm) (by decide)
    · rw [johnstone_eq_top rfl hytop, johnstone_le_top_iff]
      rcases hxA with rfl | rfl <;> exact Or.inr (WithTop.coe_le_coe.mpr (Nat.zero_le _))
  have hsub : Set.range (fun m : ℕ ↦ (⟨m, ⊤⟩ : JohnstoneDcpo)) ⊆ mubSet A := by
    rintro _ ⟨m, rfl⟩
    rw [mem_mubSet_iff]
    refine ⟨(hub_iff ⟨m, ⊤⟩).mpr rfl, fun z hz hzm ↦ ?_⟩
    have hzeq := johnstone_eq_top rfl ((hub_iff z).mp hz)
    exact ((johnstone_top_le_iff.mp (hzeq ▸ hzm)).trans hzeq.symm).le
  have hinj : Function.Injective (fun m : ℕ ↦ (⟨m, ⊤⟩ : JohnstoneDcpo)) :=
    fun _ _ h ↦ congrArg JohnstoneDcpo.fst h
  exact Set.infinite_range_of_injective hinj (hfin.subset hsub)

end JohnstoneExample

/-! ### Remark 4.1(1): Adjoining a top element preserves `C_σ`-uniqueness -/

section Remark41

private theorem withTop_exists_coe_isLUB {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] {D : Set (WithTop P)} (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) (hnot : (⊤ : WithTop P) ∉ D) :
    ∃ u : P, IsLUB D (u : WithTop P) := by
  let D₀ : Set P := {x : P | (x : WithTop P) ∈ D}
  have hD₀ne : D₀.Nonempty := by
    obtain ⟨d, hdD⟩ := hDne
    cases d with
    | top => exact absurd hdD hnot
    | coe x => exact ⟨x, hdD⟩
  have hD₀dir : DirectedOn (· ≤ ·) D₀ := fun a ha b hb ↦ by
    obtain ⟨c, hcD, hac, hbc⟩ := hDdir _ ha _ hb
    cases c with
    | top => exact absurd hcD hnot
    | coe z => exact ⟨z, hcD, WithTop.coe_le_coe.mp hac, WithTop.coe_le_coe.mp hbc⟩
  obtain ⟨u, hulub⟩ := Order.IsDirectedComplete.exists_isLUB hD₀ne hD₀dir
  refine ⟨u, fun d hdD ↦ ?_, fun w hw ↦ ?_⟩
  · cases d with
    | top => exact absurd hdD hnot
    | coe x => exact WithTop.coe_le_coe.mpr (hulub.1 hdD)
  · cases w with
    | top => exact le_top
    | coe v => exact WithTop.coe_le_coe.mpr (hulub.2 fun x hx ↦ WithTop.coe_le_coe.mp (hw hx))

/-- Adjoining a top element to a dcpo `P` yields a dcpo `WithTop P`. -/
theorem isDirectedComplete_withTop (P : Type u) [PartialOrder P] [Order.IsDirectedComplete P] :
    Order.IsDirectedComplete (WithTop P) := by
  refine ⟨fun D hDne hDdir ↦ ?_⟩
  by_cases htop : (⊤ : WithTop P) ∈ D
  · exact ⟨⊤, fun _ _ ↦ le_top, fun _ hu ↦ hu htop⟩
  · obtain ⟨u, hu⟩ := withTop_exists_coe_isLUB hDne hDdir htop
    exact ⟨(u : WithTop P), hu⟩

private theorem withTop_ne_top_isClosed (P : Type u) [PartialOrder P]
    [Order.IsDirectedComplete P] :
    IsClosed ({z : WithScott (WithTop P) | z ≠ WithScott.toScott (⊤ : WithTop P)}) := by
  let S : Set (WithTop P) := {x : WithTop P | x ≠ ⊤}
  have himg : WithScott.toScott '' S =
      {z : WithScott (WithTop P) | z ≠ WithScott.toScott (⊤ : WithTop P)} := by
    ext z
    exact ⟨by rintro ⟨x, hx, rfl⟩ h; exact hx (WithScott.toScott.injective h),
      fun hz ↦ ⟨WithScott.ofScott z,
        fun h ↦ hz (by simpa [h] using (WithScott.toScott_ofScott z).symm),
        WithScott.toScott_ofScott z⟩⟩
  rw [← himg, isClosed_withScott_image_iff]
  refine ⟨fun _ _ hba ha htop ↦ ha (top_le_iff.mp (htop ▸ hba)),
    fun D hDsub hDne hDdir u hu hutop ↦ ?_⟩
  obtain ⟨a, ha⟩ := withTop_exists_coe_isLUB hDne hDdir (fun h ↦ hDsub h rfl)
  exact WithTop.coe_ne_top (top_le_iff.mp (hutop ▸ hu.2 ha.1))

/-- Remark 4.1(1): if `P` is a `C_σ`-unique dcpo, then `WithTop P` is also a `C_σ`-unique dcpo. -/
theorem isCσUnique_withTop {P : Type u} [PartialOrder P] [Order.IsDirectedComplete P]
    (hP : IsCσUnique.{u, v} P) : IsCσUnique.{u, v} (WithTop P) := by
  rw [isCσUnique_iff] at hP ⊢
  intro Q _ _ ⟨e⟩
  have : Order.IsDirectedComplete (WithTop P) := isDirectedComplete_withTop P
  let M_P : Closeds (WithScott (WithTop P)) :=
    ⟨{z | z ≠ WithScott.toScott (⊤ : WithTop P)}, withTop_ne_top_isClosed P⟩
  have hMP_lt : M_P < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hmem : WithScott.toScott (⊤ : WithTop P) ∈ (M_P : Set _) := by rw [htop]; trivial
    exact hmem rfl
  have hMP_coatom : ∀ A : Closeds (WithScott (WithTop P)), A < ⊤ ↔ A ≤ M_P := fun A ↦
    ⟨fun hAlt z hzA hzeq ↦ hAlt.ne (Closeds.ext (by
        ext w; simp only [Closeds.coe_top, mem_univ, iff_true]
        have hAlow := (Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp A.isClosed).1
        exact hAlow (show w ≤ z by rw [hzeq]; exact le_top (a := WithScott.ofScott w)) hzA)),
      fun hAle ↦ lt_of_le_of_lt hAle hMP_lt⟩
  let M_Q : Closeds (WithScott Q) := e M_P
  have hMQ_coatom : ∀ B : Closeds (WithScott Q), B < ⊤ ↔ B ≤ M_Q := fun B ↦ by
    have h := hMP_coatom (e.symm B)
    rw [show (e.symm B < ⊤) ↔ B < ⊤ by rw [← map_top e.symm]; exact e.symm.lt_iff_lt] at h
    simpa [M_Q, e.symm_apply_le] using h
  have hMQ_ne_univ : (M_Q : Set (WithScott Q)) ≠ Set.univ := fun huniv ↦
    (lt_irrefl (⊤ : Closeds (WithScott Q))) ((hMQ_coatom ⊤).mpr (Closeds.ext huniv).ge)
  obtain ⟨zq, hzq⟩ : ∃ z : WithScott Q, z ∉ (M_Q : Set (WithScott Q)) := by
    by_contra h; push Not at h; exact hMQ_ne_univ (Set.eq_univ_of_forall h)
  let q : Q := WithScott.ofScott zq
  have hq_not : WithScott.toScott q ∉ (M_Q : Set (WithScott Q)) := by simpa [q] using hzq
  have htop_of_not_mem : ∀ y : Q, WithScott.toScott y ∉ (M_Q : Set (WithScott Q)) →
      ∀ z : Q, z ≤ y := fun y hy z ↦ by
    let By : Closeds (WithScott Q) := irrToCloseds (scottPrincipalClosed y)
    have hBy_not : ¬ By ≤ M_Q := fun hle ↦ hy (hle (by
      change WithScott.toScott y ∈ (irrToCloseds (scottPrincipalClosed y) : Set _)
      rw [coe_irrToCloseds, coe_scottPrincipalClosed, mem_Iic]))
    have hBy_top : By = ⊤ := by
      by_contra hne; exact hBy_not ((hMQ_coatom By).mp (lt_top_iff_ne_top.mpr hne))
    have hmem : WithScott.toScott z ∈ (irrToCloseds (scottPrincipalClosed y) : Set _) := by
      change WithScott.toScott z ∈ (By : Set _); rw [hBy_top]; trivial
    rw [coe_irrToCloseds, coe_scottPrincipalClosed, mem_Iic] at hmem
    exact hmem
  have hq_top : ∀ y : Q, y ≤ q := htop_of_not_mem q hq_not
  have hMQ_mem_iff : ∀ y : Q, WithScott.toScott y ∈ (M_Q : Set (WithScott Q)) ↔ y ≠ q := fun y ↦
    ⟨by rintro hy rfl; exact hq_not hy,
      fun hne ↦ by_contra fun hnot ↦ hne (le_antisymm (hq_top y) (htop_of_not_mem y hnot q))⟩
  let P₀ := {x : WithTop P // WithScott.toScott x ∈ (M_P : Set (WithScott (WithTop P)))}
  let Q₀ := {y : Q // WithScott.toScott y ∈ (M_Q : Set (WithScott Q))}
  have hQ₀_dcpo : Order.IsDirectedComplete Q₀ := by
    let A₀ : Set Q := {y : Q | WithScott.toScott y ∈ (M_Q : Set (WithScott Q))}
    have hcl : IsClosed (WithScott.toScott '' A₀) := by
      have heq : WithScott.toScott '' A₀ = (M_Q : Set (WithScott Q)) := by
        ext z
        exact ⟨by rintro ⟨_, hx, rfl⟩; exact hx,
          fun hz ↦ ⟨WithScott.ofScott z, by simpa [A₀] using hz, WithScott.toScott_ofScott z⟩⟩
      rw [heq]; exact M_Q.isClosed
    exact isDirectedComplete_subtype_of_isClosed hcl
  let eP₀ : P ≃o P₀ :=
    { toFun := fun p ↦ ⟨(p : WithTop P), fun h ↦
        WithTop.coe_ne_top (WithScott.toScott.injective h)⟩
      invFun := fun x ↦ x.1.untop fun h ↦ x.2 (by rw [h])
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (WithTop.coe_untop x.1 _)
      map_rel_iff' := fun {_ _} ↦ WithTop.coe_le_coe }
  let eIic : Set.Iic M_P ≃o Set.Iic M_Q :=
    { toFun := fun A ↦ ⟨e A.1, e.monotone A.2⟩
      invFun := fun B ↦ ⟨e.symm B.1, e.symm_apply_le.mpr B.2⟩
      left_inv := fun A ↦ Subtype.ext (e.symm_apply_apply A.1)
      right_inv := fun B ↦ Subtype.ext (e.apply_symm_apply B.1)
      map_rel_iff' := fun {_ _} ↦ e.le_iff_le }
  let eC : Closeds (WithScott P) ≃o Closeds (WithScott Q₀) :=
    (closedsOrderIsoOfHomeomorph (withScottHomeomorphOfOrderIso eP₀)).trans
      ((closedsWithScottSubtypeOrderIso M_P).trans
        (eIic.trans (closedsWithScottSubtypeOrderIso M_Q).symm))
  obtain ⟨f⟩ := hP Q₀ ⟨eC⟩
  classical
  refine ⟨{
    toFun := fun x ↦ match x with
      | (p : P) => (f p).1
      | ⊤ => q
    invFun := fun y ↦ if hy : y = q then ⊤ else (f.symm ⟨y, (hMQ_mem_iff y).mpr hy⟩ : WithTop P)
    left_inv := fun x ↦ by
      cases x with
      | top => simp
      | coe p =>
        have hne : (f p).1 ≠ q := (hMQ_mem_iff (f p).1).mp (f p).2
        simp [hne]
    right_inv := fun y ↦ by by_cases hy : y = q <;> simp [hy]
    map_rel_iff' := fun {a b} ↦ by
      cases a with
      | top =>
        cases b with
        | top => simp
        | coe p =>
          have hne : (f p).1 ≠ q := (hMQ_mem_iff (f p).1).mp (f p).2
          simp only [top_le_iff, WithTop.coe_ne_top, iff_false]
          exact fun hle ↦ hne (le_antisymm (hq_top _) hle)
      | coe p₁ =>
        cases b with
        | top => simpa using hq_top (f p₁).1
        | coe p₂ => exact f.le_iff_le.trans WithTop.coe_le_coe.symm
  }⟩

/-- Remark 4.1(1): `WithTop JohnstoneDcpo` is `C_σ`-unique. -/
theorem withTop_johnstone_isCσUnique : IsCσUnique.{0, u} (WithTop JohnstoneDcpo) :=
  isCσUnique_withTop johnstone_isCσUnique

/-- Remark 4.1(1): `WithTop JohnstoneDcpo` is not bounded-sober (the copy of `JohnstoneDcpo` is
an upper-bounded irreducible Scott closed subset that is not the closure of any point). -/
theorem withTop_johnstone_not_isBoundedSober :
    ¬ IsBoundedSober (WithScott (WithTop JohnstoneDcpo)) := by
  intro hB
  let φ : WithScott JohnstoneDcpo → WithScott (WithTop JohnstoneDcpo) :=
    fun z ↦ WithScott.toScott ((WithScott.ofScott z : JohnstoneDcpo) : WithTop JohnstoneDcpo)
  have hφ_cont : Continuous φ := continuous_iff_isClosed.mpr fun S hS ↦ by
    have ⟨hSlow, hSdir⟩ := Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed.mp hS
    rw [Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
    refine ⟨fun _ _ hba ha ↦ hSlow (WithTop.coe_le_coe.mpr hba) ha,
      fun D hDsub hDne hDdir u hu ↦ ?_⟩
    have hD'dir : DirectedOn (· ≤ ·) (φ '' D) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨φ c, mem_image_of_mem φ hc, WithTop.coe_le_coe.mpr hac, WithTop.coe_le_coe.mpr hbc⟩
    have hD'lub : IsLUB (φ '' D) (φ u) :=
      ⟨by rintro _ ⟨a, ha, rfl⟩; exact WithTop.coe_le_coe.mpr (hu.1 ha), fun w hw ↦ by
        cases h : WithScott.ofScott w with
        | top =>
          change ((WithScott.ofScott u : JohnstoneDcpo) : WithTop JohnstoneDcpo) ≤
            WithScott.ofScott w
          rw [h]; exact le_top
        | coe v =>
          have hv : WithScott.ofScott u ≤ v := hu.2 fun a ha ↦ by
            have hwa : ((WithScott.ofScott a : JohnstoneDcpo) : WithTop JohnstoneDcpo) ≤
                WithScott.ofScott w := hw (mem_image_of_mem φ ha)
            rw [h] at hwa; exact WithTop.coe_le_coe.mp hwa
          change ((WithScott.ofScott u : JohnstoneDcpo) : WithTop JohnstoneDcpo) ≤
            WithScott.ofScott w
          rw [h]; exact WithTop.coe_le_coe.mpr hv⟩
    exact hSdir (image_subset_iff.mpr hDsub) (hDne.image φ) hD'dir hD'lub
  let Fset : Set (WithScott (WithTop JohnstoneDcpo)) :=
    {z | z ≠ WithScott.toScott (⊤ : WithTop JohnstoneDcpo)}
  have hFimg : φ '' Set.univ = Fset := by
    ext z
    refine ⟨by rintro ⟨a, _, rfl⟩ h; exact WithTop.coe_ne_top (WithScott.toScott.injective h),
      fun hz ↦ ?_⟩
    cases h : WithScott.ofScott z with
    | top => exact absurd (by simpa [h] using (WithScott.toScott_ofScott z).symm) hz
    | coe a => exact ⟨WithScott.toScott a, trivial, by simp [φ, ← h]⟩
  let F : IrreducibleCloseds (WithScott (WithTop JohnstoneDcpo)) :=
    ⟨Fset, hFimg ▸ johnstone_isIrreducible_univ.image φ hφ_cont.continuousOn,
      withTop_ne_top_isClosed JohnstoneDcpo⟩
  have hFbdd : ∃ a : WithScott (WithTop JohnstoneDcpo),
      (F : Set (WithScott (WithTop JohnstoneDcpo))) ⊆ closure ({a} : Set _) :=
    ⟨WithScott.toScott (⊤ : WithTop JohnstoneDcpo), fun z _ ↦ by
      rw [Topology.IsScott.closure_singleton, mem_Iic]; exact le_top (a := WithScott.ofScott z)⟩
  obtain ⟨x, hx⟩ := (isBoundedSober_iff.mp hB).2 F hFbdd
  rw [Topology.IsScott.closure_singleton] at hx
  change Fset = Set.Iic x at hx
  cases h : WithScott.ofScott x with
  | top =>
    have hmem : x ∈ Fset := by rw [hx]; exact Set.self_mem_Iic
    exact hmem (by simpa [h] using (WithScott.toScott_ofScott x).symm)
  | coe a =>
    have hmem : WithScott.toScott ((⟨a.fst + 1, ⊤⟩ : JohnstoneDcpo) : WithTop JohnstoneDcpo) ∈
        Set.Iic x := by
      rw [← hx]; exact fun heq ↦ WithTop.coe_ne_top (WithScott.toScott.injective heq)
    have hle : ((⟨a.fst + 1, ⊤⟩ : JohnstoneDcpo) : WithTop JohnstoneDcpo) ≤
        (a : WithTop JohnstoneDcpo) := by
      change ((⟨a.fst + 1, ⊤⟩ : JohnstoneDcpo) : WithTop JohnstoneDcpo) ≤ WithScott.ofScott x
        at hmem
      rwa [h] at hmem
    have hfst : a.fst = a.fst + 1 :=
      congrArg JohnstoneDcpo.fst (johnstone_top_le_iff.mp (WithTop.coe_le_coe.mp hle))
    omega

/-- Remark 4.1(1): a `C_σ`-unique dcpo need not be bounded-sober. -/
theorem exists_isCσUnique_not_isBoundedSober :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Order.IsDirectedComplete P),
      IsCσUnique.{0, u} P ∧ ¬ IsBoundedSober (WithScott P) :=
  ⟨WithTop JohnstoneDcpo, inferInstance, isDirectedComplete_withTop JohnstoneDcpo,
    withTop_johnstone_isCσUnique, withTop_johnstone_not_isBoundedSober⟩

end Remark41

end Papers.arxiv_1709_03700
