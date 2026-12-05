module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagarmoy Bag, Sudip Kumar Acharyya, Pritam
   Rooj, Goutam Bhunia, "Some new results on functions in $C(X)$ having their support on ideals
   of closed sets", arXiv:1712.09820v1, https://arxiv.org/abs/1712.09820. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1712_09820.Defs

/-!
# Characterization of Pseudocompact Spaces via Support Ideals $C_{\mathcal{P}}(X)$

This module formalizes Section 2 of Sagarmoy Bag, Sudip Kumar Acharyya, Pritam Rooj, and Goutam
Bhunia, *Some new results on functions in $C(X)$ having their support on ideals of closed sets*
(`arXiv:1712.09820v1`), characterizing pseudocompact Tychonoff spaces via the realcompact spaces
$\upsilon_{C_{\mathcal{P}}} X$ lying between $X$ and $\beta X$.

## Main declarations

- `Papers.arxiv_1712_09820.deAcharyya_tfae`: Theorem 2.1, characterizing
  $C$-type intermediate rings among members of $\Sigma(X)$ as maximal members of their
  $\sim$-equivalence classes and as rings of the form $C_T$ for $T \subseteq \beta X$.
- `Papers.arxiv_1712_09820.dominguezGomezMulero_isCType`: Theorem 2.2,
  establishing that $C^*(X) + I$ is a $C$-type intermediate ring for every ideal $I$ of
  $C(X, \mathbb{R})$.
- `Papers.arxiv_1712_09820.forall_isRealcompactSpace_eq_upsilonSupport_iff_isPseudocompact`:
  Theorem 2.3, showing that for a Tychonoff space $X$, every realcompact space
  lying between $X$ and $\beta X$ has the form $\upsilon_{C_{\mathcal{P}}} X$ for some
  $\mathcal{P} \in \Omega(X)$ if and only if $X$ is pseudocompact.
- `Papers.arxiv_1712_09820.forall_isCType_eq_boundedAddIdeal_iff_isPseudocompact`: Remark 2.4,
  characterizing pseudocompactness of $X$ by every $C$-type intermediate ring having the form
  $C^*(X) + I$.

## Source correspondence

- `main.tex` (`arXiv:1712.09820v1`), Section 2:
  - Theorem 2.1: `deAcharyya_tfae`.
  - Theorem 2.2: `dominguezGomezMulero_isCType`.
  - Theorem 2.3: `forall_isRealcompactSpace_eq_upsilonSupport_iff_isPseudocompact`.
  - Remark 2.4: `forall_isCType_eq_boundedAddIdeal_iff_isPseudocompact`.
-/

@[expose] public section

namespace Papers.arxiv_1712_09820

open Filter Set Topology
open scoped OnePoint

universe u

section DeAcharyyaAndDGM

variable {X : Type u} [TopologicalSpace X]

private lemma isCType_ringFromPoints (T : Set (StoneCech X)) :
    ContinuousMap.IsCType (ringFromPoints T) := by
  rw [ContinuousMap.IsIntermediateRing.isCType_iff_surjective_upsilonARestrictHom]
  intro ψ
  let A := ringFromPoints T
  let f : C(X, ℝ) := ψ.comp
    ⟨fun x ↦ ⟨stoneCechUnit x, ContinuousMap.stoneCechUnit_mem_upsilonA A x⟩,
      continuous_stoneCechUnit.subtype_mk _⟩
  have heq : (fun p : ContinuousMap.upsilonA A ↦ ContinuousMap.stoneRealExt f p.1) =
      fun p : ContinuousMap.upsilonA A ↦ (ψ p : OnePoint ℝ) :=
    (ContinuousMap.denseRange_stoneCechUnitToUpsilonA A).equalizer
      ((ContinuousMap.stoneRealExt f).continuous.comp continuous_subtype_val)
      (OnePoint.continuous_coe.comp ψ.continuous) <|
      funext fun x ↦ by simp [f, ContinuousMap.stoneRealExt_stoneCechUnit]
  have hfA : f ∈ A := fun p hpT ↦ by
    have hpA : p ∈ ContinuousMap.upsilonA A := fun g hg ↦ hg p hpT
    rw [congrFun heq ⟨p, hpA⟩]
    exact OnePoint.coe_ne_infty _
  refine ⟨⟨f, hfA⟩, DFunLike.coe_injective <|
    (ContinuousMap.denseRange_stoneCechUnitToUpsilonA A).equalizer
      (ContinuousMap.upsilonARestrictHom A ⟨f, hfA⟩).continuous ψ.continuous <|
      funext fun x ↦ by simp [f]⟩

/-- **Theorem 2.1 (De--Acharyya)**: for an intermediate ring $A \in \Sigma(X)$, the
following three statements are equivalent:
1. $A$ is a $C$-type ring;
2. $A$ is the largest member of its equivalence class modulo $\sim$ on $\Sigma(X)$;
3. there exists a subset $T \subseteq \beta X$ such that $A = C_T$. -/
theorem deAcharyya_tfae (A : Subring C(X, ℝ)) [hA : ContinuousMap.IsIntermediateRing A] :
    List.TFAE [
      ContinuousMap.IsCType A,
      ∀ B : Subring C(X, ℝ), ContinuousMap.IsIntermediateRing B →
        intermediateRingEquiv A B → B ≤ A,
      ∃ T : Set (StoneCech X), A = ringFromPoints T
    ] := by
  tfae_have 1 → 2 := fun hct B _ heq g hgB ↦ by
    have hsurj :=
      ContinuousMap.IsIntermediateRing.isCType_iff_surjective_upsilonARestrictHom.mp hct
    have hcont : Continuous (fun p : ContinuousMap.upsilonA A ↦
        (ContinuousMap.stoneRealExt g p.1).elim (0 : ℝ) id) := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
      have hfun : ((↑) : ℝ → OnePoint ℝ) ∘
          (fun p : ContinuousMap.upsilonA A ↦
            (ContinuousMap.stoneRealExt g p.1).elim (0 : ℝ) id) =
          fun p : ContinuousMap.upsilonA A ↦ ContinuousMap.stoneRealExt g p.1 := by
        funext p
        have hpB : p.1 ∈ ContinuousMap.upsilonA B := heq ▸ p.2
        cases h : ContinuousMap.stoneRealExt g p.1 using OnePoint.rec with
        | infty => exact False.elim (hpB g hgB h)
        | coe r => simp [h]
      rw [hfun]
      exact (ContinuousMap.stoneRealExt g).continuous.comp continuous_subtype_val
    obtain ⟨f, hf⟩ := hsurj ⟨_, hcont⟩
    have hfg : f.1 = g := by
      ext x
      have hx := DFunLike.congr_fun hf
        ⟨stoneCechUnit x, ContinuousMap.stoneCechUnit_mem_upsilonA A x⟩
      simpa [ContinuousMap.upsilonARestrictHom_apply_stoneCechUnit,
        ContinuousMap.stoneRealExt_stoneCechUnit] using hx
    exact hfg ▸ f.2
  tfae_have 2 → 3 := fun hmax ↦ by
    let T := ContinuousMap.upsilonA A
    have hAT : A ≤ ringFromPoints T := fun f hfA p hpT ↦ hpT f hfA
    have heqT : intermediateRingEquiv A (ringFromPoints T) := by
      ext p
      refine ⟨fun hpT f hfB ↦ hfB p hpT, fun hpB f hfA ↦ hpB f (hAT hfA)⟩
    exact ⟨T, le_antisymm hAT (hmax (ringFromPoints T) inferInstance heqT)⟩
  tfae_have 3 → 1 := by
    rintro ⟨T, rfl⟩
    exact isCType_ringFromPoints T
  tfae_finish

/-- **Theorem 2.2 (Domínguez--Gómez--Mulero)**: for any ideal $I$ of
$C(X, \mathbb{R})$, the intermediate ring $C^*(X) + I$ is a $C$-type ring. -/
theorem dominguezGomezMulero_isCType (I : Ideal C(X, ℝ)) :
    ContinuousMap.IsCType (ContinuousMap.boundedAddIdeal I) :=
  ContinuousMap.isCType_boundedAddIdeal I

end DeAcharyyaAndDGM

section MainPseudocompactCharacterization

variable {X : Type u} [TopologicalSpace X] [T35Space X]

omit [T35Space X] in
private lemma isPseudocompact_of_range_stoneCechUnit_subset {Y : Set (StoneCech X)}
    (hpc : TopologicalSpace.IsPseudocompact X) (hXY : Set.range (stoneCechUnit (α := X)) ⊆ Y) :
    TopologicalSpace.IsPseudocompact Y := by
  rw [TopologicalSpace.isPseudocompact_iff] at hpc ⊢
  intro g
  let ι : C(X, Y) := ⟨fun x ↦ ⟨stoneCechUnit x, hXY ⟨x, rfl⟩⟩,
    continuous_stoneCechUnit.subtype_mk _⟩
  have hι_dense : DenseRange ι := fun p ↦ by
    rw [mem_closure_iff]
    intro U hUo hpU
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨_, ⟨hqW, ⟨x, rfl⟩⟩⟩ := mem_closure_iff.mp (denseRange_stoneCechUnit p.1) W hWo hpU
    exact ⟨ι x, hqW, ⟨x, rfl⟩⟩
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp (hpc (g.comp ι)))
  refine Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mpr ⟨M, ?_⟩
  have hclosed : IsClosed (g ⁻¹' Metric.closedBall (0 : ℝ) M) :=
    Metric.isClosed_closedBall.preimage g.continuous
  have hsub_range : Set.range ι ⊆ g ⁻¹' Metric.closedBall (0 : ℝ) M := by
    rintro _ ⟨x, rfl⟩
    exact hM ⟨x, rfl⟩
  have huniv : g ⁻¹' Metric.closedBall (0 : ℝ) M = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ (hclosed.closure_subset_iff.mpr hsub_range) (hι_dense y)
  rintro _ ⟨y, rfl⟩
  have hy : y ∈ g ⁻¹' Metric.closedBall (0 : ℝ) M := by rw [huniv]; trivial
  exact hy

omit [T35Space X] in
private lemma isRealcompactSpace_upsilonA (A : Subring C(X, ℝ)) :
    TopologicalSpace.IsRealcompactSpace (ContinuousMap.upsilonA A) := by
  rw [TopologicalSpace.isRealcompactSpace_iff]
  obtain ⟨ι₁, e₁, he₁⟩ := (TopologicalSpace.isRealcompactSpace_iff (StoneCech X)).mp
    TopologicalSpace.IsRealcompactSpace.of_compactSpace
  let Φ : ContinuousMap.upsilonA A → StoneCech X × (A → ℝ) :=
    fun p ↦ (p.1, fun f : A ↦ ContinuousMap.upsilonARestrictHom A f p)
  have hΦ_cont : Continuous Φ := continuous_subtype_val.prodMk <|
    continuous_pi fun f ↦ (ContinuousMap.upsilonARestrictHom A f).continuous
  have hΦ_ind : IsInducing Φ :=
    IsInducing.of_comp hΦ_cont continuous_fst IsInducing.subtypeVal
  have hΦ_inj : Function.Injective Φ := fun p q hpq ↦
    Subtype.ext (congrArg Prod.fst hpq)
  have hΦ_emb : IsEmbedding Φ := ⟨hΦ_ind, hΦ_inj⟩
  have hΦ_range : Set.range Φ =
      {z : StoneCech X × (A → ℝ) | ∀ f : A,
        ContinuousMap.stoneRealExt f.1 z.1 = (z.2 f : OnePoint ℝ)} := by
    ext ⟨q, α⟩
    simp only [Set.mem_range, Set.mem_ofPred_eq, Φ, Prod.mk.injEq]
    refine ⟨?_, fun hall ↦ ?_⟩
    · rintro ⟨p, rfl, rfl⟩ f
      exact (ContinuousMap.coe_upsilonARestrictHom_apply A f p).symm
    · have hqA : q ∈ ContinuousMap.upsilonA A := fun f hf ↦ by
        rw [hall ⟨f, hf⟩]
        exact OnePoint.coe_ne_infty _
      refine ⟨⟨q, hqA⟩, rfl, funext fun f ↦ ?_⟩
      exact OnePoint.coe_injective ((ContinuousMap.coe_upsilonARestrictHom_apply A f ⟨q, hqA⟩).trans
        (hall f))
  have hΦ_closed : IsClosed (Set.range Φ) := by
    rw [hΦ_range, Set.ofPred_forall]
    refine isClosed_iInter fun f ↦ isClosed_eq
      ((ContinuousMap.stoneRealExt f.1).continuous.comp continuous_fst)
      (OnePoint.continuous_coe.comp ((continuous_apply f).comp continuous_snd))
  have hΦ_closedEmb : IsClosedEmbedding Φ := ⟨hΦ_emb, hΦ_closed⟩
  let sumHomeo : (ι₁ ⊕ A → ℝ) ≃ₜ (ι₁ → ℝ) × (A → ℝ) :=
    { toEquiv := Equiv.sumArrowEquivProdArrow ι₁ A ℝ
      continuous_toFun :=
        (continuous_pi fun i ↦ continuous_apply (Sum.inl i)).prodMk
          (continuous_pi fun f ↦ continuous_apply (Sum.inr f))
      continuous_invFun := continuous_pi fun
        | Sum.inl i => (continuous_apply i).comp continuous_fst
        | Sum.inr f => (continuous_apply f).comp continuous_snd }
  let Ψ : StoneCech X × (A → ℝ) → (ι₁ ⊕ A → ℝ) :=
    sumHomeo.symm ∘ Prod.map e₁ (id : (A → ℝ) → (A → ℝ))
  have hΨ_closedEmb : IsClosedEmbedding Ψ :=
    sumHomeo.symm.isClosedEmbedding.comp (he₁.prodMap IsClosedEmbedding.id)
  exact ⟨ι₁ ⊕ A, Ψ ∘ Φ, hΨ_closedEmb.comp hΦ_closedEmb⟩

/-- **Theorem 2.3 (First Main Theorem)**: for a Tychonoff space $X$, each
realcompact space lying between $X$ and $\beta X$ can be achieved as $\upsilon_{C_{\mathcal{P}}} X$
for some ideal of closed sets $\mathcal{P} \in \Omega(X)$ if and only if $X$ is pseudocompact. -/
theorem forall_isRealcompactSpace_eq_upsilonSupport_iff_isPseudocompact :
    (∀ Y : Set (StoneCech X), Set.range (stoneCechUnit (α := X)) ⊆ Y →
      TopologicalSpace.IsRealcompactSpace Y →
        ∃ P : TopologicalSpace.ClosedSetIdeal X,
          upsilonIdeal (ContinuousMap.supportIdeal P) = Y) ↔
      TopologicalSpace.IsPseudocompact X := by
  refine ⟨fun hall ↦ ?_, fun hpc Y hXY hYrc ↦ ?_⟩
  · by_contra hnp
    obtain ⟨A, hA_int, hA_ctype, hA_ne⟩ :=
      ContinuousMap.exists_isCType_not_eq_boundedAddIdeal_of_not_isPseudocompact hnp
    obtain ⟨P, hP⟩ := hall (ContinuousMap.upsilonA A)
      (ContinuousMap.range_stoneCechUnit_subset_upsilonA A) (isRealcompactSpace_upsilonA A)
    let B := ContinuousMap.boundedAddIdeal (ContinuousMap.supportIdeal P)
    have hAB_equiv : intermediateRingEquiv A B := by
      rw [intermediateRingEquiv_iff, ← hP, upsilonIdeal_eq_upsilonA_boundedAddIdeal]
    have hB_ctype : ContinuousMap.IsCType B :=
      dominguezGomezMulero_isCType (ContinuousMap.supportIdeal P)
    have hAB_le : B ≤ A :=
      ((deAcharyya_tfae A).out 1 2 rfl rfl).mp hA_ctype B inferInstance hAB_equiv
    have hBA_le : A ≤ B :=
      ((deAcharyya_tfae B).out 1 2 rfl rfl).mp hB_ctype A hA_int hAB_equiv.symm
    exact hA_ne (ContinuousMap.supportIdeal P) (le_antisymm hBA_le hAB_le)
  · have hYpc : TopologicalSpace.IsPseudocompact Y :=
      isPseudocompact_of_range_stoneCechUnit_subset hpc hXY
    have hYcomp : CompactSpace Y :=
      TopologicalSpace.IsRealcompactSpace.compactSpace_of_isPseudocompact hYrc
    have hYclosed : IsClosed Y := (isCompact_iff_compactSpace.mpr hYcomp).isClosed
    have hY_univ : Y = Set.univ := by
      have hcl : closure Y = Set.univ :=
        Set.eq_univ_of_subset (closure_mono hXY) denseRange_stoneCechUnit.closure_range
      rwa [hYclosed.closure_eq] at hcl
    refine ⟨TopologicalSpace.ClosedSetIdeal.compact X, ?_⟩
    rw [hY_univ]
    ext p
    simp only [mem_upsilonIdeal_iff, Set.mem_univ, iff_true]
    intro f _
    have hbdd : f ∈ ContinuousMap.boundedSubring X := by
      rw [ContinuousMap.boundedSubring_eq_top_iff_isPseudocompact.mpr hpc]
      trivial
    exact (instIsIntermediateRingRingFromPoints {p}).boundedSubring_le hbdd p rfl

/-- **Remark 2.4**: a Tychonoff space $X$ is pseudocompact if and only if each $C$-type
intermediate ring lying between $C^*(X)$ and $C(X, \mathbb{R})$ is of the form $C^*(X) + I$ for
some ideal $I$ of $C(X, \mathbb{R})$. -/
theorem forall_isCType_eq_boundedAddIdeal_iff_isPseudocompact :
    (∀ A : Subring C(X, ℝ), ContinuousMap.IsIntermediateRing A → ContinuousMap.IsCType A →
      ∃ I : Ideal C(X, ℝ), A = ContinuousMap.boundedAddIdeal I) ↔
      TopologicalSpace.IsPseudocompact X :=
  (ContinuousMap.isPseudocompact_iff_forall_isCType_eq_boundedAddIdeal (X := X)).symm

end MainPseudocompactCharacterization

section Witnesses

/-- Intended-domain positive witness: on the compact (hence pseudocompact) unit interval
`unitInterval`, every realcompact subspace between `unitInterval` and `StoneCech unitInterval`
is realized as $\upsilon_{C_{\mathcal{P}}}([0, 1])$. -/
theorem exists_upsilonSupport_unitInterval (Y : Set (StoneCech unitInterval))
    (hXY : Set.range (stoneCechUnit (α := unitInterval)) ⊆ Y)
    (hYrc : TopologicalSpace.IsRealcompactSpace Y) :
    ∃ P : TopologicalSpace.ClosedSetIdeal unitInterval,
      upsilonIdeal (ContinuousMap.supportIdeal P) = Y :=
  forall_isRealcompactSpace_eq_upsilonSupport_iff_isPseudocompact.mpr
    TopologicalSpace.IsPseudocompact.of_compactSpace Y hXY hYrc

/-- Intended-domain negative witness: on the non-pseudocompact real line $\mathbb{R}$, there exists
a realcompact space lying between $\mathbb{R}$ and $\beta \mathbb{R}$ that cannot be realized as
$\upsilon_{C_{\mathcal{P}}}(\mathbb{R})$ for any ideal of closed sets $\mathcal{P}$. -/
theorem exists_isRealcompactSpace_not_upsilonSupport_real :
    ∃ Y : Set (StoneCech ℝ), Set.range (stoneCechUnit (α := ℝ)) ⊆ Y ∧
      TopologicalSpace.IsRealcompactSpace Y ∧
      ∀ P : TopologicalSpace.ClosedSetIdeal ℝ, upsilonIdeal (ContinuousMap.supportIdeal P) ≠ Y := by
  have h := mt forall_isRealcompactSpace_eq_upsilonSupport_iff_isPseudocompact.mp
    Real.not_isPseudocompact
  push Not at h
  exact h

end Witnesses

end Papers.arxiv_1712_09820
