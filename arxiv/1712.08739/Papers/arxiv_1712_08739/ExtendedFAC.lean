module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Goubault-Larrecq, Maurice Pouzet, "A
   few characterizations of topological spaces with no infinite discrete subspace",
   arXiv:1712.08739v6, https://arxiv.org/abs/1712.08739. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Sober
public import «Papers».arxiv_1712_08739.MainTheorem
public import «Papers».arxiv_1712_08739.TopologicalMinMax

import Mathlib.Tactic.TFAE

/-!
# Extended FAC Characterizations: A.H. Stone's `(iv)`–`(vii)` and Theorem 14 (Sec. 3.1, 3.5)

This module formalizes the extended characterizations of FAC spaces (topological spaces with no
infinite discrete subspace) in Goubault-Larrecq and Pouzet (`arXiv:1712.08739v6`), Sections 3.1
and 3.5:

1. **KC-spaces and `[GL19, Prop. 2.7]`**:
   - `IsKCSpace`, `isKCSpace_def`, `IsKCSpace.t1Space`, `isKCSpace_of_t2Space`.
   - `NoInfiniteDiscrete.subspace`: every subspace of a FAC space is FAC.
   - `fac_tfae_soberT1_kc_t2_finiteDiscrete`: for a FAC space, being sober and `T₁`, being a
     KC-space, being Hausdorff, and being finite discrete are all equivalent.
2. **A.H. Stone's conditions `(iv)`–`(vii)` (Section 3.1)**:
   - `EverySubspaceOpenCoverHasFiniteDenseSubfamily` `(iv)`,
     `EverySubspaceContinuousRealBounded` `(v)`,
     `EveryClosedSemiIrreducible` `(vi)`,
     `EveryClosedFiniteRegularOpens` `(vii)`.
3. **Theorem 14 (`\label{thm:haus:discr}`, Section 3.5)**:
   - Conditions `(viii)`–`(xi)`: `NoInfiniteSoberT1Subspace`, `NoInfiniteKCSubspace`,
     `NoInfiniteHausdorffSubspace`, `EverySubspaceNoInfiniteRelativelyHausdorff`.
   - `theorem_haus_discr_tfae` and individual biconditionals, `fac_all_characterizations_tfae`
     (11-way TFAE combining `(i)`–`(xi)`), and
     `noInfiniteDiscrete_implies_subspace_topological_minmax` (subspace min-max clause).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_1712_08739

public section

open Set Topology TopologicalSpace

section ExtendedFACCharacterizations

/-- A topological space is a *KC-space* if every compact subset is closed (Section 3.5). -/
def IsKCSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ K : Set X, IsCompact K → IsClosed K

/-- Unfolding lemma for `IsKCSpace`. -/
theorem isKCSpace_def (X : Type*) [TopologicalSpace X] :
    IsKCSpace X ↔ ∀ K : Set X, IsCompact K → IsClosed K :=
  Iff.rfl

/-- Every KC-space is `T1Space` (since singletons are compact). -/
theorem IsKCSpace.t1Space {X : Type*} [TopologicalSpace X] (hKC : IsKCSpace X) : T1Space X :=
  ⟨fun x ↦ hKC {x} isCompact_singleton⟩

/-- Every Hausdorff space (`T2Space`) is a KC-space. -/
theorem isKCSpace_of_t2Space (X : Type*) [TopologicalSpace X] [T2Space X] : IsKCSpace X :=
  fun _ hK ↦ hK.isClosed

/-- Every subspace of a FAC space is a FAC space (proof of Theorem 14, `\label{thm:haus:discr}`). -/
theorem NoInfiniteDiscrete.subspace {E : Type*} [TopologicalSpace E]
    (hFAC : NoInfiniteDiscrete E) (X : Set E) : NoInfiniteDiscrete X := by
  rw [noInfiniteDiscrete_def]
  intro A hA
  have hA' : IsDiscrete (Subtype.val '' A) := by
    rw [← isIndependent_topology_closureOperator_iff, ← inducedClosure_topology_closureOperator,
      isIndependent_inducedClosure_iff, isIndependent_topology_closureOperator_iff] at hA
    exact hA
  exact ((noInfiniteDiscrete_def E).mp hFAC _ hA').of_finite_image Subtype.val_injective.injOn

/-- Proposition 2.7 of Goubault-Larrecq (2019), cited in the proof of Theorem 14: for any FAC
space `E`, being sober and `T₁`, being a KC-space, being Hausdorff, and being finite discrete are
all equivalent. -/
theorem fac_tfae_soberT1_kc_t2_finiteDiscrete {E : Type*} [TopologicalSpace E]
    (hFAC : NoInfiniteDiscrete E) :
    [QuasiSober E ∧ T1Space E,
     IsKCSpace E,
     T2Space E,
     Finite E ∧ DiscreteTopology E].TFAE := by
  tfae_have 1 → 4 := by
    rintro ⟨hSober, hT1⟩
    have hII : EveryClosedFiniteUnionIrreducible E :=
      (noInfiniteDiscrete_iff_everyClosedFiniteUnionIrreducible E).mp hFAC
    obtain ⟨s, hs_ir, huniv⟩ :=
      ((everyClosedFiniteUnionIrreducible_def E).mp hII) Set.univ isClosed_univ
    have hfin_C : ∀ C ∈ s, C.Finite := by
      intro C hCs
      obtain ⟨x, hx⟩ := hSober.sober (hs_ir C hCs).2 (hs_ir C hCs).1
      have hC_eq : C = {x} := hx.def.symm.trans isClosed_singleton.closure_eq
      exact hC_eq ▸ finite_singleton x
    have huniv_fin : (Set.univ : Set E).Finite := by
      rw [huniv]
      exact s.finite_toSet.biUnion hfin_C
    have hFin : Finite E := finite_univ_iff.mp huniv_fin
    refine ⟨hFin, ?_⟩
    refine discreteTopology_iff_forall_isClosed.mpr fun S ↦ ?_
    have hS_eq : S = ⋃ x ∈ S, ({x} : Set E) := by
      ext y
      simp
    rw [hS_eq]
    exact (Set.toFinite S).isClosed_biUnion fun x _ ↦ isClosed_singleton
  tfae_have 2 → 4 := by
    intro hKC
    have hIII : EveryClosedContainsDenseNoetherian E :=
      (noInfiniteDiscrete_iff_everyClosedContainsDenseNoetherian E).mp hFAC
    obtain ⟨D, _, hclD, hNoethD⟩ :=
      ((everyClosedContainsDenseNoetherian_def E).mp hIII) Set.univ isClosed_univ
    have hD_comp : IsCompact D :=
      isCompact_iff_compactSpace.mpr (@NoetherianSpace.compactSpace D _ hNoethD)
    have hD_closed : IsClosed D := hKC D hD_comp
    have hD_univ : D = Set.univ := by
      rw [← hD_closed.closure_eq, hclD]
    have hNoethE : NoetherianSpace E := by
      rw [← noetherian_univ_iff, ← hD_univ]
      exact hNoethD
    have hDisc : DiscreteTopology E :=
      discreteTopology_iff_forall_isClosed.mpr fun S ↦ hKC S (NoetherianSpace.isCompact S)
    have huniv_disc : IsDiscrete (Set.univ : Set E) :=
      isDiscrete_iff_discreteTopology.mpr inferInstance
    exact ⟨finite_univ_iff.mp ((noInfiniteDiscrete_def E).mp hFAC Set.univ huniv_disc), hDisc⟩
  tfae_have 3 → 1 := fun _ ↦ ⟨inferInstance, inferInstance⟩
  tfae_have 3 → 2 := fun _ ↦ isKCSpace_of_t2Space E
  tfae_have 4 → 3 := by
    rintro ⟨_, _⟩
    infer_instance
  tfae_finish

/-- Condition `(iv)` of A.H. Stone (Section 3.1): every open cover of every subspace `X` of `E`
has a finite subfamily whose union is dense in `X`. -/
def EverySubspaceOpenCoverHasFiniteDenseSubfamily (E : Type*) [TopologicalSpace E] : Prop :=
  ∀ (X : Set E) (𝒰 : Set (Set X)),
    (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
      ∃ ℱ : Finset (Set X), (ℱ : Set (Set X)) ⊆ 𝒰 ∧ Dense (⋃₀ (ℱ : Set (Set X)))

/-- Condition `(v)` of A.H. Stone (Section 3.1): every continuous real-valued function on every
subspace of `E` is bounded. -/
def EverySubspaceContinuousRealBounded (E : Type*) [TopologicalSpace E] : Prop :=
  ∀ (X : Set E) (f : X → ℝ), Continuous f → ∃ M : ℝ, ∀ x : X, |f x| ≤ M

/-- Condition `(vi)` of A.H. Stone (Section 3.1): every closed subspace of `E` is semi-irreducible
(every collection of pairwise disjoint nonempty open sets is finite). -/
def EveryClosedSemiIrreducible (E : Type*) [TopologicalSpace E] : Prop :=
  ∀ C : Set E, IsClosed C →
    ∀ 𝒰 : Set (Set C), (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → 𝒰.PairwiseDisjoint id → 𝒰.Finite

/-- Condition `(vii)` of A.H. Stone (Section 3.1): every closed subspace of `E` has only finitely
many regular open sets (`interior (closure U) = U`). -/
def EveryClosedFiniteRegularOpens (E : Type*) [TopologicalSpace E] : Prop :=
  ∀ C : Set E, IsClosed C → { U : Set C | interior (closure U) = U }.Finite

/-- Condition `(viii)` of Theorem 14 (`\label{thm:haus:discr}`): no infinite subspace of `E` is
both sober and `T₁`. -/
def NoInfiniteSoberT1Subspace (E : Type*) [TopologicalSpace E] : Prop :=
  ∀ X : Set E, QuasiSober X → T1Space X → X.Finite

/-- Condition `(ix)` of Theorem 14 (`\label{thm:haus:discr}`): no infinite subspace of `E` is a
KC-space. -/
def NoInfiniteKCSubspace (E : Type*) [TopologicalSpace E] : Prop :=
  ∀ X : Set E, IsKCSpace X → X.Finite

/-- Condition `(x)` of Theorem 14 (`\label{thm:haus:discr}`): no infinite subspace of `E` is
Hausdorff (`T2Space`). -/
def NoInfiniteHausdorffSubspace (E : Type*) [TopologicalSpace E] : Prop :=
  ∀ X : Set E, T2Space X → X.Finite

/-- Condition `(xi)` of Theorem 14 (`\label{thm:haus:discr}`): for no subspace `X` of `E` is
there any infinite subset of `X` that is relatively Hausdorff in `X`. -/
def EverySubspaceNoInfiniteRelativelyHausdorff (E : Type*) [TopologicalSpace E] : Prop :=
  ∀ X : Set E, NoInfiniteRelativelyHausdorff X

private theorem regularOpen_interior_closure_of_isOpen {Y : Type*} [TopologicalSpace Y]
    {U : Set Y} (hU : IsOpen U) :
    interior (closure (interior (closure U))) = interior (closure U) := by
  have hcl : closure (interior (closure U)) = closure U := by
    apply Subset.antisymm
    · exact isClosed_closure.closure_subset_iff.mpr interior_subset
    · exact closure_mono (hU.subset_interior_iff.mpr subset_closure)
  rw [hcl]

private theorem noInfiniteDiscrete_implies_stone_iv {E : Type*} [TopologicalSpace E]
    (hFAC : NoInfiniteDiscrete E) : EverySubspaceOpenCoverHasFiniteDenseSubfamily E := by
  classical
  intro X 𝒰 h𝒰o h𝒰cov
  have hX_FAC : NoInfiniteDiscrete X := hFAC.subspace X
  have hX_III : EveryClosedContainsDenseNoetherian X :=
    (noInfiniteDiscrete_iff_everyClosedContainsDenseNoetherian X).mp hX_FAC
  obtain ⟨D, _, hclD, hNoethD⟩ :=
    ((everyClosedContainsDenseNoetherian_def X).mp hX_III) Set.univ isClosed_univ
  have hD_comp : IsCompact D :=
    isCompact_iff_compactSpace.mpr (@NoetherianSpace.compactSpace D _ hNoethD)
  have hD_sub : D ⊆ ⋃ U ∈ 𝒰, U := by
    intro x _
    have hx : x ∈ ⋃₀ 𝒰 := h𝒰cov ▸ trivial
    simpa [sUnion_eq_biUnion] using hx
  obtain ⟨ℱ, hℱsub, hℱfin, hD_cov⟩ := hD_comp.elim_finite_subcover_image h𝒰o hD_sub
  refine ⟨hℱfin.toFinset, fun U hU ↦ hℱsub (hℱfin.mem_toFinset.mp hU), ?_⟩
  rw [dense_iff_closure_eq]
  apply Subset.antisymm (subset_univ _)
  rw [← hclD]
  refine closure_mono (hD_cov.trans ?_)
  intro x hx
  rw [mem_iUnion₂] at hx
  obtain ⟨U, hU, hxU⟩ := hx
  exact mem_sUnion.mpr ⟨U, Finset.mem_coe.mpr (hℱfin.mem_toFinset.mpr hU), hxU⟩

private theorem stone_iv_implies_stone_v {E : Type*} [TopologicalSpace E]
    (hiv : EverySubspaceOpenCoverHasFiniteDenseSubfamily E) :
    EverySubspaceContinuousRealBounded E := by
  classical
  intro X f hf
  let U : ℕ → Set X := fun n ↦ f ⁻¹' Set.Ioo (-(n : ℝ)) (n : ℝ)
  let 𝒰 : Set (Set X) := Set.range U
  have h𝒰o : ∀ V ∈ 𝒰, IsOpen V := by
    rintro _ ⟨n, rfl⟩
    exact isOpen_Ioo.preimage hf
  have h𝒰cov : ⋃₀ 𝒰 = Set.univ := by
    apply Subset.antisymm (subset_univ _)
    intro x _
    obtain ⟨n, hn⟩ := exists_nat_gt |f x|
    have hlt : -(n : ℝ) < f x ∧ f x < (n : ℝ) := abs_lt.mp hn
    exact mem_sUnion.mpr ⟨U n, ⟨n, rfl⟩, hlt⟩
  obtain ⟨ℱ, hℱsub, hℱdense⟩ := hiv X 𝒰 h𝒰o h𝒰cov
  let idx : { V : Set X // V ∈ ℱ } → ℕ := fun V ↦ (hℱsub V.2).choose
  let N : ℕ := ℱ.attach.sup idx
  have hsub_Icc : ⋃₀ (ℱ : Set (Set X)) ⊆ f ⁻¹' Set.Icc (-(N : ℝ)) (N : ℝ) := by
    rintro x ⟨V, hVℱ, hxV⟩
    have hVmem : V ∈ ℱ := Finset.mem_coe.mp hVℱ
    have hVeq : U (idx ⟨V, hVmem⟩) = V := (hℱsub hVmem).choose_spec
    have hxU : x ∈ U (idx ⟨V, hVmem⟩) := hVeq.symm ▸ hxV
    have hleN : (idx ⟨V, hVmem⟩ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Finset.le_sup (f := idx) (Finset.mem_attach ℱ ⟨V, hVmem⟩)
    exact ⟨(neg_le_neg hleN).trans hxU.1.le, hxU.2.le.trans hleN⟩
  have hcl_sub : Set.univ ⊆ f ⁻¹' Set.Icc (-(N : ℝ)) (N : ℝ) := by
    rw [← hℱdense.closure_eq]
    exact (isClosed_Icc.preimage hf).closure_subset_iff.mpr hsub_Icc
  refine ⟨(N : ℝ), fun x ↦ abs_le.mpr (hcl_sub (mem_univ x))⟩

private theorem stone_v_implies_noInfiniteDiscrete {E : Type*} [TopologicalSpace E]
    (hv : EverySubspaceContinuousRealBounded E) : NoInfiniteDiscrete E := by
  classical
  rw [noInfiniteDiscrete_def]
  intro X hX
  by_contra hXinf
  have hDisc : DiscreteTopology X := isDiscrete_iff_discreteTopology.mp hX
  let e : ℕ ↪ X := Set.Infinite.natEmbedding X hXinf
  let f : X → ℝ := fun x ↦ if h : ∃ n : ℕ, e n = x then (h.choose : ℝ) else 0
  obtain ⟨M, hM⟩ := hv X f continuous_of_discreteTopology
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hfn : f (e n) = (n : ℝ) := by
    have hex : ∃ m : ℕ, e m = e n := ⟨n, rfl⟩
    have heq : hex.choose = n := e.injective hex.choose_spec
    simp only [f, hex, ↓reduceDIte, heq]
  have hle : (n : ℝ) ≤ M := by
    have h1 := hM (e n)
    rw [hfn, abs_of_nonneg (Nat.cast_nonneg n)] at h1
    exact h1
  exact not_lt_of_ge hle hn

private theorem everyClosedFiniteUnionIrreducible_implies_stone_vii {E : Type*}
    [TopologicalSpace E] (hII : EveryClosedFiniteUnionIrreducible E) :
    EveryClosedFiniteRegularOpens E := by
  classical
  intro C hC
  obtain ⟨s, hs_ir, hs_eq⟩ := ((everyClosedFiniteUnionIrreducible_def E).mp hII) C hC
  let sC : Finset (Set C) := s.image fun I ↦ (Subtype.val : C → E) ⁻¹' I
  have hsC_ir : ∀ F ∈ sC, IsClosed F ∧ IsIrreducible F := by
    intro F hF
    obtain ⟨I, hIs, rfl⟩ := Finset.mem_image.mp hF
    have hI_sub : I ⊆ C := hs_eq ▸ subset_iUnion₂ (s := fun J _ ↦ J) I hIs
    refine ⟨(hs_ir I hIs).1.preimage continuous_subtype_val, ?_, ?_⟩
    · obtain ⟨x, hxI⟩ := (hs_ir I hIs).2.nonempty
      exact ⟨⟨x, hI_sub hxI⟩, hxI⟩
    · rw [isPreirreducible_iff_isClosed_union_isClosed]
      intro Z₁ Z₂ hZ₁ hZ₂ hsubZ
      have hD₁ : IsClosed ((Subtype.val : C → E) '' Z₁) :=
        (IsClosedEmbedding.subtypeVal hC).isClosed_iff_image_isClosed.mp hZ₁
      have hD₂ : IsClosed ((Subtype.val : C → E) '' Z₂) :=
        (IsClosedEmbedding.subtypeVal hC).isClosed_iff_image_isClosed.mp hZ₂
      have hI_subD : I ⊆ ((Subtype.val : C → E) '' Z₁) ∪ ((Subtype.val : C → E) '' Z₂) := by
        intro x hxI
        have hxpre : (⟨x, hI_sub hxI⟩ : C) ∈ (Subtype.val : C → E) ⁻¹' I := hxI
        rcases hsubZ hxpre with hx₁ | hx₂
        · exact Or.inl ⟨⟨x, hI_sub hxI⟩, hx₁, rfl⟩
        · exact Or.inr ⟨⟨x, hI_sub hxI⟩, hx₂, rfl⟩
      rcases (isPreirreducible_iff_isClosed_union_isClosed.mp (hs_ir I hIs).2.isPreirreducible)
        _ _ hD₁ hD₂ hI_subD with h1 | h2
      · left
        rintro ⟨x, hxC⟩ hxI
        obtain ⟨y, hy₁, hyx⟩ := h1 hxI
        exact (Subtype.ext hyx : y = ⟨x, hxC⟩) ▸ hy₁
      · right
        rintro ⟨x, hxC⟩ hxI
        obtain ⟨y, hy₂, hyx⟩ := h2 hxI
        exact (Subtype.ext hyx : y = ⟨x, hxC⟩) ▸ hy₂
  have hsC_cov : (Set.univ : Set C) = ⋃ F ∈ sC, F := by
    apply Subset.antisymm _ (subset_univ _)
    rintro ⟨x, hxC⟩ _
    rw [hs_eq, mem_iUnion₂] at hxC
    obtain ⟨I, hIs, hxI⟩ := hxC
    exact mem_iUnion₂.mpr ⟨(Subtype.val : C → E) ⁻¹' I, Finset.mem_image_of_mem _ hIs, hxI⟩
  have hcl_eq : ∀ U : Set C, IsOpen U →
      closure U = ⋃ F ∈ sC.filter (fun F ↦ (F ∩ U).Nonempty), F := by
    intro U hUo
    apply Subset.antisymm
    · refine ((sC.filter fun F ↦ (F ∩ U).Nonempty).finite_toSet.isClosed_biUnion
        fun F hF ↦ (hsC_ir F (Finset.mem_filter.mp hF).1).1).closure_subset_iff.mpr ?_
      intro x hxU
      have hx : x ∈ ⋃ F ∈ sC, F := hsC_cov ▸ trivial
      rw [mem_iUnion₂] at hx
      obtain ⟨F, hFsC, hxF⟩ := hx
      exact mem_iUnion₂.mpr ⟨F, Finset.mem_filter.mpr ⟨hFsC, ⟨x, hxF, hxU⟩⟩, hxF⟩
    · intro x hx
      rw [mem_iUnion₂] at hx
      obtain ⟨F, hF, hxF⟩ := hx
      obtain ⟨hFsC, hne⟩ := Finset.mem_filter.mp hF
      have hFsub := subset_closure_inter_of_isPreirreducible_of_isOpen
        (hsC_ir F hFsC).2.isPreirreducible hUo hne
      exact closure_mono inter_subset_right (hFsub hxF)
  let tag : Set C → Finset (Set C) := fun U ↦ sC.filter fun F ↦ (F ∩ U).Nonempty
  have htag_inj : Set.InjOn tag { U : Set C | interior (closure U) = U } := by
    intro U₁ hU₁ U₂ hU₂ heq
    have hU₁o : IsOpen U₁ := hU₁ ▸ isOpen_interior
    have hU₂o : IsOpen U₂ := hU₂ ▸ isOpen_interior
    have hcl : closure U₁ = closure U₂ := by
      rw [hcl_eq U₁ hU₁o, hcl_eq U₂ hU₂o]
      change ⋃ F ∈ tag U₁, F = ⋃ F ∈ tag U₂, F
      rw [heq]
    rw [← hU₁, ← hU₂, hcl]
  have hsub_pow : tag '' { U : Set C | interior (closure U) = U } ⊆ (sC.powerset : Set _) := by
    rintro _ ⟨U, -, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  exact (sC.powerset.finite_toSet.subset hsub_pow).of_finite_image htag_inj

private theorem stone_vii_implies_stone_vi {E : Type*} [TopologicalSpace E]
    (hvii : EveryClosedFiniteRegularOpens E) : EveryClosedSemiIrreducible E := by
  intro C hC 𝒰 h𝒰 hdisj
  by_contra h𝒰inf
  let u : ℕ ↪ 𝒰 := Set.Infinite.natEmbedding 𝒰 h𝒰inf
  let V : Set ℕ → Set C := fun S ↦ interior (closure (⋃ n ∈ S, (u n : Set C)))
  have hV_reg : ∀ S : Set ℕ, interior (closure (V S)) = V S := fun S ↦
    regularOpen_interior_closure_of_isOpen (isOpen_biUnion fun n _ ↦ (h𝒰 (u n).1 (u n).2).1)
  have hV_inj : Function.Injective V := by
    intro S₁ S₂ heq
    ext n
    have hmem_iff : ∀ S : Set ℕ, (u n : Set C) ⊆ V S ↔ n ∈ S := by
      intro S
      constructor
      · intro hsub
        by_contra hnS
        obtain ⟨x, hxu⟩ := (h𝒰 (u n).1 (u n).2).2
        have hxcl : x ∈ closure (⋃ m ∈ S, (u m : Set C)) := interior_subset (hsub hxu)
        obtain ⟨y, hyu, hyU⟩ := mem_closure_iff.mp hxcl (u n : Set C) (h𝒰 (u n).1 (u n).2).1 hxu
        rw [mem_iUnion₂] at hyU
        obtain ⟨m, hmS, hym⟩ := hyU
        have hnm : n ≠ m := fun h ↦ hnS (h ▸ hmS)
        have hune : (u n : Set C) ≠ (u m : Set C) := fun h ↦
          hnm (u.injective (Subtype.ext h))
        exact disjoint_left.mp (hdisj (u n).2 (u m).2 hune) hyu hym
      · intro hnS
        have hsub : (u n : Set C) ⊆ ⋃ m ∈ S, (u m : Set C) :=
          subset_iUnion₂ (s := fun m _ ↦ (u m : Set C)) n hnS
        exact ((h𝒰 (u n).1 (u n).2).1).subset_interior_iff.mpr (hsub.trans subset_closure)
    rw [← hmem_iff S₁, ← hmem_iff S₂, heq]
  have hfin_setNat : (Set.univ : Set (Set ℕ)).Finite := by
    have hsub : V '' (Set.univ : Set (Set ℕ)) ⊆ { U : Set C | interior (closure U) = U } := by
      rintro _ ⟨S, -, rfl⟩
      exact hV_reg S
    exact ((hvii C hC).subset hsub).of_finite_image hV_inj.injOn
  exact Set.infinite_univ hfin_setNat

private theorem stone_vi_implies_everyClosedFiniteUnionIrreducible {E : Type*} [TopologicalSpace E]
    (hvi : EveryClosedSemiIrreducible E) : EveryClosedFiniteUnionIrreducible E := by
  classical
  rw [everyClosedFiniteUnionIrreducible_def]
  intro C hC
  obtain ⟨𝒞, h𝒞_ir, h𝒞_cov⟩ :=
    exists_finite_irreducible_closed_cover_of_semiIrreducible (hvi C hC)
  refine ⟨𝒞.image fun F : Set C ↦ (Subtype.val : C → E) '' F, ?_, ?_⟩
  · intro I hI
    obtain ⟨F, hF𝒞, rfl⟩ := Finset.mem_image.mp hI
    exact ⟨(IsClosedEmbedding.subtypeVal hC).isClosed_iff_image_isClosed.mp (h𝒞_ir F hF𝒞).1,
      (h𝒞_ir F hF𝒞).2.image Subtype.val continuous_subtype_val.continuousOn⟩
  · apply Subset.antisymm
    · intro x hxC
      have hx : (⟨x, hxC⟩ : C) ∈ ⋃ F ∈ 𝒞, F := h𝒞_cov ▸ trivial
      rw [mem_iUnion₂] at hx
      obtain ⟨F, hF𝒞, hxF⟩ := hx
      exact mem_iUnion₂.mpr ⟨(Subtype.val : C → E) '' F,
        Finset.mem_image_of_mem _ hF𝒞, ⟨⟨x, hxC⟩, hxF, rfl⟩⟩
    · intro x hx
      rw [mem_iUnion₂] at hx
      obtain ⟨_, hI, hxI⟩ := hx
      obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hI
      obtain ⟨y, _, rfl⟩ := hxI
      exact y.2

/-- **Theorem 14 (`\label{thm:haus:discr}`)**: a topological space `E` is a FAC space
(`NoInfiniteDiscrete E`) if and only if it satisfies any of the equivalent conditions
`(viii)` (`NoInfiniteSoberT1Subspace E`), `(ix)` (`NoInfiniteKCSubspace E`),
`(x)` (`NoInfiniteHausdorffSubspace E`), or `(xi)` (`EverySubspaceNoInfiniteRelativelyHausdorff E`).
-/
theorem theorem_haus_discr_tfae (E : Type*) [TopologicalSpace E] :
    [NoInfiniteDiscrete E,
     NoInfiniteSoberT1Subspace E,
     NoInfiniteKCSubspace E,
     NoInfiniteHausdorffSubspace E,
     EverySubspaceNoInfiniteRelativelyHausdorff E].TFAE := by
  classical
  tfae_have 1 → 2 := by
    intro hFAC X hSober hT1
    have hiff : (QuasiSober X ∧ T1Space X) ↔ (Finite X ∧ DiscreteTopology X) :=
      (fac_tfae_soberT1_kc_t2_finiteDiscrete (hFAC.subspace X)).out 1 4
    exact Set.finite_coe_iff.mp (hiff.mp ⟨hSober, hT1⟩).1
  tfae_have 1 → 3 := by
    intro hFAC X hKC
    have hiff : IsKCSpace X ↔ (Finite X ∧ DiscreteTopology X) :=
      (fac_tfae_soberT1_kc_t2_finiteDiscrete (hFAC.subspace X)).out 2 4
    exact Set.finite_coe_iff.mp (hiff.mp hKC).1
  tfae_have 2 → 4 := fun h X _ ↦ h X inferInstance inferInstance
  tfae_have 3 → 4 := fun h X _ ↦ h X (isKCSpace_of_t2Space X)
  tfae_have 4 → 5 := by
    intro hX X
    rw [noInfiniteRelativelyHausdorff_def]
    intro L hL
    have hT2L : T2Space L := hL.t2Space
    let L' : Set E := (Subtype.val : X → E) '' L
    let e : L ≃ₜ L' :=
      { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, by
            rcases y with ⟨_, ⟨z, _, rfl⟩⟩
            exact z.2⟩, by
          rcases y with ⟨_, ⟨z, hz, rfl⟩⟩
          exact hz⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by continuity
        continuous_invFun := by continuity }
    have hT2L' : T2Space L' := e.symm.isEmbedding.t2Space
    exact (hX L' hT2L').of_finite_image Subtype.val_injective.injOn
  tfae_have 5 → 1 := by
    intro hxi
    refine (noInfiniteDiscrete_iff_everyClosedFiniteUnionIrreducible E).mpr ?_
    rw [everyClosedFiniteUnionIrreducible_def]
    intro C hC
    obtain ⟨_, _, _, _, _, ⟨_, 𝒞, _, h𝒞_ir, h𝒞_cov⟩, _⟩ := topological_minmax (hxi C)
    refine ⟨𝒞.image fun F : Set C ↦ (Subtype.val : C → E) '' F, ?_, ?_⟩
    · intro I hI
      obtain ⟨F, hF𝒞, rfl⟩ := Finset.mem_image.mp hI
      exact ⟨(IsClosedEmbedding.subtypeVal hC).isClosed_iff_image_isClosed.mp (h𝒞_ir F hF𝒞).1,
        (h𝒞_ir F hF𝒞).2.image Subtype.val continuous_subtype_val.continuousOn⟩
    · apply Subset.antisymm
      · intro x hxC
        have hx : (⟨x, hxC⟩ : C) ∈ ⋃ F ∈ 𝒞, F := h𝒞_min_cov_aux h𝒞_cov hxC
        rw [mem_iUnion₂] at hx
        obtain ⟨F, hF𝒞, hxF⟩ := hx
        exact mem_iUnion₂.mpr ⟨(Subtype.val : C → E) '' F,
          Finset.mem_image_of_mem _ hF𝒞, ⟨⟨x, hxC⟩, hxF, rfl⟩⟩
      · intro x hx
        rw [mem_iUnion₂] at hx
        obtain ⟨_, hI, hxI⟩ := hx
        obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hI
        obtain ⟨y, _, rfl⟩ := hxI
        exact y.2
  tfae_finish
where
  h𝒞_min_cov_aux {C : Set E} {𝒞 : Finset (Set C)}
      (h𝒞_cov : (Set.univ : Set C) = ⋃ F ∈ 𝒞, F) {x : E} (hxC : x ∈ C) :
      (⟨x, hxC⟩ : C) ∈ ⋃ F ∈ 𝒞, F :=
    h𝒞_cov ▸ trivial

/-- Equivalence `(i) ↔ (viii)` of Theorem 14 (`\label{thm:haus:discr}`). -/
theorem noInfiniteDiscrete_iff_noInfiniteSoberT1Subspace (E : Type*) [TopologicalSpace E] :
    NoInfiniteDiscrete E ↔ NoInfiniteSoberT1Subspace E :=
  (theorem_haus_discr_tfae E).out 1 2

/-- Equivalence `(i) ↔ (ix)` of Theorem 14 (`\label{thm:haus:discr}`). -/
theorem noInfiniteDiscrete_iff_noInfiniteKCSubspace (E : Type*) [TopologicalSpace E] :
    NoInfiniteDiscrete E ↔ NoInfiniteKCSubspace E :=
  (theorem_haus_discr_tfae E).out 1 3

/-- Equivalence `(i) ↔ (x)` of Theorem 14 (`\label{thm:haus:discr}`). -/
theorem noInfiniteDiscrete_iff_noInfiniteHausdorffSubspace (E : Type*) [TopologicalSpace E] :
    NoInfiniteDiscrete E ↔ NoInfiniteHausdorffSubspace E :=
  (theorem_haus_discr_tfae E).out 1 4

/-- Equivalence `(i) ↔ (xi)` of Theorem 14 (`\label{thm:haus:discr}`). -/
theorem noInfiniteDiscrete_iff_everySubspaceNoInfiniteRelativelyHausdorff
    (E : Type*) [TopologicalSpace E] :
    NoInfiniteDiscrete E ↔ EverySubspaceNoInfiniteRelativelyHausdorff E :=
  (theorem_haus_discr_tfae E).out 1 5

/-- Full 11-way characterization of FAC spaces combining Theorem 1 (`(i)`–`(iii)`), A.H. Stone's
conditions (`(iv)`–`(vii)`, Section 3.1), and Theorem 14 (`(viii)`–`(xi)`,
`\label{thm:haus:discr}`). -/
theorem fac_all_characterizations_tfae (E : Type*) [TopologicalSpace E] :
    [NoInfiniteDiscrete E,
     EveryClosedFiniteUnionIrreducible E,
     EveryClosedContainsDenseNoetherian E,
     EverySubspaceOpenCoverHasFiniteDenseSubfamily E,
     EverySubspaceContinuousRealBounded E,
     EveryClosedSemiIrreducible E,
     EveryClosedFiniteRegularOpens E,
     NoInfiniteSoberT1Subspace E,
     NoInfiniteKCSubspace E,
     NoInfiniteHausdorffSubspace E,
     EverySubspaceNoInfiniteRelativelyHausdorff E].TFAE := by
  have h12 : NoInfiniteDiscrete E ↔ EveryClosedFiniteUnionIrreducible E :=
    noInfiniteDiscrete_iff_everyClosedFiniteUnionIrreducible E
  have h13 : NoInfiniteDiscrete E ↔ EveryClosedContainsDenseNoetherian E :=
    noInfiniteDiscrete_iff_everyClosedContainsDenseNoetherian E
  have h14 : NoInfiniteDiscrete E ↔ EverySubspaceOpenCoverHasFiniteDenseSubfamily E :=
    ⟨noInfiniteDiscrete_implies_stone_iv,
      fun hiv ↦ stone_v_implies_noInfiniteDiscrete (stone_iv_implies_stone_v hiv)⟩
  have h15 : NoInfiniteDiscrete E ↔ EverySubspaceContinuousRealBounded E :=
    ⟨fun h ↦ stone_iv_implies_stone_v (noInfiniteDiscrete_implies_stone_iv h),
      stone_v_implies_noInfiniteDiscrete⟩
  have h26 : EveryClosedFiniteUnionIrreducible E ↔ EveryClosedSemiIrreducible E :=
    ⟨fun hII ↦ stone_vii_implies_stone_vi (everyClosedFiniteUnionIrreducible_implies_stone_vii hII),
      stone_vi_implies_everyClosedFiniteUnionIrreducible⟩
  have h27 : EveryClosedFiniteUnionIrreducible E ↔ EveryClosedFiniteRegularOpens E :=
    ⟨everyClosedFiniteUnionIrreducible_implies_stone_vii,
      fun hvii ↦ stone_vi_implies_everyClosedFiniteUnionIrreducible
        (stone_vii_implies_stone_vi hvii)⟩
  have h18 : NoInfiniteDiscrete E ↔ NoInfiniteSoberT1Subspace E :=
    noInfiniteDiscrete_iff_noInfiniteSoberT1Subspace E
  have h19 : NoInfiniteDiscrete E ↔ NoInfiniteKCSubspace E :=
    noInfiniteDiscrete_iff_noInfiniteKCSubspace E
  have h110 : NoInfiniteDiscrete E ↔ NoInfiniteHausdorffSubspace E :=
    noInfiniteDiscrete_iff_noInfiniteHausdorffSubspace E
  have h111 : NoInfiniteDiscrete E ↔ EverySubspaceNoInfiniteRelativelyHausdorff E :=
    noInfiniteDiscrete_iff_everySubspaceNoInfiniteRelativelyHausdorff E
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 1 ↔ 4 := h14
  tfae_have 1 ↔ 5 := h15
  tfae_have 2 ↔ 6 := h26
  tfae_have 2 ↔ 7 := h27
  tfae_have 1 ↔ 8 := h18
  tfae_have 1 ↔ 9 := h19
  tfae_have 1 ↔ 10 := h110
  tfae_have 1 ↔ 11 := h111
  tfae_finish

/-- Final clause of Theorem 14 (`\label{thm:haus:discr}`): if `E` is a FAC space, then the min-max
equalities of Proposition 13 (`topological_minmax`) hold on every subspace `X` of `E`. -/
theorem noInfiniteDiscrete_implies_subspace_topological_minmax {E : Type*} [TopologicalSpace E]
    (hFAC : NoInfiniteDiscrete E) (X : Set E) :
    let S_rh : Set ℕ := { k : ℕ | ∃ s : Finset X, IsRelativelyHausdorff (s : Set X) ∧ s.card = k }
    let S_open : Set ℕ := { k : ℕ | ∃ 𝒰 : Finset (Set X),
      (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) ∧ (𝒰 : Set (Set X)).PairwiseDisjoint id ∧ 𝒰.card = k }
    let S_irred : Set ℕ := { k : ℕ | ∃ 𝒞 : Finset (Set X),
      𝒞.card = k ∧ (∀ C ∈ 𝒞, IsClosed C ∧ IsIrreducible C) ∧ (Set.univ : Set X) = ⋃ C ∈ 𝒞, C }
    let S_hyp : Set ℕ := { k : ℕ | ∃ ℋ : Finset (Set X),
      ℋ.card = k ∧ (∀ H ∈ ℋ, IsHyperconnected H) ∧ (Set.univ : Set X) = ⋃ H ∈ ℋ, H }
    (∃ B : ℕ, ∀ s : Finset X, IsRelativelyHausdorff (s : Set X) → s.card ≤ B) ∧
    S_rh.Nonempty ∧ BddAbove S_rh ∧
    S_open.Nonempty ∧ BddAbove S_open ∧
    S_irred.Nonempty ∧ S_hyp.Nonempty ∧
    sSup S_rh = sSup S_open ∧
    sSup S_open = sInf S_irred ∧
    sInf S_irred = sInf S_hyp :=
  topological_minmax
    ((noInfiniteDiscrete_iff_everySubspaceNoInfiniteRelativelyHausdorff E).mp hFAC X)

end ExtendedFACCharacterizations

end

end Papers.arxiv_1712_08739
