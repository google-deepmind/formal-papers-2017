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

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sets.Closeds
public import «Papers».arxiv_1712_08739.ClosureSystems

/-!
# Theorem 1 and Closed-Set Lattice Invariance (`arXiv:1712.08739v6`, Sections 1, 2, 3.4)

This module formalizes the main topological theorem of Goubault-Larrecq and Pouzet
(`arXiv:1712.08739v6`, Theorem 1 `\label{theorem-main}`) together with the lattice-invariance
remarks of Section 3.4:

1. **Theorem 1 (`theorem_main_tfae`)**: For any topological space `E`, the following are
   equivalent:
   - `(i)` (`NoInfiniteDiscrete E`): No infinite subset of `E` is discrete.
   - `(ii)` (`EveryClosedFiniteUnionIrreducible E`): Every closed subset of `E` is a finite union
     of irreducible closed subsets.
   - `(iii)` (`EveryClosedContainsDenseNoetherian E`): Every closed subset of `E` contains a
     dense subset on which the induced subspace topology is noetherian.
2. **Closed-set lattice invariance (Section 3.4)**: Conditions `(i)`, `(ii)`, and `(iii)` are
   invariant under order-isomorphisms of closed-set lattices; an infinite discrete subspace yields
   an order-embedding of `Set ℕ` into the closed-set lattice; and the cofinite topology on `ℕ`
   versus its sobrification `Option ℕ` provides two spaces with order-isomorphic closed-set
   lattices where one has no finite dense subset while the other has a one-point dense subset.
-/

namespace Papers.arxiv_1712_08739

public section

open Set TopologicalSpace

section Definitions

variable (E : Type*) [TopologicalSpace E]

/-- Condition `(i)` of Theorem 1 (`\label{theorem-main}`): no infinite subset of `E` is
discrete in the subspace topology. -/
def NoInfiniteDiscrete : Prop :=
  ∀ X : Set E, IsDiscrete X → X.Finite

/-- Condition `(ii)` of Theorem 1 (`\label{theorem-main}`): every closed subset of `E` is a
finite union of irreducible closed subsets. -/
def EveryClosedFiniteUnionIrreducible : Prop :=
  ∀ C : Set E, IsClosed C →
    ∃ s : Finset (Set E), (∀ I ∈ s, IsClosed I ∧ IsIrreducible I) ∧ C = ⋃ I ∈ s, I

/-- Condition `(iii)` of Theorem 1 (`\label{theorem-main}`): every closed subset `C` of `E`
contains a subset `D ⊆ C` that is dense in `C` (`closure D = C`) and whose induced subspace
topology is noetherian (`NoetherianSpace D`). -/
def EveryClosedContainsDenseNoetherian : Prop :=
  ∀ C : Set E, IsClosed C →
    ∃ D : Set E, D ⊆ C ∧ closure D = C ∧ NoetherianSpace D

/-- Unfolding lemma for `NoInfiniteDiscrete`. -/
theorem noInfiniteDiscrete_def :
    NoInfiniteDiscrete E ↔ ∀ X : Set E, IsDiscrete X → X.Finite :=
  Iff.rfl

/-- Unfolding lemma for `EveryClosedFiniteUnionIrreducible`. -/
theorem everyClosedFiniteUnionIrreducible_def :
    EveryClosedFiniteUnionIrreducible E ↔
      ∀ C : Set E, IsClosed C →
        ∃ s : Finset (Set E), (∀ I ∈ s, IsClosed I ∧ IsIrreducible I) ∧ C = ⋃ I ∈ s, I :=
  Iff.rfl

/-- Unfolding lemma for `EveryClosedContainsDenseNoetherian`. -/
theorem everyClosedContainsDenseNoetherian_def :
    EveryClosedContainsDenseNoetherian E ↔
      ∀ C : Set E, IsClosed C →
        ∃ D : Set E, D ⊆ C ∧ closure D = C ∧ NoetherianSpace D :=
  Iff.rfl

end Definitions

section MainTheoremProofs

variable {E : Type*} [TopologicalSpace E]

private theorem closure_biUnion_finset {ι : Type*} (s : Finset ι) (f : ι → Set E) :
    closure (⋃ i ∈ s, f i) = ⋃ i ∈ s, closure (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    rw [closure_union, ih]

/-- Helper for `(i) → (iii)` (Section 2, `\label{sec:proof-1}`): if `D` has no infinite discrete
subspace and the finitely generated initial segments of `(D, specializationPreorder)` have no
infinite strictly descending sequence, then `D` is a Noetherian topological space. -/
private theorem noetherianSpace_of_noInfiniteDiscrete_of_wf_finset_lowerClosure
    {D : Type*} [TopologicalSpace D]
    (hdisc : NoInfiniteDiscrete D)
    (hwf : ∀ A : ℕ → Finset D,
      ¬ ∀ n : ℕ,
        (@lowerClosure D (specializationPreorder (Topology.closureOperator D))
          (↑(A (n + 1)) : Set D) : Set D) ⊂
        (@lowerClosure D (specializationPreorder (Topology.closureOperator D))
          (↑(A n) : Set D) : Set D)) :
    NoetherianSpace D := by
  classical
  refine ((noetherianSpace_tfae (α := D)).out 1 2).mpr ?_
  refine ⟨fun C0 ↦ ?_⟩
  by_contra hnot_acc
  have hex_lt : ∀ C : Closeds D, ¬ Acc (· < ·) C → ∃ C' : Closeds D, C' < C ∧ ¬ Acc (· < ·) C' := by
    intro C hC
    by_contra! hall
    exact hC (Acc.intro C fun C' hlt ↦ hall C' hlt)
  let I : ℕ → Closeds D := Nat.rec C0 fun _ C ↦
    if h : ¬ Acc (· < ·) C then Classical.choose (hex_lt C h) else C
  have hI_not_acc : ∀ n : ℕ, ¬ Acc (· < ·) (I n) := by
    intro n
    induction n with
    | zero => exact hnot_acc
    | succ n ih =>
      have h1 : I (n + 1) = Classical.choose (hex_lt (I n) ih) :=
        dite_eq_left fun h ↦ False.elim (ih h)
      rw [h1]
      exact (Classical.choose_spec (hex_lt (I n) ih)).2
  have hI_strict_closeds : ∀ n : ℕ, (I (n + 1) : Closeds D) < (I n : Closeds D) := by
    intro n
    have hna := hI_not_acc n
    have h1 : I (n + 1) = Classical.choose (hex_lt (I n) hna) :=
      dite_eq_left fun h ↦ False.elim (hna h)
    rw [h1]
    exact (Classical.choose_spec (hex_lt (I n) hna)).1
  have hI_strict : ∀ n : ℕ, SetLike.coe (I (n + 1)) ⊂ SetLike.coe (I n) := by
    intro n
    exact ⟨(hI_strict_closeds n).1, (hI_strict_closeds n).2⟩
  have hI_anti : Antitone I := antitone_nat_of_succ_le fun n ↦ (hI_strict_closeds n).1
  let φD := Topology.closureOperator D
  have hφD_top : IsTopologicalClosure φD := isTopologicalClosure_topology_closureOperator
  have hstep : ∀ k : ℕ, ∃ (m : ℕ) (F : Finset D),
      k + 1 ≤ m ∧
      (↑F : Set D) ⊆ SetLike.coe (I k) \ SetLike.coe (I m) ∧
      ∀ n : ℕ, m ≤ n → SetLike.coe (I m) \ SetLike.coe (I n) ⊆ φD (↑F : Set D) := by
    intro k
    let ℐ : Set (Set D) := Set.range fun r : ℕ ↦ SetLike.coe (I (k + r))
    have hsUnion : ⋃₀ ℐ = SetLike.coe (I k) := by
      apply Subset.antisymm
      · rintro x ⟨_, ⟨r, rfl⟩, hx⟩
        exact hI_anti (Nat.le_add_right k r) hx
      · intro x hx
        exact mem_sUnion.mpr ⟨SetLike.coe (I k), ⟨0, by simp⟩, hx⟩
    have hℐ_inf : ℐ.Infinite := by
      refine Set.infinite_range_of_injective fun r₁ r₂ heq ↦ ?_
      by_contra hne
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · obtain ⟨x, hxk1, hxk2⟩ := exists_of_ssubset (hI_strict (k + r₁))
        have hx_in : x ∈ SetLike.coe (I (k + r₁)) := hxk1
        rw [heq] at hx_in
        exact hxk2 (hI_anti (by omega : k + r₁ + 1 ≤ k + r₂) hx_in)
      · exact hne rfl
      · obtain ⟨x, hxk1, hxk2⟩ := exists_of_ssubset (hI_strict (k + r₂))
        have hx_in : x ∈ SetLike.coe (I (k + r₂)) := hxk1
        rw [← heq] at hx_in
        exact hxk2 (hI_anti (by omega : k + r₂ + 1 ≤ k + r₁) hx_in)
    have hnot_sep : ¬ IsSeparatingChain φD ℐ := by
      intro hsep
      have hsep' : IsSeparatingChain (inducedClosure φD Set.univ)
          ((fun S : Set D ↦ Subtype.val ⁻¹' S) '' ℐ) := by
        rw [isSeparatingChain_def]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact ⟨Subtype.val ⁻¹' SetLike.coe (I k), ⟨SetLike.coe (I k), ⟨0, by simp⟩, rfl⟩⟩
        · rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ hne
          rcases ((isSeparatingChain_def φD).mp hsep).2.1 hS₁ hS₂
            (fun heq ↦ hne (congrArg _ heq)) with h12 | h21
          · exact Or.inl (preimage_mono h12)
          · exact Or.inr (preimage_mono h21)
        · rintro _ ⟨S, hS, rfl⟩
          rw [inducedClosure_isClosed_iff]
          ext ⟨x, _⟩
          have hcl : φD S = S :=
            (φD.isClosed_iff).mp (((isSeparatingChain_def φD).mp hsep).2.2.1 S hS)
          simp [hcl]
        · rintro _ ⟨S, hS, rfl⟩ hne' F hF
          have hS_ne : S ≠ ⋃₀ ℐ := by
            intro heq
            apply hne'
            ext ⟨x, _⟩
            simp [heq]
          have hF' : (↑(F.image Subtype.val) : Set D) ⊆ ⋃₀ ℐ \ S := by
            intro x hx
            rw [Finset.mem_coe, Finset.mem_image] at hx
            obtain ⟨y, hyF, rfl⟩ := hx
            have hy := hF (Finset.mem_coe.mpr hyF)
            simp only [mem_sdiff, mem_sUnion, mem_image, mem_preimage] at hy ⊢
            obtain ⟨⟨_, ⟨T, hT, rfl⟩, hxT⟩, hxS⟩ := hy
            exact ⟨⟨T, hT, hxT⟩, hxS⟩
          obtain ⟨J, hJ, hnot⟩ :=
            ((isSeparatingChain_def φD).mp hsep).2.2.2 S hS hS_ne (F.image Subtype.val) hF'
          refine ⟨Subtype.val ⁻¹' J, ⟨J, hJ, rfl⟩, fun hsub ↦ hnot fun x hxS ↦ ?_⟩
          have hx' : (⟨x, trivial⟩ : (Set.univ : Set D)) ∈
              inducedClosure φD Set.univ (↑F ∪ Subtype.val ⁻¹' J) := hsub hxS
          rw [inducedClosure_apply, mem_preimage] at hx'
          have himg : Subtype.val '' (↑F ∪ (Subtype.val ⁻¹' J : Set (Set.univ : Set D))) ⊆
              (↑(F.image Subtype.val) : Set D) ∪ J := by
            rintro y ⟨⟨z, _⟩, hz | hz, rfl⟩
            · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz))
            · exact Or.inr hz
          exact φD.monotone himg hx'
      have hinf' : ((fun S : Set D ↦ Subtype.val ⁻¹' S) '' ℐ).Infinite :=
        hℐ_inf.image fun S₁ _ S₂ _ heq ↦ by
          ext x
          exact Set.ext_iff.mp heq ⟨x, trivial⟩
      obtain ⟨X', hX'inf, hX'ind⟩ :=
        exists_infinite_isIndependent_of_exists_induced_separatingChain φD hinf' hsep'
      have hX_disc : IsDiscrete X' :=
        (isIndependent_topology_closureOperator_iff (X := X')).mp hX'ind
      exact hX'inf (hdisc X' hX_disc)
    have hchain : IsChain (· ⊆ ·) ℐ := by
      rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ _
      rcases le_total r₁ r₂ with h12 | h21
      · exact Or.inr (hI_anti (Nat.add_le_add_left h12 k))
      · exact Or.inl (hI_anti (Nat.add_le_add_left h21 k))
    have hclosed : ∀ S ∈ ℐ, φD.IsClosed S := by
      rintro _ ⟨r, rfl⟩
      exact (φD.isClosed_iff).mpr (I (k + r)).isClosed.closure_eq
    rw [isSeparatingChain_def] at hnot_sep
    simp only [not_and, not_forall, not_exists, Classical.not_not] at hnot_sep
    obtain ⟨_, ⟨r, rfl⟩, hne, F, hF, hall⟩ :=
      hnot_sep ⟨SetLike.coe (I k), ⟨0, by simp⟩⟩ hchain hclosed
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · exact False.elim (hne (by simpa using hsUnion.symm))
      · exact hpos
    refine ⟨k + r, F, by omega, ?_, ?_⟩
    · rwa [hsUnion] at hF
    · intro n hn x ⟨hxm, hxn⟩
      have hmem : x ∈ φD (↑F ∪ SetLike.coe (I (k + (n - k)))) :=
        hall (SetLike.coe (I (k + (n - k)))) ⟨n - k, rfl⟩ hxm
      have hkn : k + (n - k) = n := by omega
      rw [hkn, hφD_top.union] at hmem
      dsimp only [φD] at hmem
      simp only [Topology.closureOperator_apply, (I n).isClosed.closure_eq] at hmem
      rcases hmem with hxF | hxIn
      · exact hxF
      · exact False.elim (hxn hxIn)
  let seq : ℕ → Σ m : ℕ, { F : Finset D //
      (∀ t < m, True) ∧
      ∀ n : ℕ, m ≤ n → SetLike.coe (I m) \ SetLike.coe (I n) ⊆ φD (↑F : Set D) } :=
    Nat.rec
      (let h0 := hstep 0
       ⟨Classical.choose h0, ⟨Classical.choose (Classical.choose_spec h0),
         fun _ _ ↦ trivial, (Classical.choose_spec (Classical.choose_spec h0)).2.2⟩⟩)
      fun _ ih ↦
        let hk := hstep ih.1
        ⟨Classical.choose hk, ⟨Classical.choose (Classical.choose_spec hk),
          fun _ _ ↦ trivial, (Classical.choose_spec (Classical.choose_spec hk)).2.2⟩⟩
  let m : ℕ → ℕ := fun k ↦ (seq k).1
  let F : ℕ → Finset D := fun k ↦ (seq k).2.1
  have hm_succ : ∀ k : ℕ, m k + 1 ≤ m (k + 1) := fun k ↦
    (Classical.choose_spec (Classical.choose_spec (hstep (m k)))).1
  have hF_sub : ∀ k : ℕ,
      (↑(F (k + 1)) : Set D) ⊆ SetLike.coe (I (m k)) \ SetLike.coe (I (m (k + 1))) :=
    fun k ↦ (Classical.choose_spec (Classical.choose_spec (hstep (m k)))).2.1
  have hF_cov : ∀ k : ℕ, ∀ n : ℕ,
      m k ≤ n → SetLike.coe (I (m k)) \ SetLike.coe (I n) ⊆ φD (↑(F k) : Set D) :=
    fun k ↦ (seq k).2.2.2
  have hφF_anti : ∀ k : ℕ, φD (↑(F (k + 1)) : Set D) ⊆ φD (↑(F k) : Set D) := by
    intro k
    have hsub1 : (↑(F (k + 1)) : Set D) ⊆ φD (↑(F k) : Set D) :=
      (hF_sub k).trans (hF_cov k (m (k + 1)) (by have := hm_succ k; omega))
    have hmono := φD.monotone hsub1
    rwa [φD.idempotent] at hmono
  have hφF_strict : ∀ k : ℕ, φD (↑(F (k + 2)) : Set D) ⊂ φD (↑(F (k + 1)) : Set D) := by
    intro k
    refine ssubset_of_subset_of_ne (hφF_anti (k + 1)) fun heq ↦ ?_
    obtain ⟨y, hym1, hym2⟩ := exists_of_ssubset (hI_strict (m (k + 1)))
    have hy_in : y ∈ SetLike.coe (I (m (k + 1))) \ SetLike.coe (I (m (k + 2))) :=
      ⟨hym1, fun hym2' ↦ hym2 (hI_anti (hm_succ (k + 1)) hym2')⟩
    have hy_φ : y ∈ φD (↑(F (k + 1)) : Set D) :=
      hF_cov (k + 1) (m (k + 2)) (Nat.le_of_succ_le (hm_succ (k + 1))) hy_in
    have hFk1_ne : (F (k + 1)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp, hφD_top.empty] at hy_φ
    obtain ⟨x, hxFk1⟩ := hFk1_ne
    have hx_diff : x ∈ SetLike.coe (I (m k)) \ SetLike.coe (I (m (k + 1))) :=
      hF_sub k (Finset.mem_coe.mpr hxFk1)
    have hx_φ : x ∈ φD (↑(F (k + 2)) : Set D) := by
      rw [heq]
      exact φD.le_closure _ (Finset.mem_coe.mpr hxFk1)
    have hsub2 : φD (↑(F (k + 2)) : Set D) ⊆ SetLike.coe (I (m (k + 1))) := by
      have h1 : (↑(F (k + 2)) : Set D) ⊆ SetLike.coe (I (m (k + 1))) :=
        (hF_sub (k + 1)).trans sdiff_subset
      have h2 := φD.monotone h1
      dsimp only [φD] at h2
      simp only [Topology.closureOperator_apply, (I (m (k + 1))).isClosed.closure_eq] at h2
      exact h2
    exact hx_diff.2 (hsub2 hx_φ)
  apply hwf (fun k ↦ F (k + 1))
  intro k
  rw [← hφD_top.closure_finset_eq_lowerClosure (A := F (k + 2)),
    ← hφD_top.closure_finset_eq_lowerClosure (A := F (k + 1))]
  exact hφF_strict k

/-- Implication `(i) → (iii)` of Theorem 1 (`\label{theorem-main}`, Section 2): if `E` has no
infinite discrete subspace, then every closed subset `C` of `E` contains a dense subset `D` on
which the induced topology is noetherian. -/
theorem noInfiniteDiscrete_implies_everyClosedContainsDenseNoetherian
    (hdisc : NoInfiniteDiscrete E) : EveryClosedContainsDenseNoetherian E := by
  intro C hC
  let φC := Topology.closureOperator C
  obtain ⟨D₀, hD₀_gen, hD₀_wf⟩ := exists_isGenerating_wellFounded_finset_lowerClosure φC
  rw [isGenerating_def] at hD₀_gen
  let D : Set E := Subtype.val '' D₀
  have hDC : D ⊆ C := Subtype.coe_image_subset C D₀
  have hclD : closure D = C := by
    apply Subset.antisymm (hC.closure_subset_iff.mpr hDC)
    intro x hxC
    have hx_univ : (⟨x, hxC⟩ : C) ∈ Set.univ := trivial
    rw [← hD₀_gen, Topology.closureOperator_apply, closure_subtype] at hx_univ
    exact hx_univ
  have hD_no_disc : NoInfiniteDiscrete D := by
    intro X hX
    have hX' : IsDiscrete (Subtype.val '' X) := by
      rw [← isIndependent_topology_closureOperator_iff, ← inducedClosure_topology_closureOperator,
        isIndependent_inducedClosure_iff, isIndependent_topology_closureOperator_iff] at hX
      exact hX
    have hfinImg : (Subtype.val '' X).Finite := hdisc _ hX'
    exact hfinImg.of_finite_image Subtype.val_injective.injOn
  let e : D₀ ≃ₜ D :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, hDC y.2⟩, by
        rcases y with ⟨_, ⟨z, hz, rfl⟩⟩
        exact hz⟩
      left_inv := fun x ↦ by ext; rfl
      right_inv := fun y ↦ by ext; rfl
      continuous_toFun := by continuity
      continuous_invFun := by continuity }
  have hD_wf : ∀ A : ℕ → Finset D,
      ¬ ∀ n : ℕ,
        (@lowerClosure D (specializationPreorder (Topology.closureOperator D))
          (↑(A (n + 1)) : Set D) : Set D) ⊂
        (@lowerClosure D (specializationPreorder (Topology.closureOperator D))
          (↑(A n) : Set D) : Set D) := by
    classical
    intro A hdesc
    let B : ℕ → Finset D₀ := fun n ↦ (A n).image e.symm
    have hle_iff : ∀ u v : D₀,
        @LE.le D₀ (specializationPreorder (inducedClosure φC D₀)).toLE u v ↔
          @LE.le D (specializationPreorder (Topology.closureOperator D)).toLE (e u) (e v) := by
      intro u v
      rw [specializationPreorder_le_iff, specializationPreorder_le_iff, inducedClosure_apply,
        Topology.closureOperator_apply, Topology.closureOperator_apply]
      simp only [Set.image_singleton, mem_preimage, closure_subtype]
      rfl
    have hmem_iff : ∀ (n : ℕ) (u : D₀),
        u ∈ (@lowerClosure D₀ (specializationPreorder (inducedClosure φC D₀))
          (↑(B n) : Set D₀) : Set D₀) ↔
        e u ∈ (@lowerClosure D (specializationPreorder (Topology.closureOperator D))
          (↑(A n) : Set D) : Set D) := by
      intro n u
      rw [SetLike.mem_coe,
        @mem_lowerClosure D₀ (specializationPreorder (inducedClosure φC D₀)),
        SetLike.mem_coe,
        @mem_lowerClosure D (specializationPreorder (Topology.closureOperator D))]
      constructor
      · rintro ⟨w, hwB, huw⟩
        obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hwB)
        refine ⟨a, Finset.mem_coe.mpr haA, ?_⟩
        have h1 := (hle_iff u (e.symm a)).mp huw
        simpa using h1
      · rintro ⟨a, haA, hua⟩
        refine ⟨e.symm a, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ haA), ?_⟩
        rw [hle_iff, e.apply_symm_apply]
        exact hua
    apply hD₀_wf B
    intro n
    have hsub : (@lowerClosure D₀ (specializationPreorder (inducedClosure φC D₀))
        (↑(B (n + 1)) : Set D₀) : Set D₀) ⊆
        (@lowerClosure D₀ (specializationPreorder (inducedClosure φC D₀))
          (↑(B n) : Set D₀) : Set D₀) := fun u hu ↦
      (hmem_iff n u).mpr ((hdesc n).1 ((hmem_iff (n + 1) u).mp hu))
    refine ssubset_of_subset_of_ne hsub fun heq ↦ ?_
    obtain ⟨y, hyAn, hyAn1⟩ := exists_of_ssubset (hdesc n)
    have h1 : e.symm y ∈ (@lowerClosure D₀ (specializationPreorder (inducedClosure φC D₀))
        (↑(B n) : Set D₀) : Set D₀) := by
      rw [hmem_iff, e.apply_symm_apply]
      exact hyAn
    rw [← heq, hmem_iff, e.apply_symm_apply] at h1
    exact hyAn1 h1
  exact ⟨D, hDC, hclD,
    noetherianSpace_of_noInfiniteDiscrete_of_wf_finset_lowerClosure hD_no_disc hD_wf⟩

/-- Implication `(iii) → (ii)` of Theorem 1 (`\label{theorem-main}`, Section 2): if every closed
subset `C` contains a dense Noetherian subspace `D`, then `C` is a finite union of irreducible
closed subsets. -/
theorem everyClosedContainsDenseNoetherian_implies_everyClosedFiniteUnionIrreducible
    (hdenseNoeth : EveryClosedContainsDenseNoetherian E) : EveryClosedFiniteUnionIrreducible E := by
  classical
  intro C hC
  obtain ⟨D, hDC, hclD, hNoeth⟩ := hdenseNoeth C hC
  have hD_decomp : ∀ F : Closeds D,
      ∃ s : Finset (Closeds D),
        (∀ K ∈ s, IsIrreducible (K : Set D)) ∧ (F : Set D) = ⋃ K ∈ s, (K : Set D) := by
    intro F
    induction F using WellFoundedLT.induction with
    | ind F ih =>
      by_cases hFir : IsIrreducible (F : Set D)
      · refine ⟨{F}, fun K hK ↦ ?_, by simp⟩
        rw [Finset.mem_singleton] at hK
        exact hK ▸ hFir
      · rw [isIrreducible_iff_sUnion_isClosed] at hFir
        push Not at hFir
        obtain ⟨t, ht_cl, hF_sub, hnot_sub⟩ := hFir
        have hGz_lt : ∀ z (hz : z ∈ t),
            (⟨(F : Set D) ∩ z, F.isClosed.inter (ht_cl z hz)⟩ : Closeds D) < F := by
          intro z hz
          refine lt_of_le_of_ne inter_subset_left fun heq ↦ hnot_sub z hz fun x hxF ↦ ?_
          have : x ∈ ((⟨(F : Set D) ∩ z, F.isClosed.inter (ht_cl z hz)⟩ : Closeds D) : Set D) :=
            heq.symm ▸ hxF
          exact this.2
        choose s_of hs_ir hs_eq using fun z (hz : z ∈ t) ↦
          ih ⟨(F : Set D) ∩ z, F.isClosed.inter (ht_cl z hz)⟩ (hGz_lt z hz)
        refine ⟨t.attach.biUnion fun z ↦ s_of z.1 z.2, ?_, ?_⟩
        · intro K hK
          rw [Finset.mem_biUnion] at hK
          obtain ⟨z, _, hKz⟩ := hK
          exact hs_ir z.1 z.2 K hKz
        · apply Subset.antisymm
          · intro x hxF
            have hxs : x ∈ ⋃₀ (↑t : Set (Set D)) := hF_sub hxF
            rw [mem_sUnion] at hxs
            obtain ⟨z, hzt, hxz⟩ := hxs
            have hzt' : z ∈ t := Finset.mem_coe.mp hzt
            have hxFz :
                x ∈ ((⟨(F : Set D) ∩ z, F.isClosed.inter (ht_cl z hzt')⟩ : Closeds D) : Set D) :=
              ⟨hxF, hxz⟩
            rw [hs_eq z hzt'] at hxFz
            simp only [mem_iUnion, exists_prop] at hxFz ⊢
            obtain ⟨K, hKs, hxK⟩ := hxFz
            refine ⟨K, ?_, hxK⟩
            rw [Finset.mem_biUnion]
            exact ⟨⟨z, hzt'⟩, Finset.mem_attach _ _, hKs⟩
          · intro x hx
            simp only [mem_iUnion, exists_prop] at hx
            obtain ⟨K, hK, hxK⟩ := hx
            rw [Finset.mem_biUnion] at hK
            obtain ⟨z, _, hKz⟩ := hK
            have hxFz :
                x ∈ ((⟨(F : Set D) ∩ z.1, F.isClosed.inter (ht_cl z.1 z.2)⟩ : Closeds D) :
                  Set D) := by
              rw [hs_eq z.1 z.2]
              exact mem_iUnion₂.mpr ⟨K, hKz, hxK⟩
            exact hxFz.1
  obtain ⟨sD, hsD_ir, hsD_eq⟩ := hD_decomp ⊤
  let sE : Finset (Set E) := sD.image fun K : Closeds D ↦ closure (Subtype.val '' (K : Set D))
  refine ⟨sE, ?_, ?_⟩
  · intro I hIs
    rw [Finset.mem_image] at hIs
    obtain ⟨K, hK, rfl⟩ := hIs
    refine ⟨isClosed_closure, ?_⟩
    exact ((hsD_ir K hK).image Subtype.val continuous_subtype_val.continuousOn).closure
  · have hunivD : D = ⋃ K ∈ sD, Subtype.val '' (K : Set D) := by
      ext x
      simp only [mem_iUnion, mem_image, exists_prop]
      constructor
      · intro hxD
        have hx_top : (⟨x, hxD⟩ : D) ∈ ((⊤ : Closeds D) : Set D) := trivial
        rw [hsD_eq] at hx_top
        simp only [mem_iUnion, exists_prop] at hx_top
        obtain ⟨K, hKs, hxK⟩ := hx_top
        exact ⟨K, hKs, ⟨x, hxD⟩, hxK, rfl⟩
      · rintro ⟨K, _, y, _, rfl⟩
        exact y.2
    rw [← hclD, hunivD, closure_biUnion_finset]
    ext x
    simp [sE]

/-- Implication `(ii) → (i)` of Theorem 1 (`\label{theorem-main}`, Section 2): if every closed
subset of `E` is a finite union of irreducible closed subsets, then every discrete subset of `E`
is finite. -/
theorem everyClosedFiniteUnionIrreducible_implies_noInfiniteDiscrete
    (hfinIrred : EveryClosedFiniteUnionIrreducible E) : NoInfiniteDiscrete E := by
  classical
  intro X hX
  have hXind : IsIndependent (Topology.closureOperator E) X :=
    isIndependent_topology_closureOperator_iff.mpr hX
  rw [isIndependent_def] at hXind
  obtain ⟨s, hs_ir, hclX⟩ := hfinIrred (closure X) isClosed_closure
  have hI_eq_cl : ∀ x ∈ X, ∀ I ∈ s, x ∈ I → I = closure ({x} : Set E) := by
    intro x hxX I hIs hxI
    have hI_closed : IsClosed I := (hs_ir I hIs).1
    have hI_irred : IsIrreducible I := (hs_ir I hIs).2
    have hx_not_cl : x ∉ closure (X \ {x}) := hXind x hxX
    have hX_split : X = {x} ∪ (X \ {x}) := by
      ext y
      simp only [mem_union, mem_singleton_iff, mem_sdiff]
      by_cases hyx : y = x
      · subst hyx
        simp [hxX]
      · simp [hyx]
    have hI_sub : I ⊆ closure ({x} : Set E) ∪ closure (X \ {x}) := by
      calc
        I ⊆ closure X := by
          rw [hclX]
          exact subset_iUnion₂ (s := fun J _ ↦ J) I hIs
        _ = closure ({x} ∪ (X \ {x})) := by rw [← hX_split]
        _ = closure ({x} : Set E) ∪ closure (X \ {x}) := @closure_union E _ _ _
    have hI_union : I = (closure ({x} : Set E) ∩ I) ∪ (closure (X \ {x}) ∩ I) := by
      ext y
      simp only [mem_union, mem_inter_iff]
      constructor
      · intro hyI
        rcases hI_sub hyI with hy1 | hy2
        · exact Or.inl ⟨hy1, hyI⟩
        · exact Or.inr ⟨hy2, hyI⟩
      · rintro (⟨_, hyI⟩ | ⟨_, hyI⟩) <;> exact hyI
    have hnot_proper : ¬ (closure ({x} : Set E) ∩ I ⊂ I) := by
      intro hprop1
      have hprop2 : closure (X \ {x}) ∩ I ⊂ I := by
        refine ssubset_of_subset_of_ne inter_subset_right fun heq ↦ hx_not_cl ?_
        have : x ∈ closure (X \ {x}) ∩ I := heq.symm ▸ hxI
        exact this.1
      rw [isIrreducible_iff_sUnion_isClosed] at hI_irred
      let t2 : Finset (Set E) := {closure ({x} : Set E) ∩ I, closure (X \ {x}) ∩ I}
      have ht2_cl : ∀ z ∈ t2, IsClosed z := by
        intro z hz
        simp only [t2, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact isClosed_closure.inter hI_closed
      have hI_sub_t2 : I ⊆ ⋃₀ (↑t2 : Set (Set E)) := by
        intro y hyI
        have hyu : y ∈ (closure ({x} : Set E) ∩ I) ∪ (closure (X \ {x}) ∩ I) :=
          hI_union ▸ hyI
        simp only [t2, Finset.coe_insert, Finset.coe_singleton, sUnion_insert, sUnion_singleton]
        exact hyu
      obtain ⟨z, hzt2, hIz⟩ := hI_irred t2 ht2_cl hI_sub_t2
      simp only [t2, Finset.mem_insert, Finset.mem_singleton] at hzt2
      rcases hzt2 with rfl | rfl
      · exact not_ssubset_of_subset hIz hprop1
      · exact not_ssubset_of_subset hIz hprop2
    have hI_sub_clx : I ⊆ closure ({x} : Set E) := by
      by_contra hnot_sub
      apply hnot_proper
      refine ssubset_of_subset_of_ne inter_subset_right fun heq ↦ hnot_sub fun y hyI ↦ ?_
      have : y ∈ closure ({x} : Set E) ∩ I := heq.symm ▸ hyI
      exact this.1
    exact Subset.antisymm hI_sub_clx
      (hI_closed.closure_subset_iff.mpr (singleton_subset_iff.mpr hxI))
  have hex_I : ∀ x : X, ∃ I : s, x.1 ∈ (I : Set E) := by
    rintro ⟨x, hxX⟩
    have hxcl : x ∈ closure X := subset_closure hxX
    rw [hclX, mem_iUnion₂] at hxcl
    obtain ⟨I, hIs, hxI⟩ := hxcl
    exact ⟨⟨I, hIs⟩, hxI⟩
  choose f hf using hex_I
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hcl_eq : closure ({x.1} : Set E) = closure ({y.1} : Set E) := by
      have h1 := hI_eq_cl x.1 x.2 (f x).1 (f x).2 (hf x)
      have h2 := hI_eq_cl y.1 y.2 (f y).1 (f y).2 (hf y)
      rw [← h1, hxy, h2]
    apply Subtype.ext
    by_contra hne
    have hx_in : x.1 ∈ closure ({y.1} : Set E) := by
      rw [← hcl_eq]
      exact subset_closure (mem_singleton x.1)
    have hsub : ({y.1} : Set E) ⊆ X \ {x.1} := by
      rw [singleton_subset_iff]
      exact ⟨y.2, Ne.symm hne⟩
    exact hXind x.1 x.2 (closure_mono hsub hx_in)
  let _ : Finite X := Finite.of_injective f hf_inj
  exact Set.toFinite X

end MainTheoremProofs

/-- **Theorem 1 (`\label{theorem-main}`)**: For any topological space `E`, the three properties
`(i)` (`NoInfiniteDiscrete E`), `(ii)` (`EveryClosedFiniteUnionIrreducible E`), and `(iii)`
(`EveryClosedContainsDenseNoetherian E`) are equivalent. -/
theorem theorem_main_tfae (E : Type*) [TopologicalSpace E] :
    [NoInfiniteDiscrete E,
     EveryClosedFiniteUnionIrreducible E,
     EveryClosedContainsDenseNoetherian E].TFAE := by
  tfae_have 1 → 3 := noInfiniteDiscrete_implies_everyClosedContainsDenseNoetherian
  tfae_have 3 → 2 := everyClosedContainsDenseNoetherian_implies_everyClosedFiniteUnionIrreducible
  tfae_have 2 → 1 := everyClosedFiniteUnionIrreducible_implies_noInfiniteDiscrete
  tfae_finish

/-- Equivalence `(i) ↔ (ii)` of Theorem 1 (`\label{theorem-main}`). -/
theorem noInfiniteDiscrete_iff_everyClosedFiniteUnionIrreducible
    (E : Type*) [TopologicalSpace E] :
    NoInfiniteDiscrete E ↔ EveryClosedFiniteUnionIrreducible E :=
  (theorem_main_tfae E).out 1 2

/-- Equivalence `(i) ↔ (iii)` of Theorem 1 (`\label{theorem-main}`). -/
theorem noInfiniteDiscrete_iff_everyClosedContainsDenseNoetherian
    (E : Type*) [TopologicalSpace E] :
    NoInfiniteDiscrete E ↔ EveryClosedContainsDenseNoetherian E :=
  (theorem_main_tfae E).out 1 3

section LatticeInvariance

/-- Section 3.4 (`Topological properties versus lattice properties`): a closed subset `C` of `E`
is irreducible iff it is join-irreducible (and not `⊥`) in the lattice `Closeds E` of closed
sets. -/
theorem isIrreducible_iff_closeds {E : Type*} [TopologicalSpace E] (C : Closeds E) :
    IsIrreducible (C : Set E) ↔
      C ≠ ⊥ ∧ ∀ C₁ C₂ : Closeds E, C ≤ C₁ ⊔ C₂ → C ≤ C₁ ∨ C ≤ C₂ := by
  classical
  rw [isIrreducible_iff_sUnion_isClosed]
  constructor
  · intro hir
    refine ⟨fun hbot ↦ ?_, fun C₁ C₂ hle ↦ ?_⟩
    · obtain ⟨z, hz, _⟩ := hir ∅ (by simp) (by simp [hbot])
      exact Finset.notMem_empty z hz
    · let t : Finset (Set E) := {(C₁ : Set E), (C₂ : Set E)}
      have ht_cl : ∀ z ∈ t, IsClosed z := by
        intro z hz
        simp only [t, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact C₁.isClosed
        · exact C₂.isClosed
      have hC_sub : (C : Set E) ⊆ ⋃₀ (↑t : Set (Set E)) := by
        intro x hxC
        have hx12 : x ∈ (C₁ : Set E) ∪ (C₂ : Set E) := hle hxC
        simp only [t, Finset.coe_insert, Finset.coe_singleton, sUnion_insert, sUnion_singleton]
        exact hx12
      obtain ⟨z, hzt, hCz⟩ := hir t ht_cl hC_sub
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hzt
      rcases hzt with rfl | rfl
      · exact Or.inl hCz
      · exact Or.inr hCz
  · rintro ⟨hne, hir⟩ t ht_cl hC_sub
    induction t using Finset.induction_on with
    | empty =>
      exfalso
      apply hne
      ext x
      simp only [Closeds.coe_bot, mem_empty_iff_false, iff_false]
      intro hxC
      have := hC_sub hxC
      simp at this
    | @insert a s ha ih =>
      have hac : IsClosed a := ht_cl a (Finset.mem_insert_self a s)
      have hsc : IsClosed (⋃₀ (↑s : Set (Set E))) :=
        s.finite_toSet.isClosed_sUnion fun z hz ↦ ht_cl z (Finset.mem_insert_of_mem hz)
      have hle : C ≤ (⟨a, hac⟩ : Closeds E) ⊔ ⟨⋃₀ (↑s : Set (Set E)), hsc⟩ := by
        intro x hxC
        have hx := hC_sub hxC
        simp only [Finset.coe_insert, sUnion_insert] at hx
        exact hx
      rcases hir ⟨a, hac⟩ ⟨⋃₀ (↑s : Set (Set E)), hsc⟩ hle with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · obtain ⟨z, hzs, hCz⟩ := ih (fun z hz ↦ ht_cl z (Finset.mem_insert_of_mem hz)) h2
        exact ⟨z, Finset.mem_insert_of_mem hzs, hCz⟩

private theorem closeds_sup_finset {X : Type*} [TopologicalSpace X]
    [DecidablePred (IsClosed : Set X → Prop)]
    (s : Finset (Set X)) (hs : ∀ I ∈ s, IsClosed I) :
    ((s.sup fun I : Set X ↦ if hI : IsClosed I then (⟨I, hI⟩ : Closeds X) else ⊥ :
      Closeds X) : Set X) = ⋃ I ∈ s, I := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hac : IsClosed a := hs a (Finset.mem_insert_self a s)
    simp only [Finset.sup_insert, Closeds.coe_sup, Finset.mem_insert, iUnion_iUnion_eq_or_left]
    split_ifs
    rw [ih fun z hz ↦ hs z (Finset.mem_insert_of_mem hz)]
    rfl

private theorem image_sup_finset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DecidablePred (IsClosed : Set X → Prop)]
    (φ : Closeds X ≃o Closeds Y) (s : Finset (Set X)) (hs : ∀ I ∈ s, IsClosed I) :
    ((s.sup fun I : Set X ↦
      φ (if hI : IsClosed I then (⟨I, hI⟩ : Closeds X) else ⊥) : Closeds Y) : Set Y) =
    ⋃ J ∈ s.image (fun I : Set X ↦ if hI : IsClosed I then (φ ⟨I, hI⟩ : Set Y) else ∅), J := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hac : IsClosed a := hs a (Finset.mem_insert_self a s)
    simp only [Finset.sup_insert, Closeds.coe_sup, Finset.image_insert, Finset.mem_insert,
      iUnion_iUnion_eq_or_left]
    split_ifs
    rw [ih fun z hz ↦ hs z (Finset.mem_insert_of_mem hz)]

private theorem everyClosedFiniteUnionIrreducible_of_closeds_iso
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : Closeds X ≃o Closeds Y)
    (hX : EveryClosedFiniteUnionIrreducible X) :
    EveryClosedFiniteUnionIrreducible Y := by
  classical
  have hir_iff : ∀ A : Closeds X, IsIrreducible (A : Set X) ↔ IsIrreducible (φ A : Set Y) := by
    intro A
    rw [isIrreducible_iff_closeds, isIrreducible_iff_closeds]
    constructor
    · rintro ⟨hne, hir⟩
      refine ⟨fun hbot ↦ hne (φ.injective (hbot.trans (map_bot φ).symm)), fun D₁ D₂ hle ↦ ?_⟩
      have hle' : A ≤ φ.symm D₁ ⊔ φ.symm D₂ := by
        rw [← map_sup φ.symm, ← φ.symm_apply_apply A]
        exact φ.symm.monotone hle
      rcases hir (φ.symm D₁) (φ.symm D₂) hle' with h1 | h2
      · exact Or.inl (by simpa using φ.monotone h1)
      · exact Or.inr (by simpa using φ.monotone h2)
    · rintro ⟨hne, hir⟩
      refine ⟨fun hbot ↦ hne (hbot ▸ map_bot φ), fun C₁ C₂ hle ↦ ?_⟩
      have hle' : φ A ≤ φ C₁ ⊔ φ C₂ := by
        rw [← map_sup φ]
        exact φ.monotone hle
      rcases hir (φ C₁) (φ C₂) hle' with h1 | h2
      · exact Or.inl (φ.le_iff_le.mp h1)
      · exact Or.inr (φ.le_iff_le.mp h2)
  intro C hC
  obtain ⟨s, hs_ir, hs_eq⟩ := hX (φ.symm ⟨C, hC⟩ : Closeds X) (φ.symm ⟨C, hC⟩).isClosed
  refine ⟨s.image fun I : Set X ↦ if hI : IsClosed I then (φ ⟨I, hI⟩ : Set Y) else ∅, ?_, ?_⟩
  · intro J hJ
    rw [Finset.mem_image] at hJ
    obtain ⟨I, hIs, rfl⟩ := hJ
    have hIc : IsClosed I := (hs_ir I hIs).1
    split_ifs
    exact ⟨(φ ⟨I, hIc⟩).isClosed, (hir_iff ⟨I, hIc⟩).mp (hs_ir I hIs).2⟩
  · have hsup : φ.symm ⟨C, hC⟩ = s.sup fun I : Set X ↦
        if hI : IsClosed I then (⟨I, hI⟩ : Closeds X) else ⊥ := by
      apply SetLike.coe_injective
      rw [hs_eq, closeds_sup_finset s fun I hI ↦ (hs_ir I hI).1]
    have hmap := congrArg φ hsup
    rw [φ.apply_symm_apply, map_finset_sup] at hmap
    have hcoe := congrArg SetLike.coe hmap
    change C = ((s.sup fun I : Set X ↦
      φ (if hI : IsClosed I then (⟨I, hI⟩ : Closeds X) else ⊥) : Closeds Y) : Set Y) at hcoe
    rw [hcoe, image_sup_finset φ s fun I hI ↦ (hs_ir I hI).1]

/-- Section 3.4: condition `(ii)` (`EveryClosedFiniteUnionIrreducible`) is invariant under
order-isomorphisms of closed-set lattices `Closeds E ≃o Closeds F`. -/
theorem everyClosedFiniteUnionIrreducible_congr_closeds
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (e : Closeds E ≃o Closeds F) :
    EveryClosedFiniteUnionIrreducible E ↔ EveryClosedFiniteUnionIrreducible F :=
  ⟨everyClosedFiniteUnionIrreducible_of_closeds_iso e,
   everyClosedFiniteUnionIrreducible_of_closeds_iso e.symm⟩

/-- Section 3.4: by Theorem 1, both `(i)` (`NoInfiniteDiscrete`) and `(iii)`
(`EveryClosedContainsDenseNoetherian`) are also invariant under order-isomorphisms of
closed-set lattices `Closeds E ≃o Closeds F`. -/
theorem noInfiniteDiscrete_congr_closeds
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (e : Closeds E ≃o Closeds F) :
    NoInfiniteDiscrete E ↔ NoInfiniteDiscrete F := by
  rw [noInfiniteDiscrete_iff_everyClosedFiniteUnionIrreducible,
    noInfiniteDiscrete_iff_everyClosedFiniteUnionIrreducible]
  exact everyClosedFiniteUnionIrreducible_congr_closeds e

/-- Section 3.4: invariance of `(iii)` (`EveryClosedContainsDenseNoetherian`) under closed-set
lattice isomorphisms `Closeds E ≃o Closeds F`. -/
theorem everyClosedContainsDenseNoetherian_congr_closeds
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (e : Closeds E ≃o Closeds F) :
    EveryClosedContainsDenseNoetherian E ↔ EveryClosedContainsDenseNoetherian F := by
  rw [← noInfiniteDiscrete_iff_everyClosedContainsDenseNoetherian,
    ← noInfiniteDiscrete_iff_everyClosedContainsDenseNoetherian]
  exact noInfiniteDiscrete_congr_closeds e

/-- Section 3.4: an infinite discrete subset of `E` induces an order-embedding `Set ℕ ↪o Closeds E`
mapping `A ⊆ ℕ` to `closure (e '' A)`. -/
theorem exists_orderEmbedding_setNat_closeds_of_infinite_isDiscrete
    {E : Type*} [TopologicalSpace E] {X : Set E} (hXinf : X.Infinite) (hXdisc : IsDiscrete X) :
    Nonempty (Set ℕ ↪o Closeds E) := by
  have hXind : IsIndependent (Topology.closureOperator E) X :=
    isIndependent_topology_closureOperator_iff.mpr hXdisc
  rw [isIndependent_def] at hXind
  let f : ℕ ↪ E := (hXinf.natEmbedding X).trans (Function.Embedding.subtype _)
  have hf_mem : ∀ n : ℕ, f n ∈ X := fun n ↦ (hXinf.natEmbedding X n).2
  refine ⟨⟨⟨fun A : Set ℕ ↦ ⟨closure (f '' A), isClosed_closure⟩, ?_⟩, ?_⟩⟩
  · intro A B hAB
    have hcl : closure (f '' A) = closure (f '' B) := congrArg SetLike.coe hAB
    ext n
    constructor
    · intro hnA
      have hfn : f n ∈ closure (f '' B) := hcl ▸ subset_closure (mem_image_of_mem f hnA)
      by_contra hnB
      have hsub : f '' B ⊆ X \ {f n} := by
        rintro _ ⟨m, hmB, rfl⟩
        refine ⟨hf_mem m, ?_⟩
        simp only [mem_singleton_iff]
        intro heq
        exact hnB (f.injective heq ▸ hmB)
      exact hXind (f n) (hf_mem n) (closure_mono hsub hfn)
    · intro hnB
      have hfn : f n ∈ closure (f '' A) := hcl.symm ▸ subset_closure (mem_image_of_mem f hnB)
      by_contra hnA
      have hsub : f '' A ⊆ X \ {f n} := by
        rintro _ ⟨m, hmA, rfl⟩
        refine ⟨hf_mem m, ?_⟩
        simp only [mem_singleton_iff]
        intro heq
        exact hnA (f.injective heq ▸ hmA)
      exact hXind (f n) (hf_mem n) (closure_mono hsub hfn)
  · intro A B
    constructor
    · intro hle n hnA
      have hfn : f n ∈ closure (f '' B) := hle (subset_closure (mem_image_of_mem f hnA))
      by_contra hnB
      have hsub : f '' B ⊆ X \ {f n} := by
        rintro _ ⟨m, hmB, rfl⟩
        refine ⟨hf_mem m, ?_⟩
        simp only [mem_singleton_iff]
        intro heq
        exact hnB (f.injective heq ▸ hmB)
      exact hXind (f n) (hf_mem n) (closure_mono hsub hfn)
    · intro hAB
      exact closure_mono (image_mono hAB)

/-- Section 3.4 counterexample: the sobrification `ℕ^s = ℕ ∪ {∞}` of `CofiniteTopology ℕ`,
defined as a non-reducible type synonym of `Option ℕ` whose closed sets are `Set.univ` and
finite subsets of `Set.range SobrifiedCofiniteNat.of`. -/
@[expose] def SobrifiedCofiniteNat : Type := Option ℕ

namespace SobrifiedCofiniteNat

/-- Canonical embedding `ℕ → SobrifiedCofiniteNat` (`n ↦ some n`). -/
def of : ℕ → SobrifiedCofiniteNat := Option.some

/-- The adjoined sobrification point `∞ : SobrifiedCofiniteNat` (`none`). -/
def infty : SobrifiedCofiniteNat := Option.none

theorem of_injective : Function.Injective of :=
  Option.some_injective ℕ

theorem of_ne_infty (n : ℕ) : of n ≠ infty :=
  Option.some_ne_none n

theorem infty_notMem_range_of : infty ∉ Set.range of := by
  rintro ⟨n, hn⟩
  exact of_ne_infty n hn

end SobrifiedCofiniteNat

/-- The closed-set family of `SobrifiedCofiniteNat`: `Set.univ` together with all finite sets
contained in `Set.range SobrifiedCofiniteNat.of`. -/
def sobrifiedClosedFamily : Set (Set SobrifiedCofiniteNat) :=
  { C | C = Set.univ ∨ ∃ s : Finset ℕ, C = SobrifiedCofiniteNat.of '' (s : Set ℕ) }

/-- The sobrified cofinite topology on `SobrifiedCofiniteNat` (Section 3.4). -/
instance instTopologicalSpaceSobrifiedCofiniteNat :
    TopologicalSpace SobrifiedCofiniteNat where
  IsOpen U := Uᶜ ∈ sobrifiedClosedFamily
  isOpen_univ := by
    rw [compl_univ]
    exact Or.inr ⟨∅, by simp⟩
  isOpen_inter U V hU hV := by
    rw [compl_inter]
    rcases hU with hU' | ⟨s₁, hU'⟩
    · exact Or.inl (by rw [hU', univ_union])
    · rcases hV with hV' | ⟨s₂, hV'⟩
      · exact Or.inl (by rw [hV', union_univ])
      · classical
        refine Or.inr ⟨s₁ ∪ s₂, ?_⟩
        rw [hU', hV', Finset.coe_union, image_union]
  isOpen_sUnion F hF := by
    rw [compl_sUnion]
    by_cases hall : ∀ U ∈ F, Uᶜ = Set.univ
    · left
      ext x
      simp only [mem_univ, iff_true, mem_sInter]
      rintro _ ⟨U, hUF, rfl⟩
      rw [hall U hUF]
      trivial
    · push Not at hall
      obtain ⟨U₀, hU₀F, hU₀_ne⟩ := hall
      rcases hF U₀ hU₀F with hU₀' | ⟨s₀, hU₀'⟩
      · exact False.elim (hU₀_ne hU₀')
      · right
        classical
        let t : Finset ℕ := s₀.filter fun n ↦ SobrifiedCofiniteNat.of n ∈ ⋂₀ (compl '' F)
        refine ⟨t, ?_⟩
        ext x
        simp only [t, Finset.coe_filter]
        constructor
        · intro hx
          have hx₀ : x ∈ SobrifiedCofiniteNat.of '' (s₀ : Set ℕ) := by
            rw [← hU₀']
            exact mem_sInter.mp hx U₀ᶜ ⟨U₀, hU₀F, rfl⟩
          obtain ⟨n, hn, rfl⟩ := hx₀
          exact ⟨n, ⟨hn, hx⟩, rfl⟩
        · rintro ⟨n, ⟨_, hx⟩, rfl⟩
          exact hx

theorem isClosed_sobrifiedCofiniteNat_iff (C : Set SobrifiedCofiniteNat) :
    IsClosed C ↔ C = Set.univ ∨ ∃ s : Finset ℕ, C = SobrifiedCofiniteNat.of '' (s : Set ℕ) := by
  rw [← isOpen_compl_iff]
  change Cᶜᶜ ∈ sobrifiedClosedFamily ↔ _
  rw [compl_compl]
  rfl

/-- Section 3.4: `CofiniteTopology ℕ` and its sobrification `SobrifiedCofiniteNat` have
order-isomorphic closed-set lattices. -/
noncomputable def cofiniteClosedsOrderIsoSobrified :
    Closeds (CofiniteTopology ℕ) ≃o Closeds SobrifiedCofiniteNat := by
  classical
  let toFun : Closeds (CofiniteTopology ℕ) → Closeds SobrifiedCofiniteNat := fun C ↦
    if h : C = ⊤ then ⊤
    else
      have hne : (C : Set (CofiniteTopology ℕ)) ≠ Set.univ := fun huniv ↦ h (Closeds.ext huniv)
      have hfinC : (C : Set (CofiniteTopology ℕ)).Finite :=
        (CofiniteTopology.isClosed_iff.mp C.isClosed).resolve_left hne
      have hfinN : (CofiniteTopology.of ⁻¹' (C : Set (CofiniteTopology ℕ))).Finite :=
        hfinC.preimage CofiniteTopology.of.injective.injOn
      ⟨SobrifiedCofiniteNat.of '' (hfinN.toFinset : Set ℕ),
        (isClosed_sobrifiedCofiniteNat_iff _).mpr (Or.inr ⟨_, rfl⟩)⟩
  let invFun : Closeds SobrifiedCofiniteNat → Closeds (CofiniteTopology ℕ) := fun D ↦
    if h : D = ⊤ then ⊤
    else ⟨CofiniteTopology.of ''
        (SobrifiedCofiniteNat.of ⁻¹' (D : Set SobrifiedCofiniteNat)), by
      have hne : (D : Set SobrifiedCofiniteNat) ≠ Set.univ := fun huniv ↦ h (Closeds.ext huniv)
      rw [CofiniteTopology.isClosed_iff]
      right
      rcases (isClosed_sobrifiedCofiniteNat_iff (D : Set SobrifiedCofiniteNat)).mp D.isClosed with
        hD' | ⟨s, hs⟩
      · exact False.elim (hne hD')
      · rw [hs, preimage_image_eq _ SobrifiedCofiniteNat.of_injective]
        exact s.finite_toSet.image CofiniteTopology.of⟩
  have hto_top : ∀ C : Closeds (CofiniteTopology ℕ), C = ⊤ → toFun C = ⊤ := fun C hC ↦ by
    simp [toFun, hC]
  have hto_ne : ∀ C : Closeds (CofiniteTopology ℕ),
      C ≠ ⊤ →
      (toFun C : Set SobrifiedCofiniteNat) =
        SobrifiedCofiniteNat.of '' (CofiniteTopology.of ⁻¹' (C : Set (CofiniteTopology ℕ))) :=
    fun C hC ↦ by simp [toFun, hC]
  have hinv_top : ∀ D : Closeds SobrifiedCofiniteNat, D = ⊤ → invFun D = ⊤ := fun D hD ↦ by
    simp [invFun, hD]
  have hinv_ne : ∀ D : Closeds SobrifiedCofiniteNat,
      D ≠ ⊤ →
      (invFun D : Set (CofiniteTopology ℕ)) =
        CofiniteTopology.of '' (SobrifiedCofiniteNat.of ⁻¹' (D : Set SobrifiedCofiniteNat)) :=
    fun D hD ↦ by simp [invFun, hD]
  have hleft : Function.LeftInverse invFun toFun := by
    intro C
    by_cases hC : C = ⊤
    · rw [hto_top C hC, hinv_top ⊤ rfl, hC]
    · have htoC_ne : toFun C ≠ ⊤ := by
        intro htop
        have huniv : (toFun C : Set SobrifiedCofiniteNat) = Set.univ := congrArg SetLike.coe htop
        rw [hto_ne C hC] at huniv
        have hmem : SobrifiedCofiniteNat.infty ∈ (Set.univ : Set SobrifiedCofiniteNat) := trivial
        rw [← huniv] at hmem
        exact SobrifiedCofiniteNat.infty_notMem_range_of ⟨_, hmem.choose_spec.2⟩
      ext x
      rw [hinv_ne (toFun C) htoC_ne, hto_ne C hC,
        preimage_image_eq _ SobrifiedCofiniteNat.of_injective,
        image_preimage_eq _ CofiniteTopology.of.surjective]
  have hright : Function.RightInverse invFun toFun := by
    intro D
    by_cases hD : D = ⊤
    · rw [hinv_top D hD, hto_top ⊤ rfl, hD]
    · have hD_ne : (D : Set SobrifiedCofiniteNat) ≠ Set.univ := fun huniv ↦ hD (Closeds.ext huniv)
      rcases (isClosed_sobrifiedCofiniteNat_iff (D : Set SobrifiedCofiniteNat)).mp D.isClosed with
        hD' | ⟨s, hs⟩
      · exact False.elim (hD_ne hD')
      · have hinvD_ne : invFun D ≠ ⊤ := by
          intro htop
          have huniv : (invFun D : Set (CofiniteTopology ℕ)) = Set.univ :=
            congrArg SetLike.coe htop
          rw [hinv_ne D hD, hs, preimage_image_eq _ SobrifiedCofiniteNat.of_injective] at huniv
          have hfinU : (Set.univ : Set (CofiniteTopology ℕ)).Finite :=
            huniv ▸ (s.finite_toSet.image CofiniteTopology.of)
          exact Set.infinite_univ (hfinU.preimage CofiniteTopology.of.injective.injOn)
        ext x
        rw [hto_ne (invFun D) hinvD_ne, hinv_ne D hD,
          preimage_image_eq _ CofiniteTopology.of.injective, hs,
          preimage_image_eq _ SobrifiedCofiniteNat.of_injective]
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := by
        intro C₁ C₂
        change toFun C₁ ≤ toFun C₂ ↔ C₁ ≤ C₂
        by_cases h₂ : C₂ = ⊤
        · subst h₂
          rw [hto_top ⊤ rfl]
          simp
        · by_cases h₁ : C₁ = ⊤
          · subst h₁
            rw [hto_top ⊤ rfl]
            constructor
            · intro hle
              exfalso
              have hmem : SobrifiedCofiniteNat.infty ∈
                  ((⊤ : Closeds SobrifiedCofiniteNat) : Set SobrifiedCofiniteNat) := trivial
              have hmem' : SobrifiedCofiniteNat.infty ∈
                  (toFun C₂ : Set SobrifiedCofiniteNat) := hle hmem
              rw [hto_ne C₂ h₂] at hmem'
              exact SobrifiedCofiniteNat.infty_notMem_range_of ⟨_, hmem'.choose_spec.2⟩
            · intro hle
              exfalso
              apply h₂
              ext x
              exact iff_of_true (hle trivial) trivial
          · change (toFun C₁ : Set SobrifiedCofiniteNat) ⊆ (toFun C₂ : Set SobrifiedCofiniteNat) ↔
              (C₁ : Set (CofiniteTopology ℕ)) ⊆ (C₂ : Set (CofiniteTopology ℕ))
            rw [hto_ne C₁ h₁, hto_ne C₂ h₂,
              Set.image_subset_image_iff SobrifiedCofiniteNat.of_injective,
              preimage_subset_preimage_iff
                (by rw [CofiniteTopology.of.surjective.range_eq]; exact subset_univ _)] }

/-- Section 3.4: every dense subset of `CofiniteTopology ℕ` is infinite (so the smallest
cardinality of a dense subset is infinite). -/
theorem infinite_of_dense_cofiniteNat {D : Set (CofiniteTopology ℕ)} (hD : Dense D) :
    D.Infinite := by
  intro hfin
  have hDc : IsClosed D :=
    CofiniteTopology.isClosed_iff.mpr (Or.inr hfin)
  have huniv : D = Set.univ := by
    rw [← hDc.closure_eq]
    exact hD.closure_eq
  have hfinU : (Set.univ : Set (CofiniteTopology ℕ)).Finite := huniv ▸ hfin
  exact Set.infinite_univ (hfinU.preimage CofiniteTopology.of.injective.injOn)

/-- Section 3.4: in the sobrification `SobrifiedCofiniteNat`, the singleton `{∞}` is dense. -/
theorem dense_singleton_infty_sobrifiedCofiniteNat :
    Dense ({SobrifiedCofiniteNat.infty} : Set SobrifiedCofiniteNat) := by
  rw [dense_iff_closure_eq]
  rcases (isClosed_sobrifiedCofiniteNat_iff
    (closure ({SobrifiedCofiniteNat.infty} : Set SobrifiedCofiniteNat))).mp
    isClosed_closure with hcl | ⟨s, hs⟩
  · exact hcl
  · exfalso
    have hmem : SobrifiedCofiniteNat.infty ∈
        closure ({SobrifiedCofiniteNat.infty} : Set SobrifiedCofiniteNat) :=
      subset_closure (mem_singleton SobrifiedCofiniteNat.infty)
    rw [hs] at hmem
    exact SobrifiedCofiniteNat.infty_notMem_range_of ⟨_, hmem.choose_spec.2⟩

end LatticeInvariance

end

end Papers.arxiv_1712_08739
