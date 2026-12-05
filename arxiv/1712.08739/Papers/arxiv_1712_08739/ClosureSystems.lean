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

public import Mathlib.Order.Closure
public import Mathlib.Topology.DiscreteSubset

import Mathlib.Data.Fintype.Card
import Mathlib.Order.Zorn

/-!
# Closure Systems, Separating Chains, and Well-Founded Generating Subsets

This module formalizes Section 2 (`\label{sec:proof}`) preliminaries and foundational lemmas for
closure systems `(E, φ)` modeled via `φ : ClosureOperator (Set E)` from `arXiv:1712.08739v6`:

- Independent and generating subsets (`IsIndependent`, `IsGenerating`), induced closure operators on
  subsets (`inducedClosure`), topological closure operators (`IsTopologicalClosure`), and their
  equivalences with `IsDiscrete`, `Dense`, and subspace topologies (`Topology.closureOperator`).
- Separating descending chains of closed sets (`IsSeparatingChain`) and the equivalence between
  infinite independent sets and infinite separating chains in induced closures
  (`exists_infinite_isIndependent_iff_exists_induced_separatingChain`, Lemma 1,
  `\label{independent}`).
- Specialization to topological closure operators
  (`IsTopologicalClosure.exists_separatingChain_of_infinite_isIndependent`, Remark 2,
  `\label{remark1}`) and the non-topological powerset-union counterexample on `Set ℕ`
  (`powersetNatClosure`, `powersetNatClosure_no_infinite_separatingChain`, Remark 3,
  `\label{remark2}`).
- The specialization preorder `specializationPreorder φ` and existence of a generating subset `D`
  whose finitely generated initial segments are well-founded
  (`exists_isGenerating_wellFounded_finset_lowerClosure`, Lemma 2, `\label{cofinality1}`).

## Main declarations

- `IsIndependent`, `IsGenerating`, `inducedClosure`, `IsTopologicalClosure`
- `IsSeparatingChain`, `exists_infinite_isIndependent_iff_exists_induced_separatingChain`
- `IsTopologicalClosure.exists_separatingChain_of_infinite_isIndependent`, `powersetNatClosure`,
  `powersetNatClosure_no_nontrivial_separatingChain`
- `specializationPreorder`, `wellFounded_finset_lowerClosure`, `exists_wellFounded_isCofinal`,
  `exists_isGenerating_wellFounded_finset_lowerClosure`

## Source correspondence

- `NewFinalCharacterization-no-infinite-22-09-2023.tex` (`arXiv:1712.08739v6`): Section 2
  (`\label{sec:proof}`), Lemma 1 (`\label{independent}`), Remark 2 (`\label{remark1}`),
  Remark 3 (`\label{remark2}`), and Lemma 2 (`\label{cofinality1}`).
-/

public section

open Set Topology

namespace Papers.arxiv_1712_08739

section ClosureDefinitions

variable {E : Type*} (φ : ClosureOperator (Set E))

/-- A subset `C` of a closure system `(E, φ)` is *independent* if `x ∉ φ (C \ {x})` for every
`x ∈ C`. -/
def IsIndependent (C : Set E) : Prop :=
  ∀ x ∈ C, x ∉ φ (C \ {x})

theorem isIndependent_def (C : Set E) :
    IsIndependent φ C = ∀ x ∈ C, x ∉ φ (C \ {x}) := by
  unfold IsIndependent
  rfl

@[simp]
theorem isIndependent_empty : IsIndependent φ ∅ := by
  intro x hx
  exact False.elim hx

theorem IsIndependent.mono {C D : Set E} (hD : IsIndependent φ D) (hCD : C ⊆ D) :
    IsIndependent φ C := by
  intro x hx hxφ
  have hsub : C \ {x} ⊆ D \ {x} := sdiff_subset_sdiff_left hCD
  exact hD x (hCD hx) (φ.monotone hsub hxφ)

/-- A subset `C` of a closure system `(E, φ)` is *generating* if `φ C = Set.univ`. -/
def IsGenerating (C : Set E) : Prop :=
  φ C = Set.univ

theorem isGenerating_def (C : Set E) : IsGenerating φ C = (φ C = Set.univ) := by
  unfold IsGenerating
  rfl

/-- The closure operator `φ_{\restriction E'}` induced by `φ : ClosureOperator (Set E)` on a
subset `E' : Set E`, sending `X : Set E'` to `Subtype.val ⁻¹' φ (Subtype.val '' X)`. -/
def inducedClosure (E' : Set E) : ClosureOperator (Set E') where
  toFun X := Subtype.val ⁻¹' φ (Subtype.val '' X)
  monotone' X Y hXY := preimage_mono (φ.monotone (image_mono hXY))
  le_closure' X x hx := φ.le_closure (Subtype.val '' X) (mem_image_of_mem Subtype.val hx)
  idempotent' X := by
    apply Subset.antisymm
    · intro x hx
      have hsub : Subtype.val '' ((Subtype.val : E' → E) ⁻¹' φ (Subtype.val '' X)) ⊆
          φ (Subtype.val '' X) := by
        rw [Subtype.image_preimage_coe]
        exact inter_subset_right
      have hx' : x ∈ Subtype.val ⁻¹' φ (φ (Subtype.val '' X)) := φ.monotone hsub hx
      rw [mem_preimage, φ.idempotent] at hx'
      exact hx'
    · intro x hx
      have hsub : Subtype.val '' X ⊆
          Subtype.val '' ((Subtype.val : E' → E) ⁻¹' φ (Subtype.val '' X)) := by
        intro y hy
        rcases hy with ⟨z, hz, rfl⟩
        refine ⟨z, ?_, rfl⟩
        exact φ.le_closure (Subtype.val '' X) (mem_image_of_mem Subtype.val hz)
      exact φ.monotone hsub hx

@[simp]
theorem inducedClosure_apply (E' : Set E) (X : Set E') :
    inducedClosure φ E' X = Subtype.val ⁻¹' φ (Subtype.val '' X) := by
  unfold inducedClosure
  rfl

theorem image_val_inducedClosure (E' : Set E) (X : Set E') :
    Subtype.val '' (inducedClosure φ E' X) = φ (Subtype.val '' X) ∩ E' := by
  rw [inducedClosure_apply, Subtype.image_preimage_coe, inter_comm]

theorem inducedClosure_isClosed_iff (E' : Set E) (X : Set E') :
    (inducedClosure φ E').IsClosed X ↔ Subtype.val ⁻¹' φ (Subtype.val '' X) = X :=
  (inducedClosure φ E').isClosed_iff

theorem isIndependent_inducedClosure_iff {E' : Set E} {X : Set E'} :
    IsIndependent (inducedClosure φ E') X ↔ IsIndependent φ (Subtype.val '' X) := by
  constructor
  · intro hX y hy hyφ
    rcases hy with ⟨x, hx, rfl⟩
    have hdiff : Subtype.val '' (X \ {x}) = (Subtype.val '' X) \ {x.1} := by
      rw [Set.image_sdiff Subtype.val_injective, Set.image_singleton]
    apply hX x hx
    rw [inducedClosure_apply, mem_preimage, hdiff]
    exact hyφ
  · intro hX x hx hxφ
    have hdiff : Subtype.val '' (X \ {x}) = (Subtype.val '' X) \ {x.1} := by
      rw [Set.image_sdiff Subtype.val_injective, Set.image_singleton]
    rw [inducedClosure_apply, mem_preimage, hdiff] at hxφ
    exact hX x.1 (mem_image_of_mem Subtype.val hx) hxφ

/-- A closure operator `φ : ClosureOperator (Set E)` is *topological* if it preserves finite
unions (the empty union `∅` and binary unions `A ∪ B`). -/
def IsTopologicalClosure : Prop :=
  φ ∅ = ∅ ∧ ∀ A B : Set E, φ (A ∪ B) = φ A ∪ φ B

theorem isTopologicalClosure_def :
    IsTopologicalClosure φ = (φ ∅ = ∅ ∧ ∀ A B : Set E, φ (A ∪ B) = φ A ∪ φ B) := by
  unfold IsTopologicalClosure
  rfl

@[simp]
theorem IsTopologicalClosure.empty (hφ : IsTopologicalClosure φ) : φ ∅ = ∅ := hφ.1

theorem IsTopologicalClosure.union (hφ : IsTopologicalClosure φ) (A B : Set E) :
    φ (A ∪ B) = φ A ∪ φ B := hφ.2 A B

theorem IsTopologicalClosure.biUnion_finset {ι : Type*} (hφ : IsTopologicalClosure φ)
    (s : Finset ι) (f : ι → Set E) :
    φ (⋃ i ∈ s, f i) = ⋃ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hφ.empty]
  | @insert a s ha ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    rw [hφ.union, ih]

theorem IsTopologicalClosure.inducedClosure (hφ : IsTopologicalClosure φ) (E' : Set E) :
    IsTopologicalClosure (inducedClosure φ E') := by
  refine ⟨?_, fun A B ↦ ?_⟩
  · ext x
    simp [inducedClosure_apply, hφ.empty]
  · ext x
    simp [inducedClosure_apply, image_union, hφ.union]

end ClosureDefinitions

section TopologicalBridges

variable {E : Type*} [TopologicalSpace E]

/-- The Kuratowski closure operator `Topology.closureOperator E` is topological. -/
theorem isTopologicalClosure_topology_closureOperator :
    IsTopologicalClosure (Topology.closureOperator E) :=
  ⟨closure_empty, @closure_union E _⟩

/-- In a topological space, independent sets for `Topology.closureOperator E` are precisely
discrete subsets (`IsDiscrete`). -/
theorem isIndependent_topology_closureOperator_iff {X : Set E} :
    IsIndependent (Topology.closureOperator E) X ↔ IsDiscrete X := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  constructor
  · intro hX x hx
    refine ⟨(closure (X \ {x}))ᶜ, isClosed_closure.isOpen_compl, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hyc, hyX⟩
      by_contra hyx
      exact hyc (subset_closure ⟨hyX, hyx⟩)
    · intro hyx
      rw [hyx]
      exact ⟨hX x hx, hx⟩
  · intro hX x hx hxcl
    obtain ⟨U, hUo, hUX⟩ := hX x hx
    have hsub : X \ {x} ⊆ Uᶜ := by
      intro y ⟨hyX, hyx⟩ hyU
      have : y ∈ U ∩ X := ⟨hyU, hyX⟩
      rw [hUX, mem_singleton_iff] at this
      exact hyx this
    have hxU : x ∈ U := by
      have : x ∈ ({x} : Set E) := mem_singleton x
      rw [← hUX] at this
      exact this.1
    exact hUo.isClosed_compl.closure_subset_iff.mpr hsub hxcl hxU

/-- In a topological space, generating sets for `Topology.closureOperator E` are precisely dense
subsets (`Dense`). -/
theorem isGenerating_topology_closureOperator_iff {X : Set E} :
    IsGenerating (Topology.closureOperator E) X ↔ Dense X := by
  rw [isGenerating_def, Topology.closureOperator_apply, dense_iff_closure_eq]

/-- The induced closure of `Topology.closureOperator E` on `S : Set E` coincides with
`Topology.closureOperator S` for the subspace topology. -/
theorem inducedClosure_topology_closureOperator (S : Set E) :
    inducedClosure (Topology.closureOperator E) S = Topology.closureOperator S := by
  ext X x
  simp [inducedClosure_apply, Topology.closureOperator_apply, closure_subtype]

end TopologicalBridges

section SeparatingChains

variable {E : Type*} (φ : ClosureOperator (Set E))

/-- A non-empty chain `ℐ` of closed subsets of `(E, φ)` is *separating* if for every
`I ∈ ℐ \ {⋃₀ ℐ}` and every finite subset `F ⊆ ⋃₀ ℐ \ I`, there exists `J ∈ ℐ` such that
`I ⊈ φ (F ∪ J)`. -/
def IsSeparatingChain (ℐ : Set (Set E)) : Prop :=
  ℐ.Nonempty ∧
  IsChain (· ⊆ ·) ℐ ∧
  (∀ I ∈ ℐ, φ.IsClosed I) ∧
  ∀ I ∈ ℐ, I ≠ ⋃₀ ℐ → ∀ F : Finset E, (↑F : Set E) ⊆ ⋃₀ ℐ \ I → ∃ J ∈ ℐ, ¬ (I ⊆ φ (↑F ∪ J))

/-- Unfolding lemma for `IsSeparatingChain`. -/
theorem isSeparatingChain_def {ℐ : Set (Set E)} :
    IsSeparatingChain φ ℐ ↔
      ℐ.Nonempty ∧
      IsChain (· ⊆ ·) ℐ ∧
      (∀ I ∈ ℐ, φ.IsClosed I) ∧
      ∀ I ∈ ℐ, I ≠ ⋃₀ ℐ → ∀ F : Finset E, (↑F : Set E) ⊆ ⋃₀ ℐ \ I → ∃ J ∈ ℐ, ¬ (I ⊆ φ (↑F ∪ J)) :=
  Iff.rfl

/-- Forward direction of Lemma 1 (`\label{independent}`): if `X : Set E` is an infinite
independent set in `(E, φ)`, then on `E' = Set.range e` (for an enumeration `e : ℕ ↪ E` of a
countable subset of `X`), the sets `I n = inducedClosure φ E' {k | ∃ m ≥ n, e m = k.1}` form an
infinite separating chain of closed sets. -/
theorem exists_infinite_isSeparatingChain_of_infinite_isIndependent
    {X : Set E} (hXinf : X.Infinite) (hXind : IsIndependent φ X) :
    ∃ (E' : Set E) (ℐ : Set (Set E')), ℐ.Infinite ∧ IsSeparatingChain (inducedClosure φ E') ℐ := by
  let e : ℕ ↪ E := (hXinf.natEmbedding X).trans (Function.Embedding.subtype _)
  have he_mem : ∀ n : ℕ, e n ∈ X := fun n ↦ (hXinf.natEmbedding X n).2
  let E' : Set E := Set.range e
  let φ' := inducedClosure φ E'
  let I : ℕ → Set E' := fun n ↦ φ' {k : E' | ∃ m : ℕ, n ≤ m ∧ e m = k.1}
  let ℐ : Set (Set E') := Set.range I
  have hI_anti : Antitone I := by
    intro m n hmn
    apply φ'.monotone
    rintro k ⟨r, hnr, hr⟩
    exact ⟨r, hmn.trans hnr, hr⟩
  have hI0 : I 0 = Set.univ := by
    apply Subset.antisymm (subset_univ _)
    rintro ⟨y, m, rfl⟩ -
    exact φ'.le_closure _ ⟨m, Nat.zero_le m, rfl⟩
  have hsUnion : ⋃₀ ℐ = Set.univ := by
    apply Subset.antisymm (subset_univ _)
    intro k hk
    exact mem_sUnion.mpr ⟨I 0, ⟨0, rfl⟩, hI0 ▸ hk⟩
  have hx_mem_I : ∀ n : ℕ, (⟨e n, ⟨n, rfl⟩⟩ : E') ∈ I n := fun n ↦
    φ'.le_closure _ ⟨n, le_rfl, rfl⟩
  have hx_not_mem_I_succ : ∀ n : ℕ, (⟨e n, ⟨n, rfl⟩⟩ : E') ∉ I (n + 1) := by
    intro n hmem
    have hsub : Subtype.val '' {k : E' | ∃ m : ℕ, n + 1 ≤ m ∧ e m = k.1} ⊆ X \ {e n} := by
      rintro y ⟨⟨z, hz⟩, ⟨m, hnm, rfl⟩, rfl⟩
      refine ⟨he_mem m, ?_⟩
      simp only [mem_singleton_iff]
      intro heq
      have : m = n := e.injective heq
      omega
    exact hXind (e n) (he_mem n) (φ.monotone hsub hmem)
  have hI_inj : Function.Injective I := by
    intro m n hmn
    by_contra hne
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hle : I n ⊆ I (m + 1) := hI_anti (Nat.succ_le_of_lt hlt)
      have hmem : (⟨e m, ⟨m, rfl⟩⟩ : E') ∈ I m := hx_mem_I m
      rw [hmn] at hmem
      exact hx_not_mem_I_succ m (hle hmem)
    · exact hne rfl
    · have hle : I m ⊆ I (n + 1) := hI_anti (Nat.succ_le_of_lt hgt)
      have hmem : (⟨e n, ⟨n, rfl⟩⟩ : E') ∈ I n := hx_mem_I n
      rw [← hmn] at hmem
      exact hx_not_mem_I_succ n (hle hmem)
  refine ⟨E', ℐ, Set.infinite_range_of_injective hI_inj, ?_⟩
  refine ⟨⟨I 0, 0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    rcases le_total m n with hmn | hnm
    · exact Or.inr (hI_anti hmn)
    · exact Or.inl (hI_anti hnm)
  · rintro _ ⟨n, rfl⟩
    exact φ'.isClosed_closure _
  · rintro _ ⟨n, rfl⟩ _ F hs
    refine ⟨I (n + 1), ⟨n + 1, rfl⟩, fun hsub ↦ ?_⟩
    have hxn : (⟨e n, ⟨n, rfl⟩⟩ : E') ∈ φ' (↑F ∪ I (n + 1)) := hsub (hx_mem_I n)
    have hsub1 : Subtype.val '' (↑F ∪ I (n + 1)) ⊆ X \ {e n} := by
      rintro y ⟨k, hk, rfl⟩
      rcases k with ⟨_, ⟨m, rfl⟩⟩
      refine ⟨he_mem m, ?_⟩
      simp only [mem_singleton_iff]
      intro heq
      have hmn : m = n := e.injective heq
      subst hmn
      rcases hk with hkF | hkJ
      · exact False.elim ((hs hkF).2 (hx_mem_I m))
      · exact hx_not_mem_I_succ m hkJ
    exact hXind (e n) (he_mem n) (φ.monotone hsub1 hxn)

private theorem separatingChain_step {E : Type*} (φ' : ClosureOperator (Set E))
    (ℐ : Set (Set E)) (hchain : IsChain (· ⊆ ·) ℐ)
    (hsep : ∀ I ∈ ℐ, I ≠ ⋃₀ ℐ → ∀ F : Finset E, (↑F : Set E) ⊆ ⋃₀ ℐ \ I →
      ∃ J ∈ ℐ, ¬ (I ⊆ φ' (↑F ∪ J)))
    (s : Finset E) (I : Set E) (hI_mem : I ∈ ℐ) (hI_ne : I ≠ ⋃₀ ℐ)
    (hs : (↑s : Set E) ⊆ ⋃₀ ℐ \ I) :
    ∃ q : E × Set E, q.2 ∈ ℐ ∧ q.2 ≠ ⋃₀ ℐ ∧ q.2 ⊂ I ∧ q.1 ∈ I \ φ' (↑s ∪ q.2) := by
  obtain ⟨J, hJ_mem, hnot_sub⟩ := hsep I hI_mem hI_ne s hs
  obtain ⟨z, hzI, hz_not_φ⟩ := not_subset.mp hnot_sub
  have hI_not_J : ¬ (I ⊆ J) := fun hIJ ↦
    hz_not_φ (φ'.monotone (subset_union_of_subset_right hIJ _) (φ'.le_closure I hzI))
  have hJ_ssub_I : J ⊂ I := by
    rcases hchain.total hJ_mem hI_mem with hJI | hIJ
    · exact ssubset_of_subset_of_ne hJI fun heq ↦ hI_not_J (heq ▸ Subset.rfl)
    · exact False.elim (hI_not_J hIJ)
  have hJ_ne : J ≠ ⋃₀ ℐ := fun heq ↦ hI_not_J (heq ▸ subset_sUnion_of_mem hI_mem)
  exact ⟨⟨z, J⟩, hJ_mem, hJ_ne, hJ_ssub_I, hzI, hz_not_φ⟩

private structure SepState (E : Type*) (ℐ : Set (Set E)) where
  pt : E
  set : Set E
  hist : Finset E
  mem : set ∈ ℐ
  ne : set ≠ ⋃₀ ℐ
  histSub : (↑hist : Set E) ⊆ ⋃₀ ℐ \ set

private noncomputable def separatingChoice {E : Type*} (φ' : ClosureOperator (Set E))
    (ℐ : Set (Set E)) (hchain : IsChain (· ⊆ ·) ℐ)
    (hsep : ∀ I ∈ ℐ, I ≠ ⋃₀ ℐ → ∀ F : Finset E, (↑F : Set E) ⊆ ⋃₀ ℐ \ I →
      ∃ J ∈ ℐ, ¬ (I ⊆ φ' (↑F ∪ J)))
    (st : SepState E ℐ) : E × Set E :=
  Classical.choose (separatingChain_step φ' ℐ hchain hsep st.hist st.set st.mem st.ne st.histSub)

private theorem separatingChoice_spec {E : Type*} (φ' : ClosureOperator (Set E))
    (ℐ : Set (Set E)) (hchain : IsChain (· ⊆ ·) ℐ)
    (hsep : ∀ I ∈ ℐ, I ≠ ⋃₀ ℐ → ∀ F : Finset E, (↑F : Set E) ⊆ ⋃₀ ℐ \ I →
      ∃ J ∈ ℐ, ¬ (I ⊆ φ' (↑F ∪ J)))
    (st : SepState E ℐ) :
    let q := separatingChoice φ' ℐ hchain hsep st
    q.2 ∈ ℐ ∧ q.2 ≠ ⋃₀ ℐ ∧ q.2 ⊂ st.set ∧ q.1 ∈ st.set \ φ' (↑st.hist ∪ q.2) :=
  Classical.choose_spec
    (separatingChain_step φ' ℐ hchain hsep st.hist st.set st.mem st.ne st.histSub)

private noncomputable def separatingNext {E : Type*} (φ' : ClosureOperator (Set E))
    (ℐ : Set (Set E)) (hchain : IsChain (· ⊆ ·) ℐ)
    (hsep : ∀ I ∈ ℐ, I ≠ ⋃₀ ℐ → ∀ F : Finset E, (↑F : Set E) ⊆ ⋃₀ ℐ \ I →
      ∃ J ∈ ℐ, ¬ (I ⊆ φ' (↑F ∪ J)))
    (st : SepState E ℐ) : SepState E ℐ := by
  classical
  have hq := separatingChoice_spec φ' ℐ hchain hsep st
  refine ⟨(separatingChoice φ' ℐ hchain hsep st).1,
    (separatingChoice φ' ℐ hchain hsep st).2,
    insert (separatingChoice φ' ℐ hchain hsep st).1 st.hist,
    hq.1, hq.2.1, ?_⟩
  intro y hy
  simp only [Finset.coe_insert, mem_insert_iff] at hy
  rcases hy with rfl | hy'
  · refine ⟨mem_sUnion_of_mem hq.2.2.2.1 st.mem, fun hqJ ↦ hq.2.2.2.2 ?_⟩
    exact φ'.le_closure _ (Or.inr hqJ)
  · have hyprev := st.histSub hy'
    exact ⟨hyprev.1, fun hyJ ↦ hyprev.2 (hq.2.2.1.1 hyJ)⟩

private theorem separatingNext_spec {E : Type*} (φ' : ClosureOperator (Set E))
    (ℐ : Set (Set E)) (hchain : IsChain (· ⊆ ·) ℐ)
    (hsep : ∀ I ∈ ℐ, I ≠ ⋃₀ ℐ → ∀ F : Finset E, (↑F : Set E) ⊆ ⋃₀ ℐ \ I →
      ∃ J ∈ ℐ, ¬ (I ⊆ φ' (↑F ∪ J)))
    (st : SepState E ℐ) :
    (separatingNext φ' ℐ hchain hsep st).set ⊂ st.set ∧
    (separatingNext φ' ℐ hchain hsep st).pt ∈
      st.set \ φ' (↑st.hist ∪ (separatingNext φ' ℐ hchain hsep st).set) ∧
    ∀ y : E, y ∈ (separatingNext φ' ℐ hchain hsep st).hist ↔
      y = (separatingNext φ' ℐ hchain hsep st).pt ∨ y ∈ st.hist := by
  have hq := separatingChoice_spec φ' ℐ hchain hsep st
  refine ⟨hq.2.2.1, hq.2.2.2, fun y ↦ ?_⟩
  unfold separatingNext
  simp

/-- Converse direction of Lemma 1 (`\label{independent}`): if `(E', φ')` admits an infinite
separating chain `ℐ` of closed sets, then `(E, φ)` contains an infinite independent set. -/
theorem exists_infinite_isIndependent_of_exists_induced_separatingChain
    {E' : Set E} {ℐ : Set (Set E')} (hℐinf : ℐ.Infinite)
    (hℐsep : IsSeparatingChain (inducedClosure φ E') ℐ) :
    ∃ X : Set E, X.Infinite ∧ IsIndependent φ X := by
  classical
  let φ' := inducedClosure φ E'
  rcases hℐsep with ⟨_, hchain, _, hsep⟩
  have hex0 : ∃ I0 ∈ ℐ, I0 ≠ ⋃₀ ℐ := by
    by_contra! hall
    have hsub : ℐ ⊆ {⋃₀ ℐ} := fun I hI ↦ mem_singleton_iff.mpr (hall I hI)
    exact hℐinf ((Set.finite_singleton _).subset hsub)
  obtain ⟨I0, hI0_mem, hI0_ne⟩ := hex0
  have hI0_ssub : I0 ⊂ ⋃₀ ℐ := ssubset_of_subset_of_ne (subset_sUnion_of_mem hI0_mem) hI0_ne
  obtain ⟨x0, hx0_sUnion, hx0_not_I0⟩ := exists_of_ssubset hI0_ssub
  let st0 : SepState E' ℐ := ⟨x0, I0, {x0}, hI0_mem, hI0_ne, by simp [hx0_sUnion, hx0_not_I0]⟩
  let seq : ℕ → SepState E' ℐ := fun n ↦ Nat.rec st0 (fun _ ↦ separatingNext φ' ℐ hchain hsep) n
  have hI_ssub : ∀ n : ℕ, (seq (n + 1)).set ⊂ (seq n).set := fun n ↦
    (separatingNext_spec φ' ℐ hchain hsep (seq n)).1
  have hI_anti_lt : ∀ {m n : ℕ}, m < n → (seq n).set ⊂ (seq m).set := by
    intro m n hmn
    induction hmn with
    | refl => exact hI_ssub m
    | step _ ih => exact (hI_ssub _).trans ih
  have hx_mem_prev : ∀ n : ℕ, (seq (n + 1)).pt ∈ (seq n).set := fun n ↦
    (separatingNext_spec φ' ℐ hchain hsep (seq n)).2.1.1
  have hx_not_mem_φ : ∀ n : ℕ,
      (seq (n + 1)).pt ∉ φ' (↑(seq n).hist ∪ (seq (n + 1)).set) := fun n ↦
    (separatingNext_spec φ' ℐ hchain hsep (seq n)).2.1.2
  have hs_eq : ∀ n : ℕ, (↑(seq n).hist : Set E') = {y | ∃ k ≤ n, (seq k).pt = y} := by
    intro n
    induction n with
    | zero =>
      ext y
      simp [seq, st0]
    | succ n ih =>
      ext y
      have hmem_iff := (separatingNext_spec φ' ℐ hchain hsep (seq n)).2.2 y
      rw [Finset.mem_coe, hmem_iff, ← Finset.mem_coe, ih]
      simp only [mem_ofPred_eq]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨n + 1, le_rfl, rfl⟩
        · exact ⟨k, Nat.le_succ_of_le hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.of_le_succ hk with hle | rfl
        · exact Or.inr ⟨k, hle, rfl⟩
        · exact Or.inl rfl
  let x : ℕ → E' := fun n ↦ (seq (n + 1)).pt
  have hx_inj : Function.Injective x := by
    intro m n hmn
    by_contra hne
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hmem : x n ∈ (seq (m + 1)).set := by
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
        · dsimp only [x]
          rw [show m + 1 = n by omega]
          exact hx_mem_prev n
        · exact (hI_anti_lt hlt').1 (hx_mem_prev n)
      rw [← hmn] at hmem
      exact hx_not_mem_φ m (φ'.le_closure _ (Or.inr hmem))
    · exact hne rfl
    · have hmem : x m ∈ (seq (n + 1)).set := by
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
        · dsimp only [x]
          rw [show n + 1 = m by omega]
          exact hx_mem_prev m
        · exact (hI_anti_lt hlt').1 (hx_mem_prev m)
      rw [hmn] at hmem
      exact hx_not_mem_φ n (φ'.le_closure _ (Or.inr hmem))
  have hx_ind : IsIndependent φ' (Set.range x) := by
    rintro _ ⟨n, rfl⟩ hmem
    have hsub : Set.range x \ {x n} ⊆ ↑(seq n).hist ∪ (seq (n + 1)).set := by
      rintro y ⟨⟨k, rfl⟩, hne⟩
      rcases lt_trichotomy k n with hlt | rfl | hgt
      · left
        rw [hs_eq]
        exact ⟨k + 1, Nat.succ_le_of_lt hlt, rfl⟩
      · exact False.elim (hne rfl)
      · right
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
        · dsimp only [x]
          rw [show n + 1 = k by omega]
          exact hx_mem_prev k
        · exact (hI_anti_lt hlt').1 (hx_mem_prev k)
    exact hx_not_mem_φ n (φ'.monotone hsub hmem)
  refine ⟨Subtype.val '' Set.range x, ?_, (isIndependent_inducedClosure_iff φ).mp hx_ind⟩
  exact (Set.infinite_range_of_injective hx_inj).image Subtype.val_injective.injOn

/-- Lemma 1 (`\label{independent}`): a closure system `(E, φ)` contains an infinite independent
set if and only if `E` contains a subset `E'` whose induced closure contains an infinite
separating chain of closed sets. -/
theorem exists_infinite_isIndependent_iff_exists_induced_separatingChain :
    (∃ X : Set E, X.Infinite ∧ IsIndependent φ X) ↔
      ∃ (E' : Set E) (ℐ : Set (Set E')),
        ℐ.Infinite ∧ IsSeparatingChain (inducedClosure φ E') ℐ :=
  ⟨fun ⟨_, hXinf, hXind⟩ ↦
      exists_infinite_isSeparatingChain_of_infinite_isIndependent φ hXinf hXind,
   fun ⟨_, _, hℐinf, hℐsep⟩ ↦
     exists_infinite_isIndependent_of_exists_induced_separatingChain φ hℐinf hℐsep⟩

/-- Remark 2 (`\label{remark1}`): when `φ` is topological, if `(E, φ)` contains an infinite
independent set then `(E, φ)` itself (taking `E' = Set.univ`) contains an infinite separating
chain of closed sets. -/
theorem IsTopologicalClosure.exists_separatingChain_of_infinite_isIndependent
    (hφ : IsTopologicalClosure φ) {X : Set E} (hXinf : X.Infinite) (hXind : IsIndependent φ X) :
    ∃ ℐ : Set (Set E), ℐ.Infinite ∧ IsSeparatingChain φ ℐ := by
  let e : ℕ ↪ E := (hXinf.natEmbedding X).trans (Function.Embedding.subtype _)
  have he_mem : ∀ n : ℕ, e n ∈ X := fun n ↦ (hXinf.natEmbedding X n).2
  let I : ℕ → Set E := fun n ↦ φ (Set.range e \ {e i | i < n})
  let ℐ : Set (Set E) := Set.range I
  have hI_anti : Antitone I := by
    intro m n hmn
    apply φ.monotone
    rintro y ⟨hy, hnot⟩
    refine ⟨hy, ?_⟩
    rintro ⟨i, hi, rfl⟩
    exact hnot ⟨i, hi.trans_le hmn, rfl⟩
  have hI0 : I 0 = φ (Set.range e) := by
    dsimp only [I]
    congr 1
    ext y
    simp
  have hsUnion : ⋃₀ ℐ = φ (Set.range e) := by
    apply Subset.antisymm
    · rintro y ⟨_, ⟨n, rfl⟩, hy⟩
      exact hI0 ▸ hI_anti (Nat.zero_le n) hy
    · intro y hy
      exact mem_sUnion.mpr ⟨I 0, ⟨0, rfl⟩, hI0 ▸ hy⟩
  have hx_mem_I : ∀ n : ℕ, e n ∈ I n := by
    intro n
    apply φ.le_closure
    refine ⟨⟨n, rfl⟩, ?_⟩
    rintro ⟨i, hi, heq⟩
    have : i = n := e.injective heq
    omega
  have hx_not_mem_I_succ : ∀ n : ℕ, e n ∉ I (n + 1) := by
    intro n hmem
    have hsub : Set.range e \ {e i | i < n + 1} ⊆ X \ {e n} := by
      rintro y ⟨⟨m, rfl⟩, hnot⟩
      refine ⟨he_mem m, ?_⟩
      simp only [mem_singleton_iff]
      intro heq
      have : m = n := e.injective heq
      subst this
      exact hnot ⟨m, Nat.lt_succ_self m, rfl⟩
    exact hXind (e n) (he_mem n) (φ.monotone hsub hmem)
  have hI_inj : Function.Injective I := by
    intro m n hmn
    by_contra hne
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hmem : e m ∈ I m := hx_mem_I m
      rw [hmn] at hmem
      exact hx_not_mem_I_succ m (hI_anti (Nat.succ_le_of_lt hlt) hmem)
    · exact hne rfl
    · have hmem : e n ∈ I n := hx_mem_I n
      rw [← hmn] at hmem
      exact hx_not_mem_I_succ n (hI_anti (Nat.succ_le_of_lt hgt) hmem)
  refine ⟨ℐ, Set.infinite_range_of_injective hI_inj, ⟨I 0, 0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    rcases le_total m n with hmn | hnm
    · exact Or.inr (hI_anti hmn)
    · exact Or.inl (hI_anti hnm)
  · rintro _ ⟨n, rfl⟩
    exact φ.isClosed_closure _
  · rintro _ ⟨n, rfl⟩ hne F hF
    have hdecomp : I n ∪ φ (Set.range e \ {e n}) = φ (Set.range e) := by
      dsimp only [I]
      rw [← hφ.union]
      congr 1
      ext y
      simp only [mem_union, mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
      · intro hy
        by_cases hyn : y = e n
        · left
          refine ⟨hy, ?_⟩
          rintro ⟨i, hi, heq⟩
          have : i = n := e.injective (heq.trans hyn)
          omega
        · exact Or.inr ⟨hy, hyn⟩
    have hFsub : (↑F : Set E) ⊆ φ (Set.range e \ {e n}) := by
      intro y hyF
      have hy := hF hyF
      rw [hsUnion] at hy
      have hy' : y ∈ I n ∪ φ (Set.range e \ {e n}) := hdecomp ▸ hy.1
      exact Or.resolve_left hy' hy.2
    refine ⟨I (n + 1), ⟨n + 1, rfl⟩, fun hsub ↦ ?_⟩
    have hxn : e n ∈ φ (↑F ∪ I (n + 1)) := hsub (hx_mem_I n)
    rw [hφ.union, φ.isClosed_closure _ |>.closure_eq] at hxn
    rcases hxn with hxF | hxJ
    · have hsub2 : Set.range e \ {e n} ⊆ X \ {e n} :=
        sdiff_subset_sdiff_left (by rintro _ ⟨m, rfl⟩; exact he_mem m)
      have hcl : φ (Set.range e \ {e n}) ⊆ φ (X \ {e n}) := φ.monotone hsub2
      have hxcl : e n ∈ φ (φ (Set.range e \ {e n})) := φ.monotone hFsub hxF
      rw [φ.idempotent] at hxcl
      exact hXind (e n) (he_mem n) (hcl hxcl)
    · exact hx_not_mem_I_succ n hxJ

end SeparatingChains

section Remark3Counterexample

/-- Remark 3 (`\label{remark2}`): the non-topological closure operator on `Set ℕ` given by
`φ 𝒜 = 𝒫(⋃₀ 𝒜)`. -/
def powersetNatClosure : ClosureOperator (Set (Set ℕ)) where
  toFun 𝒜 := Set.powerset (⋃₀ 𝒜)
  monotone' _ _ h := Set.powerset_mono.mpr (sUnion_mono h)
  le_closure' _ _ hA := subset_sUnion_of_mem hA
  idempotent' 𝒜 := by
    ext B
    simp only [mem_powerset_iff, subset_def]
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ mem_sUnion.mpr ⟨B, fun y hy ↦ h y hy, hx⟩⟩
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp (h x hx)
    exact hC hxC

@[simp]
theorem powersetNatClosure_apply (𝒜 : Set (Set ℕ)) :
    powersetNatClosure 𝒜 = Set.powerset (⋃₀ 𝒜) := by
  unfold powersetNatClosure
  rfl

theorem powersetNatClosure_isClosed_iff {ℐ : Set (Set ℕ)} :
    powersetNatClosure.IsClosed ℐ ↔ ∃ A : Set ℕ, ℐ = Set.powerset A := by
  have hfun : ∀ 𝒜, powersetNatClosure.toFun 𝒜 = Set.powerset (⋃₀ 𝒜) := by
    intro 𝒜
    unfold powersetNatClosure
    rfl
  rw [powersetNatClosure.isClosed_iff, hfun]
  refine ⟨fun h ↦ ⟨⋃₀ ℐ, h.symm⟩, ?_⟩
  rintro ⟨A, rfl⟩
  ext B
  simp only [mem_powerset_iff, subset_def]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ mem_sUnion.mpr ⟨B, fun y hy ↦ h y hy, hx⟩⟩
  obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp (h x hx)
  exact hC hxC

/-- In Remark 3 (`\label{remark2}`), `{{n} | n ∈ ℕ}` is an infinite independent set for
`powersetNatClosure`. -/
theorem powersetNatClosure_singletons_infinite_isIndependent :
    ({s : Set ℕ | ∃ n : ℕ, s = {n}} : Set (Set ℕ)).Infinite ∧
      IsIndependent powersetNatClosure {s : Set ℕ | ∃ n : ℕ, s = {n}} := by
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (fun n : ℕ ↦ ({n} : Set ℕ)) := fun m n h ↦
      singleton_eq_singleton_iff.mp h
    have hrange : Set.range (fun n : ℕ ↦ ({n} : Set ℕ)) = {s : Set ℕ | ∃ n : ℕ, s = {n}} := by
      ext s
      simp [eq_comm]
    rw [← hrange]
    exact Set.infinite_range_of_injective hinj
  · rintro _ ⟨n, rfl⟩ hmem
    rw [powersetNatClosure_apply, mem_powerset_iff] at hmem
    obtain ⟨B, ⟨⟨m, rfl⟩, hne⟩, hnB⟩ := hmem (mem_singleton n)
    have : n = m := mem_singleton_iff.mp hnB
    subst this
    exact hne rfl

/-- In Remark 3 (`\label{remark2}`), `(𝒫(ℕ), powersetNatClosure)` itself has no nontrivial
(in particular, no infinite) separating chain of closed sets, showing that `E' = E` does not
suffice in Lemma 1 when `φ` is not topological. -/
theorem powersetNatClosure_no_nontrivial_separatingChain {ℐ : Set (Set (Set ℕ))}
    (hℐnt : ℐ.Nontrivial) : ¬ IsSeparatingChain powersetNatClosure ℐ := by
  rintro ⟨_, hchain, hclosed, hsep⟩
  have hex : ∃ I ∈ ℐ, I ≠ ⋃₀ ℐ := by
    by_contra! hall
    obtain ⟨I₁, hI₁, I₂, hI₂, hne⟩ := hℐnt
    exact hne ((hall I₁ hI₁).trans (hall I₂ hI₂).symm)
  obtain ⟨I, hI_mem, hI_ne⟩ := hex
  obtain ⟨A, rfl⟩ := powersetNatClosure_isClosed_iff.mp (hclosed I hI_mem)
  have hI_ssub : Set.powerset A ⊂ ⋃₀ ℐ :=
    ssubset_of_subset_of_ne (subset_sUnion_of_mem hI_mem) hI_ne
  obtain ⟨B, hB_sUnion, hB_not_powA⟩ := exists_of_ssubset hI_ssub
  obtain ⟨K, hK_mem, hBK⟩ := mem_sUnion.mp hB_sUnion
  obtain ⟨C, rfl⟩ := powersetNatClosure_isClosed_iff.mp (hclosed K hK_mem)
  have hnot_sub : ¬ (Set.powerset C ⊆ Set.powerset A) := fun hCA ↦ hB_not_powA (hCA hBK)
  have hAC_pow : Set.powerset A ⊆ Set.powerset C := by
    rcases hchain.total hI_mem hK_mem with hIK | hKI
    · exact hIK
    · exact False.elim (hnot_sub hKI)
  have hC_not_powA : C ∉ Set.powerset A := fun hCA ↦ by
    rw [mem_powerset_iff] at hCA
    exact hnot_sub (Set.powerset_mono.mpr hCA)
  have hC_sUnion : C ∈ ⋃₀ ℐ := mem_sUnion.mpr ⟨Set.powerset C, hK_mem, Subset.rfl⟩
  obtain ⟨J, _, hnot_sub_J⟩ := hsep (Set.powerset A) hI_mem hI_ne {C} (by
    intro X hX
    rw [Finset.coe_singleton, mem_singleton_iff] at hX
    subst hX
    exact ⟨hC_sUnion, hC_not_powA⟩)
  apply hnot_sub_J
  intro X hX
  rw [powersetNatClosure_apply, mem_powerset_iff]
  intro n hnX
  refine mem_sUnion.mpr ⟨C, ?_, hAC_pow hX hnX⟩
  left
  rw [Finset.coe_singleton, mem_singleton_iff]

theorem powersetNatClosure_no_infinite_separatingChain {ℐ : Set (Set (Set ℕ))}
    (hℐinf : ℐ.Infinite) : ¬ IsSeparatingChain powersetNatClosure ℐ :=
  powersetNatClosure_no_nontrivial_separatingChain hℐinf.nontrivial

end Remark3Counterexample

section SpecializationPreorder

variable {E : Type*} (φ : ClosureOperator (Set E))

/-- The specialization preorder on a closure system `(E, φ)` defined by `x ≤ y ↔ x ∈ φ {y}`. -/
@[instance_reducible]
def specializationPreorder : Preorder E where
  le x y := x ∈ φ {y}
  le_refl x := φ.le_closure {x} (mem_singleton x)
  le_trans x y z hxy hyz := by
    have hsub : ({y} : Set E) ⊆ φ {z} := singleton_subset_iff.mpr hyz
    have hcl : φ {y} ⊆ φ {z} := by
      simpa [φ.idempotent] using φ.monotone hsub
    exact hcl hxy

theorem specializationPreorder_le_iff {x y : E} :
    @LE.le E (specializationPreorder φ).toLE x y ↔ x ∈ φ {y} := by
  unfold specializationPreorder
  rfl

/-- Every closed subset of `(E, φ)` is an initial segment (lower set) in
`specializationPreorder φ`. -/
theorem IsClosed.isLowerSet_specializationPreorder {C : Set E} (hC : φ.IsClosed C) :
    @IsLowerSet E (specializationPreorder φ).toLE C := by
  let _ : Preorder E := specializationPreorder φ
  intro x y hyx hyC
  have hsub : ({x} : Set E) ⊆ C := singleton_subset_iff.mpr hyC
  have hcl : φ {x} ⊆ C := hC.closure_eq ▸ φ.monotone hsub
  exact hcl hyx

/-- When `φ` is topological, the closure `φ A` of every finite set `A` coincides with the finitely
generated initial segment `↓A` in `specializationPreorder φ`. -/
theorem IsTopologicalClosure.closure_finset_eq_lowerClosure
    (hφ : IsTopologicalClosure φ) (A : Finset E) :
    φ (↑A : Set E) = @lowerClosure E (specializationPreorder φ) (↑A : Set E) := by
  let _ : Preorder E := specializationPreorder φ
  have h1 : (↑A : Set E) = ⋃ x ∈ A, ({x} : Set E) := by
    ext z
    simp
  have h2 : φ (↑A : Set E) = ⋃ x ∈ A, φ {x} := by
    rw [h1, hφ.biUnion_finset]
  rw [h2]
  ext z
  rw [SetLike.mem_coe, mem_lowerClosure]
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, hi, hz⟩
    refine ⟨i, Finset.mem_coe.mpr hi, hz⟩
  · rintro ⟨i, hi, hz⟩
    refine ⟨i, Finset.mem_coe.mp hi, hz⟩

end SpecializationPreorder

section Lemma2Cofinality

private theorem not_strict_anti_of_wellFoundedLT {D : Type*} [Preorder D] [WellFoundedLT D]
    (x : ℕ → D) : ¬ ∀ n : ℕ, x (n + 1) < x n := by
  intro hstrict
  exact @WellFounded.induction D (· < ·) wellFounded_lt
    (fun d ↦ ∀ n : ℕ, x n = d → False) (x 0)
    (fun d ih n hnd ↦ ih (x (n + 1)) (hnd ▸ hstrict n) (n + 1) rfl)
    0 rfl

private def treeProj {Level : ℕ → Type*} (parent : ∀ n, Level (n + 1) → Level n)
    (m : ℕ) : ∀ n : ℕ, m ≤ n → Level n → Level m
  | 0, h, x => by
    have hm : m = 0 := by omega
    subst hm
    exact x
  | k + 1, h, x =>
    if hmk : m ≤ k then treeProj parent m k hmk (parent k x)
    else by
      have hm : m = k + 1 := by omega
      subst hm
      exact x

private theorem treeProj_self {Level : ℕ → Type*} (parent : ∀ n, Level (n + 1) → Level n)
    (m : ℕ) (h : m ≤ m) (x : Level m) : treeProj parent m m h x = x := by
  cases m with
  | zero => rfl
  | succ k =>
    have hnot : ¬ (k + 1 ≤ k) := by omega
    simp [treeProj, hnot]

private theorem treeProj_succ {Level : ℕ → Type*} (parent : ∀ n, Level (n + 1) → Level n)
    {m k : ℕ} (hmk : m ≤ k) (hmk1 : m ≤ k + 1) (x : Level (k + 1)) :
    treeProj parent m (k + 1) hmk1 x = treeProj parent m k hmk (parent k x) := by
  simp [treeProj, hmk]

private theorem treeProj_comp {Level : ℕ → Type*} (parent : ∀ n, Level (n + 1) → Level n)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x : Level c) :
    treeProj parent a b hab (treeProj parent b c hbc x) =
      treeProj parent a c (hab.trans hbc) x := by
  induction c with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha
    subst hb
    rfl
  | succ k ih =>
    by_cases hbk : b ≤ k
    · have hak : a ≤ k := hab.trans hbk
      rw [treeProj_succ parent hbk hbc, treeProj_succ parent hak (hab.trans hbc)]
      exact ih hbk (parent k x)
    · have hb : b = k + 1 := by omega
      subst hb
      rw [treeProj_self parent (k + 1) hbc x]

/-- König's lemma for finitely branching layered trees: if `Level : ℕ → Type*` is a sequence of
finite types with transition maps `parent : ∀ n, Level (n + 1) → Level n` and every `Level n` is
nonempty, then there is a coherent branch `b : ∀ n, Level n` with `parent n (b (n + 1)) = b n`. -/
private theorem exists_coherent_branch {Level : ℕ → Type*} [∀ n, Finite (Level n)]
    (parent : ∀ n, Level (n + 1) → Level n) (hne : ∀ n, Nonempty (Level n)) :
    ∃ b : ∀ n, Level n, ∀ n, parent n (b (n + 1)) = b n := by
  classical
  let InfExt : ∀ m, Set (Level m) := fun m ↦
    {x | ∀ n (hmn : m ≤ n), ∃ y : Level n, treeProj parent m n hmn y = x}
  have hInfExt_ne : ∀ m, (InfExt m).Nonempty := by
    intro m
    by_contra! hemp
    have : ∀ x : Level m, ∃ n ≥ m, ∀ (hmn : m ≤ n) (y : Level n),
        treeProj parent m n hmn y ≠ x := by
      intro x
      by_contra! hall
      have hmem : x ∈ InfExt m := fun n hmn ↦ by
        obtain ⟨_, y, hy⟩ := hall n hmn
        exact ⟨y, hy⟩
      exact Set.notMem_empty x (hemp ▸ hmem)
    choose f hf using this
    let _ : Fintype (Level m) := Fintype.ofFinite (Level m)
    let N := m + Finset.univ.sup f
    obtain ⟨z⟩ := hne N
    have hmN : m ≤ N := Nat.le_add_right m _
    let x := treeProj parent m N hmN z
    have hfx_ge : m ≤ f x := (hf x).1
    have hfx_le : f x ≤ N :=
      (Finset.le_sup (Finset.mem_univ x)).trans (Nat.le_add_left _ _)
    have hnot := (hf x).2 hfx_ge (treeProj parent (f x) N hfx_le z)
    exact hnot (treeProj_comp parent hfx_ge hfx_le z)
  have hstep : ∀ m (x : Level m), x ∈ InfExt m →
      ∃ x' : Level (m + 1), parent m x' = x ∧ x' ∈ InfExt (m + 1) := by
    intro m x hx
    by_contra! hall
    have : ∀ y : Level (m + 1), parent m y = x →
        ∃ n ≥ m + 1, ∀ (hmn : m + 1 ≤ n) (z : Level n),
          treeProj parent (m + 1) n hmn z ≠ y := by
      intro y hy
      by_contra! hok
      have hmem : y ∈ InfExt (m + 1) := fun n hmn ↦ by
        obtain ⟨_, z, hz⟩ := hok n hmn
        exact ⟨z, hz⟩
      exact hall y hy hmem
    choose f hf using this
    let _ : Fintype (Level (m + 1)) := Fintype.ofFinite (Level (m + 1))
    let g : Level (m + 1) → ℕ := fun y ↦ if hy : parent m y = x then f y hy else 0
    let S := Finset.univ.filter (fun y : Level (m + 1) ↦ parent m y = x)
    let N := (m + 1) + S.sup g
    have hmN : m ≤ N := (Nat.le_succ m).trans (Nat.le_add_right _ _)
    have hm1N : m + 1 ≤ N := Nat.le_add_right (m + 1) _
    obtain ⟨z, hz⟩ := hx N hmN
    let y : Level (m + 1) := treeProj parent (m + 1) N hm1N z
    have hy_par : parent m y = x := by
      have h1 := treeProj_comp parent (Nat.le_succ m) hm1N z
      rw [treeProj_succ parent le_rfl (Nat.le_succ m), treeProj_self parent m le_rfl] at h1
      exact h1.trans hz
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_par⟩
    have hfy_ge : m + 1 ≤ f y hy_par := (hf y hy_par).1
    have hfy_le : f y hy_par ≤ N := by
      have hval : g y = f y hy_par := by simp [g, hy_par]
      rw [← hval]
      exact (Finset.le_sup hyS).trans (Nat.le_add_left _ _)
    have hnot := (hf y hy_par).2 hfy_ge (treeProj parent (f y hy_par) N hfy_le z)
    exact hnot (treeProj_comp parent hfy_ge hfy_le z)
  obtain ⟨b0, hb0⟩ := hInfExt_ne 0
  let build : ∀ n, {x : Level n // x ∈ InfExt n} := by
    intro n
    induction n with
    | zero => exact ⟨b0, hb0⟩
    | succ n ih =>
      exact ⟨Classical.choose (hstep n ih.1 ih.2),
        (Classical.choose_spec (hstep n ih.1 ih.2)).2⟩
  refine ⟨fun n ↦ (build n).1, fun n ↦ ?_⟩
  exact (Classical.choose_spec (hstep n (build n).1 (build n).2)).1

private theorem finite_sigma.{u, v} {α : Type u} {β : α → Type v}
    (hα : Finite α) (hβ : ∀ a, Finite (β a)) : Finite (Σ a, β a) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : ∀ a, Fintype (β a) := fun a ↦ Fintype.ofFinite (β a)
  have h : (Set.univ : Set (Σ a, β a)).Finite := by
    have huniv : (Set.univ : Set (Σ a, β a)) =
        ⋃ a ∈ (Finset.univ : Finset α), Set.range (Sigma.mk a) := by
      ext ⟨a, b⟩
      simp
    rw [huniv]
    exact (Finset.finite_toSet _).biUnion fun a _ ↦ Set.finite_range _
  exact Set.finite_univ_iff.mp h

/-- Birkhoff's lemma (1937, Theorem 2, p. 182): if `(D, ≤)` is a well-founded preorder
(`WellFoundedLT D`), then the poset of finitely generated initial segments of `D` has no infinite
strictly descending sequence. -/
theorem wellFounded_finset_lowerClosure {D : Type*} [Preorder D] [WellFoundedLT D]
    (A : ℕ → Finset D) :
    ¬ ∀ n : ℕ, (lowerClosure (↑(A (n + 1)) : Set D) : Set D) ⊂
      (lowerClosure (↑(A n) : Set D) : Set D) := by
  classical
  intro hdesc
  have hlow_anti : Antitone (fun n ↦ (lowerClosure (↑(A n) : Set D) : Set D)) :=
    antitone_nat_of_succ_le fun n ↦ (hdesc n).1
  let HasExit : D → Prop := fun u ↦ ∃ m : ℕ, u ∉ (lowerClosure (↑(A m) : Set D) : Set D)
  have hHasExit_up : ∀ {y u : D}, y ≤ u → HasExit y → HasExit u := by
    rintro y u hyu ⟨m, hym⟩
    exact ⟨m, fun hum ↦ hym ((lowerClosure (↑(A m) : Set D)).lower hyu hum)⟩
  let exitIdx : D → ℕ := fun u ↦ if hu : HasExit u then Nat.find hu else 0
  have hexit_spec : ∀ {u : D}, HasExit u →
      u ∉ (lowerClosure (↑(A (exitIdx u)) : Set D) : Set D) := by
    intro u hu
    dsimp only [exitIdx]
    split_ifs
    exact Nat.find_spec hu
  let Level : ℕ → Type _ := fun d ↦
    { p : (Fin (d + 1) → ℕ) × (Fin (d + 1) → D) //
      p.1 0 = 0 ∧
      (∀ j : Fin d, p.1 j.castSucc < p.1 j.succ) ∧
      (∀ j : Fin (d + 1), p.2 j ∈ A (p.1 j)) ∧
      (∀ j : Fin d, p.2 j.succ < p.2 j.castSucc) ∧
      (∀ j : Fin (d + 1), HasExit (p.2 j)) ∧
      (∀ j : Fin d, p.1 j.succ ≤ exitIdx (p.2 j.castSucc)) }
  let parent : ∀ d, Level (d + 1) → Level d := fun d p ↦
    ⟨(fun j ↦ p.1.1 j.castSucc, fun j ↦ p.1.2 j.castSucc),
     ⟨p.2.1,
      fun j ↦ by simpa [Fin.castSucc_succ] using p.2.2.1 j.castSucc,
      fun j ↦ p.2.2.2.1 j.castSucc,
      fun j ↦ by simpa [Fin.castSucc_succ] using p.2.2.2.2.1 j.castSucc,
      fun j ↦ p.2.2.2.2.2.1 j.castSucc,
      fun j ↦ by simpa [Fin.castSucc_succ] using p.2.2.2.2.2.2 j.castSucc⟩⟩
  have hfin : ∀ d, Finite (Level d) := by
    intro d
    induction d with
    | zero =>
      let emb : Level 0 ↪ A 0 :=
        ⟨fun p ↦ ⟨p.1.2 0, by have h0 := p.2.2.2.1 0; rw [p.2.1] at h0; exact h0⟩,
         fun p₁ p₂ h ↦ by
          apply Subtype.ext
          ext i
          · have hi : i = 0 := Fin.ext (by omega)
            subst hi
            exact p₁.2.1.trans p₂.2.1.symm
          · have hi : i = 0 := Fin.ext (by omega)
            subst hi
            exact congrArg Subtype.val h⟩
      exact Finite.of_injective emb emb.injective
    | succ d ih =>
      let fiber : Level (d + 1) →
          Σ p : Level d, Σ m : Fin (exitIdx (p.1.2 ⟨d, Nat.lt_succ_self d⟩) + 1), A m.1 :=
        fun q ↦
          ⟨parent d q,
           ⟨⟨q.1.1 ⟨d + 1, Nat.lt_succ_self (d + 1)⟩,
             Nat.lt_succ_of_le (q.2.2.2.2.2.2 ⟨d, Nat.lt_succ_self d⟩)⟩,
            ⟨q.1.2 ⟨d + 1, Nat.lt_succ_self (d + 1)⟩,
             q.2.2.2.1 ⟨d + 1, Nat.lt_succ_self (d + 1)⟩⟩⟩⟩
      have hfiber_inj : Function.Injective fiber := by
        intro q₁ q₂ h
        have hp : parent d q₁ = parent d q₂ := congrArg Sigma.fst h
        have hidx_last : q₁.1.1 ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ =
            q₂.1.1 ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ :=
          congrArg (fun s : Σ p : Level d,
            Σ m : Fin (exitIdx (p.1.2 ⟨d, Nat.lt_succ_self d⟩) + 1), A m.1 ↦ s.2.1.1) h
        have hc_last : q₁.1.2 ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ =
            q₂.1.2 ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ :=
          congrArg (fun s : Σ p : Level d,
            Σ m : Fin (exitIdx (p.1.2 ⟨d, Nat.lt_succ_self d⟩) + 1), A m.1 ↦ (s.2.2 : D)) h
        apply Subtype.ext
        ext i
        · refine Fin.lastCases ?_ ?_ i
          · exact hidx_last
          · intro j
            exact congrArg (fun p : Level d ↦ p.1.1 j) hp
        · refine Fin.lastCases ?_ ?_ i
          · exact hc_last
          · intro j
            exact congrArg (fun p : Level d ↦ p.1.2 j) hp
      let _ : Finite (Σ p : Level d,
          Σ m : Fin (exitIdx (p.1.2 ⟨d, Nat.lt_succ_self d⟩) + 1), A m.1) :=
        finite_sigma ih fun _ ↦ finite_sigma (Finite.of_fintype _) fun _ ↦ Finite.of_fintype _
      exact Finite.of_injective fiber hfiber_inj
  have hex_step : ∀ m : ℕ, ∃ y ∈ A m, y ∉ (lowerClosure (↑(A (m + 1)) : Set D) : Set D) := by
    intro m
    by_contra! hall
    have hsub : (lowerClosure (↑(A m) : Set D) : Set D) ⊆
        (lowerClosure (↑(A (m + 1)) : Set D) : Set D) := by
      intro x hx
      obtain ⟨y, hyAm, hxy⟩ := mem_lowerClosure.mp hx
      exact (lowerClosure (↑(A (m + 1)) : Set D)).lower hxy (hall y hyAm)
    exact not_ssubset_of_subset hsub (hdesc m)
  have hproj_le : ∀ {a b : ℕ}, a ≤ b → Level b → Level a := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha
      exact id
    | succ b ihb =>
      by_cases hab' : a ≤ b
      · exact fun q ↦ ihb hab' (parent b q)
      · have ha : a = b + 1 := by omega
        subst ha
        exact id
  have hne : ∀ d, Nonempty (Level d) := by
    by_contra! hnot_all
    let d := Nat.find hnot_all
    have hd_spec : IsEmpty (Level d) := Nat.find_spec hnot_all
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hpos
      · obtain ⟨y0, hy0A, hy0_not⟩ := hex_step 0
        have hy0_exit : HasExit y0 := ⟨1, hy0_not⟩
        let p0 : Level 0 :=
          ⟨(fun _ ↦ 0, fun _ ↦ y0),
           ⟨rfl, fun j ↦ Fin.elim0 j, fun _ ↦ hy0A, fun j ↦ Fin.elim0 j,
            fun _ ↦ hy0_exit, fun j ↦ Fin.elim0 j⟩⟩
        exact False.elim ((hd0 ▸ hd_spec).false p0)
      · exact hpos
    let _ : ∀ r : Fin d, Fintype (Level r.1) := fun r ↦ Fintype.ofFinite (Level r.1)
    let K : ℕ := Finset.univ.sup fun r : Fin d ↦
      Finset.univ.sup fun p : Level r.1 ↦ exitIdx (p.1.2 ⟨r.1, Nat.lt_succ_self r.1⟩)
    obtain ⟨y_K, hyKA, hyK_not⟩ := hex_step K
    have hyK_exit : HasExit y_K := ⟨K + 1, hyK_not⟩
    have hchain_build : ∀ k (hk : k ≤ K),
        ∃ z : Fin (k + 1) → D,
          z ⟨k, Nat.lt_succ_self k⟩ = y_K ∧
          (∀ m : Fin (k + 1), z m ∈ A (K - k + m.1)) ∧
          (∀ m : Fin k, z m.succ ≤ z m.castSucc) ∧
          (∀ m : Fin (k + 1), y_K ≤ z m) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨fun _ ↦ y_K, rfl, fun _ ↦ by simpa using hyKA,
          fun m ↦ Fin.elim0 m, fun _ ↦ le_rfl⟩
      | succ k ihk =>
        intro hkK
        obtain ⟨z, hlast, hzA, hz_anti, hz_ge⟩ := ihk (Nat.le_of_succ_le hkK)
        have hz0A : z 0 ∈ A (K - k) := by simpa using hzA 0
        have hmem_prev : z 0 ∈ (lowerClosure (↑(A (K - (k + 1))) : Set D) : Set D) := by
          apply (hdesc (K - (k + 1))).1
          have heq : K - (k + 1) + 1 = K - k := by omega
          rw [heq]
          exact subset_lowerClosure hz0A
        obtain ⟨w, hwA, hzw⟩ := mem_lowerClosure.mp hmem_prev
        refine ⟨Fin.cons w z, hlast, ?_, ?_, ?_⟩
        · intro m
          refine Fin.cases ?_ ?_ m
          · simpa using hwA
          · intro j
            have heq : K - (k + 1) + j.succ.1 = K - k + j.1 := by
              simp only [Fin.val_succ]
              omega
            simp only [Fin.cons_succ]
            rw [heq]
            exact hzA j
        · intro m
          refine Fin.cases ?_ ?_ m
          · simpa using hzw
          · intro j
            simpa using hz_anti j
        · intro m
          refine Fin.cases ?_ ?_ m
          · exact (hz_ge 0).trans hzw
          · intro j
            simpa using hz_ge j
    obtain ⟨z, _, hzA, hz_anti, hz_ge⟩ := hchain_build K le_rfl
    have hzA' : ∀ m : Fin (K + 1), z m ∈ A m.1 := by
      intro m
      have heq : K - K + m.1 = m.1 := by omega
      rw [← heq]
      exact hzA m
    have hz_anti' : Antitone z :=
      Fin.antitone_iff_succ_le.mpr hz_anti
    have hprefix : ∀ r : ℕ, ∃ (p : Level r) (pos : Fin (K + 1)),
        p.1.1 ⟨r, Nat.lt_succ_self r⟩ = pos.1 ∧
        p.1.2 ⟨r, Nat.lt_succ_self r⟩ = z pos := by
      intro r
      induction r with
      | zero =>
        let pos0 : Fin (K + 1) := ⟨0, Nat.zero_lt_succ K⟩
        refine ⟨⟨(fun _ ↦ 0, fun _ ↦ z pos0),
          ⟨rfl, fun j ↦ Fin.elim0 j, fun _ ↦ hzA' pos0, fun j ↦ Fin.elim0 j,
           fun _ ↦ hHasExit_up (hz_ge pos0) hyK_exit, fun j ↦ Fin.elim0 j⟩⟩,
          pos0, rfl, rfl⟩
      | succ r ihr =>
        obtain ⟨p, pos, hpos_idx, hpos_val⟩ := ihr
        have hr_lt_d : r < d := by
          by_contra! hrd
          exact hd_spec.false (hproj_le hrd p)
        let rFin : Fin d := ⟨r, hr_lt_d⟩
        let _ : Fintype (Level rFin.1) := Fintype.ofFinite (Level rFin.1)
        have hexit_le_K : exitIdx (z pos) ≤ K := by
          have h1 : exitIdx (p.1.2 ⟨r, Nat.lt_succ_self r⟩) ≤
              Finset.univ.sup fun q : Level rFin.1 ↦
                exitIdx (q.1.2 ⟨rFin.1, Nat.lt_succ_self rFin.1⟩) :=
            Finset.le_sup (f := fun q : Level rFin.1 ↦
              exitIdx (q.1.2 ⟨rFin.1, Nat.lt_succ_self rFin.1⟩)) (Finset.mem_univ p)
          have h2 : (Finset.univ.sup fun q : Level rFin.1 ↦
              exitIdx (q.1.2 ⟨rFin.1, Nat.lt_succ_self rFin.1⟩)) ≤ K :=
            Finset.le_sup (f := fun s : Fin d ↦
              Finset.univ.sup fun q : Level s.1 ↦
                exitIdx (q.1.2 ⟨s.1, Nat.lt_succ_self s.1⟩)) (Finset.mem_univ rFin)
          rw [← hpos_val]
          exact h1.trans h2
        have hpos_exit : HasExit (z pos) := hHasExit_up (hz_ge pos) hyK_exit
        have hnot_le_last : ¬ (z pos ≤ z ⟨K, Nat.lt_succ_self K⟩) := by
          intro hle
          have hmemK : z ⟨K, Nat.lt_succ_self K⟩ ∈ (lowerClosure (↑(A K) : Set D) : Set D) :=
            subset_lowerClosure (hzA' ⟨K, Nat.lt_succ_self K⟩)
          have hmemE : z pos ∈ (lowerClosure (↑(A (exitIdx (z pos))) : Set D) : Set D) :=
            hlow_anti hexit_le_K ((lowerClosure (↑(A K) : Set D)).lower hle hmemK)
          exact hexit_spec hpos_exit hmemE
        have hpos_lt_K : pos < ⟨K, Nat.lt_succ_self K⟩ := by
          refine lt_of_le_of_ne (Fin.le_last pos) fun heq ↦ ?_
          exact hnot_le_last (heq ▸ le_rfl)
        have hlast_lt : z ⟨K, Nat.lt_succ_self K⟩ < z pos :=
          lt_of_le_not_ge (hz_anti' (le_of_lt hpos_lt_K)) hnot_le_last
        let S : Finset (Fin (K + 1)) :=
          Finset.univ.filter fun m : Fin (K + 1) ↦ pos < m ∧ z m < z pos
        have hS_ne : S.Nonempty :=
          ⟨⟨K, Nat.lt_succ_self K⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hpos_lt_K, hlast_lt⟩⟩
        let m₀ := S.min' hS_ne
        have hm₀_mem : pos < m₀ ∧ z m₀ < z pos :=
          (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
        have hm₀_le_exit : m₀.1 ≤ exitIdx (z pos) := by
          by_contra! hexit_lt
          have hmem_exit : z pos ∈ (lowerClosure (↑(A (exitIdx (z pos))) : Set D) : Set D) := by
            by_cases hle_pos : exitIdx (z pos) ≤ pos.1
            · exact hlow_anti hle_pos (subset_lowerClosure (hzA' pos))
            · have hgt_pos : pos.1 < exitIdx (z pos) := Nat.lt_of_not_ge hle_pos
              let m_e : Fin (K + 1) := ⟨exitIdx (z pos), Nat.lt_succ_of_le hexit_le_K⟩
              have hm_e_not_S : m_e ∉ S := fun hm_e_S ↦
                not_lt_of_ge (Finset.min'_le S m_e hm_e_S) hexit_lt
              have hm_e_not_lt : ¬ (z m_e < z pos) := by
                intro hlt_e
                exact hm_e_not_S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_pos, hlt_e⟩)
              have hm_e_le : z m_e ≤ z pos :=
                hz_anti' (le_of_lt hgt_pos)
              by_cases hpos_le_me : z pos ≤ z m_e
              · exact (lowerClosure (↑(A (exitIdx (z pos))) : Set D)).lower
                  hpos_le_me (subset_lowerClosure (hzA' m_e))
              · exact False.elim (hm_e_not_lt (lt_iff_le_not_ge.mpr ⟨hm_e_le, hpos_le_me⟩))
          exact hexit_spec hpos_exit hmem_exit
        refine ⟨⟨(Fin.snoc p.1.1 m₀.1, Fin.snoc p.1.2 (z m₀)),
          ⟨by simp [p.2.1], ?_, ?_, ?_, ?_, ?_⟩⟩,
          m₀,
          by dsimp only; exact Fin.snoc_last (α := fun _ ↦ ℕ) m₀.1 p.1.1,
          by dsimp only; exact Fin.snoc_last (α := fun _ ↦ D) (z m₀) p.1.2⟩
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · dsimp only
            rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
            change p.1.1 ⟨r, Nat.lt_succ_self r⟩ < ↑m₀
            rw [hpos_idx]
            exact hm₀_mem.1
          · intro i
            dsimp only
            rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
            exact p.2.2.1 i
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · dsimp only
            rw [Fin.snoc_last, Fin.snoc_last]
            exact hzA' m₀
          · intro i
            dsimp only
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact p.2.2.2.1 i
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · dsimp only
            rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
            change z m₀ < p.1.2 ⟨r, Nat.lt_succ_self r⟩
            rw [hpos_val]
            exact hm₀_mem.2
          · intro i
            dsimp only
            rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact p.2.2.2.2.1 i
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · dsimp only
            rw [Fin.snoc_last]
            exact hHasExit_up (hz_ge m₀) hyK_exit
          · intro i
            dsimp only
            rw [Fin.snoc_castSucc]
            exact p.2.2.2.2.2.1 i
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · dsimp only
            rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
            change ↑m₀ ≤ exitIdx (p.1.2 ⟨r, Nat.lt_succ_self r⟩)
            rw [hpos_val]
            exact hm₀_le_exit
          · intro i
            dsimp only
            rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact p.2.2.2.2.2.2 i
    obtain ⟨pd, _⟩ := hprefix d
    exact hd_spec.false pd
  obtain ⟨b, hb⟩ := exists_coherent_branch parent hne
  let x : ℕ → D := fun d ↦ (b d).1.2 ⟨d, Nat.lt_succ_self d⟩
  have hx_strict : ∀ d : ℕ, x (d + 1) < x d := by
    intro d
    have hstep := (b (d + 1)).2.2.2.2.1 ⟨d, Nat.lt_succ_self d⟩
    have hpar : (b (d + 1)).1.2 ⟨d, Nat.lt_succ_of_lt (Nat.lt_succ_self d)⟩ = x d :=
      congrArg (fun p : Level d ↦ p.1.2 ⟨d, Nat.lt_succ_self d⟩) (hb d)
    simpa [x, hpar] using hstep
  exact not_strict_anti_of_wellFoundedLT x hx_strict

private structure WFSubset (E : Type*) [Preorder E] where
  carrier : Set E
  wf : WellFoundedLT carrier

@[instance_reducible]
private def wfSubsetPartialOrder (E : Type*) [Preorder E] : PartialOrder (WFSubset E) where
  le A B := B.carrier ∩ (lowerClosure A.carrier : Set E) = A.carrier
  le_refl A := inter_eq_left.mpr subset_lowerClosure
  le_trans A B C hAB hBC := by
    have hBC_sub : B.carrier ⊆ C.carrier := hBC ▸ inter_subset_left
    apply Subset.antisymm
    · rintro x ⟨hxC, hxlowA⟩
      have hxlowB : x ∈ (lowerClosure B.carrier : Set E) :=
        lowerClosure_mono (hAB ▸ inter_subset_left) hxlowA
      have hxB : x ∈ B.carrier := hBC ▸ ⟨hxC, hxlowB⟩
      exact hAB ▸ ⟨hxB, hxlowA⟩
    · intro x hxA
      have hxB : x ∈ B.carrier := (hAB ▸ hxA).1
      exact ⟨hBC_sub hxB, subset_lowerClosure hxA⟩
  le_antisymm A B hAB hBA := by
    have hcarrier : A.carrier = B.carrier :=
      Subset.antisymm (hAB ▸ inter_subset_left) (hBA ▸ inter_subset_left)
    cases A
    cases B
    dsimp only at hcarrier
    subst hcarrier
    rfl

/-- Hausdorff's theorem (cf. Fraïssé 2000, Chapter 2, p. 57): every preorder `(E, ≤)` contains a
cofinal subset `D` on which the induced order is well-founded (`WellFoundedLT D`). -/
theorem exists_wellFounded_isCofinal (E : Type*) [Preorder E] :
    ∃ D : Set E, (∀ x : E, ∃ y ∈ D, x ≤ y) ∧ WellFoundedLT D := by
  let _ : PartialOrder (WFSubset E) := wfSubsetPartialOrder E
  have hchain_ub : ∀ c : Set (WFSubset E), IsChain (· ≤ ·) c →
      ∃ ub : WFSubset E, ∀ A ∈ c, A ≤ ub := by
    intro c hc
    let U : Set E := ⋃ A ∈ c, A.carrier
    have hwfU : WellFoundedLT U := by
      refine ⟨fun ⟨x0, hx0U⟩ ↦ ?_⟩
      rw [mem_iUnion₂] at hx0U
      obtain ⟨A, hAc, hx0A⟩ := hx0U
      have hacc : ∀ (a : A.carrier) (y : U) (hy_le : y.1 ≤ a.1), Acc (· < ·) y := by
        intro a
        induction a using A.wf.induction with
        | ind a ih =>
          intro y hy_le
          refine Acc.intro y fun z hz_lt ↦ ?_
          have hz_le_a : z.1 ≤ a.1 := (le_of_lt hz_lt : z.1 ≤ y.1).trans hy_le
          have hzU : z.1 ∈ U := z.2
          rw [mem_iUnion₂] at hzU
          obtain ⟨B, hBc, hzB⟩ := hzU
          have hz_lowA : z.1 ∈ (lowerClosure A.carrier : Set E) :=
            (lowerClosure A.carrier).lower hz_le_a (subset_lowerClosure a.2)
          have hzA : z.1 ∈ A.carrier := by
            by_cases hAB : A = B
            · exact hAB ▸ hzB
            · rcases hc hAc hBc hAB with hle | hle
              · exact hle ▸ ⟨hzB, hz_lowA⟩
              · exact (hle ▸ inter_subset_left) hzB
          exact ih ⟨z.1, hzA⟩ (lt_of_lt_of_le (hz_lt : z.1 < y.1) hy_le : z.1 < a.1) z le_rfl
      exact hacc ⟨x0, hx0A⟩ ⟨x0, mem_iUnion₂.mpr ⟨A, hAc, hx0A⟩⟩ le_rfl
    refine ⟨⟨U, hwfU⟩, fun A hAc ↦ ?_⟩
    change U ∩ (lowerClosure A.carrier : Set E) = A.carrier
    apply Subset.antisymm
    · rintro x ⟨hxU, hxlow⟩
      rw [mem_iUnion₂] at hxU
      obtain ⟨B, hBc, hxB⟩ := hxU
      by_cases hAB : A = B
      · exact hAB ▸ hxB
      · rcases hc hAc hBc hAB with hle | hle
        · exact hle ▸ ⟨hxB, hxlow⟩
        · exact (hle ▸ inter_subset_left) hxB
    · intro x hxA
      exact ⟨mem_iUnion₂.mpr ⟨A, hAc, hxA⟩, subset_lowerClosure hxA⟩
  obtain ⟨D, _, hDmax⟩ := zorn_le_nonempty₀ (Set.univ : Set (WFSubset E))
    (fun c _ hc _ _ ↦ let ⟨ub, hub⟩ := hchain_ub c hc; ⟨ub, trivial, hub⟩)
    ⟨∅, inferInstance⟩ trivial
  refine ⟨D.carrier, fun x ↦ ?_, D.wf⟩
  by_contra! hnot_cof
  let D' : Set E := insert x D.carrier
  have hwfD' : WellFoundedLT D' := by
    refine ⟨fun y ↦ ?_⟩
    have haccD : ∀ (d : D.carrier) (y : D') (hy_le : y.1 ≤ d.1), Acc (· < ·) y := by
      intro d
      induction d using D.wf.induction with
      | ind d ih =>
        intro y hy_le
        refine Acc.intro y fun z hz_lt ↦ ?_
        have hz_le_d : z.1 ≤ d.1 := (le_of_lt hz_lt : z.1 ≤ y.1).trans hy_le
        have hzD : z.1 ∈ D.carrier := by
          rcases mem_insert_iff.mp z.2 with heq | hzD
          · exact False.elim (hnot_cof d.1 d.2 (heq ▸ hz_le_d))
          · exact hzD
        exact ih ⟨z.1, hzD⟩ (lt_of_lt_of_le (hz_lt : z.1 < y.1) hy_le : z.1 < d.1) z le_rfl
    rcases mem_insert_iff.mp y.2 with heq | hyD
    · refine Acc.intro y fun z hz_lt ↦ ?_
      have hzD : z.1 ∈ D.carrier := by
        rcases mem_insert_iff.mp z.2 with hzx | hzD
        · exact False.elim ((lt_irrefl y) (Subtype.ext (heq.trans hzx.symm) ▸ hz_lt))
        · exact hzD
      exact haccD ⟨z.1, hzD⟩ z le_rfl
    · exact haccD ⟨y.1, hyD⟩ y le_rfl
  have hpre : D ≤ ⟨D', hwfD'⟩ := by
    change D' ∩ (lowerClosure D.carrier : Set E) = D.carrier
    apply Subset.antisymm
    · rintro y ⟨hyD', hylow⟩
      rcases mem_insert_iff.mp hyD' with rfl | hyD
      · obtain ⟨z, hzD, hxz⟩ := mem_lowerClosure.mp hylow
        exact False.elim (hnot_cof z hzD hxz)
      · exact hyD
    · intro y hyD
      exact ⟨mem_insert_of_mem x hyD, subset_lowerClosure hyD⟩
  have heq : (⟨D', hwfD'⟩ : WFSubset E) = D := hDmax.eq_of_ge trivial hpre
  have hxD : x ∈ D.carrier := by
    have : x ∈ (⟨D', hwfD'⟩ : WFSubset E).carrier := mem_insert x D.carrier
    rwa [heq] at this
  exact hnot_cof x hxD le_rfl

/-- Lemma 2 (`\label{cofinality1}`): every closure system `(E, φ)` contains a generating subset
`D` on which the collection of finitely generated initial segments of `(D, specializationPreorder
(inducedClosure φ D))` is well-founded. -/
theorem exists_isGenerating_wellFounded_finset_lowerClosure {E : Type*}
    (φ : ClosureOperator (Set E)) :
    ∃ D : Set E, IsGenerating φ D ∧
      ∀ A : ℕ → Finset D,
        ¬ ∀ n : ℕ,
          (@lowerClosure D (specializationPreorder (inducedClosure φ D)) (↑(A (n + 1)) : Set D) :
            Set D) ⊂
          (@lowerClosure D (specializationPreorder (inducedClosure φ D)) (↑(A n) : Set D) :
            Set D) := by
  let _ : Preorder E := specializationPreorder φ
  obtain ⟨D, hcof, hwfD⟩ := exists_wellFounded_isCofinal E
  refine ⟨D, ?_, ?_⟩
  · apply Subset.antisymm (subset_univ _)
    intro x _
    obtain ⟨y, hyD, hxy⟩ := hcof x
    have hsub : ({y} : Set E) ⊆ D := singleton_subset_iff.mpr hyD
    exact φ.monotone hsub hxy
  · intro A
    let instP : Preorder D := specializationPreorder (inducedClosure φ D)
    have hle_iff : ∀ u v : D, @LE.le D instP.toLE u v ↔ (u : E) ≤ (v : E) := by
      intro u v
      change u ∈ inducedClosure φ D {v} ↔ u.1 ∈ φ {v.1}
      rw [inducedClosure_apply, Set.image_singleton, mem_preimage]
    have hwf' : @WellFoundedLT D instP.toLT := by
      refine ⟨fun x ↦ ?_⟩
      have hacc : ∀ (y : D), Acc (fun u v : D ↦ u.1 < v.1) y →
          Acc (@LT.lt D instP.toLT) y := by
        intro y hy
        induction hy with
        | intro y _ ih =>
          refine Acc.intro y fun z hz_lt ↦ ?_
          have hz_lt' : (z : E) < (y : E) :=
            ⟨(hle_iff z y).mp hz_lt.1, fun h ↦ hz_lt.2 ((hle_iff y z).mpr h)⟩
          exact ih z hz_lt'
      exact hacc x (hwfD.apply x)
    exact @wellFounded_finset_lowerClosure D instP hwf' A

end Lemma2Cofinality

end Papers.arxiv_1712_08739
