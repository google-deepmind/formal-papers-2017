module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongle Jiang, "Continuous cocycle
   superrigidity for coinduced actions and relative ends", arXiv:1711.02251v3,
   https://arxiv.org/abs/1711.02251. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_02251.Defs
public import Papers.arxiv_1711_02251.RelativeEnds

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Three-Point Dichotomy for Algebraic Relative Ends

Formalization under standard Lean axioms of the $\{1, 2, \infty\}$ trichotomy (end dichotomy)
for the algebraic relative end invariant $\widetilde{e}(G, K)$ of finitely generated pairs
$K \le G$ in Yongle Jiang's *Continuous cocycle superrigidity for coinduced actions and relative
ends* (`arXiv:1711.02251v3`; the geometric normalizer dichotomy Proposition 2.5 (6) lives in
`Papers.arxiv_1711_02251.GeomEndsDichotomy`):

1. **Proposition 2.5 (5)** (`tildeEndCount_mem_of_fg_infiniteIndex_commensurator`): if $G$ and $K$
   are finitely generated and $[ \mathrm{Comm}_G(K) : K ] = \infty$, then
   $\widetilde{e}(G, K) \in \{1, 2, \infty\}$.

## Source correspondence

* Section 2, Proposition 2.5 (`arXiv:1711.02251v3`, L177):
  * Part (5): `tildeEndCount_mem_of_fg_infiniteIndex_commensurator` (Kropholler–Roller,
    Theorem 1.3).
-/

public section

universe u

namespace Papers.arxiv_1711_02251

open Function Set
open scoped Cardinal Pointwise symmDiff

/-! ### 1. Dimension, Subgroup Index, and Boolean-Atom Partition Helpers -/

section Helpers

lemma not_finiteIndex_of_not_finiteIndex_subgroupOf {G : Type*} [Group G]
    (K C : Subgroup G) (hinf : ¬ (K.subgroupOf C).FiniteIndex) : ¬ K.FiniteIndex :=
  fun _ ↦ hinf inferInstance

lemma not_finiteIndex_subgroupOf_of_finiteIndex {G : Type*} [Group G]
    (K C : Subgroup G) (C₀ : Subgroup C) [C₀.FiniteIndex]
    (hinf : ¬ (K.subgroupOf C).FiniteIndex) :
    ¬ ((K.subgroupOf C).subgroupOf C₀).FiniteIndex := by
  intro hfin
  have hne0 : (((K.subgroupOf C).subgroupOf C₀).map C₀.subtype).index ≠ 0 := by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hfinMap : (((K.subgroupOf C).subgroupOf C₀).map C₀.subtype).FiniteIndex := ⟨hne0⟩
  have hle : ((K.subgroupOf C).subgroupOf C₀).map C₀.subtype ≤ K.subgroupOf C := by
    rintro x ⟨y, hy, rfl⟩
    exact hy
  exact hinf (Subgroup.finiteIndex_of_le hle)

lemma exists_nat_ge_three_of_dimZ2_not_mem {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (hne0 : dimZ2 V ≠ 0) (hnot : dimZ2 V ∉ ({1, 2, ⊤} : Set ℕ∞)) :
    ∃ e : ℕ, 3 ≤ e ∧ dimZ2 V = e := by
  have hne1 : dimZ2 V ≠ 1 := fun h ↦ hnot (by simp [h])
  have hne2 : dimZ2 V ≠ 2 := fun h ↦ hnot (by simp [h])
  have hneTop : dimZ2 V ≠ ⊤ := fun h ↦ hnot (by simp [h])
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp hneTop
  refine ⟨e, ?_, he.symm⟩
  have h0 : e ≠ 0 := fun h0 ↦ hne0 (by simp [← he, h0])
  have h1 : e ≠ 1 := fun h1 ↦ hne1 (by simp [← he, h1])
  have h2 : e ≠ 2 := fun h2 ↦ hne2 (by simp [← he, h2])
  omega

lemma finite_and_linearIndependent_of_dimZ2_eq_nat {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {e : ℕ} (hdim : dimZ2 V = e) :
    Finite V ∧ ∃ v : Fin e → V, LinearIndependent (ZMod 2) v := by
  rw [dimZ2_def, Cardinal.toENat_eq_natCast] at hdim
  have hlt : Module.rank (ZMod 2) V < ℵ₀ := hdim ▸ Cardinal.natCast_lt_aleph0
  have : Module.Finite (ZMod 2) V := Module.rank_lt_aleph0_iff.mp hlt
  exact ⟨Module.finite_of_finite (R := ZMod 2) (M := V), Module.le_rank_iff.mp hdim.ge⟩

/-- Indicator function of `A : Set α` valued in `ZMod 2`. -/
noncomputable def setInd {α : Type*} (A : Set α) (x : α) : ZMod 2 := by
  classical
  exact if x ∈ A then 1 else 0

lemma setInd_of_mem {α : Type*} {A : Set α} {x : α} (hx : x ∈ A) :
    setInd A x = 1 := by
  classical
  change (if x ∈ A then (1 : ZMod 2) else 0) = 1
  simp [hx]

lemma setInd_of_notMem {α : Type*} {A : Set α} {x : α} (hx : x ∉ A) :
    setInd A x = 0 := by
  classical
  change (if x ∈ A then (1 : ZMod 2) else 0) = 0
  simp [hx]

lemma setInd_ne_zero_iff {α : Type*} {A : Set α} {x : α} :
    setInd A x ≠ 0 ↔ x ∈ A := by
  by_cases hx : x ∈ A
  · simp [setInd_of_mem hx, hx]
  · simp [setInd_of_notMem hx, hx]

private lemma eq_setInd_setOf_eq_one {α : Type*} (f : α → ZMod 2) :
    f = setInd {x : α | f x = 1} := by
  ext x
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz (f x) with h0 | h1
  · have hmem : x ∉ {x : α | f x = 1} := by simp [h0]
    rw [h0, setInd_of_notMem hmem]
  · have hmem : x ∈ {x : α | f x = 1} := h1
    rw [h1, setInd_of_mem hmem]

lemma setInd_univ {α : Type*} :
    setInd (Set.univ : Set α) = fun _ ↦ (1 : ZMod 2) := by
  ext x
  exact setInd_of_mem (Set.mem_univ x)

private lemma setInd_empty {α : Type*} :
    setInd (∅ : Set α) = (0 : α → ZMod 2) := by
  ext x
  exact setInd_of_notMem (Set.notMem_empty x)

private lemma setInd_add_setInd {α : Type*} (A B : Set α) :
    setInd A + setInd B = setInd (A ∆ B) := by
  ext x
  change setInd A x + setInd B x = setInd (A ∆ B) x
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
  · have hnot : x ∉ A ∆ B := fun h ↦ by simp [mem_symmDiff, hxA, hxB] at h
    rw [setInd_of_mem hxA, setInd_of_mem hxB, setInd_of_notMem hnot]
    decide
  · have hmem : x ∈ A ∆ B := Or.inl ⟨hxA, hxB⟩
    rw [setInd_of_mem hxA, setInd_of_notMem hxB, setInd_of_mem hmem]
    decide
  · have hmem : x ∈ A ∆ B := Or.inr ⟨hxB, hxA⟩
    rw [setInd_of_notMem hxA, setInd_of_mem hxB, setInd_of_mem hmem]
    decide
  · have hnot : x ∉ A ∆ B := fun h ↦ by simp [mem_symmDiff, hxA, hxB] at h
    rw [setInd_of_notMem hxA, setInd_of_notMem hxB, setInd_of_notMem hnot]
    decide

lemma setInd_sub_setInd {α : Type*} (A B : Set α) :
    setInd A - setInd B = setInd (A ∆ B) := by
  have hneg : ∀ f : α → ZMod 2, -f = f := fun f ↦ by
    ext x
    change -(f x) = f x
    have hz : ∀ z : ZMod 2, -z = z := by decide
    exact hz (f x)
  rw [sub_eq_add_neg, hneg, setInd_add_setInd]

private lemma setInd_union_mem {α : Type*} (M : Submodule (ZMod 2) (α → ZMod 2))
    (hmono : ∀ X Y : Set α, X ⊆ Y → setInd Y ∈ M → setInd X ∈ M)
    {A B : Set α} (hA : setInd A ∈ M) (hB : setInd B ∈ M) :
    setInd (A ∪ B) ∈ M := by
  have hdiff : setInd (A \ B) ∈ M := hmono (A \ B) A Set.sdiff_subset hA
  have heq : (A \ B) ∆ B = A ∪ B := by
    ext x
    simp only [mem_symmDiff, mem_sdiff, mem_union]
    tauto
  rw [← heq, ← setInd_add_setInd]
  exact M.add_mem hdiff hB

private lemma setInd_biUnion_mem {α ι : Type*} (M : Submodule (ZMod 2) (α → ZMod 2))
    (hmono : ∀ X Y : Set α, X ⊆ Y → setInd Y ∈ M → setInd X ∈ M)
    (s : Finset ι) (C : ι → Set α) (hC : ∀ i ∈ s, setInd (C i) ∈ M) :
    setInd (⋃ i ∈ s, C i) ∈ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [setInd_empty]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact setInd_union_mem M hmono (hC a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hC i (Finset.mem_insert_of_mem hi))

lemma setInd_biUnion_of_pairwiseDisjoint {α ι : Type*} (s : Finset ι) (C : ι → Set α)
    (hdisj : (s : Set ι).PairwiseDisjoint C) :
    setInd (⋃ i ∈ s, C i) = ∑ i ∈ s, setInd (C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [setInd_empty]
  | @insert a s ha ih =>
    have hdisj' : Disjoint (C a) (⋃ i ∈ s, C i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    have hsymm : C a ∆ (⋃ i ∈ s, C i) = C a ∪ ⋃ i ∈ s, C i :=
      hdisj'.symmDiff_eq_sup
    rw [Finset.set_biUnion_insert, ← hsymm, ← setInd_add_setInd, Finset.sum_insert ha,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

/-- Extracts a Boolean-atom partition of `α` with at least `3` `M`-non-small `R`-invariant parts
from `e ≥ 3` linearly independent elements of `R.invariants`. -/
lemma exists_boolean_partition {G : Type*} {α : Type u} [Group G] [MulAction G α]
    (M : Submodule (ZMod 2) (α → ZMod 2))
    (hmono : ∀ X Y : Set α, X ⊆ Y → setInd Y ∈ M → setInd X ∈ M)
    (hconst : setInd (Set.univ : Set α) ∉ M)
    (R : Representation (ZMod 2) G ((α → ZMod 2) ⧸ M))
    (hR : ∀ (g : G) (f : α → ZMod 2),
      R g (Submodule.Quotient.mk f) = Submodule.Quotient.mk (fun x ↦ f (g⁻¹ • x)))
    {e : ℕ} (he : 3 ≤ e) (v : Fin e → R.invariants)
    (hv : LinearIndependent (ZMod 2) v) :
    ∃ (m : ℕ) (B : Fin m → Set α), 3 ≤ m ∧
      (Pairwise fun i j ↦ Disjoint (B i) (B j)) ∧
      (⋃ i, B i = Set.univ) ∧
      (∀ i, setInd (B i) ∉ M) ∧
      (∀ i, Submodule.Quotient.mk (setInd (B i)) ∈ R.invariants) := by
  classical
  have hlift (i : Fin e) : ∃ A : Set α, Submodule.Quotient.mk (setInd A) = (v i).1 := by
    obtain ⟨f, hf⟩ := M.mkQ_surjective (v i).1
    refine ⟨{x : α | f x = 1}, ?_⟩
    rw [← eq_setInd_setOf_eq_one f]
    exact hf
  choose A hA using hlift
  have hA_inv (i : Fin e) (g : G) : setInd ((g • A i) ∆ A i) ∈ M := by
    have hv_inv := (v i).2 g
    rw [← hA i, hR] at hv_inv
    have hsmul : (fun x ↦ setInd (A i) (g⁻¹ • x)) = setInd (g • A i) := by
      ext x
      by_cases hx : x ∈ g • A i
      · have hx' : g⁻¹ • x ∈ A i := Set.mem_smul_set_iff_inv_smul_mem.mp hx
        rw [setInd_of_mem hx, setInd_of_mem hx']
      · have hx' : g⁻¹ • x ∉ A i := fun h ↦ hx (Set.mem_smul_set_iff_inv_smul_mem.mpr h)
        rw [setInd_of_notMem hx, setInd_of_notMem hx']
    rw [hsmul] at hv_inv
    have hsub := (Submodule.Quotient.eq M).mp hv_inv
    rwa [setInd_sub_setInd] at hsub
  let P : (Fin e → Bool) → Set α := fun σ ↦ ⋂ i : Fin e, if σ i then A i else (A i)ᶜ
  have hP_disj : Pairwise fun σ₁ σ₂ ↦ Disjoint (P σ₁) (P σ₂) := by
    intro σ₁ σ₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hne_i : ∃ i : Fin e, σ₁ i ≠ σ₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hne_i
    have h1 := Set.mem_iInter.mp hx₁ i
    have h2 := Set.mem_iInter.mp hx₂ i
    cases hσ₁ : σ₁ i <;> cases hσ₂ : σ₂ i <;> simp_all
  have hP_univ : (⋃ σ : Fin e → Bool, P σ) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨fun i ↦ decide (x ∈ A i), ?_⟩
    rw [Set.mem_iInter]
    intro i
    by_cases hx : x ∈ A i <;> simp [hx]
  have hP_inv (σ : Fin e → Bool) (g : G) : setInd ((g • P σ) ∆ P σ) ∈ M := by
    have hsub : (g • P σ) ∆ P σ ⊆ ⋃ i : Fin e, (g • A i) ∆ A i := by
      intro x hx
      rw [Set.mem_iUnion]
      by_contra hall
      push Not at hall
      have hiff (i : Fin e) : g⁻¹ • x ∈ A i ↔ x ∈ A i := by
        have hnot := hall i
        simp only [mem_symmDiff, Set.mem_smul_set_iff_inv_smul_mem, not_or, not_and,
          not_not] at hnot
        exact ⟨hnot.1, hnot.2⟩
      have hP_iff : g⁻¹ • x ∈ P σ ↔ x ∈ P σ := by
        simp only [P, Set.mem_iInter]
        refine forall_congr' fun i ↦ ?_
        cases σ i <;> simp [hiff i]
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · exact hx2 (hP_iff.mp (Set.mem_smul_set_iff_inv_smul_mem.mp hx1))
      · exact hx2 (Set.mem_smul_set_iff_inv_smul_mem.mpr (hP_iff.mpr hx1))
    refine hmono _ _ hsub ?_
    have hU : (⋃ i : Fin e, (g • A i) ∆ A i) =
        ⋃ i ∈ (Finset.univ : Finset (Fin e)), (g • A i) ∆ A i := by
      simp
    rw [hU]
    exact setInd_biUnion_mem M hmono Finset.univ (fun i ↦ (g • A i) ∆ A i) fun i _ ↦ hA_inv i g
  let S_nonfin : Finset (Fin e → Bool) := Finset.univ.filter fun σ ↦ setInd (P σ) ∉ M
  have hS_ne : S_nonfin.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ σ : Fin e → Bool, setInd (P σ) ∈ M := by
      intro σ
      by_contra hnot
      have hmem : σ ∈ S_nonfin := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hnot⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty σ hmem
    have hsum : setInd (Set.univ : Set α) = ∑ σ : Fin e → Bool, setInd (P σ) := by
      have hU : (⋃ σ : Fin e → Bool, P σ) =
          ⋃ σ ∈ (Finset.univ : Finset (Fin e → Bool)), P σ := by
        simp
      rw [← hP_univ, hU]
      exact setInd_biUnion_of_pairwiseDisjoint Finset.univ P (hP_disj.set_pairwise _)
    apply hconst
    rw [hsum]
    exact M.sum_mem fun σ _ ↦ hall σ
  obtain ⟨σ₀, hσ₀⟩ := hS_ne
  let S_fin : Finset (Fin e → Bool) := Finset.univ.filter fun τ ↦ τ ∉ S_nonfin
  let B₀ : S_nonfin → Set α := fun σ ↦
    if σ.1 = σ₀ then P σ₀ ∪ ⋃ τ ∈ S_fin, P τ else P σ.1
  have hB₀_disj : Pairwise fun σ₁ σ₂ : S_nonfin ↦ Disjoint (B₀ σ₁) (B₀ σ₂) := by
    intro σ₁ σ₂ hne
    have hne' : σ₁.1 ≠ σ₂.1 := fun h ↦ hne (Subtype.ext h)
    by_cases h1 : σ₁.1 = σ₀ <;> by_cases h2 : σ₂.1 = σ₀
    · exact absurd (h1.trans h2.symm) hne'
    · simp only [B₀, h1, h2, ↓reduceIte, Set.disjoint_union_left, Set.disjoint_iUnion₂_left]
      refine ⟨hP_disj (h1 ▸ hne'), fun τ hτ ↦ hP_disj ?_⟩
      intro heq
      have hτ_not : τ ∉ S_nonfin := (Finset.mem_filter.mp hτ).2
      exact hτ_not (heq ▸ σ₂.2)
    · simp only [B₀, h1, h2, ↓reduceIte, Set.disjoint_union_right, Set.disjoint_iUnion₂_right]
      refine ⟨hP_disj h1, fun τ hτ ↦ hP_disj ?_⟩
      intro heq
      have hτ_not : τ ∉ S_nonfin := (Finset.mem_filter.mp hτ).2
      exact hτ_not (heq.symm ▸ σ₁.2)
    · simp only [B₀, h1, h2, ↓reduceIte]
      exact hP_disj hne'
  have hB₀_univ : (⋃ σ : S_nonfin, B₀ σ) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    have hxU : x ∈ ⋃ τ : Fin e → Bool, P τ := hP_univ.symm ▸ Set.mem_univ x
    obtain ⟨τ, hxτ⟩ := Set.mem_iUnion.mp hxU
    by_cases hτ : τ ∈ S_nonfin
    · refine Set.mem_iUnion.mpr ⟨⟨τ, hτ⟩, ?_⟩
      by_cases heq : τ = σ₀
      · simp only [B₀, heq, ↓reduceIte, Set.mem_union]
        exact Or.inl (heq ▸ hxτ)
      · simp only [B₀, heq, ↓reduceIte]
        exact hxτ
    · refine Set.mem_iUnion.mpr ⟨⟨σ₀, hσ₀⟩, ?_⟩
      simp only [B₀, ↓reduceIte, Set.mem_union, Set.mem_iUnion]
      exact Or.inr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩, hxτ⟩
  have hB₀_mk (σ : S_nonfin) :
      (Submodule.Quotient.mk (setInd (B₀ σ)) : (α → ZMod 2) ⧸ M) =
        Submodule.Quotient.mk (setInd (P σ.1)) := by
    by_cases hσ : σ.1 = σ₀
    · rw [Submodule.Quotient.eq, setInd_sub_setInd]
      have hdisj_fin : Disjoint (P σ₀) (⋃ τ ∈ S_fin, P τ) := by
        rw [Set.disjoint_iUnion₂_right]
        intro τ hτ
        refine hP_disj fun heq ↦ (Finset.mem_filter.mp hτ).2 (heq ▸ hσ₀)
      have hdiff_eq : (B₀ σ) ∆ P σ.1 = ⋃ τ ∈ S_fin, P τ := by
        simp only [B₀, hσ, ↓reduceIte]
        ext x
        simp only [mem_symmDiff, mem_union]
        constructor
        · rintro (⟨h1 | h1, h2⟩ | ⟨h1, h2⟩)
          · exact absurd h1 h2
          · exact h1
          · exact absurd (Or.inl h1) h2
        · intro hx
          exact Or.inl ⟨Or.inr hx, fun h ↦ Set.disjoint_left.mp hdisj_fin h hx⟩
      rw [hdiff_eq]
      exact setInd_biUnion_mem M hmono S_fin P fun τ hτ ↦ by
        have hnot : τ ∉ S_nonfin := (Finset.mem_filter.mp hτ).2
        by_contra hmem
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hmem⟩)
    · simp only [B₀, hσ, ↓reduceIte]
  have hB₀_notMem (σ : S_nonfin) : setInd (B₀ σ) ∉ M := by
    intro hmem
    have h1 : (Submodule.Quotient.mk (setInd (B₀ σ)) : (α → ZMod 2) ⧸ M) = 0 :=
      (Submodule.Quotient.mk_eq_zero M).mpr hmem
    rw [hB₀_mk σ, Submodule.Quotient.mk_eq_zero] at h1
    exact (Finset.mem_filter.mp σ.2).2 h1
  have hB₀_inv (σ : S_nonfin) : Submodule.Quotient.mk (setInd (B₀ σ)) ∈ R.invariants := by
    rw [hB₀_mk σ, Representation.mem_invariants]
    intro g
    rw [hR]
    have hsmul : (fun x ↦ setInd (P σ.1) (g⁻¹ • x)) = setInd (g • P σ.1) := by
      ext x
      by_cases hx : x ∈ g • P σ.1
      · rw [setInd_of_mem hx, setInd_of_mem (Set.mem_smul_set_iff_inv_smul_mem.mp hx)]
      · rw [setInd_of_notMem hx,
          setInd_of_notMem (fun h ↦ hx (Set.mem_smul_set_iff_inv_smul_mem.mpr h))]
    rw [hsmul, Submodule.Quotient.eq, setInd_sub_setInd]
    exact hP_inv σ.1 g
  have hcard : 3 ≤ Fintype.card S_nonfin := by
    let Q := (α → ZMod 2) ⧸ M
    let w : Fin e → Q := fun i ↦ (v i).1
    have hw_ind : LinearIndependent (ZMod 2) w := by
      rw [linearIndependent_iff']
      intro s g hg i hi
      apply linearIndependent_iff'.mp hv s g _ i hi
      apply Subtype.ext
      simpa [w] using hg
    let S_span : Submodule (ZMod 2) Q :=
      Submodule.span (ZMod 2) (Set.range fun σ : S_nonfin ↦ Submodule.Quotient.mk (setInd (B₀ σ)))
    have hw_mem (i : Fin e) : w i ∈ S_span := by
      let F_i : Finset (Fin e → Bool) := Finset.univ.filter fun σ ↦ σ i = true
      have hAi_eq : A i = ⋃ σ ∈ F_i, P σ := by
        ext x
        simp only [F_i, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          refine ⟨fun j ↦ decide (x ∈ A j), by simp [hx], ?_⟩
          rw [Set.mem_iInter]
          intro j
          by_cases hj : x ∈ A j <;> simp [hj]
        · rintro ⟨σ, hσi, hxP⟩
          have hmem := Set.mem_iInter.mp hxP i
          simpa [hσi] using hmem
      have hAi_ind : setInd (A i) = ∑ σ ∈ F_i, setInd (P σ) := by
        rw [hAi_eq]
        exact setInd_biUnion_of_pairwiseDisjoint F_i P (hP_disj.set_pairwise _)
      have hwi_eq : w i = ∑ σ ∈ F_i, (Submodule.Quotient.mk (setInd (P σ)) : Q) := by
        dsimp only [w]
        rw [← hA i, hAi_ind]
        change M.mkQ (∑ σ ∈ F_i, setInd (P σ)) = ∑ σ ∈ F_i, M.mkQ (setInd (P σ))
        exact map_sum M.mkQ _ F_i
      rw [hwi_eq]
      refine Submodule.sum_mem _ fun σ _ ↦ ?_
      by_cases hσ : σ ∈ S_nonfin
      · rw [← hB₀_mk ⟨σ, hσ⟩]
        exact Submodule.subset_span ⟨⟨σ, hσ⟩, rfl⟩
      · have h0 : (Submodule.Quotient.mk (setInd (P σ)) : Q) = 0 := by
          rw [Submodule.Quotient.mk_eq_zero]
          by_contra hnot
          exact hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hnot⟩)
        rw [h0]
        exact S_span.zero_mem
    let w' : Fin e → S_span := fun i ↦ ⟨w i, hw_mem i⟩
    have hw'_ind : LinearIndependent (ZMod 2) w' := by
      rw [linearIndependent_iff']
      intro s g hg i hi
      exact linearIndependent_iff'.mp hw_ind s g (by simpa using congrArg Subtype.val hg) i hi
    have hle1 : Cardinal.lift.{u, 0} (e : Cardinal.{0}) ≤
        Cardinal.lift.{0, u} (Module.rank (ZMod 2) S_span) := by
      simpa using hw'_ind.cardinal_lift_le_rank
    have hle2 : Cardinal.lift.{0, u} (Module.rank (ZMod 2) S_span) ≤
        Cardinal.lift.{u, 0} (Fintype.card S_nonfin : Cardinal.{0}) := by
      calc Cardinal.lift.{0, u} (Module.rank (ZMod 2) S_span)
          ≤ Cardinal.lift.{0, u} (Cardinal.mk (Set.range fun σ : S_nonfin ↦
              (Submodule.Quotient.mk (setInd (B₀ σ)) : Q))) :=
            Cardinal.lift_le.mpr (rank_span_le _)
        _ ≤ Cardinal.lift.{u, 0} (Cardinal.mk S_nonfin) := Cardinal.mk_range_le_lift
        _ = Cardinal.lift.{u, 0} (Fintype.card S_nonfin : Cardinal.{0}) := by
          rw [Cardinal.mk_fintype]
    have hle_c : Cardinal.lift.{u, 0} (e : Cardinal.{0}) ≤
        Cardinal.lift.{u, 0} (Fintype.card S_nonfin : Cardinal.{0}) :=
      hle1.trans hle2
    simp only [Cardinal.lift_natCast] at hle_c
    exact le_trans he (Nat.cast_le.mp hle_c)
  let eqv := (Fintype.equivFin S_nonfin).symm
  refine ⟨Fintype.card S_nonfin, fun j ↦ B₀ (eqv j), hcard, ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ hj
    exact hB₀_disj (eqv.injective.ne hj)
  · rw [← hB₀_univ]
    exact Function.Surjective.iUnion_comp eqv.surjective B₀
  · intro j
    exact hB₀_notMem (eqv j)
  · intro j
    exact hB₀_inv (eqv j)

end Helpers

/-! ### 2. Proposition 2.5 (5): Algebraic Relative Ends and the Commensurator -/

section CommensuratorDichotomy

private lemma subgroup_le_commensurator {G : Type*} [Group G] (K : Subgroup G) :
    K ≤ Subgroup.Commensurable.commensurator K := by
  intro k hk
  rw [Subgroup.Commensurable.commensurator_mem_iff]
  have hconj : MulAut.conj k • K = K := by
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    change (MulAut.conj k)⁻¹ x ∈ K ↔ x ∈ K
    simp only [MulAut.conj_inv_apply]
    exact ⟨fun h ↦ by
      have h' := K.mul_mem (K.mul_mem hk h) (K.inv_mem hk)
      simpa [mul_assoc] using h',
      fun h ↦ K.mul_mem (K.mul_mem (K.inv_mem hk) h) hk⟩
  rw [hconj]

private lemma exists_finset_mul_subset_of_mem_commensurator {G : Type*} [Group G]
    (K : Subgroup G) {g : G} (hg : g ∈ Subgroup.Commensurable.commensurator K) :
    ∃ F : Finset G, ∀ k ∈ K, ∃ s ∈ F, ∃ k' ∈ K, k * g = s * k' := by
  classical
  rw [Subgroup.Commensurable.commensurator_mem_iff] at hg
  have : (MulAut.conj g • K).IsFiniteRelIndex K := hg.1
  have : ((MulAut.conj g • K).subgroupOf K).FiniteIndex := inferInstance
  let _ : Fintype (K ⧸ (MulAut.conj g • K).subgroupOf K) :=
    Subgroup.fintypeQuotientOfFiniteIndex
  let F : Finset G :=
    Finset.univ.image (fun q : K ⧸ (MulAut.conj g • K).subgroupOf K ↦
      ((Quotient.out q : K) : G) * g)
  refine ⟨F, fun k hk ↦ ?_⟩
  let kK : K := ⟨k, hk⟩
  let q : K ⧸ (MulAut.conj g • K).subgroupOf K := QuotientGroup.mk kK
  let r : K := Quotient.out q
  have hrq : (r : K ⧸ (MulAut.conj g • K).subgroupOf K) = q := Quotient.out_eq' q
  have hmem : r⁻¹ * kK ∈ (MulAut.conj g • K).subgroupOf K := QuotientGroup.eq.mp hrq
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hmem
  change (MulAut.conj g)⁻¹ ((r⁻¹ * kK : K) : G) ∈ K at hmem
  simp only [MulAut.conj_inv_apply, Subgroup.coe_mul, InvMemClass.coe_inv] at hmem
  refine ⟨(r : G) * g, Finset.mem_image_of_mem _ (Finset.mem_univ q),
    g⁻¹ * ((r : G)⁻¹ * k) * g, hmem, ?_⟩
  group

private def rightMulMap {G : Type*} [Group G] (c : G) :
    (G → ZMod 2) →ₗ[ZMod 2] (G → ZMod 2) where
  toFun f x := f (x * c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma rightMulMap_one {G : Type*} [Group G] :
    rightMulMap (1 : G) = LinearMap.id := by
  ext f x
  simp [rightMulMap]

private lemma rightMulMap_mul {G : Type*} [Group G] (c₁ c₂ : G) :
    rightMulMap (c₁ * c₂) = (rightMulMap c₁).comp (rightMulMap c₂) := by
  ext f x
  simp [rightMulMap, mul_assoc]

private lemma rightMulMap_comm_leftMul {G : Type*} [Group G] (g c : G) (f : G → ZMod 2) :
    leftMulRepresentation G g (rightMulMap c f) =
      rightMulMap c (leftMulRepresentation G g f) := by
  ext x
  simp [rightMulMap, leftMulRepresentation_apply, mul_assoc]

private lemma rightMulMap_mem_kFiniteSubmodule {G : Type*} [Group G] (K : Subgroup G)
    {c : G} (hc : c ∈ Subgroup.Commensurable.commensurator K) {f : G → ZMod 2}
    (hf : f ∈ kFiniteSubmodule G K) :
    rightMulMap c f ∈ kFiniteSubmodule G K := by
  classical
  obtain ⟨F₀, hF₀⟩ := (mem_kFiniteSubmodule_iff K f).mp hf
  obtain ⟨Fc, hFc⟩ := exists_finset_mul_subset_of_mem_commensurator K (Subgroup.inv_mem _ hc)
  refine (mem_kFiniteSubmodule_iff K _).mpr
    ⟨F₀.biUnion fun s₀ ↦ Fc.image (s₀ * ·), fun x hx ↦ ?_⟩
  obtain ⟨s₀, hs₀, k, hk, hmul⟩ := hF₀ (x * c) hx
  obtain ⟨s, hs, k', hk', hkc⟩ := hFc k hk
  refine ⟨s₀ * s, Finset.mem_biUnion.mpr ⟨s₀, hs₀, Finset.mem_image_of_mem _ hs⟩, k', hk', ?_⟩
  calc x = (x * c) * c⁻¹ := (mul_inv_cancel_right x c).symm
    _ = (s₀ * k) * c⁻¹ := by rw [hmul]
    _ = s₀ * (k * c⁻¹) := mul_assoc _ _ _
    _ = s₀ * (s * k') := by rw [hkc]
    _ = (s₀ * s) * k' := (mul_assoc _ _ _).symm

private noncomputable def commensuratorInvariantsAction {G : Type*} [Group G] (K : Subgroup G) :
    Subgroup.Commensurable.commensurator K →*
      Equiv.Perm (quotKFiniteRepresentation G K).invariants where
  toFun c :=
    let mapQ (d : Subgroup.Commensurable.commensurator K) :
        ((G → ZMod 2) ⧸ kFiniteSubmodule G K) →ₗ[ZMod 2]
          ((G → ZMod 2) ⧸ kFiniteSubmodule G K) :=
      (kFiniteSubmodule G K).mapQ (kFiniteSubmodule G K) (rightMulMap (d : G))
        fun _ hf ↦ rightMulMap_mem_kFiniteSubmodule K d.2 hf
    have mapQ_comm (d : Subgroup.Commensurable.commensurator K) (g : G)
        (q : (G → ZMod 2) ⧸ kFiniteSubmodule G K) :
        mapQ d (quotKFiniteRepresentation G K g q) =
          quotKFiniteRepresentation G K g (mapQ d q) := by
      refine Quotient.inductionOn q fun f ↦ ?_
      change Submodule.Quotient.mk (rightMulMap (d : G) (leftMulRepresentation G g f)) =
        Submodule.Quotient.mk (leftMulRepresentation G g (rightMulMap (d : G) f))
      rw [rightMulMap_comm_leftMul]
    have mapQ_one (q : (G → ZMod 2) ⧸ kFiniteSubmodule G K) : mapQ 1 q = q := by
      refine Quotient.inductionOn q fun f ↦ ?_
      change Submodule.Quotient.mk (rightMulMap (1 : G) f) = Submodule.Quotient.mk f
      simp [rightMulMap_one]
    have mapQ_mul (d₁ d₂ : Subgroup.Commensurable.commensurator K)
        (q : (G → ZMod 2) ⧸ kFiniteSubmodule G K) :
        mapQ d₁ (mapQ d₂ q) = mapQ (d₁ * d₂) q := by
      refine Quotient.inductionOn q fun f ↦ ?_
      change Submodule.Quotient.mk (rightMulMap (d₁ : G) (rightMulMap (d₂ : G) f)) =
        Submodule.Quotient.mk
          (rightMulMap ((d₁ * d₂ : Subgroup.Commensurable.commensurator K) : G) f)
      simp [rightMulMap_mul]
    let act (d : Subgroup.Commensurable.commensurator K)
        (v : (quotKFiniteRepresentation G K).invariants) :
        (quotKFiniteRepresentation G K).invariants :=
      ⟨mapQ d v.1, fun g ↦ by rw [← mapQ_comm d g v.1, v.2 g]⟩
    { toFun := act c
      invFun := act c⁻¹
      left_inv := fun v ↦ Subtype.ext (by
        change mapQ c⁻¹ (mapQ c v.1) = v.1
        rw [mapQ_mul, inv_mul_cancel, mapQ_one])
      right_inv := fun v ↦ Subtype.ext (by
        change mapQ c (mapQ c⁻¹ v.1) = v.1
        rw [mapQ_mul, mul_inv_cancel, mapQ_one]) }
  map_one' := by
    ext v
    obtain ⟨f, hf⟩ := (kFiniteSubmodule G K).mkQ_surjective v.1
    change (((kFiniteSubmodule G K).mapQ (kFiniteSubmodule G K) (rightMulMap (1 : G))
      fun _ h ↦ rightMulMap_mem_kFiniteSubmodule K (1 : Subgroup.Commensurable.commensurator K).2
        h) v.1) = v.1
    rw [← hf]
    change Submodule.Quotient.mk (rightMulMap (1 : G) f) = Submodule.Quotient.mk f
    simp [rightMulMap_one]
  map_mul' c₁ c₂ := by
    ext v
    obtain ⟨f, hf⟩ := (kFiniteSubmodule G K).mkQ_surjective v.1
    change (((kFiniteSubmodule G K).mapQ (kFiniteSubmodule G K)
      (rightMulMap ((c₁ * c₂ : Subgroup.Commensurable.commensurator K) : G))
      fun _ h ↦ rightMulMap_mem_kFiniteSubmodule K (c₁ * c₂).2 h) v.1) =
      (((kFiniteSubmodule G K).mapQ (kFiniteSubmodule G K) (rightMulMap (c₁ : G))
        fun _ h ↦ rightMulMap_mem_kFiniteSubmodule K c₁.2 h)
        (((kFiniteSubmodule G K).mapQ (kFiniteSubmodule G K) (rightMulMap (c₂ : G))
          fun _ h ↦ rightMulMap_mem_kFiniteSubmodule K c₂.2 h) v.1))
    rw [← hf]
    change Submodule.Quotient.mk
        (rightMulMap ((c₁ * c₂ : Subgroup.Commensurable.commensurator K) : G) f) =
      Submodule.Quotient.mk (rightMulMap (c₁ : G) (rightMulMap (c₂ : G) f))
    simp [rightMulMap_mul]

private lemma commensuratorInvariantsAction_apply_mk {G : Type*} [Group G] (K : Subgroup G)
    (c : Subgroup.Commensurable.commensurator K) (f : G → ZMod 2)
    (hf : Submodule.Quotient.mk f ∈ (quotKFiniteRepresentation G K).invariants) :
    (commensuratorInvariantsAction K c ⟨Submodule.Quotient.mk f, hf⟩).1 =
      Submodule.Quotient.mk (rightMulMap (c : G) f) := rfl

private lemma exists_mem_not_mul_finset_of_not_finiteIndex {G : Type*} [Group G]
    (K : Subgroup G) (C : Subgroup G) (C₀ : Subgroup C)
    (hinf : ¬ ((K.subgroupOf C).subgroupOf C₀).FiniteIndex) (F : Finset G) :
    ∃ c : C₀, ∀ s ∈ F, ∀ k ∈ K, ((c : C) : G) ≠ s * k := by
  by_contra hnot
  push Not at hnot
  let H : Subgroup C₀ := (K.subgroupOf C).subgroupOf C₀
  let φ : (C₀ ⧸ H) → G ⧸ K :=
    Quotient.lift (fun c : C₀ ↦ (((c : C) : G) : G ⧸ K)) fun a b hab ↦ by
      change QuotientGroup.leftRel H a b at hab
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at hab
      rw [QuotientGroup.eq]
      exact hab
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hq ↦ ?_) hq
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    exact QuotientGroup.eq.mp hq
  have hrange : Set.range φ ⊆ QuotientGroup.mk '' (F : Set G) := by
    rintro _ ⟨q, rfl⟩
    refine Quotient.inductionOn q fun c ↦ ?_
    obtain ⟨s, hs, k, hk, hmul⟩ := hnot c
    refine ⟨s, Finset.mem_coe.mpr hs, ?_⟩
    change ((s : G) : G ⧸ K) = (((c : C) : G) : G ⧸ K)
    rw [hmul, QuotientGroup.eq]
    simpa using K.inv_mem hk
  have hfin_range : (Set.range φ).Finite :=
    (F.finite_toSet.image (QuotientGroup.mk : G → G ⧸ K)).subset hrange
  have _ : Finite (Set.range φ) := hfin_range
  have _ : Finite (C₀ ⧸ H) := Finite.of_equiv _ (Equiv.ofInjective φ hφ_inj).symm
  exact hinf Subgroup.finiteIndex_of_finite_quotient

/-- **Proposition 2.5 (5)** (Kropholler–Roller, Theorem 1.3): If $G$ and $K \le G$ are finitely
generated and $[ \mathrm{Comm}_G(K) : K ] = \infty$, then
$\widetilde{e}(G, K) \in \{1, 2, \infty\}$. -/
theorem tildeEndCount_mem_of_fg_infiniteIndex_commensurator {G : Type*} [Group G]
    (K : Subgroup G) [Group.FG G] [Group.FG K]
    (hinf : ¬ (K.subgroupOf (Subgroup.Commensurable.commensurator K)).FiniteIndex) :
    tildeEndCount G K ∈ ({1, 2, ⊤} : Set ℕ∞) := by
  classical
  let C := Subgroup.Commensurable.commensurator K
  have hK_notFin : ¬ K.FiniteIndex := not_finiteIndex_of_not_finiteIndex_subgroupOf K C hinf
  have hne0 : tildeEndCount G K ≠ 0 := fun h0 ↦
    hK_notFin ((tildeEndCount_eq_zero_iff_finiteIndex K).mp h0)
  by_contra hnot
  obtain ⟨e, he, hdim⟩ := exists_nat_ge_three_of_dimZ2_not_mem hne0 hnot
  obtain ⟨hfinV, v, hv⟩ := finite_and_linearIndependent_of_dimZ2_eq_nat hdim
  have hconst : setInd (Set.univ : Set G) ∉ kFiniteSubmodule G K := by
    rw [setInd_univ, mem_kFiniteSubmodule_iff]
    rintro ⟨F, hF⟩
    have hsur : (Set.univ : Set (G ⧸ K)) ⊆ QuotientGroup.mk '' (F : Set G) := by
      intro q _
      refine Quotient.inductionOn q fun x ↦ ?_
      obtain ⟨s, hs, k, hk, rfl⟩ := hF x one_ne_zero
      exact ⟨s, Finset.mem_coe.mpr hs, (QuotientGroup.eq.mpr (by simpa using hk)).symm⟩
    have hfin : (Set.univ : Set (G ⧸ K)).Finite :=
      (F.finite_toSet.image QuotientGroup.mk).subset hsur
    have _ : Finite (G ⧸ K) := Set.finite_univ_iff.mp hfin
    exact hK_notFin Subgroup.finiteIndex_of_finite_quotient
  have hmono : ∀ X Y : Set G, X ⊆ Y →
      setInd Y ∈ kFiniteSubmodule G K → setInd X ∈ kFiniteSubmodule G K := by
    intro X Y hXY hY
    rw [mem_kFiniteSubmodule_iff] at hY ⊢
    obtain ⟨F, hF⟩ := hY
    refine ⟨F, fun x hx ↦ hF x (setInd_ne_zero_iff.mpr (hXY (setInd_ne_zero_iff.mp hx)))⟩
  obtain ⟨m, B, hm, hB_disj, hB_univ, hB_notMem, hB_inv⟩ :=
    exists_boolean_partition (kFiniteSubmodule G K) hmono hconst (quotKFiniteRepresentation G K)
      (fun _ _ ↦ rfl) he v hv
  have hB_symm (g : G) (j : Fin m) :
      ∃ F : Finset G, ∀ x ∈ (g • B j) ∆ B j, ∃ s ∈ F, ∃ k ∈ K, x = s * k := by
    have hinv := hB_inv j
    rw [Representation.mem_invariants] at hinv
    specialize hinv g
    change Submodule.Quotient.mk (leftMulRepresentation G g (setInd (B j))) =
      Submodule.Quotient.mk (setInd (B j)) at hinv
    have hsmul : leftMulRepresentation G g (setInd (B j)) = setInd (g • B j) := by
      ext x
      by_cases hx : x ∈ g • B j
      · rw [leftMulRepresentation_apply, setInd_of_mem hx]
        exact setInd_of_mem (Set.mem_smul_set_iff_inv_smul_mem.mp hx)
      · rw [leftMulRepresentation_apply, setInd_of_notMem hx]
        exact setInd_of_notMem (fun h ↦ hx (Set.mem_smul_set_iff_inv_smul_mem.mpr h))
    rw [hsmul, Submodule.Quotient.eq, setInd_sub_setInd, mem_kFiniteSubmodule_iff] at hinv
    obtain ⟨F, hF⟩ := hinv
    exact ⟨F, fun x hx ↦ hF x (setInd_ne_zero_iff.mpr hx)⟩
  let act := commensuratorInvariantsAction K
  let _ : Finite (quotKFiniteRepresentation G K).invariants := hfinV
  have : Finite (Equiv.Perm (quotKFiniteRepresentation G K).invariants) := inferInstance
  have : Finite act.range := Subtype.finite
  let C₀ : Subgroup C := act.ker
  have : C₀.FiniteIndex := Subgroup.finiteIndex_ker act
  have hC₀_inf : ¬ ((K.subgroupOf C).subgroupOf C₀).FiniteIndex :=
    not_finiteIndex_subgroupOf_of_finiteIndex K C C₀ hinf
  obtain ⟨S₀, hS₀_gen, hS₀_fin⟩ := Group.fg_iff.mp ‹Group.FG G›
  let S : Finset G := hS₀_fin.toFinset ∪ hS₀_fin.toFinset.image (·⁻¹)
  have hS_gen : Subgroup.closure (S : Set G) = ⊤ := by
    rw [eq_top_iff, ← hS₀_gen]
    refine Subgroup.closure_mono fun s hs ↦ ?_
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hS₀_fin.mem_toFinset.mpr hs))
  have hS_symm : ∀ s ∈ S, s⁻¹ ∈ S := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs0 | hs1
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs0)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs1
      rw [inv_inv]
      exact Finset.mem_union_left _ ha
  obtain ⟨T₀, hT₀_gen, hT₀_fin⟩ := Group.fg_iff.mp ‹Group.FG K›
  let T : Finset K := hT₀_fin.toFinset ∪ hT₀_fin.toFinset.image (·⁻¹)
  have hT_gen : Subgroup.closure (T : Set K) = ⊤ := by
    rw [eq_top_iff, ← hT₀_gen]
    refine Subgroup.closure_mono fun t ht ↦ ?_
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hT₀_fin.mem_toFinset.mpr ht))
  have hT_symm : ∀ t ∈ T, t⁻¹ ∈ T := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht0 | ht1
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht0)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht1
      rw [inv_inv]
      exact Finset.mem_union_left _ ha
  choose F_symm hF_symm using hB_symm
  let F₀ : Finset G :=
    insert 1 (S.biUnion fun s ↦ Finset.univ.biUnion fun j : Fin m ↦ F_symm s⁻¹ j)
  have hF₀_one : (1 : G) ∈ F₀ := Finset.mem_insert_self _ _
  have hF₀_step (s : G) (hs : s ∈ S) (j : Fin m) (x : G)
      (hxnot : ¬ ∃ u ∈ F₀, ∃ k ∈ K, x = u * k) :
      s * x ∈ B j ↔ x ∈ B j := by
    have hnot : x ∉ (s⁻¹ • B j) ∆ B j := by
      intro hmem
      obtain ⟨u, hu, k, hk, hxk⟩ := hF_symm s⁻¹ j x hmem
      exact hxnot ⟨u, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨s, hs, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hu⟩⟩), k, hk, hxk⟩
    have hiff : x ∈ s⁻¹ • B j ↔ x ∈ B j := by
      by_contra hne
      apply hnot
      rw [mem_symmDiff]
      tauto
    simpa [Set.mem_smul_set_iff_inv_smul_mem] using hiff
  let F_T : Finset G := T.biUnion fun t ↦ Finset.univ.biUnion fun j : Fin m ↦ F_symm (t : G)⁻¹ j
  let F_F0 : Finset G := F₀.biUnion fun f ↦ Finset.univ.biUnion fun j : Fin m ↦ F_symm f⁻¹ j
  let F_bad : Finset G := F_T ∪ F_F0
  let F_cov_piece (w : G) : Finset G :=
    if h : ∃ x ∈ C, ∃ k₁ ∈ K, ∃ k₂ ∈ K, x = k₁ * w * k₂ then
      (exists_finset_mul_subset_of_mem_commensurator K h.choose_spec.1).choose
    else ∅
  let F_cov : Finset G := (F_bad ∪ F_bad.image (·⁻¹)).biUnion F_cov_piece
  obtain ⟨c₀, hc₀⟩ := exists_mem_not_mul_finset_of_not_finiteIndex K C C₀ hC₀_inf F_cov
  let c : G := (c₀ : C)
  have hc_not_double : ∀ w ∈ F_bad ∪ F_bad.image (·⁻¹),
      ∀ k₁ ∈ K, ∀ k₂ ∈ K, c ≠ k₁ * w * k₂ := by
    intro w hw k₁ hk₁ k₂ hk₂ heq
    have hex : ∃ x ∈ C, ∃ a ∈ K, ∃ b ∈ K, x = a * w * b := ⟨c, c₀.1.2, k₁, hk₁, k₂, hk₂, heq⟩
    let xw := hex.choose
    have hxw_mem : xw ∈ C := hex.choose_spec.1
    obtain ⟨a, ha, b, hb, hxw_eq⟩ := hex.choose_spec.2
    let Fw := (exists_finset_mul_subset_of_mem_commensurator K hxw_mem).choose
    have hFw : ∀ k ∈ K, ∃ s ∈ Fw, ∃ k' ∈ K, k * xw = s * k' :=
      (exists_finset_mul_subset_of_mem_commensurator K hxw_mem).choose_spec
    obtain ⟨s, hs, k', hk', hsk'⟩ := hFw (k₁ * a⁻¹) (K.mul_mem hk₁ (K.inv_mem ha))
    have hs_cov : s ∈ F_cov := by
      refine Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩
      dsimp only [F_cov_piece]
      split_ifs
      exact hs
    apply hc₀ s hs_cov (k' * (b⁻¹ * k₂)) (K.mul_mem hk' (K.mul_mem (K.inv_mem hb) hk₂))
    change c = s * (k' * (b⁻¹ * k₂))
    calc c = k₁ * w * k₂ := heq
      _ = k₁ * (a⁻¹ * xw * b⁻¹) * k₂ := by dsimp only [xw]; rw [hxw_eq]; group
      _ = ((k₁ * a⁻¹) * xw) * (b⁻¹ * k₂) := by group
      _ = (s * k') * (b⁻¹ * k₂) := by rw [hsk']
      _ = s * (k' * (b⁻¹ * k₂)) := mul_assoc _ _ _
  have hc_avoid (d : G) (hd : d = c ∨ d = c⁻¹) (w : G) (hw : w ∈ F_bad)
      (k₁ k₂ : G) (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K) : k₁ * d ≠ w * k₂ := by
    intro heq
    rcases hd with rfl | rfl
    · apply hc_not_double w (Finset.mem_union_left _ hw) k₁⁻¹ (K.inv_mem hk₁) k₂ hk₂
      calc c = k₁⁻¹ * (k₁ * c) := (inv_mul_cancel_left _ _).symm
        _ = k₁⁻¹ * (w * k₂) := by rw [heq]
        _ = k₁⁻¹ * w * k₂ := (mul_assoc _ _ _).symm
    · apply hc_not_double w⁻¹ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
        k₂⁻¹ (K.inv_mem hk₂) k₁ hk₁
      have heq' := congrArg (·⁻¹) heq
      simp only [mul_inv_rev, inv_inv] at heq'
      calc c = (c * k₁⁻¹) * k₁ := (inv_mul_cancel_right _ _).symm
        _ = (k₂⁻¹ * w⁻¹) * k₁ := by rw [heq']
  have hpart_exists (x : G) : ∃ j : Fin m, x ∈ B j := by
    have hx : x ∈ ⋃ j, B j := hB_univ.symm ▸ Set.mem_univ x
    exact Set.mem_iUnion.mp hx
  obtain ⟨i₀, hi₀⟩ := hpart_exists c
  obtain ⟨j₀, hj₀⟩ := hpart_exists c⁻¹
  have hF₀K_sub (d : G) (hd : d = c ∨ d = c⁻¹) (p₀ : Fin m) (hp₀ : d ∈ B p₀) :
      ∀ f ∈ F₀, ∀ k ∈ K, f * k * d ∈ B p₀ := by
    have hKd : ∀ k ∈ K, k * d ∈ B p₀ := by
      intro k hk
      let kK : K := ⟨k, hk⟩
      have hkK : kK ∈ Subgroup.closure (T : Set K) := hT_gen.symm ▸ Subgroup.mem_top kK
      change (kK : G) * d ∈ B p₀
      refine @Subgroup.closure_induction_left K _ (T : Set K) (fun y _ ↦ (y : G) * d ∈ B p₀)
        (by simpa using hp₀) ?_ ?_ kK hkK
      · intro t ht y _ hy
        have hnot : (y : G) * d ∉ ((t : G)⁻¹ • B p₀) ∆ B p₀ := by
          intro hmem
          obtain ⟨w, hw, k', hk', hwk⟩ := hF_symm (t : G)⁻¹ p₀ ((y : G) * d) hmem
          exact hc_avoid d hd w
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨t, ht, Finset.mem_biUnion.mpr ⟨p₀, Finset.mem_univ p₀, hw⟩⟩))
            (y : G) k' y.2 hk' hwk
        have hiff : (y : G) * d ∈ (t : G)⁻¹ • B p₀ ↔ (y : G) * d ∈ B p₀ := by
          by_contra hne
          apply hnot
          rw [mem_symmDiff]
          tauto
        have hsmul : (t : G) * ((y : G) * d) ∈ B p₀ := by
          simpa [Set.mem_smul_set_iff_inv_smul_mem] using hiff.mpr hy
        simpa [mul_assoc] using hsmul
      · intro t ht y _ hy
        have ht' := hT_symm t ht
        have hnot : (y : G) * d ∉ (((t⁻¹ : K) : G)⁻¹ • B p₀) ∆ B p₀ := by
          intro hmem
          obtain ⟨w, hw, k', hk', hwk⟩ := hF_symm ((t⁻¹ : K) : G)⁻¹ p₀ ((y : G) * d) hmem
          exact hc_avoid d hd w
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨t⁻¹, ht', Finset.mem_biUnion.mpr ⟨p₀, Finset.mem_univ p₀, hw⟩⟩))
            (y : G) k' y.2 hk' hwk
        have hiff : (y : G) * d ∈ ((t⁻¹ : K) : G)⁻¹ • B p₀ ↔ (y : G) * d ∈ B p₀ := by
          by_contra hne
          apply hnot
          rw [mem_symmDiff]
          tauto
        have hsmul : ((t⁻¹ : K) : G) * ((y : G) * d) ∈ B p₀ := by
          simpa [Set.mem_smul_set_iff_inv_smul_mem] using hiff.mpr hy
        simpa [mul_assoc] using hsmul
    intro f hf k hk
    have hkd : k * d ∈ B p₀ := hKd k hk
    have hnot : k * d ∉ (f⁻¹ • B p₀) ∆ B p₀ := by
      intro hmem
      obtain ⟨w, hw, k', hk', hwk⟩ := hF_symm f⁻¹ p₀ (k * d) hmem
      exact hc_avoid d hd w
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨f, hf, Finset.mem_biUnion.mpr ⟨p₀, Finset.mem_univ p₀, hw⟩⟩))
        k k' hk hk' hwk
    have hiff : k * d ∈ f⁻¹ • B p₀ ↔ k * d ∈ B p₀ := by
      by_contra hne
      apply hnot
      rw [mem_symmDiff]
      tauto
    have hsmul : f * (k * d) ∈ B p₀ := by
      simpa [Set.mem_smul_set_iff_inv_smul_mem] using hiff.mpr hkd
    simpa [mul_assoc] using hsmul
  have hF₀K_c : ∀ f ∈ F₀, ∀ k ∈ K, f * k * c ∈ B i₀ := hF₀K_sub c (Or.inl rfl) i₀ hi₀
  have hF₀K_cinv : ∀ f ∈ F₀, ∀ k ∈ K, f * k * c⁻¹ ∈ B j₀ := hF₀K_sub c⁻¹ (Or.inr rfl) j₀ hj₀
  have hdisj_walk (k ℓ : Fin m) (hk : k ≠ i₀) (hℓ : ℓ ≠ j₀) :
      ∀ x : G, ¬ (x ∈ B k ∧ x * c⁻¹ ∈ B ℓ) := by
    intro x hx
    have hstep (s : G) (hs : s ∈ S) (y : G) (hy : y ∈ B k ∧ y * c⁻¹ ∈ B ℓ) :
        s * y ∈ B k ∧ (s * y) * c⁻¹ ∈ B ℓ := by
      have hy_not : ¬ ∃ u ∈ F₀, ∃ a ∈ K, y = u * a := by
        rintro ⟨u, hu, a, ha, rfl⟩
        have hmem := hF₀K_cinv u hu a ha
        exact Set.disjoint_left.mp (hB_disj hℓ) hy.2 hmem
      have hyc_not : ¬ ∃ u ∈ F₀, ∃ a ∈ K, y * c⁻¹ = u * a := by
        rintro ⟨u, hu, a, ha, heq⟩
        have hy_eq : y = u * a * c := by
          calc y = (y * c⁻¹) * c := (inv_mul_cancel_right y c).symm
            _ = u * a * c := by rw [heq]
        have hmem := hF₀K_c u hu a ha
        rw [← hy_eq] at hmem
        exact Set.disjoint_left.mp (hB_disj hk) hy.1 hmem
      refine ⟨(hF₀_step s hs k y hy_not).mpr hy.1, ?_⟩
      rw [mul_assoc]
      exact (hF₀_step s hs ℓ (y * c⁻¹) hyc_not).mpr hy.2
    have hall : ∀ g ∈ Subgroup.closure (S : Set G), g * x ∈ B k ∧ (g * x) * c⁻¹ ∈ B ℓ := by
      intro g hg
      refine Subgroup.closure_induction_left
        (p := fun g _ ↦ g * x ∈ B k ∧ (g * x) * c⁻¹ ∈ B ℓ)
        (by simpa using hx) ?_ ?_ hg
      · intro s hs y _ hy
        simpa [mul_assoc] using hstep s hs (y * x) hy
      · intro s hs y _ hy
        simpa [mul_assoc] using hstep s⁻¹ (hS_symm s hs) (y * x) hy
    have h1 := hall x⁻¹ (hS_gen.symm ▸ Subgroup.mem_top x⁻¹)
    rw [inv_mul_cancel] at h1
    have h1_mem := hF₀K_cinv 1 hF₀_one 1 K.one_mem
    rw [mul_one] at h1_mem
    exact Set.disjoint_left.mp (hB_disj hℓ) h1.2 h1_mem
  have hBk_sub (k : Fin m) (hk : k ≠ i₀) : ∀ x ∈ B k, x * c⁻¹ ∈ B j₀ := by
    intro x hx
    obtain ⟨ℓ, hℓ⟩ := hpart_exists (x * c⁻¹)
    by_contra hne
    exact hdisj_walk k ℓ hk (fun heq ↦ hne (heq ▸ hℓ)) x ⟨hx, hℓ⟩
  have hk₁_ex : ∃ k₁ : Fin m, k₁ ≠ i₀ ∧ k₁ ≠ j₀ := by
    have hcard : ({i₀, j₀} : Finset (Fin m)).card < Fintype.card (Fin m) := by
      calc ({i₀, j₀} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
        _ < m := by omega
        _ = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    obtain ⟨k₁, hk₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk₁
    exact ⟨k₁, hk₁.2.1, hk₁.2.2⟩
  obtain ⟨k₁, hk₁_i, hk₁_j⟩ := hk₁_ex
  have hk₁_diff : B k₁ ⊆ {x : G | x * c⁻¹ ∈ B k₁} ∆ B k₁ := by
    intro x hx
    have hxj : x * c⁻¹ ∈ B j₀ := hBk_sub k₁ hk₁_i x hx
    have hxnot : x * c⁻¹ ∉ B k₁ := fun h ↦ Set.disjoint_left.mp (hB_disj hk₁_j) h hxj
    exact Or.inr ⟨hx, hxnot⟩
  have hfix : (commensuratorInvariantsAction K c₀.1⁻¹ ⟨Submodule.Quotient.mk (setInd (B k₁)),
      hB_inv k₁⟩).1 = Submodule.Quotient.mk (setInd (B k₁)) := by
    have hker : c₀.1⁻¹ ∈ act.ker := Subgroup.inv_mem _ c₀.2
    rw [MonoidHom.mem_ker] at hker
    have := congrArg (fun p : Equiv.Perm (quotKFiniteRepresentation G K).invariants ↦
      (p ⟨Submodule.Quotient.mk (setInd (B k₁)), hB_inv k₁⟩).1) hker
    simpa [act] using this
  rw [commensuratorInvariantsAction_apply_mk] at hfix
  have hrmul : rightMulMap ((c₀.1⁻¹ : C) : G) (setInd (B k₁)) =
      setInd {x : G | x * c⁻¹ ∈ B k₁} := by
    ext x
    change setInd (B k₁) (x * c⁻¹) = setInd {x : G | x * c⁻¹ ∈ B k₁} x
    by_cases hx : x * c⁻¹ ∈ B k₁
    · rw [setInd_of_mem hx, setInd_of_mem (A := {x : G | x * c⁻¹ ∈ B k₁}) hx]
    · rw [setInd_of_notMem hx, setInd_of_notMem (A := {x : G | x * c⁻¹ ∈ B k₁}) hx]
  rw [hrmul, Submodule.Quotient.eq, setInd_sub_setInd] at hfix
  exact hB_notMem k₁ (hmono _ _ hk₁_diff hfix)

end CommensuratorDichotomy

end Papers.arxiv_1711_02251

end
