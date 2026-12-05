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

public import Mathlib.Order.Antichain
public import Mathlib.Order.Ideal
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import «Papers».arxiv_1712_08739.MainTheorem

import Mathlib.Data.Fintype.Card
import Mathlib.Order.Zorn
import Mathlib.Tactic.TFAE

/-!
# The Case of Posets and the Erdős–Tarski Min-Max Theorem (`arXiv:1712.08739v6`, Section 3.5)

This module formalizes the poset portion of Section 3.5 ("The case of posets") of Goubault-Larrecq
and Pouzet (`arXiv:1712.08739v6`):

1. **Alexandroff topology correspondences (`Topology.WithUpperSet P`)**:
   - Closed sets in `Topology.WithUpperSet P` are initial segments (`isClosed_withUpperSet_iff`).
   - Discrete subsets are antichains (`isDiscrete_withUpperSet_iff_isAntichain`).
   - Dense subsets are cofinal subsets (`dense_withUpperSet_iff_cofinal`).
   - Irreducible subsets are nonempty up-directed subsets
     (`isIrreducible_withUpperSet_iff_directed`), so closed irreducible subsets are precisely
     order ideals (`Order.Ideal P`).
   - Higman's characterization (`wellQuasiOrderedLE_iff_wellFoundedLT_lowerSet`) and the
     equivalence `NoetherianSpace (Topology.WithUpperSet P) ↔ WellQuasiOrderedLE P`
     (`noetherianSpace_withUpperSet_iff_wellQuasiOrderedLE`).
2. **Theorem 10 (`\label{thm:fraisse}`, `poset_theorem_tfae`)**: For any poset `P`, the following
   are equivalent:
   - `(a)` `NoInfiniteAntichain P`: `P` contains no infinite antichain.
   - `(b)` `EveryLowerSetFiniteUnionIdeals P`: every initial segment of `P` is a finite union of
     order ideals.
   - `(c)` `EveryLowerSetContainsCofinalWQO P`: every initial segment of `P` contains a cofinal
     well-quasi-ordered subset.
3. **Up-independence, consistency, and Remark 11 (`\label{rem:ET}`, `erdos_tarski_minmax`)**: If a
   poset `P` contains no infinite up-independent set, then the sizes of up-independent sets are
   bounded above, and the maximum size of an up-independent set equals both the least number of
   ideals covering `P` and the least number of consistent sets covering `P`.
4. **Direct deduction of `(a) → (b)` from Remark 11**:
   `noInfiniteAntichain_implies_everyLowerSetFiniteUnionIdeals_via_erdos_tarski`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `isClosed_withUpperSet_iff`, `isDiscrete_withUpperSet_iff_isAntichain`,
  `dense_withUpperSet_iff_cofinal`, `isIrreducible_withUpperSet_iff_directed`,
  `wellQuasiOrderedLE_iff_wellFoundedLT_lowerSet`,
  `noetherianSpace_withUpperSet_iff_wellQuasiOrderedLE`
- `NoInfiniteAntichain`, `EveryLowerSetFiniteUnionIdeals`, `EveryLowerSetContainsCofinalWQO`,
  `poset_theorem_tfae`, `noInfiniteAntichain_iff_everyLowerSetFiniteUnionIdeals`,
  `noInfiniteAntichain_iff_everyLowerSetContainsCofinalWQO`
- `IsUpIndependent`, `IsConsistent`, `NoInfiniteUpIndependent`, `erdos_tarski_minmax`
- `noInfiniteAntichain_implies_everyLowerSetFiniteUnionIdeals_via_erdos_tarski`

## Source correspondence

- `NewFinalCharacterization-no-infinite-22-09-2023.tex` (`arXiv:1712.08739v6`): Section 3.5
  ("The case of posets"), including Theorem 10 (`\label{thm:fraisse}`) and Remark 11
  (`\label{rem:ET}`).
-/

namespace Papers.arxiv_1712_08739

public section

open Set Topology TopologicalSpace

section AlexandroffCorrespondences

/-- In the Alexandroff topology `Topology.WithUpperSet P` (where open sets are upper sets), a
subset `S` is closed if and only if its underlying set in `P` is a lower set (initial segment). -/
theorem isClosed_withUpperSet_iff {P : Type*} [PartialOrder P]
    (S : Set (Topology.WithUpperSet P)) :
    IsClosed S ↔ IsLowerSet (Topology.WithUpperSet.toUpperSet ⁻¹' S) :=
  Topology.IsUpperSet.isClosed_iff_isLower

/-- In `Topology.WithUpperSet P`, a subset `A` is discrete if and only if its underlying set in
`P` is an antichain. -/
theorem isDiscrete_withUpperSet_iff_isAntichain {P : Type*} [PartialOrder P]
    (A : Set (Topology.WithUpperSet P)) :
    IsDiscrete A ↔ IsAntichain (· ≤ ·) (Topology.WithUpperSet.toUpperSet ⁻¹' A) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  constructor
  · intro hA x hx y hy hne hxy
    obtain ⟨U, hUo, hUA⟩ := hA (Topology.WithUpperSet.toUpperSet x) hx
    have hxU : Topology.WithUpperSet.toUpperSet x ∈ U := by
      have : Topology.WithUpperSet.toUpperSet x ∈ ({Topology.WithUpperSet.toUpperSet x} :
          Set (Topology.WithUpperSet P)) := mem_singleton _
      rw [← hUA] at this
      exact this.1
    have hUup : IsUpperSet U := Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hUo
    have hyU : Topology.WithUpperSet.toUpperSet y ∈ U :=
      hUup (Topology.WithUpperSet.toUpperSet_le_iff.mpr hxy) hxU
    have hyUA : Topology.WithUpperSet.toUpperSet y ∈ U ∩ A := ⟨hyU, hy⟩
    rw [hUA, mem_singleton_iff, Topology.WithUpperSet.toUpperSet_inj] at hyUA
    exact hne hyUA.symm
  · intro hanti a ha
    let x : P := Topology.WithUpperSet.ofUpperSet a
    refine ⟨Set.Ici a, Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici a), ?_⟩
    ext b
    simp only [mem_inter_iff, mem_Ici, mem_singleton_iff]
    constructor
    · rintro ⟨hab, hbA⟩
      by_contra hba
      have hxne : x ≠ Topology.WithUpperSet.ofUpperSet b := fun heq ↦
        hba (Topology.WithUpperSet.ofUpperSet.injective heq.symm)
      have hxle : x ≤ Topology.WithUpperSet.ofUpperSet b :=
        Topology.WithUpperSet.ofUpperSet_le_iff.mpr hab
      exact hanti ha hbA hxne hxle
    · rintro rfl
      exact ⟨le_rfl, ha⟩

/-- In `Topology.WithUpperSet P`, a subset `A` is dense if and only if its underlying set in `P`
is cofinal in `P`. -/
theorem dense_withUpperSet_iff_cofinal {P : Type*} [PartialOrder P]
    (A : Set (Topology.WithUpperSet P)) :
    Dense A ↔ ∀ x : P, ∃ a ∈ Topology.WithUpperSet.toUpperSet ⁻¹' A, x ≤ a := by
  rw [dense_iff_closure_eq, Topology.IsUpperSet.closure_eq_lowerClosure]
  constructor
  · intro huniv x
    have hx : Topology.WithUpperSet.toUpperSet x ∈
        (lowerClosure A : Set (Topology.WithUpperSet P)) := by
      rw [huniv]
      trivial
    obtain ⟨b, hbA, hxb⟩ := mem_lowerClosure.mp hx
    exact ⟨Topology.WithUpperSet.ofUpperSet b, by simpa using hbA,
      Topology.WithUpperSet.toUpperSet_le_iff.mp hxb⟩
  · intro hcof
    apply Subset.antisymm (subset_univ _)
    intro y _
    obtain ⟨a, ha, hya⟩ := hcof (Topology.WithUpperSet.ofUpperSet y)
    exact mem_lowerClosure.mpr ⟨Topology.WithUpperSet.toUpperSet a, ha,
      Topology.WithUpperSet.toUpperSet_le_iff.mpr hya⟩

/-- In `Topology.WithUpperSet P`, a subset `I` is irreducible if and only if its underlying set in
`P` is nonempty and up-directed. Consequently, closed irreducible subsets in
`Topology.WithUpperSet P` are precisely order ideals (`Order.Ideal P`). -/
theorem isIrreducible_withUpperSet_iff_directed {P : Type*} [PartialOrder P]
    (I : Set (Topology.WithUpperSet P)) :
    IsIrreducible I ↔
      (Topology.WithUpperSet.toUpperSet ⁻¹' I).Nonempty ∧
        DirectedOn (· ≤ ·) (Topology.WithUpperSet.toUpperSet ⁻¹' I) := by
  constructor
  · rintro ⟨⟨a, haI⟩, hpre⟩
    refine ⟨⟨Topology.WithUpperSet.ofUpperSet a, by simpa using haI⟩, fun x hx y hy ↦ ?_⟩
    have hxo : IsOpen (Set.Ici (Topology.WithUpperSet.toUpperSet x)) :=
      Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici _)
    have hyo : IsOpen (Set.Ici (Topology.WithUpperSet.toUpperSet y)) :=
      Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici _)
    obtain ⟨w, hwI, hxw, hyw⟩ := hpre _ _ hxo hyo
      ⟨Topology.WithUpperSet.toUpperSet x, hx, le_rfl⟩
      ⟨Topology.WithUpperSet.toUpperSet y, hy, le_rfl⟩
    exact ⟨Topology.WithUpperSet.ofUpperSet w, by simpa using hwI,
      Topology.WithUpperSet.toUpperSet_le_iff.mp hxw,
      Topology.WithUpperSet.toUpperSet_le_iff.mp hyw⟩
  · rintro ⟨⟨x₀, hx₀⟩, hdir⟩
    refine ⟨⟨Topology.WithUpperSet.toUpperSet x₀, hx₀⟩,
      fun u v hu hv ⟨a, haI, hau⟩ ⟨b, hbI, hbv⟩ ↦ ?_⟩
    have huup : IsUpperSet u := Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hu
    have hvup : IsUpperSet v := Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hv
    obtain ⟨z, hzI, haz, hbz⟩ := hdir (Topology.WithUpperSet.ofUpperSet a) (by simpa using haI)
      (Topology.WithUpperSet.ofUpperSet b) (by simpa using hbI)
    refine ⟨Topology.WithUpperSet.toUpperSet z, hzI, ?_, ?_⟩
    · exact huup (Topology.WithUpperSet.toUpperSet_le_iff.mpr haz) hau
    · exact hvup (Topology.WithUpperSet.toUpperSet_le_iff.mpr hbz) hbv

/-- Order-isomorphism between closed subsets of `Topology.WithUpperSet P` and `LowerSet P`. -/
private def closedsWithUpperSetOrderIsoLowerSet (P : Type*) [PartialOrder P] :
    Closeds (Topology.WithUpperSet P) ≃o LowerSet P where
  toFun C := ⟨Topology.WithUpperSet.toUpperSet ⁻¹' (C : Set (Topology.WithUpperSet P)),
    (isClosed_withUpperSet_iff (C : Set (Topology.WithUpperSet P))).mp C.isClosed⟩
  invFun L := ⟨Topology.WithUpperSet.toUpperSet '' (L : Set P),
    (isClosed_withUpperSet_iff _).mpr (by
      convert L.lower
      ext x
      simp)⟩
  left_inv C := by
    ext x
    simp
  right_inv L := by
    ext x
    simp
  map_rel_iff' {C₁ C₂} := by
    change Topology.WithUpperSet.toUpperSet ⁻¹' (C₁ : Set (Topology.WithUpperSet P)) ⊆
        Topology.WithUpperSet.toUpperSet ⁻¹' (C₂ : Set (Topology.WithUpperSet P)) ↔
      (C₁ : Set (Topology.WithUpperSet P)) ⊆ (C₂ : Set (Topology.WithUpperSet P))
    constructor
    · intro hsub x hx
      exact hsub (show Topology.WithUpperSet.ofUpperSet x ∈
        Topology.WithUpperSet.toUpperSet ⁻¹' (C₁ : Set (Topology.WithUpperSet P)) by simpa using hx)
    · intro hsub x hx
      exact hsub hx

/-- Higman's characterization (Section 3.5): a preorder `P` is well-quasi-ordered if and only if
its poset `LowerSet P` of initial segments is well-founded under inclusion
(`WellFoundedLT (LowerSet P)`). -/
theorem wellQuasiOrderedLE_iff_wellFoundedLT_lowerSet (P : Type*) [Preorder P] :
    WellQuasiOrderedLE P ↔ WellFoundedLT (LowerSet P) := by
  constructor
  · intro hwqo
    rw [WellFoundedLT, RelEmbedding.wellFounded_iff_isEmpty]
    refine ⟨fun f ↦ ?_⟩
    have hssub (n : ℕ) : (f (n + 1) : Set P) ⊂ (f n : Set P) :=
      f.map_rel_iff.mpr (Nat.lt_succ_self n)
    choose x hx_mem hx_notMem using fun n ↦ exists_of_ssubset (hssub n)
    obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le x
    have hfn_le : f n ≤ f (m + 1) := by
      rcases (Nat.succ_le_of_lt hmn).eq_or_lt with heq | hlt
      · exact heq ▸ le_rfl
      · exact (f.map_rel_iff.mpr hlt).le
    exact hx_notMem m ((f (m + 1)).lower hle (hfn_le (hx_mem n)))
  · intro hwf
    rw [wellQuasiOrderedLE_def]
    intro f
    let L : ℕ → LowerSet P := fun n ↦
      { carrier := { x : P | ∀ i ≤ n, ¬ f i ≤ x }
        lower' := fun _ _ hxy hy i hi hfix ↦ hy i hi (hfix.trans hxy) }
    have hL_anti : Antitone L := fun _ _ hmn _ hx i hi ↦ hx i (hi.trans hmn)
    have hnot_strict : ¬ ∀ n : ℕ, L (n + 1) < L n := fun hstrict ↦
      (RelEmbedding.natGT L hstrict).not_wellFounded wellFounded_lt
    push Not at hnot_strict
    obtain ⟨m, hm⟩ := hnot_strict
    have hEq : L (m + 1) = L m := (hL_anti (Nat.le_succ m)).eq_or_lt.resolve_right hm
    have hmem : f (m + 1) ∉ L (m + 1) := fun h ↦ h (m + 1) le_rfl le_rfl
    rw [hEq] at hmem
    change ¬ ∀ i ≤ m, ¬ f i ≤ f (m + 1) at hmem
    push Not at hmem
    obtain ⟨i, him, hle⟩ := hmem
    exact ⟨i, m + 1, Nat.lt_succ_of_le him, hle⟩

/-- Higman's characterization: `Topology.WithUpperSet P` is a Noetherian topological space if
and only if `P` is well-quasi-ordered (`WellQuasiOrderedLE P`). -/
theorem noetherianSpace_withUpperSet_iff_wellQuasiOrderedLE (P : Type*) [PartialOrder P] :
    NoetherianSpace (Topology.WithUpperSet P) ↔ WellQuasiOrderedLE P := by
  rw [((noetherianSpace_tfae (α := Topology.WithUpperSet P)).out 1 2 :
        NoetherianSpace (Topology.WithUpperSet P) ↔
          WellFoundedLT (Closeds (Topology.WithUpperSet P))),
    wellQuasiOrderedLE_iff_wellFoundedLT_lowerSet P]
  let e := closedsWithUpperSetOrderIsoLowerSet P
  constructor
  · intro h
    refine ⟨fun L ↦ ?_⟩
    have hacc : ∀ (C : Closeds (Topology.WithUpperSet P)),
        Acc (· < ·) C → Acc (· < ·) (e C) := by
      intro C hC
      induction hC with
      | intro C _ ih =>
        refine Acc.intro (e C) fun L' hL' ↦ ?_
        have hlt : e.symm L' < C := by
          rw [← e.symm_apply_apply C]
          exact e.symm.lt_iff_lt.mpr hL'
        have heq : e (e.symm L') = L' := e.apply_symm_apply L'
        rw [← heq]
        exact ih (e.symm L') hlt
    have heq : e (e.symm L) = L := e.apply_symm_apply L
    rw [← heq]
    exact hacc (e.symm L) (h.apply (e.symm L))
  · intro h
    refine ⟨fun C ↦ ?_⟩
    have hacc : ∀ (L : LowerSet P), Acc (· < ·) L → Acc (· < ·) (e.symm L) := by
      intro L hL
      induction hL with
      | intro L _ ih =>
        refine Acc.intro (e.symm L) fun C' hC' ↦ ?_
        have hlt : e C' < L := by
          rw [← e.apply_symm_apply L]
          exact e.lt_iff_lt.mpr hC'
        have heq : e.symm (e C') = C' := e.symm_apply_apply C'
        rw [← heq]
        exact ih (e C') hlt
    have heq : e.symm (e C) = C := e.symm_apply_apply C
    rw [← heq]
    exact hacc (e C) (h.apply (e C))

end AlexandroffCorrespondences

section PosetTheorem

/-- Condition `(a)` of the poset theorem (Section 3.5): `P` contains no infinite antichain. -/
def NoInfiniteAntichain (P : Type*) [PartialOrder P] : Prop :=
  ∀ A : Set P, IsAntichain (· ≤ ·) A → A.Finite

theorem noInfiniteAntichain_def (P : Type*) [PartialOrder P] :
    NoInfiniteAntichain P = ∀ A : Set P, IsAntichain (· ≤ ·) A → A.Finite := by
  unfold NoInfiniteAntichain
  rfl

/-- Condition `(b)` of the poset theorem (Section 3.5): every initial segment (lower set) of `P`
is a finite union of order ideals. -/
def EveryLowerSetFiniteUnionIdeals (P : Type*) [PartialOrder P] : Prop :=
  ∀ L : Set P, IsLowerSet L → ∃ s : Finset (Order.Ideal P), L = ⋃ I ∈ s, (I : Set P)

theorem everyLowerSetFiniteUnionIdeals_def (P : Type*) [PartialOrder P] :
    EveryLowerSetFiniteUnionIdeals P =
      ∀ L : Set P, IsLowerSet L → ∃ s : Finset (Order.Ideal P), L = ⋃ I ∈ s, (I : Set P) := by
  unfold EveryLowerSetFiniteUnionIdeals
  rfl

/-- Condition `(c)` of the poset theorem (Section 3.5): every initial segment (lower set) of `P`
contains a cofinal subset which is well-quasi-ordered. -/
def EveryLowerSetContainsCofinalWQO (P : Type*) [PartialOrder P] : Prop :=
  ∀ L : Set P, IsLowerSet L →
    ∃ A : Set P, A ⊆ L ∧ (∀ x ∈ L, ∃ a ∈ A, x ≤ a) ∧ WellQuasiOrderedLE A

theorem everyLowerSetContainsCofinalWQO_def (P : Type*) [PartialOrder P] :
    EveryLowerSetContainsCofinalWQO P =
      ∀ L : Set P, IsLowerSet L →
        ∃ A : Set P, A ⊆ L ∧ (∀ x ∈ L, ∃ a ∈ A, x ≤ a) ∧ WellQuasiOrderedLE A := by
  unfold EveryLowerSetContainsCofinalWQO
  rfl

/-- Implication `(a) ⇒ (c)` of the poset theorem (Section 3.5): if `P` has no infinite antichain,
then every initial segment `L` contains a well-founded cofinal subset `A` (by Hausdorff's theorem),
which has no infinite antichain and is therefore well-quasi-ordered. -/
theorem noInfiniteAntichain_implies_everyLowerSetContainsCofinalWQO
    {P : Type*} [PartialOrder P] (hanti : NoInfiniteAntichain P) :
    EveryLowerSetContainsCofinalWQO P := by
  intro L _
  obtain ⟨B, hcofB, hwfB⟩ := exists_wellFounded_isCofinal L
  let A : Set P := Subtype.val '' B
  refine ⟨A, Subtype.coe_image_subset L B, fun x hxL ↦ ?_, ?_⟩
  · obtain ⟨b, hbB, hxb⟩ := hcofB ⟨x, hxL⟩
    exact ⟨b.1, mem_image_of_mem Subtype.val hbB, hxb⟩
  · rw [wellQuasiOrderedLE_iff]
    refine ⟨?_, fun S hS ↦ ?_⟩
    · refine ⟨fun a ↦ ?_⟩
      obtain ⟨x, b, hbB, rfl⟩ := a
      have hacc : ∀ (b : B), Acc (fun u v : B ↦ u < v) b →
          Acc (fun u v : A ↦ u < v) ⟨b.1.1, mem_image_of_mem Subtype.val b.2⟩ := by
        intro b hb
        induction hb with
        | intro b _ ih =>
          refine Acc.intro _ fun y hy ↦ ?_
          obtain ⟨z, c, hcB, hzy⟩ := y
          subst hzy
          exact ih ⟨c, hcB⟩ hy
      exact hacc ⟨b, hbB⟩ (hwfB.apply ⟨b, hbB⟩)
    · have hS_anti : IsAntichain (· ≤ ·) (Subtype.val '' S : Set P) := by
        rintro _ ⟨u, huS, rfl⟩ _ ⟨v, hvS, rfl⟩ hne huv
        exact hS huS hvS (fun heq ↦ hne (congrArg Subtype.val heq)) huv
      exact (hanti _ hS_anti).of_finite_image Subtype.val_injective.injOn

/-- Downward closure in `P` of a nonempty up-directed subset `J ⊆ A` inside a subposet `A : Set P`
forms an `Order.Ideal P`. -/
private def lowerClosureIdealOfSubposet {P : Type*} [PartialOrder P] (A : Set P)
    (J : Set A) (hne : J.Nonempty) (hdir : DirectedOn (· ≤ ·) J) : Order.Ideal P where
  carrier := (lowerClosure (Subtype.val '' J : Set P) : Set P)
  lower' := (lowerClosure (Subtype.val '' J : Set P)).lower
  nonempty' := by
    obtain ⟨a, haJ⟩ := hne
    exact ⟨a.1, subset_lowerClosure (mem_image_of_mem Subtype.val haJ)⟩
  directed' := by
    intro x hx y hy
    obtain ⟨_, ⟨a, haJ, rfl⟩, hxa⟩ := mem_lowerClosure.mp hx
    obtain ⟨_, ⟨b, hbJ, rfl⟩, hyb⟩ := mem_lowerClosure.mp hy
    obtain ⟨c, hcJ, hac, hbc⟩ := hdir a haJ b hbJ
    exact ⟨c.1, subset_lowerClosure (mem_image_of_mem Subtype.val hcJ),
      hxa.trans hac, hyb.trans hbc⟩

/-- Implication `(c) ⇒ (b)` of the poset theorem (Section 3.5): if an initial segment `L`
contains a cofinal w.q.o. subset `A`, then since `LowerSet A` is well-founded (Higman), `A` is a
finite union of ideals `I₁, …, I_q`, and taking downward closures `↓I_i` in `P` expresses `L` as a
finite union of ideals of `P`. -/
theorem everyLowerSetContainsCofinalWQO_implies_everyLowerSetFiniteUnionIdeals
    {P : Type*} [PartialOrder P] (hcof_wqo : EveryLowerSetContainsCofinalWQO P) :
    EveryLowerSetFiniteUnionIdeals P := by
  classical
  intro L hL
  obtain ⟨A, hAL, hcofA, hwqoA⟩ := hcof_wqo L hL
  have hwfA : WellFoundedLT (LowerSet A) :=
    (wellQuasiOrderedLE_iff_wellFoundedLT_lowerSet A).mp hwqoA
  have hcov_lower : ∀ M : LowerSet A,
      ∃ t : Finset (Order.Ideal A), (M : Set A) = ⋃ I ∈ t, (I : Set A) := by
    intro M
    induction M using hwfA.induction with
    | ind M ih =>
      by_cases hne : (M : Set A).Nonempty
      · by_cases hdir : DirectedOn (· ≤ ·) (M : Set A)
        · let I : Order.Ideal A :=
            { carrier := (M : Set A)
              lower' := M.lower
              nonempty' := hne
              directed' := hdir }
          refine ⟨{I}, ?_⟩
          ext a
          simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
          rfl
        · unfold DirectedOn at hdir
          push Not at hdir
          obtain ⟨a, haM, b, hbM, hno⟩ := hdir
          let M₁ : LowerSet A :=
            { carrier := { x ∈ (M : Set A) | ¬ b ≤ x }
              lower' := by
                rintro x y hxy ⟨hyM, hyb⟩
                exact ⟨M.lower hxy hyM, fun hbx ↦ hyb (hbx.trans hxy)⟩ }
          let M₂ : LowerSet A :=
            { carrier := { x ∈ (M : Set A) | ¬ a ≤ x }
              lower' := by
                rintro x y hxy ⟨hyM, hya⟩
                exact ⟨M.lower hxy hyM, fun hax ↦ hya (hax.trans hxy)⟩ }
          have hM₁_lt : M₁ < M := by
            refine lt_of_le_of_ne (fun x hx ↦ hx.1) fun heq ↦ ?_
            have hb₁ : b ∈ (M₁ : Set A) := heq.symm ▸ hbM
            exact hb₁.2 le_rfl
          have hM₂_lt : M₂ < M := by
            refine lt_of_le_of_ne (fun x hx ↦ hx.1) fun heq ↦ ?_
            have ha₂ : a ∈ (M₂ : Set A) := heq.symm ▸ haM
            exact ha₂.2 le_rfl
          obtain ⟨t₁, ht₁⟩ := ih M₁ hM₁_lt
          obtain ⟨t₂, ht₂⟩ := ih M₂ hM₂_lt
          refine ⟨t₁ ∪ t₂, ?_⟩
          ext x
          simp only [Finset.mem_union, iUnion_or, iUnion_union_distrib, ← ht₁, ← ht₂,
            mem_union, M₁, M₂]
          constructor
          · intro hxM
            by_cases hbx : b ≤ x
            · right
              refine ⟨hxM, fun hax ↦ hno x hxM hax hbx⟩
            · exact Or.inl ⟨hxM, hbx⟩
          · rintro (⟨hxM, _⟩ | ⟨hxM, _⟩) <;> exact hxM
      · rw [not_nonempty_iff_eq_empty] at hne
        refine ⟨∅, ?_⟩
        simp [hne]
  obtain ⟨t, ht_eq⟩ := hcov_lower ⊤
  let mkIdeal : Order.Ideal A → Order.Ideal P := fun J ↦
    lowerClosureIdealOfSubposet A (J : Set A) J.nonempty J.directed
  refine ⟨t.image mkIdeal, ?_⟩
  ext x
  rw [mem_iUnion₂]
  constructor
  · intro hxL
    obtain ⟨a, haA, hxa⟩ := hcofA x hxL
    have ha_top : (⟨a, haA⟩ : A) ∈ ((⊤ : LowerSet A) : Set A) := trivial
    rw [ht_eq, mem_iUnion₂] at ha_top
    obtain ⟨J, hJt, haJ⟩ := ha_top
    refine ⟨mkIdeal J, Finset.mem_image_of_mem mkIdeal hJt, ?_⟩
    change x ∈ (lowerClosure (Subtype.val '' (J : Set A)) : Set P)
    exact mem_lowerClosure.mpr ⟨a, ⟨⟨a, haA⟩, haJ, rfl⟩, hxa⟩
  · rintro ⟨I, hI, hxI⟩
    rw [Finset.mem_image] at hI
    obtain ⟨J, _, rfl⟩ := hI
    change x ∈ (lowerClosure (Subtype.val '' (J : Set A)) : Set P) at hxI
    obtain ⟨_, ⟨a, _, rfl⟩, hxa⟩ := mem_lowerClosure.mp hxI
    exact hL hxa (hAL a.2)

/-- Implication `(b) ⇒ (a)` of the poset theorem (Section 3.5): if `A` is an antichain of `P`,
no ideal contained in `↓A` can contain two distinct elements of `A`, so `A` is finite. -/
theorem everyLowerSetFiniteUnionIdeals_implies_noInfiniteAntichain
    {P : Type*} [PartialOrder P] (hb : EveryLowerSetFiniteUnionIdeals P) :
    NoInfiniteAntichain P := by
  intro A hanti
  let L : Set P := (lowerClosure A : Set P)
  obtain ⟨s, hs⟩ := hb L (lowerClosure A).lower
  have hsub : A ⊆ ⋃ I ∈ s, (A ∩ (I : Set P)) := by
    intro x hxA
    have hxL : x ∈ L := subset_lowerClosure hxA
    rw [hs, mem_iUnion₂] at hxL
    obtain ⟨I, hIs, hxI⟩ := hxL
    exact mem_iUnion₂.mpr ⟨I, hIs, hxA, hxI⟩
  refine ((s.finite_toSet.biUnion fun I hIs ↦ ?_).subset hsub)
  refine Set.Subsingleton.finite fun x ⟨hxA, hxI⟩ y ⟨hyA, hyI⟩ ↦ ?_
  obtain ⟨z, hzI, hxz, hyz⟩ := I.directed x hxI y hyI
  have hzL : z ∈ L := by
    rw [hs]
    exact mem_iUnion₂.mpr ⟨I, hIs, hzI⟩
  obtain ⟨a, haA, hza⟩ := mem_lowerClosure.mp hzL
  have hxa : x = a := by
    by_contra hne
    exact hanti hxA haA hne (hxz.trans hza)
  have hya : y = a := by
    by_contra hne
    exact hanti hyA haA hne (hyz.trans hza)
  exact hxa.trans hya.symm

/-- Theorem 10 (`\label{thm:fraisse}`, Section 3.5): for any poset `P`, having no infinite
antichain, every initial segment being a finite union of ideals, and every initial segment
containing a cofinal w.q.o. subset are equivalent. -/
theorem poset_theorem_tfae (P : Type*) [PartialOrder P] :
    [NoInfiniteAntichain P,
     EveryLowerSetFiniteUnionIdeals P,
     EveryLowerSetContainsCofinalWQO P].TFAE := by
  tfae_have 1 → 3 := noInfiniteAntichain_implies_everyLowerSetContainsCofinalWQO
  tfae_have 3 → 2 := everyLowerSetContainsCofinalWQO_implies_everyLowerSetFiniteUnionIdeals
  tfae_have 2 → 1 := everyLowerSetFiniteUnionIdeals_implies_noInfiniteAntichain
  tfae_finish

/-- Equivalence `(a) ↔ (b)` of the poset theorem (Section 3.5). -/
theorem noInfiniteAntichain_iff_everyLowerSetFiniteUnionIdeals
    (P : Type*) [PartialOrder P] :
    NoInfiniteAntichain P ↔ EveryLowerSetFiniteUnionIdeals P :=
  (poset_theorem_tfae P).out 1 2

/-- Equivalence `(a) ↔ (c)` of the poset theorem (Section 3.5). -/
theorem noInfiniteAntichain_iff_everyLowerSetContainsCofinalWQO
    (P : Type*) [PartialOrder P] :
    NoInfiniteAntichain P ↔ EveryLowerSetContainsCofinalWQO P :=
  (poset_theorem_tfae P).out 1 3

end PosetTheorem

section ErdosTarski

/-- A subset `A` of a poset `P` is *up-independent* if no two distinct members of `A` have a
common upper bound in `P`. -/
def IsUpIndependent {P : Type*} [PartialOrder P] (A : Set P) : Prop :=
  A.Pairwise fun x y ↦ ¬ ∃ z : P, x ≤ z ∧ y ≤ z

theorem isUpIndependent_def {P : Type*} [PartialOrder P] (A : Set P) :
    IsUpIndependent A = A.Pairwise fun x y ↦ ¬ ∃ z : P, x ≤ z ∧ y ≤ z := by
  unfold IsUpIndependent
  rfl

@[simp]
theorem isUpIndependent_empty {P : Type*} [PartialOrder P] :
    IsUpIndependent (∅ : Set P) := by
  intro x hx
  exact False.elim hx

theorem IsUpIndependent.mono {P : Type*} [PartialOrder P] {A B : Set P}
    (hB : IsUpIndependent B) (hAB : A ⊆ B) :
    IsUpIndependent A :=
  Set.Pairwise.mono hAB hB

theorem IsUpIndependent.isAntichain {P : Type*} [PartialOrder P] {A : Set P}
    (hA : IsUpIndependent A) :
    IsAntichain (· ≤ ·) A := by
  intro x hx y hy hne hxy
  exact hA hx hy hne ⟨y, hxy, le_rfl⟩

/-- A subset `A` of a poset `P` is *consistent* (or compatible) if every pair of members of `A`
has a common upper bound in `P`. -/
def IsConsistent {P : Type*} [PartialOrder P] (A : Set P) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∃ z : P, x ≤ z ∧ y ≤ z

theorem isConsistent_def {P : Type*} [PartialOrder P] (A : Set P) :
    IsConsistent A = ∀ x ∈ A, ∀ y ∈ A, ∃ z : P, x ≤ z ∧ y ≤ z := by
  unfold IsConsistent
  rfl

theorem isConsistent_ideal {P : Type*} [PartialOrder P] (I : Order.Ideal P) :
    IsConsistent (I : Set P) :=
  fun x hx y hy ↦ let ⟨z, _, hxz, hyz⟩ := I.directed x hx y hy; ⟨z, hxz, hyz⟩

/-- An up-independent set and a consistent set intersect in at most one point. -/
private theorem subsingleton_inter_of_isUpIndependent_of_isConsistent
    {P : Type*} [PartialOrder P] {A C : Set P}
    (hA : IsUpIndependent A) (hC : IsConsistent C) :
    (A ∩ C).Subsingleton := by
  intro x ⟨hxA, hxC⟩ y ⟨hyA, hyC⟩
  by_contra hne
  exact hA hxA hyA hne (hC x hxC y hyC)

/-- Condition that a poset `P` contains no infinite up-independent subset (Remark 11,
`\label{rem:ET}`). -/
def NoInfiniteUpIndependent (P : Type*) [PartialOrder P] : Prop :=
  ∀ A : Set P, IsUpIndependent A → A.Finite

theorem noInfiniteUpIndependent_def (P : Type*) [PartialOrder P] :
    NoInfiniteUpIndependent P = ∀ A : Set P, IsUpIndependent A → A.Finite := by
  unfold NoInfiniteUpIndependent
  rfl

/-- Dyadic-tree construction in `R := (lowerClosure { x : P | DirectedOn (· ≤ ·) (Set.Ici x) })ᶜ`
(for Remark 11, `\label{rem:ET}`): if `R` is nonempty, it contains an infinite up-independent
subset. -/
private theorem exists_infinite_isUpIndependent_of_nonempty_compl
    {P : Type*} [PartialOrder P]
    {r₀ : P} (hr₀ : r₀ ∈ (lowerClosure { x : P | DirectedOn (· ≤ ·) (Set.Ici x) } : Set P)ᶜ) :
    ∃ A : Set P, A.Infinite ∧ IsUpIndependent A := by
  let Q : Set P := { x : P | DirectedOn (· ≤ ·) (Set.Ici x) }
  let U : Set P := (lowerClosure Q : Set P)
  let R : Set P := Uᶜ
  have hstep : ∀ y : R, ∃ (a b : R),
      y.1 ≤ a.1 ∧ y.1 ≤ b.1 ∧ ¬ ∃ z : P, a.1 ≤ z ∧ b.1 ≤ z := by
    rintro ⟨y, hyR⟩
    have hyQ : y ∉ Q := fun hyQ ↦ hyR (subset_lowerClosure hyQ)
    change ¬ DirectedOn (· ≤ ·) (Set.Ici y) at hyQ
    unfold DirectedOn at hyQ
    push Not at hyQ
    obtain ⟨a, hya, b, hyb, hno⟩ := hyQ
    have hno' : ¬ ∃ z : P, a ≤ z ∧ b ≤ z := by
      rintro ⟨z, haz, hbz⟩
      exact hno z (hya.trans haz) haz hbz
    have haR : a ∈ R := fun haU ↦ hyR ((lowerClosure Q).lower hya haU)
    have hbR : b ∈ R := fun hbU ↦ hyR ((lowerClosure Q).lower hyb hbU)
    exact ⟨⟨a, haR⟩, ⟨b, hbR⟩, hya, hyb, hno'⟩
  let g : List Bool → R := fun s ↦ List.rec ⟨r₀, hr₀⟩ (fun b _ ih ↦
    match b with
    | false => (hstep ih).choose
    | true => (hstep ih).choose_spec.choose) s
  let f : List Bool → R := fun s ↦ g s.reverse
  have hf_false : ∀ s : List Bool, f (s ++ [false]) = (hstep (f s)).choose := by
    intro s
    simp [f, g]
  have hf_true : ∀ s : List Bool, f (s ++ [true]) = (hstep (f s)).choose_spec.choose := by
    intro s
    simp [f, g]
  have hf_incompat : ∀ s : List Bool,
      ¬ ∃ z : P, (f (s ++ [false])).1 ≤ z ∧ (f (s ++ [true])).1 ≤ z := by
    intro s
    rw [hf_false, hf_true]
    exact (hstep (f s)).choose_spec.choose_spec.2.2
  have hf_mono : ∀ (s t : List Bool), (f s).1 ≤ (f (s ++ t)).1 := by
    intro s t
    induction t using List.reverseRecOn with
    | nil => simp
    | append_singleton t b ih =>
      rw [← List.append_assoc]
      cases b with
      | false =>
        rw [hf_false]
        exact ih.trans (hstep (f (s ++ t))).choose_spec.choose_spec.1
      | true =>
        rw [hf_true]
        exact ih.trans (hstep (f (s ++ t))).choose_spec.choose_spec.2.1
  let seq : ℕ → P := fun n ↦ (f (List.replicate n false ++ [true])).1
  have hseq_pair : ∀ {n m : ℕ}, n < m → ¬ ∃ z : P, seq n ≤ z ∧ seq m ≤ z := by
    intro n m hnm ⟨z, hzn, hzm⟩
    have hsplit : List.replicate m false ++ [true] =
        (List.replicate n false ++ [false]) ++
          (List.replicate (m - n - 1) false ++ [true]) := by
      have hm : m = n + 1 + (m - n - 1) := by omega
      conv_lhs => rw [hm]
      rw [List.replicate_add, List.replicate_add]
      simp [List.append_assoc]
    have hle : (f (List.replicate n false ++ [false])).1 ≤ seq m := by
      change (f (List.replicate n false ++ [false])).1 ≤ (f (List.replicate m false ++ [true])).1
      rw [hsplit]
      exact hf_mono _ _
    exact hf_incompat (List.replicate n false) ⟨z, hle.trans hzm, hzn⟩
  have hseq_inj : Function.Injective seq := by
    intro n m heq
    by_contra hne
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · exact hseq_pair hlt ⟨seq n, le_rfl, heq.symm.le⟩
    · exact hne rfl
    · exact hseq_pair hgt ⟨seq n, heq.symm.le, le_rfl⟩
  refine ⟨Set.range seq, Set.infinite_range_of_injective hseq_inj, ?_⟩
  rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hne
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exact hseq_pair hlt
  · exact False.elim (hne rfl)
  · rintro ⟨z, hzm, hzn⟩
    exact hseq_pair hgt ⟨z, hzn, hzm⟩

/-- For `x : P` whose upper section `Set.Ici x` is up-directed, `lowerClosure (Set.Ici x)` is an
`Order.Ideal P`. -/
private def idealOfDirectedIci {P : Type*} [PartialOrder P]
    (x : P) (hx : DirectedOn (· ≤ ·) (Set.Ici x)) : Order.Ideal P where
  carrier := (lowerClosure (Set.Ici x) : Set P)
  lower' := (lowerClosure (Set.Ici x)).lower
  nonempty' := ⟨x, subset_lowerClosure le_rfl⟩
  directed' := by
    intro a ha b hb
    obtain ⟨a', ha', haa'⟩ := mem_lowerClosure.mp ha
    obtain ⟨b', hb', hbb'⟩ := mem_lowerClosure.mp hb
    obtain ⟨c, hc', ha'c, hb'c⟩ := hx a' ha' b' hb'
    exact ⟨c, subset_lowerClosure hc', haa'.trans ha'c, hbb'.trans hb'c⟩

/-- Remark 11 (`\label{rem:ET}`, Erdős–Tarski min-max theorem for posets):
if a poset `P` contains no infinite up-independent subset, then there is a finite upper bound on
the cardinality of up-independent subsets, and the maximum size of up-independent subsets, the
least number of ideals covering `P`, and the least number of consistent sets covering `P` are
equal. -/
theorem erdos_tarski_minmax {P : Type*} [PartialOrder P]
    (hup : NoInfiniteUpIndependent P) :
    (∃ B : ℕ, ∀ s : Finset P, IsUpIndependent (s : Set P) → s.card ≤ B) ∧
    { k : ℕ | ∃ s : Finset P, IsUpIndependent (s : Set P) ∧ s.card = k }.Nonempty ∧
    BddAbove { k : ℕ | ∃ s : Finset P, IsUpIndependent (s : Set P) ∧ s.card = k } ∧
    { k : ℕ | ∃ s : Finset (Order.Ideal P),
        s.card = k ∧ (Set.univ : Set P) = ⋃ I ∈ s, (I : Set P) }.Nonempty ∧
    { k : ℕ | ∃ s : Finset (Set P),
        s.card = k ∧ (∀ C ∈ s, IsConsistent C) ∧ (Set.univ : Set P) = ⋃ C ∈ s, C }.Nonempty ∧
    sSup { k : ℕ | ∃ s : Finset P, IsUpIndependent (s : Set P) ∧ s.card = k } =
      sInf { k : ℕ | ∃ s : Finset (Order.Ideal P),
        s.card = k ∧ (Set.univ : Set P) = ⋃ I ∈ s, (I : Set P) } ∧
    sInf { k : ℕ | ∃ s : Finset (Order.Ideal P),
        s.card = k ∧ (Set.univ : Set P) = ⋃ I ∈ s, (I : Set P) } =
      sInf { k : ℕ | ∃ s : Finset (Set P),
        s.card = k ∧ (∀ C ∈ s, IsConsistent C) ∧ (Set.univ : Set P) = ⋃ C ∈ s, C } := by
  classical
  let Q : Set P := { x : P | DirectedOn (· ≤ ·) (Set.Ici x) }
  let U : Set P := (lowerClosure Q : Set P)
  have hU_univ : U = Set.univ := by
    apply Subset.antisymm (subset_univ _)
    intro x _
    by_contra hxR
    obtain ⟨A, hAinf, hAup⟩ := exists_infinite_isUpIndependent_of_nonempty_compl hxR
    exact hAinf (hup A hAup)
  let 𝒮 : Set (Set P) := { A : Set P | A ⊆ Q ∧ IsUpIndependent A }
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒮, ∀ A ∈ c, A ⊆ ub := by
    intro c hcS hc
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun A hAc ↦ subset_sUnion_of_mem hAc⟩
    · rintro x ⟨A, hAc, hxA⟩
      exact (hcS hAc).1 hxA
    · rintro x ⟨A, hAc, hxA⟩ y ⟨B, hBc, hyB⟩ hne
      by_cases hAB : A = B
      · subst hAB
        exact (hcS hAc).2 hxA hyB hne
      · rcases hc hAc hBc hAB with hsub | hsub
        · exact (hcS hBc).2 (hsub hxA) hyB hne
        · exact (hcS hAc).2 hxA (hsub hyB) hne
  obtain ⟨L, hLmax⟩ := zorn_subset 𝒮 hchain
  have hL_subQ : L ⊆ Q := hLmax.prop.1
  have hL_up : IsUpIndependent L := hLmax.prop.2
  have hL_fin : L.Finite := hup L hL_up
  let sL : Finset P := hL_fin.toFinset
  have hsL_up : IsUpIndependent (sL : Set P) := by
    rwa [hL_fin.coe_toFinset]
  let t : Finset (Order.Ideal P) :=
    sL.attach.image fun x ↦ idealOfDirectedIci x.1 (hL_subQ (hL_fin.mem_toFinset.mp x.2))
  have ht_card : t.card ≤ sL.card :=
    (Finset.card_image_le).trans (by simp)
  have ht_cover : (Set.univ : Set P) = ⋃ I ∈ t, (I : Set P) := by
    apply Subset.antisymm _ (subset_univ _)
    intro p _
    have hpU : p ∈ U := by
      rw [hU_univ]
      trivial
    obtain ⟨q, hqQ, hpq⟩ := mem_lowerClosure.mp hpU
    have hex_compat : ∃ x ∈ L, ∃ z : P, x ≤ z ∧ q ≤ z := by
      by_cases hqL : q ∈ L
      · exact ⟨q, hqL, q, le_rfl, le_rfl⟩
      · have hnotS : insert q L ∉ 𝒮 := by
          intro hins
          have heq := hLmax.eq_of_subset hins (subset_insert q L)
          exact hqL (heq ▸ mem_insert q L)
        have hnot_up : ¬ IsUpIndependent (insert q L) := fun hup' ↦
          hnotS ⟨insert_subset hqQ hL_subQ, hup'⟩
        unfold IsUpIndependent Set.Pairwise at hnot_up
        push Not at hnot_up
        obtain ⟨u, hu, v, hv, huv_ne, z, huz, hvz⟩ := hnot_up
        rcases mem_insert_iff.mp hu with rfl | huL
        · rcases mem_insert_iff.mp hv with rfl | hvL
          · exact False.elim (huv_ne rfl)
          · exact ⟨v, hvL, z, hvz, huz⟩
        · rcases mem_insert_iff.mp hv with rfl | hvL
          · exact ⟨u, huL, z, huz, hvz⟩
          · exact False.elim (hL_up huL hvL huv_ne ⟨z, huz, hvz⟩)
    obtain ⟨x, hxL, z, hxz, hqz⟩ := hex_compat
    have hxsL : x ∈ sL := hL_fin.mem_toFinset.mpr hxL
    refine mem_iUnion₂.mpr ⟨idealOfDirectedIci x (hL_subQ hxL), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨⟨x, hxsL⟩, Finset.mem_attach _ _, rfl⟩
    · exact mem_lowerClosure.mpr ⟨z, hxz, hpq.trans hqz⟩
  let S_up : Set ℕ := { k : ℕ | ∃ s : Finset P, IsUpIndependent (s : Set P) ∧ s.card = k }
  let S_id : Set ℕ := { k : ℕ | ∃ s : Finset (Order.Ideal P),
    s.card = k ∧ (Set.univ : Set P) = ⋃ I ∈ s, (I : Set P) }
  let S_cons : Set ℕ := { k : ℕ | ∃ s : Finset (Set P),
    s.card = k ∧ (∀ C ∈ s, IsConsistent C) ∧ (Set.univ : Set P) = ⋃ C ∈ s, C }
  have hpigeon : ∀ {s : Finset P} {𝒞 : Finset (Set P)},
      IsUpIndependent (s : Set P) →
      (∀ C ∈ 𝒞, IsConsistent C) →
      (Set.univ : Set P) = ⋃ C ∈ 𝒞, C →
      s.card ≤ 𝒞.card := by
    intro s 𝒞 hs_up h𝒞_cons h𝒞_cov
    have hexC : ∀ x ∈ s, ∃ C ∈ 𝒞, x ∈ C := by
      intro x _
      have hxU : x ∈ (Set.univ : Set P) := trivial
      rw [h𝒞_cov, mem_iUnion₂] at hxU
      obtain ⟨C, hC𝒞, hxC⟩ := hxU
      exact ⟨C, hC𝒞, hxC⟩
    let f : P → Set P := fun x ↦ if hx : x ∈ s then (hexC x hx).choose else ∅
    refine Finset.card_le_card_of_injOn (f := f) ?_ ?_
    · intro x hx
      dsimp only [f]
      split_ifs with hxs
      · exact (hexC x hxs).choose_spec.1
      · exact False.elim (hxs hx)
    · intro x hx y hy hxy
      have hfx_mem : x ∈ f x := by
        dsimp only [f]
        split_ifs with hxs
        · exact (hexC x hxs).choose_spec.2
        · exact False.elim (hxs hx)
      have hfy_mem : y ∈ f x := by
        rw [hxy]
        dsimp only [f]
        split_ifs with hys
        · exact (hexC y hys).choose_spec.2
        · exact False.elim (hys hy)
      have hfxC : f x ∈ 𝒞 := by
        dsimp only [f]
        split_ifs with hxs
        · exact (hexC x hxs).choose_spec.1
        · exact False.elim (hxs hx)
      exact subsingleton_inter_of_isUpIndependent_of_isConsistent hs_up (h𝒞_cons _ hfxC)
        ⟨hx, hfx_mem⟩ ⟨hy, hfy_mem⟩
  have hS_up_ne : S_up.Nonempty := ⟨0, ⟨∅, by simp, rfl⟩⟩
  have hS_id_ne : S_id.Nonempty := ⟨t.card, ⟨t, rfl, ht_cover⟩⟩
  let 𝒞_t : Finset (Set P) := t.image fun I : Order.Ideal P ↦ (I : Set P)
  have h𝒞_t_cons : ∀ C ∈ 𝒞_t, IsConsistent C := by
    intro C hC
    rw [Finset.mem_image] at hC
    obtain ⟨I, _, rfl⟩ := hC
    exact isConsistent_ideal I
  have h𝒞_t_cov : (Set.univ : Set P) = ⋃ C ∈ 𝒞_t, C := by
    rw [ht_cover]
    ext x
    simp [𝒞_t]
  have hS_cons_ne : S_cons.Nonempty := ⟨𝒞_t.card, ⟨𝒞_t, rfl, h𝒞_t_cons, h𝒞_t_cov⟩⟩
  have hbdd : BddAbove S_up := by
    refine ⟨𝒞_t.card, ?_⟩
    rintro k ⟨s, hs_up, rfl⟩
    exact hpigeon hs_up h𝒞_t_cons h𝒞_t_cov
  have hle1 : sSup S_up ≤ sInf S_cons := by
    refine le_csInf hS_cons_ne ?_
    rintro m ⟨𝒞, rfl, h𝒞_cons, h𝒞_cov⟩
    refine csSup_le hS_up_ne ?_
    rintro k ⟨s, hs_up, rfl⟩
    exact hpigeon hs_up h𝒞_cons h𝒞_cov
  have hle2 : sInf S_cons ≤ sInf S_id := by
    refine le_csInf hS_id_ne ?_
    rintro m ⟨u, rfl, hu_cov⟩
    let 𝒞_u : Finset (Set P) := u.image fun I : Order.Ideal P ↦ (I : Set P)
    have h𝒞_u_mem : 𝒞_u.card ∈ S_cons := by
      refine ⟨𝒞_u, rfl, ?_, ?_⟩
      · intro C hC
        rw [Finset.mem_image] at hC
        obtain ⟨I, _, rfl⟩ := hC
        exact isConsistent_ideal I
      · rw [hu_cov]
        ext x
        simp [𝒞_u]
    exact (Nat.sInf_le h𝒞_u_mem).trans Finset.card_image_le
  have hle3 : sInf S_id ≤ sSup S_up := by
    have h1 : sInf S_id ≤ t.card := Nat.sInf_le ⟨t, rfl, ht_cover⟩
    have h2 : sL.card ≤ sSup S_up := le_csSup hbdd ⟨sL, hsL_up, rfl⟩
    exact h1.trans (ht_card.trans h2)
  refine ⟨⟨𝒞_t.card, fun s hs_up ↦ hpigeon hs_up h𝒞_t_cons h𝒞_t_cov⟩,
    hS_up_ne, hbdd, hS_id_ne, hS_cons_ne, ?_, ?_⟩
  · exact le_antisymm (hle1.trans hle2) hle3
  · exact le_antisymm (hle3.trans hle1) hle2

/-- Pushforward of an order ideal `J : Order.Ideal L` along an initial segment `L : Set P`
(`IsLowerSet L`) to an order ideal of `P`. -/
private def mapIdealOfLowerSet {P : Type*} [PartialOrder P] {L : Set P} (hL : IsLowerSet L)
    (J : Order.Ideal L) : Order.Ideal P where
  carrier := Subtype.val '' (J : Set L)
  lower' := fun ⦃a b⦄ hab ⟨j, hjJ, hja⟩ ↦ by
    rw [← hja] at hab
    have hbL : b ∈ L := hL hab j.2
    exact ⟨⟨b, hbL⟩, J.lower (show (⟨b, hbL⟩ : L) ≤ j from hab) hjJ, rfl⟩
  nonempty' := J.nonempty.image Subtype.val
  directed' := by
    rintro _ ⟨a, haJ, rfl⟩ _ ⟨b, hbJ, rfl⟩
    obtain ⟨c, hcJ, hac, hbc⟩ := J.directed a haJ b hbJ
    exact ⟨c.1, mem_image_of_mem Subtype.val hcJ, hac, hbc⟩

/-- Direct deduction of `(a) → (b)` of Theorem 10 from Remark 11 (`erdos_tarski_minmax`,
Section 3.5): if `P` has no infinite antichain, then every initial segment `L`
has no infinite up-independent subset (as every up-independent subset is an antichain), so by
Remark 11 `L` is covered by finitely many ideals of `L`, which are ideals of `P`. -/
theorem noInfiniteAntichain_implies_everyLowerSetFiniteUnionIdeals_via_erdos_tarski
    {P : Type*} [PartialOrder P] (hanti : NoInfiniteAntichain P) :
    EveryLowerSetFiniteUnionIdeals P := by
  classical
  intro L hL
  have hupL : NoInfiniteUpIndependent L := by
    intro A hAup
    have hA_anti : IsAntichain (· ≤ ·) (Subtype.val '' A : Set P) := by
      rintro _ ⟨u, huA, rfl⟩ _ ⟨v, hvA, rfl⟩ hne huv
      exact hAup.isAntichain huA hvA (fun heq ↦ hne (congrArg Subtype.val heq)) huv
    exact (hanti _ hA_anti).of_finite_image Subtype.val_injective.injOn
  obtain ⟨_, _, _, ⟨k, s₀, _, hs₀_cov⟩, _⟩ := erdos_tarski_minmax hupL
  refine ⟨s₀.image (mapIdealOfLowerSet hL), ?_⟩
  ext x
  simp only [Finset.mem_image, iUnion_exists, biUnion_and', iUnion_iUnion_eq_right]
  constructor
  · intro hxL
    have hxU : (⟨x, hxL⟩ : L) ∈ (Set.univ : Set L) := trivial
    rw [hs₀_cov, mem_iUnion₂] at hxU
    obtain ⟨J, hJs₀, hxJ⟩ := hxU
    exact mem_iUnion₂.mpr ⟨J, hJs₀, ⟨⟨x, hxL⟩, hxJ, rfl⟩⟩
  · intro hx
    rw [mem_iUnion₂] at hx
    obtain ⟨J, _, ⟨y, _, rfl⟩⟩ := hx
    exact y.2

end ErdosTarski

end

end Papers.arxiv_1712_08739
