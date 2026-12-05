module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kovács, Zsolt Tuza, Béla Vizvári,
   Hajie K. Jabbari, "A Note on the Polytope of Bipartite TSP", arXiv:1703.10821 (v1),
   https://arxiv.org/abs/1703.10821. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.TspPolytope
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_1703_10821.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Single-Intersection Comb Inequalities in Bipartite TSP

Formalization of Section 3.1 (*"Single Intersections"*) of Gergely Kovács, Zsolt Tuza, Béla
Vizvári, and Hajie K. Jabbari (*Hajieh K. Jabbari* in `main.tex`), *"A Note on the Polytope of
Bipartite TSP"* (`arXiv:1703.10821v1`), establishing that every Chvátal comb whose teeth each
intersect the handle in a single vertex (`|H ∩ T_i| = 1` for all `i`) satisfies the comb inequality
for every Dantzig--Fulkerson--Johnson (DFJ) TSP LP feasible vector on a bipartite graph.

## Main declarations

- `Papers.arxiv_1703_10821.disjoint_handClass_of_single_inter`: when every tooth meets the handle
  in a single vertex, each tooth is disjoint from at least one bipartition class of the handle.
- `Papers.arxiv_1703_10821.card_toothlessHand₁_of_single_inter` and
  `Papers.arxiv_1703_10821.card_toothlessHand₂_of_single_inter`: expressions for the numbers of
  toothless handle vertices in each bipartition class under single-vertex handle-tooth
  intersections.
- `Papers.arxiv_1703_10821.combInequality_of_single_inter_cover` and
  `Papers.arxiv_1703_10821.combInequality_completeBipartite_of_single_inter_cover`: validity of
  Chvátal's comb inequality for DFJ TSP LP feasible vectors on bipartite and complete bipartite
  graphs when every tooth meets the handle in one vertex and the teeth cover the handle.
- `Papers.arxiv_1703_10821.combInequality_of_single_inter`,
  `Papers.arxiv_1703_10821.combInequality_completeBipartite_of_single_inter`, and
  `Papers.arxiv_1703_10821.combInequality_of_single_inter_cover_of_single_inter`: validity of
  Chvátal's comb inequality for DFJ TSP LP feasible vectors on bipartite and complete bipartite
  graphs under single-vertex handle-tooth intersections without assuming handle coverage, and the
  immediate deduction of the covered case.

## Source correspondence

- `main.tex` (`arXiv:1703.10821v1`), Section 3.1 (*"Single Intersections"*):
  - Lemma 1: `combInequality_of_single_inter_cover` and
    `combInequality_completeBipartite_of_single_inter_cover`.
  - Lemma 2: `combInequality_of_single_inter` and
    `combInequality_completeBipartite_of_single_inter`.
  - Section 3.3 hierarchy remark: `combInequality_of_single_inter_cover_of_single_inter`.
-/

public section

namespace Papers.arxiv_1703_10821

open Optimization.TspPolytope

/-! ### Handle-tooth intersection structure under single-vertex intersections -/

section SingleIntersectionDecomp

private lemma card_handClass₁_inter_add_card_handClass₂_inter
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) (i : Fin C.numTeeth) :
    (handClass₁ C B ∩ C.tooth i).card + (handClass₂ C B ∩ C.tooth i).card =
      (C.hand ∩ C.tooth i).card := by
  have h1 : handClass₁ C B ∩ C.tooth i = (C.hand ∩ C.tooth i) ∩ B.class₁ := by
    ext v
    simp only [mem_handClass₁, Finset.mem_inter]
    tauto
  have h2 : handClass₂ C B ∩ C.tooth i = (C.hand ∩ C.tooth i) ∩ B.class₂ := by
    ext v
    simp only [mem_handClass₂, Finset.mem_inter]
    tauto
  rw [h1, h2, ← B.card_eq_card_inter_add_card_inter (C.hand ∩ C.tooth i)]

/-- When every tooth meets the handle in a single vertex, each tooth is disjoint from at least
one bipartition class of the handle. -/
theorem disjoint_handClass_of_single_inter
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G)
    (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1)
    (i : Fin C.numTeeth) :
    Disjoint (handClass₁ C B) (C.tooth i) ∨ Disjoint (handClass₂ C B) (C.tooth i) := by
  have hsum := card_handClass₁_inter_add_card_handClass₂_inter C B i
  rw [h_single i] at hsum
  rw [Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_inter_eq_empty,
    ← Finset.card_eq_zero, ← Finset.card_eq_zero]
  omega

private lemma card_handClass₁_inter_eq_one_of_mem_teethMeeting₁
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G)
    (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1)
    {i : Fin C.numTeeth} (hi : i ∈ teethMeeting₁ C B) :
    (handClass₁ C B ∩ C.tooth i).card = 1 := by
  have hsum := card_handClass₁_inter_add_card_handClass₂_inter C B i
  rw [h_single i] at hsum
  have hpos : 1 ≤ (handClass₁ C B ∩ C.tooth i).card := (mem_teethMeeting₁.mp hi).card_pos
  omega

private lemma card_handClass₂_inter_eq_zero_of_mem_teethMeeting₁
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G)
    (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1)
    {i : Fin C.numTeeth} (hi : i ∈ teethMeeting₁ C B) :
    (handClass₂ C B ∩ C.tooth i).card = 0 := by
  have hsum := card_handClass₁_inter_add_card_handClass₂_inter C B i
  rw [h_single i, card_handClass₁_inter_eq_one_of_mem_teethMeeting₁ C B h_single hi] at hsum
  omega

private lemma card_handClass₁_inter_eq_zero_of_mem_teethDisjoint₁
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G)
    {i : Fin C.numTeeth} (hi : i ∈ teethDisjoint₁ C B) :
    (handClass₁ C B ∩ C.tooth i).card = 0 :=
  Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp (mem_teethDisjoint₁.mp hi))

private lemma card_handClass₂_inter_eq_one_of_mem_teethDisjoint₁
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G)
    (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1)
    {i : Fin C.numTeeth} (hi : i ∈ teethDisjoint₁ C B) :
    (handClass₂ C B ∩ C.tooth i).card = 1 := by
  have hsum := card_handClass₁_inter_add_card_handClass₂_inter C B i
  rw [h_single i, card_handClass₁_inter_eq_zero_of_mem_teethDisjoint₁ C B hi] at hsum
  omega

private lemma sum_card_handClass₂_inter_sub_one_eq_zero
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G)
    (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1) :
    (∑ i ∈ teethDisjoint₁ C B, (((handClass₂ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ)) = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [card_handClass₂_inter_eq_one_of_mem_teethDisjoint₁ C B h_single hi]
  norm_num

private lemma card_eq_sum_teethMeeting₁_add_teethDisjoint₁_add_sdiff
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) (A : Finset V) :
    A.card =
      (∑ i ∈ teethMeeting₁ C B, (A ∩ C.tooth i).card) +
      (∑ i ∈ teethDisjoint₁ C B, (A ∩ C.tooth i).card) +
      (A \ toothUnion C).card := by
  have hdisj :
      ((Finset.univ : Finset (Fin C.numTeeth)) : Set (Fin C.numTeeth)).PairwiseDisjoint
        fun i ↦ A ∩ C.tooth i :=
    fun i _ j _ hij ↦ (C.tooth_pairwise_disjoint hij).mono
      Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_inter_add_card_sdiff A (toothUnion C), toothUnion_def,
    Finset.inter_biUnion, Finset.card_biUnion hdisj,
    ← Finset.sum_union (teethMeeting₁_disjoint_teethDisjoint₁ C B),
    teethMeeting₁_union_teethDisjoint₁]

private lemma card_handClass₁_eq_of_single_inter
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G)
    (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1) :
    (handClass₁ C B).card = (teethMeeting₁ C B).card + (toothlessHand₁ C B).card := by
  rw [card_eq_sum_teethMeeting₁_add_teethDisjoint₁_add_sdiff C B (handClass₁ C B),
    toothlessHand₁_def]
  have h1 : (∑ i ∈ teethMeeting₁ C B, (handClass₁ C B ∩ C.tooth i).card) =
      (teethMeeting₁ C B).card := by
    have hcongr : ∀ i ∈ teethMeeting₁ C B, (handClass₁ C B ∩ C.tooth i).card = 1 := fun i hi ↦
      card_handClass₁_inter_eq_one_of_mem_teethMeeting₁ C B h_single hi
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_one]
  have h2 : (∑ i ∈ teethDisjoint₁ C B, (handClass₁ C B ∩ C.tooth i).card) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ card_handClass₁_inter_eq_zero_of_mem_teethDisjoint₁ C B hi
  rw [h1, h2, add_zero]

private lemma card_handClass₂_eq_of_single_inter
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G)
    (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1) :
    (handClass₂ C B).card = (teethDisjoint₁ C B).card + (toothlessHand₂ C B).card := by
  rw [card_eq_sum_teethMeeting₁_add_teethDisjoint₁_add_sdiff C B (handClass₂ C B),
    toothlessHand₂_def]
  have h1 : (∑ i ∈ teethMeeting₁ C B, (handClass₂ C B ∩ C.tooth i).card) = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      card_handClass₂_inter_eq_zero_of_mem_teethMeeting₁ C B h_single hi
  have h2 : (∑ i ∈ teethDisjoint₁ C B, (handClass₂ C B ∩ C.tooth i).card) =
      (teethDisjoint₁ C B).card := by
    have hcongr : ∀ i ∈ teethDisjoint₁ C B, (handClass₂ C B ∩ C.tooth i).card = 1 := fun i hi ↦
      card_handClass₂_inter_eq_one_of_mem_teethDisjoint₁ C B h_single hi
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_one]
  rw [h1, h2, zero_add]

/-- Under single-vertex handle-tooth intersections, the number of toothless handle vertices in
the first bipartition class equals `|handClass₁ C B| - |teethMeeting₁ C B|`. -/
theorem card_toothlessHand₁_of_single_inter
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G)
    (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1) :
    (toothlessHand₁ C B).card = (handClass₁ C B).card - (teethMeeting₁ C B).card := by
  have h := card_handClass₁_eq_of_single_inter C B h_single
  omega

/-- Under single-vertex handle-tooth intersections, the number of toothless handle vertices in
the second bipartition class equals `|handClass₂ C B| - |teethDisjoint₁ C B|`. -/
theorem card_toothlessHand₂_of_single_inter
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G)
    (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1) :
    (toothlessHand₂ C B).card = (handClass₂ C B).card - (teethDisjoint₁ C B).card := by
  have h := card_handClass₂_eq_of_single_inter C B h_single
  omega

end SingleIntersectionDecomp

/-! ### Covered single-intersection comb inequality -/

section CoveredSingleIntersection

private lemma toothlessHand₁_eq_empty_of_cover
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) (h_cover : C.hand ⊆ toothUnion C) :
    toothlessHand₁ C B = ∅ := by
  ext v
  simp only [mem_toothlessHand₁, mem_handClass₁, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨hvH, _⟩ hvT
  exact hvT (h_cover hvH)

private lemma toothlessHand₂_eq_empty_of_cover
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Comb V) (B : BipartitePartition G) (h_cover : C.hand ⊆ toothUnion C) :
    toothlessHand₂ C B = ∅ := by
  ext v
  simp only [mem_toothlessHand₂, mem_handClass₂, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨hvH, _⟩ hvT
  exact hvT (h_cover hvH)

private lemma combInequality_of_single_inter_cover_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (B : BipartitePartition G) (C : Comb V)
    (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1)
    (h_cover : C.hand ⊆ toothUnion C)
    (hpq : (handClass₁ C B).card ≤ (handClass₂ C B).card)
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x := by
  refine satisfiesComb_of_bipartite_margin C B hx ?_
  have hw₁ : toothlessHand₁ C B = ∅ := toothlessHand₁_eq_empty_of_cover C B h_cover
  have hw₂ : toothlessHand₂ C B = ∅ := toothlessHand₂_eq_empty_of_cover C B h_cover
  have hp' : (teethMeeting₁ C B).card = (handClass₁ C B).card := by
    have h := card_handClass₁_eq_of_single_inter C B h_single
    rw [hw₁, Finset.card_empty, add_zero] at h
    exact h.symm
  have hq' : (teethDisjoint₁ C B).card = (handClass₂ C B).card := by
    have h := card_handClass₂_eq_of_single_inter C B h_single
    rw [hw₂, Finset.card_empty, add_zero] at h
    exact h.symm
  have htot : (teethMeeting₁ C B).card + (teethDisjoint₁ C B).card = C.numTeeth :=
    card_teethMeeting₁_add_card_teethDisjoint₁ C B
  obtain ⟨m, hm⟩ := C.odd_numTeeth
  have hnat : 3 * C.numTeeth + 1 ≤
      2 * ((teethMeeting₁ C B).card + 2 * (teethDisjoint₁ C B).card) := by
    omega
  have hreal : ((3 * C.numTeeth + 1 : ℕ) : ℝ) ≤
      2 * (((teethMeeting₁ C B).card : ℝ) + 2 * ((teethDisjoint₁ C B).card : ℝ)) := by
    exact_mod_cast hnat
  have hsum0 := sum_card_handClass₂_inter_sub_one_eq_zero C B h_single
  rw [hw₁, hw₂, Finset.card_empty, Nat.cast_zero, hsum0]
  linarith

/-- For any bipartite graph `G` with partition `B`, if every tooth of a comb `C` meets the handle
in a single vertex and the teeth cover the handle, then every DFJ TSP LP feasible vector `x`
satisfies Chvátal's comb inequality for `C`. -/
theorem combInequality_of_single_inter_cover {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (C : Comb V) (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1)
    (h_cover : C.hand ⊆ toothUnion C) {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x := by
  rcases le_total (handClass₁ C B).card (handClass₂ C B).card with hpq | hqp
  · exact combInequality_of_single_inter_cover_le B C h_single h_cover hpq hx
  · have hqp' : (handClass₁ C B.symm).card ≤ (handClass₂ C B.symm).card := by
      simpa only [handClass₁_symm, handClass₂_symm] using hqp
    exact combInequality_of_single_inter_cover_le B.symm C h_single h_cover hqp' hx

/-- Specialization of `combInequality_of_single_inter_cover` to `completeBipartiteGraph V₁ V₂`. -/
theorem combInequality_completeBipartite_of_single_inter_cover
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {hdec : DecidableRel (completeBipartiteGraph V₁ V₂).Adj}
    (C : Comb (V₁ ⊕ V₂)) (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1)
    (h_cover : C.hand ⊆ toothUnion C) {x : Sym2 (V₁ ⊕ V₂) → ℝ}
    (hx : @IsTspLpFeasible (V₁ ⊕ V₂) (completeBipartiteGraph V₁ V₂) _ hdec x) :
    @SatisfiesComb (V₁ ⊕ V₂) _ (completeBipartiteGraph V₁ V₂)
      (@SimpleGraph.fintypeEdgeSet _ (completeBipartiteGraph V₁ V₂) _ hdec) C x :=
  @combInequality_of_single_inter_cover (V₁ ⊕ V₂) _ _ (completeBipartiteGraph V₁ V₂) hdec
    (BipartitePartition.completeBipartite V₁ V₂) C h_single h_cover x hx

end CoveredSingleIntersection

/-! ### General single-intersection comb inequality -/

section GeneralSingleIntersection

private lemma satisfiesComb_of_single_inter_margin
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (B : BipartitePartition G) (C : Comb V)
    (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1)
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x)
    (hm : 3 * (C.numTeeth : ℤ) + 1 ≤
      2 * (((teethDisjoint₁ C B).card : ℤ) + 2 * ((teethMeeting₁ C B).card : ℤ) -
        ((handClass₁ C B).card : ℤ) + ((handClass₂ C B).card : ℤ))) :
    SatisfiesComb G C x := by
  refine satisfiesComb_of_bipartite_margin C B hx ?_
  have h1 : ((handClass₁ C B).card : ℝ) =
      ((teethMeeting₁ C B).card : ℝ) + ((toothlessHand₁ C B).card : ℝ) := by
    exact_mod_cast card_handClass₁_eq_of_single_inter C B h_single
  have h2 : ((handClass₂ C B).card : ℝ) =
      ((teethDisjoint₁ C B).card : ℝ) + ((toothlessHand₂ C B).card : ℝ) := by
    exact_mod_cast card_handClass₂_eq_of_single_inter C B h_single
  have hsum0 := sum_card_handClass₂_inter_sub_one_eq_zero C B h_single
  have hmR : ((3 * C.numTeeth + 1 : ℕ) : ℝ) ≤
      2 * (((teethDisjoint₁ C B).card : ℝ) + 2 * ((teethMeeting₁ C B).card : ℝ) -
        ((handClass₁ C B).card : ℝ) + ((handClass₂ C B).card : ℝ)) := by
    exact_mod_cast hm
  rw [hsum0]
  linarith

/-- For any bipartite graph `G` with partition `B`, if every tooth of a comb `C` meets the handle
in a single vertex, then every DFJ TSP LP feasible vector `x` satisfies Chvátal's comb inequality
for `C`. -/
theorem combInequality_of_single_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (C : Comb V) (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1)
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x := by
  have hsingle_class : ∀ i : Fin C.numTeeth,
      Disjoint (handClass₁ C B) (C.tooth i) ∨ Disjoint (handClass₂ C B) (C.tooth i) :=
    disjoint_handClass_of_single_inter C B h_single
  obtain ⟨m, hm_odd⟩ := C.odd_numTeeth
  have ht_eq : (teethMeeting₁ C B).card + (teethDisjoint₁ C B).card = C.numTeeth :=
    card_teethMeeting₁_add_card_teethDisjoint₁ C B
  let p : ℤ := ((handClass₁ C B).card : ℤ)
  let q : ℤ := ((handClass₂ C B).card : ℤ)
  let p' : ℤ := ((teethMeeting₁ C B).card : ℤ)
  let q' : ℤ := ((teethDisjoint₁ C B).card : ℤ)
  have : p' + q' = 2 * (m : ℤ) + 1 := by
    have h1 : (teethMeeting₁ C B).card + (teethDisjoint₁ C B).card = 2 * m + 1 :=
      ht_eq.trans hm_odd
    dsimp only [p', q']
    exact_mod_cast h1
  have : (q' + 2 * p' - p + q) + (p' + 2 * q' - q + p) = 3 * (p' + q') := by ring
  have hparity : 3 * (C.numTeeth : ℤ) + 1 ≤ 2 * (q' + 2 * p' - p + q) ∨
      3 * (C.numTeeth : ℤ) + 1 ≤ 2 * (p' + 2 * q' - q + p) := by
    have : (C.numTeeth : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm_odd
    omega
  rcases hparity with hm₁ | hm₂
  · exact satisfiesComb_of_single_inter_margin B C h_single hx hm₁
  · have hm₂' : 3 * (C.numTeeth : ℤ) + 1 ≤
        2 * (((teethDisjoint₁ C B.symm).card : ℤ) + 2 * ((teethMeeting₁ C B.symm).card : ℤ) -
          ((handClass₁ C B.symm).card : ℤ) + ((handClass₂ C B.symm).card : ℤ)) := by
      simpa only [teethDisjoint₁_symm_of_single_class C B hsingle_class,
        teethMeeting₁_symm_of_single_class C B hsingle_class,
        handClass₁_symm, handClass₂_symm] using hm₂
    exact satisfiesComb_of_single_inter_margin B.symm C h_single hx hm₂'

/-- Specialization of `combInequality_of_single_inter` to `completeBipartiteGraph V₁ V₂`. -/
theorem combInequality_completeBipartite_of_single_inter
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {hdec : DecidableRel (completeBipartiteGraph V₁ V₂).Adj}
    (C : Comb (V₁ ⊕ V₂)) (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1)
    {x : Sym2 (V₁ ⊕ V₂) → ℝ}
    (hx : @IsTspLpFeasible (V₁ ⊕ V₂) (completeBipartiteGraph V₁ V₂) _ hdec x) :
    @SatisfiesComb (V₁ ⊕ V₂) _ (completeBipartiteGraph V₁ V₂)
      (@SimpleGraph.fintypeEdgeSet _ (completeBipartiteGraph V₁ V₂) _ hdec) C x :=
  @combInequality_of_single_inter (V₁ ⊕ V₂) _ _ (completeBipartiteGraph V₁ V₂) hdec
    (BipartitePartition.completeBipartite V₁ V₂) C h_single x hx

/-- Direct deduction of `combInequality_of_single_inter_cover` from
`combInequality_of_single_inter`. -/
theorem combInequality_of_single_inter_cover_of_single_inter
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (C : Comb V) (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1)
    (h_cover : C.hand ⊆ toothUnion C) {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x := by
  have hinter_eq : ∀ i : Fin C.numTeeth, (C.hand ∩ toothUnion C) ∩ C.tooth i = C.hand ∩ C.tooth i :=
    fun i ↦ by
      ext v
      simp only [Finset.mem_inter, mem_toothUnion]
      exact ⟨fun ⟨⟨hvH, _⟩, hvT⟩ ↦ ⟨hvH, hvT⟩, fun ⟨hvH, hvT⟩ ↦ ⟨⟨hvH, ⟨i, hvT⟩⟩, hvT⟩⟩
  let C' : Comb V :=
    { hand := C.hand ∩ toothUnion C
      numTeeth := C.numTeeth
      tooth := C.tooth
      hand_inter_tooth_nonempty := fun i ↦ by
        rw [hinter_eq i]
        exact C.hand_inter_tooth_nonempty i
      tooth_sdiff_hand_nonempty := fun i ↦ by
        obtain ⟨v, hv⟩ := C.tooth_sdiff_hand_nonempty i
        rw [Finset.mem_sdiff] at hv
        exact ⟨v, Finset.mem_sdiff.mpr ⟨hv.1, fun h ↦ hv.2 (Finset.mem_inter.mp h).1⟩⟩
      tooth_pairwise_disjoint := C.tooth_pairwise_disjoint
      three_le_numTeeth := C.three_le_numTeeth
      odd_numTeeth := C.odd_numTeeth }
  have h_single' : ∀ i : Fin C'.numTeeth, (C'.hand ∩ C'.tooth i).card = 1 := fun i ↦ by
    change ((C.hand ∩ toothUnion C) ∩ C.tooth i).card = 1
    rw [hinter_eq i]
    exact h_single i
  have hC : C' = C := Comb.ext (Finset.inter_eq_left.mpr h_cover) rfl HEq.rfl
  have hcomb := combInequality_of_single_inter B C' h_single' hx
  rwa [hC] at hcomb

end GeneralSingleIntersection

end Papers.arxiv_1703_10821
