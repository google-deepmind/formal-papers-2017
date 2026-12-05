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

public import Papers.arxiv_1703_10821.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiple-Intersection Comb Inequalities in Bipartite TSP

Formalization of Section 3.2 (*Multiple Intersections*) of Gergely Kovács, Zsolt Tuza, Béla
Vizvári, and Hajie K. Jabbari (*Hajieh K. Jabbari* in `main.tex`), *"A Note on the Polytope of
Bipartite TSP"* (`arXiv:1703.10821v1`), establishing validity of Chvátal comb inequalities for
Dantzig--Fulkerson--Johnson (DFJ) TSP LP feasible vectors when teeth may intersect the handle in
multiple vertices.

## Main declarations

- `Papers.arxiv_1703_10821.combInequality_of_intersection_pattern_unordered`: unordered
  multiple-intersection comb inequality under the side condition comparing toothless handle vertices
  across the two bipartition classes and excess second-class intersections.
- `Papers.arxiv_1703_10821.combInequality_of_bounded_class_cover_unordered`: unordered
  bounded-class-cover comb inequality when every handle vertex lies in at least one tooth and fewer
  teeth meet `handClass₁` than are disjoint from `handClass₁`.
- `Papers.arxiv_1703_10821.combInequality_of_bounded_class_cover` and
  `Papers.arxiv_1703_10821.combInequality_completeBipartite_of_bounded_class_cover`: indexed
  bounded-class-cover comb inequality (with `p < q`) for general bipartite graphs and for
  `completeBipartiteGraph V₁ V₂`.
- `Papers.arxiv_1703_10821.combInequality_of_intersection_pattern`,
  `Papers.arxiv_1703_10821.combInequality_of_intersection_pattern_with_counts`, and
  `Papers.arxiv_1703_10821.combInequality_completeBipartite_of_intersection_pattern`: general
  indexed multiple-intersection comb inequality allowing toothless handle vertices (`w` and `y`)
  under the side condition `w ≤ y + (q - (p + 1)) / 2 + ∑ r_i`, for general bipartite graphs and
  for `completeBipartiteGraph V₁ V₂`.
- `Papers.arxiv_1703_10821.combInequality_of_bounded_class_cover_of_theorem_one`: direct
  deduction of the bounded-class-cover case (`w = y = 0`) from the general multiple-intersection
  theorem.

## Source correspondence

- `main.tex` (`arXiv:1703.10821v1`):
  - Section 3.2 (Lemma 3): multiple-intersection comb inequality when the teeth cover the handle
    and `p < q` (`combInequality_of_bounded_class_cover_unordered`,
    `combInequality_of_bounded_class_cover`,
    `combInequality_completeBipartite_of_bounded_class_cover`).
  - Section 3.2 (Theorem 1): general multiple-intersection comb inequality with toothless handle
    vertices (`combInequality_of_intersection_pattern_unordered`,
    `combInequality_of_intersection_pattern`,
    `combInequality_of_intersection_pattern_with_counts`,
    `combInequality_completeBipartite_of_intersection_pattern`).
  - Section 3.3 (first paragraph): deduction of the `w = y = 0` case from the general theorem
    (`combInequality_of_bounded_class_cover_of_theorem_one`).
-/

public section

namespace Papers.arxiv_1703_10821

open Optimization.TspPolytope

section Helpers

private lemma toothlessHand₁_eq_empty_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Comb V} {B : BipartitePartition G}
    (h_cover : C.hand ⊆ toothUnion C) :
    toothlessHand₁ C B = ∅ := by
  ext v
  simp only [mem_toothlessHand₁, mem_handClass₁, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨hvH, _⟩ hvT
  exact hvT (h_cover hvH)

private lemma toothlessHand₂_eq_empty_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Comb V} {B : BipartitePartition G}
    (h_cover : C.hand ⊆ toothUnion C) :
    toothlessHand₂ C B = ∅ := by
  ext v
  simp only [mem_toothlessHand₂, mem_handClass₂, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨hvH, _⟩ hvT
  exact hvT (h_cover hvH)

private lemma teethMeeting₁_eq_filter_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G) (p : ℕ)
    (h_meet : ∀ i : Fin C.numTeeth, i.val < p → (handClass₁ C B ∩ C.tooth i).Nonempty)
    (h_disj : ∀ i : Fin C.numTeeth, p ≤ i.val → Disjoint (handClass₁ C B) (C.tooth i)) :
    teethMeeting₁ C B = Finset.univ.filter fun i : Fin C.numTeeth ↦ i.val < p := by
  ext i
  rw [mem_teethMeeting₁, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  constructor
  · intro hne
    by_contra hnot
    exact Finset.not_disjoint_iff_nonempty_inter.mpr hne (h_disj i (Nat.le_of_not_lt hnot))
  · exact h_meet i

private lemma teethDisjoint₁_eq_filter_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G) (p : ℕ)
    (h_meet : ∀ i : Fin C.numTeeth, i.val < p → (handClass₁ C B ∩ C.tooth i).Nonempty)
    (h_disj : ∀ i : Fin C.numTeeth, p ≤ i.val → Disjoint (handClass₁ C B) (C.tooth i)) :
    teethDisjoint₁ C B = Finset.univ.filter fun i : Fin C.numTeeth ↦ p ≤ i.val := by
  ext i
  rw [mem_teethDisjoint₁, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  constructor
  · intro hd
    by_contra hnot
    exact Finset.not_disjoint_iff_nonempty_inter.mpr (h_meet i (Nat.lt_of_not_ge hnot)) hd
  · exact h_disj i

private lemma card_filter_lt_eq {t p q : ℕ} (ht : t = p + q) :
    (Finset.univ.filter fun i : Fin t ↦ i.val < p).card = p := by
  subst ht
  have hbij : (Finset.univ : Finset (Fin p)).card =
      (Finset.univ.filter fun i : Fin (p + q) ↦ i.val < p).card := by
    refine Finset.card_bij
      (fun a _ ↦ ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right p q)⟩)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b hb ↦ ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_le_eq {t p q : ℕ} (ht : t = p + q) :
    (Finset.univ.filter fun i : Fin t ↦ p ≤ i.val).card = q := by
  subst ht
  have hbij : (Finset.univ : Finset (Fin q)).card =
      (Finset.univ.filter fun i : Fin (p + q) ↦ p ≤ i.val).card := by
    refine Finset.card_bij
      (fun a _ ↦ ⟨p + a.val, Nat.add_lt_add_left a.isLt p⟩)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right p a.val⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h)))
      (fun b hb ↦ ?_)
    have hp_le : p ≤ b.val := (Finset.mem_filter.mp hb).2
    have : b.val < p + q := b.isLt
    exact ⟨⟨b.val - p, by omega⟩, Finset.mem_univ _, Fin.ext (Nat.add_sub_of_le hp_le)⟩
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

private lemma teeth_partition_of_indexed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G)
    (p q : ℕ) (hp_pos : 0 < p) (hq_pos : 0 < q) (ht : C.numTeeth = p + q)
    (h_meet : ∀ i : Fin C.numTeeth, i.val < p → (handClass₁ C B ∩ C.tooth i).Nonempty)
    (h_disj : ∀ i : Fin C.numTeeth, p ≤ i.val → Disjoint (handClass₁ C B) (C.tooth i)) :
    (teethMeeting₁ C B).card = p ∧ (teethDisjoint₁ C B).card = q ∧
      teethDisjoint₁ C B = Finset.univ.filter fun i : Fin C.numTeeth ↦ p ≤ i.val := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
  have hmeet_eq := teethMeeting₁_eq_filter_lt C B (p' + 1) h_meet h_disj
  have hdisj_eq := teethDisjoint₁_eq_filter_le C B (p' + 1) h_meet h_disj
  refine ⟨?_, ?_, hdisj_eq⟩
  · rw [hmeet_eq]
    exact card_filter_lt_eq ht
  · rw [hdisj_eq]
    exact card_filter_le_eq ht

end Helpers

/-! ### Unordered multiple-intersection comb inequalities -/

section Unordered

/-- Unordered multiple-intersection comb inequality: if the toothless handle counts in the two
bipartition classes satisfy the margin condition relative to the numbers of teeth meeting or
disjoint from `handClass₁` and the excess second-class intersections, then every DFJ TSP LP
feasible vector satisfies the comb inequality. -/
theorem combInequality_of_intersection_pattern_unordered {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (C : Comb V)
    (h_side : ((toothlessHand₁ C B).card : ℝ) ≤
      ((toothlessHand₂ C B).card : ℝ) +
        (((teethDisjoint₁ C B).card : ℝ) - (((teethMeeting₁ C B).card : ℝ) + 1)) / 2 +
      ∑ i ∈ teethDisjoint₁ C B, (((handClass₂ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ))
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x := by
  refine satisfiesComb_of_bipartite_margin C B hx ?_
  have ht_nat : C.numTeeth = (teethMeeting₁ C B).card + (teethDisjoint₁ C B).card :=
    (card_teethMeeting₁_add_card_teethDisjoint₁ C B).symm
  have ht_real : ((3 * C.numTeeth + 1 : ℕ) : ℝ) / 2 =
      (3 * (((teethMeeting₁ C B).card : ℝ) + ((teethDisjoint₁ C B).card : ℝ)) + 1) / 2 := by
    conv_lhs => rw [ht_nat]
    push_cast
    ring
  rw [ht_real]
  linarith

/-- Unordered bounded-class-cover comb inequality: if every vertex of `C.hand` belongs to some
tooth and strictly fewer teeth intersect `handClass₁` than are disjoint from `handClass₁`, then
every DFJ TSP LP feasible vector satisfies the comb inequality. -/
theorem combInequality_of_bounded_class_cover_unordered {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (C : Comb V) (h_cover : C.hand ⊆ toothUnion C)
    (h_lt : (teethMeeting₁ C B).card < (teethDisjoint₁ C B).card)
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x := by
  refine combInequality_of_intersection_pattern_unordered B C ?_ hx
  have hw : (toothlessHand₁ C B).card = 0 := by
    rw [toothlessHand₁_eq_empty_of_subset h_cover, Finset.card_empty]
  have hy : (toothlessHand₂ C B).card = 0 := by
    rw [toothlessHand₂_eq_empty_of_subset h_cover, Finset.card_empty]
  have hlt_real : (((teethMeeting₁ C B).card : ℝ) + 1) ≤ ((teethDisjoint₁ C B).card : ℝ) := by
    exact_mod_cast h_lt
  have hsum_nonneg :
      (0 : ℝ) ≤ ∑ i ∈ teethDisjoint₁ C B, (((handClass₂ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  rw [hw, hy]
  simp only [Nat.cast_zero, zero_add]
  linarith

end Unordered

/-! ### Indexed multiple-intersection comb inequalities -/

section Indexed

/-- Indexed bounded-class-cover comb inequality: if the teeth are partitioned into `p > 0`
teeth meeting `handClass₁` and `q > 0` teeth disjoint from `handClass₁` with `p < q`, and every
vertex of `C.hand` lies in at least one tooth, then every DFJ TSP LP feasible vector satisfies
the comb inequality. -/
theorem combInequality_of_bounded_class_cover {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (C : Comb V) (p q : ℕ) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (ht : C.numTeeth = p + q) (hpq : p < q)
    (h_meet : ∀ i : Fin C.numTeeth, i.val < p → (handClass₁ C B ∩ C.tooth i).Nonempty)
    (h_disj : ∀ i : Fin C.numTeeth, p ≤ i.val → Disjoint (handClass₁ C B) (C.tooth i))
    (h_cover : C.hand ⊆ toothUnion C) {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x := by
  obtain ⟨hm_card, hd_card, _⟩ := teeth_partition_of_indexed C B p q hp_pos hq_pos ht h_meet h_disj
  have h_lt : (teethMeeting₁ C B).card < (teethDisjoint₁ C B).card := by
    rw [hm_card, hd_card]
    exact hpq
  exact combInequality_of_bounded_class_cover_unordered B C h_cover h_lt hx

/-- Specialization of `combInequality_of_bounded_class_cover` to `completeBipartiteGraph V₁ V₂`
with its canonical bipartition `BipartitePartition.completeBipartite V₁ V₂`. -/
theorem combInequality_completeBipartite_of_bounded_class_cover
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {hdec : DecidableRel (completeBipartiteGraph V₁ V₂).Adj}
    (C : Comb (V₁ ⊕ V₂)) (p q : ℕ) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (ht : C.numTeeth = p + q) (hpq : p < q)
    (h_meet : ∀ i : Fin C.numTeeth, i.val < p →
      (handClass₁ C (BipartitePartition.completeBipartite V₁ V₂) ∩ C.tooth i).Nonempty)
    (h_disj : ∀ i : Fin C.numTeeth, p ≤ i.val →
      Disjoint (handClass₁ C (BipartitePartition.completeBipartite V₁ V₂)) (C.tooth i))
    (h_cover : C.hand ⊆ toothUnion C)
    {x : Sym2 (V₁ ⊕ V₂) → ℝ}
    (hx : @IsTspLpFeasible (V₁ ⊕ V₂) (completeBipartiteGraph V₁ V₂) _ hdec x) :
    @SatisfiesComb (V₁ ⊕ V₂) _ (completeBipartiteGraph V₁ V₂)
      (@SimpleGraph.fintypeEdgeSet _ (completeBipartiteGraph V₁ V₂) _ hdec) C x :=
  @combInequality_of_bounded_class_cover (V₁ ⊕ V₂) _ _ (completeBipartiteGraph V₁ V₂) hdec
    (BipartitePartition.completeBipartite V₁ V₂) C p q hp_pos hq_pos ht hpq h_meet h_disj
    h_cover x hx

/-- General indexed multiple-intersection comb inequality: if `p > 0` teeth meet `handClass₁`
and `q > 0` teeth are disjoint from `handClass₁`, and the toothless handle counts satisfy
`w ≤ y + (q - (p + 1)) / 2 + ∑ i ≥ p, (|handClass₂ ∩ tooth i| - 1)`, then every DFJ TSP LP
feasible vector satisfies the comb inequality. -/
theorem combInequality_of_intersection_pattern {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (C : Comb V) (p q : ℕ) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (ht : C.numTeeth = p + q)
    (h_meet : ∀ i : Fin C.numTeeth, i.val < p → (handClass₁ C B ∩ C.tooth i).Nonempty)
    (h_disj : ∀ i : Fin C.numTeeth, p ≤ i.val → Disjoint (handClass₁ C B) (C.tooth i))
    (h_side : ((toothlessHand₁ C B).card : ℝ) ≤
      ((toothlessHand₂ C B).card : ℝ) + ((q : ℝ) - ((p : ℝ) + 1)) / 2 +
      ∑ i : Fin C.numTeeth,
        if p ≤ i.val then (((handClass₂ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ) else 0)
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x := by
  obtain ⟨hm_card, hd_card, hd_eq⟩ :=
    teeth_partition_of_indexed C B p q hp_pos hq_pos ht h_meet h_disj
  have hsum : (∑ i ∈ teethDisjoint₁ C B, (((handClass₂ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ)) =
      ∑ i : Fin C.numTeeth,
        if p ≤ i.val then (((handClass₂ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ) else 0 := by
    rw [hd_eq, Finset.sum_filter]
  rw [← hsum, ← hm_card, ← hd_card] at h_side
  exact combInequality_of_intersection_pattern_unordered B C h_side hx

/-- General indexed multiple-intersection comb inequality stated with explicit natural-number
counts `w` and `y` for the toothless handle vertices in the two bipartition classes. -/
theorem combInequality_of_intersection_pattern_with_counts
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (C : Comb V) (p q : ℕ) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (ht : C.numTeeth = p + q)
    (h_meet : ∀ i : Fin C.numTeeth, i.val < p → (handClass₁ C B ∩ C.tooth i).Nonempty)
    (h_disj : ∀ i : Fin C.numTeeth, p ≤ i.val → Disjoint (handClass₁ C B) (C.tooth i))
    (w y : ℕ) (hw : w = (toothlessHand₁ C B).card) (hy : y = (toothlessHand₂ C B).card)
    (h_side : (w : ℝ) ≤ (y : ℝ) + ((q : ℝ) - ((p : ℝ) + 1)) / 2 +
      ∑ i : Fin C.numTeeth,
        if p ≤ i.val then (((handClass₂ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ) else 0)
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x := by
  rw [hw, hy] at h_side
  exact combInequality_of_intersection_pattern B C p q hp_pos hq_pos ht h_meet h_disj h_side hx

/-- Specialization of `combInequality_of_intersection_pattern` to `completeBipartiteGraph V₁ V₂`
with its canonical bipartition `BipartitePartition.completeBipartite V₁ V₂`. -/
theorem combInequality_completeBipartite_of_intersection_pattern
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {hdec : DecidableRel (completeBipartiteGraph V₁ V₂).Adj}
    (C : Comb (V₁ ⊕ V₂)) (p q : ℕ) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (ht : C.numTeeth = p + q)
    (h_meet : ∀ i : Fin C.numTeeth, i.val < p →
      (handClass₁ C (BipartitePartition.completeBipartite V₁ V₂) ∩ C.tooth i).Nonempty)
    (h_disj : ∀ i : Fin C.numTeeth, p ≤ i.val →
      Disjoint (handClass₁ C (BipartitePartition.completeBipartite V₁ V₂)) (C.tooth i))
    (h_side : ((toothlessHand₁ C (BipartitePartition.completeBipartite V₁ V₂)).card : ℝ) ≤
      ((toothlessHand₂ C (BipartitePartition.completeBipartite V₁ V₂)).card : ℝ) +
        ((q : ℝ) - ((p : ℝ) + 1)) / 2 +
      ∑ i : Fin C.numTeeth,
        if p ≤ i.val then
          (((handClass₂ C (BipartitePartition.completeBipartite V₁ V₂) ∩ C.tooth i).card - 1 :
            ℕ) : ℝ)
        else 0)
    {x : Sym2 (V₁ ⊕ V₂) → ℝ}
    (hx : @IsTspLpFeasible (V₁ ⊕ V₂) (completeBipartiteGraph V₁ V₂) _ hdec x) :
    @SatisfiesComb (V₁ ⊕ V₂) _ (completeBipartiteGraph V₁ V₂)
      (@SimpleGraph.fintypeEdgeSet _ (completeBipartiteGraph V₁ V₂) _ hdec) C x :=
  @combInequality_of_intersection_pattern (V₁ ⊕ V₂) _ _ (completeBipartiteGraph V₁ V₂) hdec
    (BipartitePartition.completeBipartite V₁ V₂) C p q hp_pos hq_pos ht h_meet h_disj h_side x hx

/-- Direct deduction of the bounded-class-cover comb inequality (`w = 0`, `y = 0`, and `p < q`
with `p + q` odd) from the general multiple-intersection comb inequality. -/
theorem combInequality_of_bounded_class_cover_of_theorem_one
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (C : Comb V) (p q : ℕ) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (ht : C.numTeeth = p + q) (hpq : p < q)
    (h_meet : ∀ i : Fin C.numTeeth, i.val < p → (handClass₁ C B ∩ C.tooth i).Nonempty)
    (h_disj : ∀ i : Fin C.numTeeth, p ≤ i.val → Disjoint (handClass₁ C B) (C.tooth i))
    (h_cover : C.hand ⊆ toothUnion C) {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x := by
  have hw : 0 = (toothlessHand₁ C B).card := by
    rw [toothlessHand₁_eq_empty_of_subset h_cover, Finset.card_empty]
  have hy : 0 = (toothlessHand₂ C B).card := by
    rw [toothlessHand₂_eq_empty_of_subset h_cover, Finset.card_empty]
  have hpq_real : ((p : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast hpq
  have hsum_nonneg : (0 : ℝ) ≤ ∑ i : Fin C.numTeeth,
      if p ≤ i.val then (((handClass₂ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ) else 0 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  refine combInequality_of_intersection_pattern_with_counts B C p q hp_pos hq_pos ht
    h_meet h_disj 0 0 hw hy ?_ hx
  simp only [Nat.cast_zero, zero_add]
  linarith

end Indexed

end Papers.arxiv_1703_10821
