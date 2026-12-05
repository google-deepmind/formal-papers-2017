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
public import Papers.arxiv_1703_10821.SingleIntersection
public import Papers.arxiv_1703_10821.MultipleIntersection

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric Single-Class Teeth and Hierarchy of Bipartite TSP Comb Results

Formalization of Section 3.3 (*"Symmetric Case and Hierarchy"*) of Gergely Kovács, Zsolt Tuza,
Béla Vizvári, and Hajie K. Jabbari (*Hajieh K. Jabbari* in `main.tex`), *"A Note on the Polytope
of Bipartite TSP"* (`arXiv:1703.10821v1`), establishing that Chvátal's comb inequality holds for
every Dantzig--Fulkerson--Johnson (DFJ) TSP LP feasible vector on a bipartite graph whenever every
tooth intersects the handle in at most one bipartition class (without requiring an asymmetric
toothless handle margin), and making explicit the implication hierarchy among the paper's comb
theorems.

## Main declarations

- `Papers.arxiv_1703_10821.combInequality_of_forall_tooth_disjoint_class`: coordinate-free
  symmetric single-class-per-tooth comb inequality on any bipartite graph.
- `Papers.arxiv_1703_10821.combInequality_of_single_class_per_tooth` and
  `Papers.arxiv_1703_10821.combInequality_completeBipartite_of_single_class_per_tooth`: indexed
  symmetric single-class-per-tooth comb inequality on general bipartite graphs and on
  `completeBipartiteGraph V₁ V₂`.
- `Papers.arxiv_1703_10821.bounded_class_cover_of_intersection_pattern`: explicit derivation of
  the covered bounded-class-count comb inequality from the general intersection-pattern theorem.
- `Papers.arxiv_1703_10821.single_inter_cover_of_bounded_class_cover`: explicit derivation of the
  covered single-intersection comb inequality from the covered bounded-class-count comb inequality
  (handling both non-degenerate and single-class-handle cases).
- `Papers.arxiv_1703_10821.single_inter_of_forall_tooth_disjoint_class`: explicit derivation of
  the general single-intersection comb inequality from the symmetric single-class-per-tooth
  theorem.

## Source correspondence

- `main.tex` (`arXiv:1703.10821v1`), Section 3.3 (*"Symmetric Case and Hierarchy"*):
  - Theorem 2:
    `combInequality_of_forall_tooth_disjoint_class`,
    `combInequality_of_single_class_per_tooth`, and
    `combInequality_completeBipartite_of_single_class_per_tooth`.
  - Section 3.3 hierarchy implications: `bounded_class_cover_of_intersection_pattern`,
    `single_inter_cover_of_bounded_class_cover`, and
    `single_inter_of_forall_tooth_disjoint_class`.
-/

public section

namespace Papers.arxiv_1703_10821

open Optimization.TspPolytope

section Helpers

private def reindexComb {V : Type*} [DecidableEq V] (C : Comb V)
    (σ : Fin C.numTeeth ≃ Fin C.numTeeth) : Comb V where
  hand := C.hand
  numTeeth := C.numTeeth
  tooth i := C.tooth (σ i)
  hand_inter_tooth_nonempty i := C.hand_inter_tooth_nonempty (σ i)
  tooth_sdiff_hand_nonempty i := C.tooth_sdiff_hand_nonempty (σ i)
  tooth_pairwise_disjoint _ _ hij := C.tooth_pairwise_disjoint (σ.injective.ne hij)
  three_le_numTeeth := C.three_le_numTeeth
  odd_numTeeth := C.odd_numTeeth

private lemma reindexComb_hand {V : Type*} [DecidableEq V] (C : Comb V)
    (σ : Fin C.numTeeth ≃ Fin C.numTeeth) :
    (reindexComb C σ).hand = C.hand := rfl

private lemma reindexComb_numTeeth {V : Type*} [DecidableEq V] (C : Comb V)
    (σ : Fin C.numTeeth ≃ Fin C.numTeeth) :
    (reindexComb C σ).numTeeth = C.numTeeth := rfl

private lemma reindexComb_tooth {V : Type*} [DecidableEq V] (C : Comb V)
    (σ : Fin C.numTeeth ≃ Fin C.numTeeth) (i : Fin (reindexComb C σ).numTeeth) :
    (reindexComb C σ).tooth i = C.tooth (σ i) := rfl

private lemma handClass₁_reindexComb {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G)
    (σ : Fin C.numTeeth ≃ Fin C.numTeeth) :
    handClass₁ (reindexComb C σ) B = handClass₁ C B := by
  rw [handClass₁_def, handClass₁_def, reindexComb_hand]

private lemma handClass₂_reindexComb {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G)
    (σ : Fin C.numTeeth ≃ Fin C.numTeeth) :
    handClass₂ (reindexComb C σ) B = handClass₂ C B := by
  rw [handClass₂_def, handClass₂_def, reindexComb_hand]

private lemma toothUnion_reindexComb {V : Type*} [DecidableEq V] (C : Comb V)
    (σ : Fin C.numTeeth ≃ Fin C.numTeeth) :
    toothUnion (reindexComb C σ) = toothUnion C := by
  ext v
  simp only [mem_toothUnion, reindexComb_tooth]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

private lemma toothlessHand₁_reindexComb {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G)
    (σ : Fin C.numTeeth ≃ Fin C.numTeeth) :
    toothlessHand₁ (reindexComb C σ) B = toothlessHand₁ C B := by
  rw [toothlessHand₁_def, toothlessHand₁_def, handClass₁_reindexComb, toothUnion_reindexComb]

private lemma toothlessHand₂_reindexComb {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G)
    (σ : Fin C.numTeeth ≃ Fin C.numTeeth) :
    toothlessHand₂ (reindexComb C σ) B = toothlessHand₂ C B := by
  rw [toothlessHand₂_def, toothlessHand₂_def, handClass₂_reindexComb, toothUnion_reindexComb]

private lemma satisfiesComb_reindexComb {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (C : Comb V) (σ : Fin C.numTeeth ≃ Fin C.numTeeth)
    (x : Sym2 V → ℝ) :
    SatisfiesComb G (reindexComb C σ) x ↔ SatisfiesComb G C x := by
  rw [satisfiesComb_iff, satisfiesComb_iff, combLhs_def, combLhs_def,
    combRhs_def, combRhs_def, reindexComb_hand]
  have h1 : (∑ i : Fin (reindexComb C σ).numTeeth,
      edgeWeightSum G x ((reindexComb C σ).tooth i)) =
      ∑ i : Fin C.numTeeth, edgeWeightSum G x (C.tooth i) :=
    Equiv.sum_comp σ (fun i ↦ edgeWeightSum G x (C.tooth i))
  have h2 : (∑ i : Fin (reindexComb C σ).numTeeth, (((reindexComb C σ).tooth i).card : ℝ)) =
      ∑ i : Fin C.numTeeth, ((C.tooth i).card : ℝ) :=
    Equiv.sum_comp σ (fun i ↦ ((C.tooth i).card : ℝ))
  rw [h1, h2, reindexComb_numTeeth]

private def shiftEquiv (t p q : ℕ) (ht : t = p + q) (ht_pos : 0 < t) : Fin t ≃ Fin t where
  toFun j := ⟨(j.val + p) % t, Nat.mod_lt _ ht_pos⟩
  invFun i := ⟨(i.val + q) % t, Nat.mod_lt _ ht_pos⟩
  left_inv j := by
    ext
    dsimp only
    rw [Nat.mod_add_mod, add_assoc, ← ht, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  right_inv i := by
    ext
    dsimp only
    rw [Nat.mod_add_mod, add_assoc, add_comm q p, ← ht, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]

private lemma shiftEquiv_val (t p q : ℕ) (ht : t = p + q) (ht_pos : 0 < t) (j : Fin t) :
    (shiftEquiv t p q ht ht_pos j).val = (j.val + p) % t := rfl

private lemma le_shiftEquiv_of_lt {t p q : ℕ} (ht : t = p + q) (ht_pos : 0 < t)
    {j : Fin t} (hj : j.val < q) :
    p ≤ (shiftEquiv t p q ht ht_pos j).val := by
  have hlt : j.val + p < t := by omega
  rw [shiftEquiv_val, Nat.mod_eq_of_lt hlt]
  omega

private lemma shiftEquiv_lt_of_le {t p q : ℕ} (ht : t = p + q) (ht_pos : 0 < t)
    {j : Fin t} (hj : q ≤ j.val) :
    (shiftEquiv t p q ht ht_pos j).val < p := by
  have : j.val < t := j.isLt
  have hsub_lt : j.val - q < t := by omega
  have heq : j.val + p = (j.val - q) + t := by omega
  rw [shiftEquiv_val, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
  omega

private def finCast {m n : ℕ} (h : m = n) : Fin m ≃ Fin n where
  toFun i := ⟨i.val, h ▸ i.isLt⟩
  invFun j := ⟨j.val, h.symm ▸ j.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def partitionSumEquiv {t : ℕ} (S₁ S₂ : Finset (Fin t))
    (hdisj : Disjoint S₁ S₂) (huniv : S₁ ∪ S₂ = Finset.univ) :
    S₁ ⊕ S₂ ≃ Fin t where
  toFun
    | Sum.inl x => x.1
    | Sum.inr y => y.1
  invFun i :=
    if hi : i ∈ S₁ then Sum.inl ⟨i, hi⟩
    else Sum.inr ⟨i, by
      have hmem : i ∈ S₁ ∪ S₂ := huniv ▸ Finset.mem_univ i
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact absurd h1 hi
      · exact h2⟩
  left_inv x := by
    rcases x with x | y
    · dsimp only
      split_ifs with h
      · rfl
      · exact absurd x.2 h
    · dsimp only
      split_ifs with h
      · exact absurd h (Finset.disjoint_right.mp hdisj y.2)
      · rfl
  right_inv i := by
    dsimp only
    split_ifs <;> rfl

private def partitionEquiv {t : ℕ} (S₁ S₂ : Finset (Fin t))
    (hdisj : Disjoint S₁ S₂) (huniv : S₁ ∪ S₂ = Finset.univ)
    {p q : ℕ} (hp : S₁.card = p) (hq : S₂.card = q) (ht : t = p + q) :
    Fin t ≃ Fin t :=
  (finCast ht).trans
    (finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (S₁.orderIsoOfFin hp).toEquiv (S₂.orderIsoOfFin hq).toEquiv).trans
        (partitionSumEquiv S₁ S₂ hdisj huniv)))

private lemma partitionEquiv_mem_left {t : ℕ} (S₁ S₂ : Finset (Fin t))
    (hdisj : Disjoint S₁ S₂) (huniv : S₁ ∪ S₂ = Finset.univ)
    {p q : ℕ} (hp : S₁.card = p) (hq : S₂.card = q) (ht : t = p + q)
    {i : Fin t} (hi : i.val < p) :
    partitionEquiv S₁ S₂ hdisj huniv hp hq ht i ∈ S₁ := by
  have hcast : finCast ht i = Fin.castAdd q ⟨i.val, hi⟩ := Fin.ext rfl
  simp only [partitionEquiv, Equiv.trans_apply, hcast, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, partitionSumEquiv, Equiv.coe_fn_mk]
  exact (S₁.orderIsoOfFin hp ⟨i.val, hi⟩).2

private lemma partitionEquiv_mem_right {t : ℕ} (S₁ S₂ : Finset (Fin t))
    (hdisj : Disjoint S₁ S₂) (huniv : S₁ ∪ S₂ = Finset.univ)
    {p q : ℕ} (hp : S₁.card = p) (hq : S₂.card = q) (ht : t = p + q)
    {i : Fin t} (hi : p ≤ i.val) :
    partitionEquiv S₁ S₂ hdisj huniv hp hq ht i ∈ S₂ := by
  have : i.val < p + q := ht ▸ i.isLt
  have hsub_lt : i.val - p < q := by omega
  have hcast : finCast ht i = Fin.natAdd p ⟨i.val - p, hsub_lt⟩ :=
    Fin.ext (by simp [finCast]; omega)
  simp only [partitionEquiv, Equiv.trans_apply, hcast, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, partitionSumEquiv, Equiv.coe_fn_mk]
  exact (S₂.orderIsoOfFin hq ⟨i.val - p, hsub_lt⟩).2

private lemma int_margin_or_symm {t p q w y s r : ℕ} (ht : t = p + q) (hodd : Odd t) :
    3 * (t : ℤ) + 1 ≤ 2 * ((p : ℤ) + 2 * (q : ℤ) - (w : ℤ) + (y : ℤ) + (s : ℤ)) ∨
    3 * (t : ℤ) + 1 ≤ 2 * ((q : ℤ) + 2 * (p : ℤ) - (y : ℤ) + (w : ℤ) + (r : ℤ)) := by
  obtain ⟨m, hm⟩ := hodd
  have : (t : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  have : (p : ℤ) + (q : ℤ) = (t : ℤ) := by exact_mod_cast ht.symm
  by_cases h : 3 * (t : ℤ) + 1 ≤ 2 * ((p : ℤ) + 2 * (q : ℤ) - (w : ℤ) + (y : ℤ) + (s : ℤ))
  · exact Or.inl h
  · exact Or.inr (by omega)

private lemma real_side_or_symm {t p q w y s r : ℕ} (ht : t = p + q) (hodd : Odd t) :
    (w : ℝ) ≤ (y : ℝ) + ((q : ℝ) - ((p : ℝ) + 1)) / 2 + (s : ℝ) ∨
    (y : ℝ) ≤ (w : ℝ) + ((p : ℝ) - ((q : ℝ) + 1)) / 2 + (r : ℝ) := by
  have htR : (t : ℝ) = (p : ℝ) + (q : ℝ) := by exact_mod_cast ht
  rcases int_margin_or_symm (s := s) (r := r) ht hodd with h1 | h2
  · left
    have h1R : ((3 * t + 1 : ℕ) : ℝ) ≤
        2 * ((p : ℝ) + 2 * (q : ℝ) - (w : ℝ) + (y : ℝ) + (s : ℝ)) := by
      exact_mod_cast h1
    push_cast at h1R
    linarith
  · right
    have h2R : ((3 * t + 1 : ℕ) : ℝ) ≤
        2 * ((q : ℝ) + 2 * (p : ℝ) - (y : ℝ) + (w : ℝ) + (r : ℝ)) := by
      exact_mod_cast h2
    push_cast at h2R
    linarith

private lemma toothlessHand₁_eq_empty_of_cover {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G)
    (h_cover : C.hand ⊆ toothUnion C) :
    toothlessHand₁ C B = ∅ := by
  ext v
  simp only [mem_toothlessHand₁, mem_handClass₁, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨hvH, _⟩ hvT
  exact hvT (h_cover hvH)

private lemma toothlessHand₂_eq_empty_of_cover {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Comb V) (B : BipartitePartition G)
    (h_cover : C.hand ⊆ toothUnion C) :
    toothlessHand₂ C B = ∅ := by
  ext v
  simp only [mem_toothlessHand₂, mem_handClass₂, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨hvH, _⟩ hvT
  exact hvT (h_cover hvH)

end Helpers

/-! ### Symmetric single-class-per-tooth comb inequalities -/

section SymmetricSingleClass

/-- Coordinate-free symmetric single-class-per-tooth comb inequality: if every tooth of a comb `C`
is disjoint from at least one bipartition class of the handle, then every DFJ TSP LP feasible
vector `x` on `G` satisfies Chvátal's comb inequality for `C`. -/
theorem combInequality_of_forall_tooth_disjoint_class {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (C : Comb V)
    (h_one_class : ∀ i : Fin C.numTeeth,
      Disjoint (handClass₁ C B) (C.tooth i) ∨ Disjoint (handClass₂ C B) (C.tooth i))
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x := by
  let s : ℕ := ∑ i ∈ teethDisjoint₁ C B, ((handClass₂ C B ∩ C.tooth i).card - 1)
  let r : ℕ := ∑ i ∈ teethDisjoint₁ C B.symm, ((handClass₂ C B.symm ∩ C.tooth i).card - 1)
  rcases real_side_or_symm (w := (toothlessHand₁ C B).card) (y := (toothlessHand₂ C B).card)
      (s := s) (r := r) (card_teethMeeting₁_add_card_teethDisjoint₁ C B).symm C.odd_numTeeth
      with h1 | h2
  · refine combInequality_of_intersection_pattern_unordered B C ?_ hx
    have hs : (s : ℝ) =
        ∑ i ∈ teethDisjoint₁ C B, (((handClass₂ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ) := by
      dsimp only [s]
      push_cast
      rfl
    rwa [← hs]
  · refine combInequality_of_intersection_pattern_unordered B.symm C ?_ hx
    have hr : (r : ℝ) =
        ∑ i ∈ teethDisjoint₁ C B.symm,
          (((handClass₂ C B.symm ∩ C.tooth i).card - 1 : ℕ) : ℝ) := by
      dsimp only [r]
      push_cast
      rfl
    rw [← hr, toothlessHand₁_symm, toothlessHand₂_symm,
      teethMeeting₁_symm_of_single_class C B h_one_class,
      teethDisjoint₁_symm_of_single_class C B h_one_class]
    exact h2

/-- Indexed symmetric single-class-per-tooth comb inequality: if the first `p > 0` teeth meet
`handClass₁` and are disjoint from `handClass₂`, and the remaining `q > 0` teeth are disjoint from
`handClass₁` and meet `handClass₂`, then every DFJ TSP LP feasible vector `x` satisfies Chvátal's
comb inequality for `C`. -/
theorem combInequality_of_single_class_per_tooth {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (C : Comb V) (p q : ℕ) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (ht : C.numTeeth = p + q)
    (h_pattern :
      (∀ i : Fin C.numTeeth, i.val < p →
        (handClass₁ C B ∩ C.tooth i).Nonempty ∧ Disjoint (handClass₂ C B) (C.tooth i)) ∧
      (∀ i : Fin C.numTeeth, p ≤ i.val →
        Disjoint (handClass₁ C B) (C.tooth i) ∧ (handClass₂ C B ∩ C.tooth i).Nonempty))
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x := by
  rcases real_side_or_symm (w := (toothlessHand₁ C B).card) (y := (toothlessHand₂ C B).card)
      (s := 0) (r := 0) ht C.odd_numTeeth with h1 | h2
  · refine combInequality_of_intersection_pattern B C p q hp_pos hq_pos ht
      (fun i hi ↦ (h_pattern.1 i hi).1) (fun i hi ↦ (h_pattern.2 i hi).1) ?_ hx
    have hsum_nonneg : (0 : ℝ) ≤ ∑ i : Fin C.numTeeth,
        if p ≤ i.val then (((handClass₂ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ) else 0 := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    rw [Nat.cast_zero, add_zero] at h1
    linarith
  · have ht_pos : 0 < C.numTeeth := by omega
    let σ : Fin C.numTeeth ≃ Fin C.numTeeth := shiftEquiv C.numTeeth p q ht ht_pos
    let C' : Comb V := reindexComb C σ
    have ht' : C'.numTeeth = q + p := by
      rw [reindexComb_numTeeth, ht, add_comm]
    have h_meet' : ∀ j : Fin C'.numTeeth, j.val < q →
        (handClass₁ C' B.symm ∩ C'.tooth j).Nonempty := by
      intro j hj
      rw [handClass₁_reindexComb, handClass₁_symm, reindexComb_tooth]
      exact (h_pattern.2 (σ j) (le_shiftEquiv_of_lt ht ht_pos hj)).2
    have h_disj' : ∀ j : Fin C'.numTeeth, q ≤ j.val →
        Disjoint (handClass₁ C' B.symm) (C'.tooth j) := by
      intro j hj
      rw [handClass₁_reindexComb, handClass₁_symm, reindexComb_tooth]
      exact (h_pattern.1 (σ j) (shiftEquiv_lt_of_le ht ht_pos hj)).2
    have h_side' : ((toothlessHand₁ C' B.symm).card : ℝ) ≤
        ((toothlessHand₂ C' B.symm).card : ℝ) + ((p : ℝ) - ((q : ℝ) + 1)) / 2 +
        ∑ j : Fin C'.numTeeth,
          if q ≤ j.val then (((handClass₂ C' B.symm ∩ C'.tooth j).card - 1 : ℕ) : ℝ) else 0 := by
      have hw1 : (toothlessHand₁ C' B.symm).card = (toothlessHand₂ C B).card := by
        rw [toothlessHand₁_reindexComb, toothlessHand₁_symm]
      have hw2 : (toothlessHand₂ C' B.symm).card = (toothlessHand₁ C B).card := by
        rw [toothlessHand₂_reindexComb, toothlessHand₂_symm]
      have hsum_nonneg : (0 : ℝ) ≤ ∑ j : Fin C'.numTeeth,
          if q ≤ j.val then
            (((handClass₂ C' B.symm ∩ C'.tooth j).card - 1 : ℕ) : ℝ)
          else 0 := by
        refine Finset.sum_nonneg fun j _ ↦ ?_
        split_ifs
        · exact Nat.cast_nonneg _
        · exact le_rfl
      rw [hw1, hw2]
      rw [Nat.cast_zero, add_zero] at h2
      linarith
    have hcomb' := combInequality_of_intersection_pattern B.symm C' q p hq_pos hp_pos ht'
      h_meet' h_disj' h_side' hx
    exact (satisfiesComb_reindexComb G C σ x).mp hcomb'

/-- Specialization of `combInequality_of_single_class_per_tooth` to `completeBipartiteGraph V₁ V₂`
with its canonical bipartition `BipartitePartition.completeBipartite V₁ V₂`. -/
theorem combInequality_completeBipartite_of_single_class_per_tooth
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {hdec : DecidableRel (completeBipartiteGraph V₁ V₂).Adj}
    (C : Comb (V₁ ⊕ V₂)) (p q : ℕ) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (ht : C.numTeeth = p + q)
    (h_pattern :
      (∀ i : Fin C.numTeeth, i.val < p →
        (handClass₁ C (BipartitePartition.completeBipartite V₁ V₂) ∩ C.tooth i).Nonempty ∧
          Disjoint (handClass₂ C (BipartitePartition.completeBipartite V₁ V₂)) (C.tooth i)) ∧
      (∀ i : Fin C.numTeeth, p ≤ i.val →
        Disjoint (handClass₁ C (BipartitePartition.completeBipartite V₁ V₂)) (C.tooth i) ∧
          (handClass₂ C (BipartitePartition.completeBipartite V₁ V₂) ∩ C.tooth i).Nonempty))
    {x : Sym2 (V₁ ⊕ V₂) → ℝ}
    (hx : @IsTspLpFeasible (V₁ ⊕ V₂) (completeBipartiteGraph V₁ V₂) _ hdec x) :
    @SatisfiesComb (V₁ ⊕ V₂) _ (completeBipartiteGraph V₁ V₂)
      (@SimpleGraph.fintypeEdgeSet _ (completeBipartiteGraph V₁ V₂) _ hdec) C x :=
  @combInequality_of_single_class_per_tooth (V₁ ⊕ V₂) _ _ (completeBipartiteGraph V₁ V₂) hdec
    (BipartitePartition.completeBipartite V₁ V₂) C p q hp_pos hq_pos ht h_pattern x hx

end SymmetricSingleClass

/-! ### Implication hierarchy among bipartite TSP comb results -/

section Hierarchy

/-- Explicit derivation of the covered bounded-class-count comb inequality (`w = y = 0`, `p < q`)
from the general intersection-pattern comb inequality. -/
theorem bounded_class_cover_of_intersection_pattern
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (C : Comb V) (p q : ℕ) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (ht : C.numTeeth = p + q) (hpq : p < q)
    (h_meet : ∀ i : Fin C.numTeeth, i.val < p → (handClass₁ C B ∩ C.tooth i).Nonempty)
    (h_disj : ∀ i : Fin C.numTeeth, p ≤ i.val → Disjoint (handClass₁ C B) (C.tooth i))
    (h_cover : C.hand ⊆ toothUnion C) {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x := by
  refine combInequality_of_intersection_pattern B C p q hp_pos hq_pos ht h_meet h_disj ?_ hx
  have hw₁ := toothlessHand₁_eq_empty_of_cover C B h_cover
  have hw₂ := toothlessHand₂_eq_empty_of_cover C B h_cover
  have hpq_real : ((p : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast hpq
  have hsum_nonneg : (0 : ℝ) ≤ ∑ i : Fin C.numTeeth,
      if p ≤ i.val then (((handClass₂ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ) else 0 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  rw [hw₁, hw₂, Finset.card_empty, Nat.cast_zero]
  linarith

private lemma single_inter_cover_of_bounded_class_cover_le
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (C : Comb V) (h_cover : C.hand ⊆ toothUnion C)
    (hcard_le : (teethMeeting₁ C B).card ≤ (teethDisjoint₁ C B).card)
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x := by
  let p : ℕ := (teethMeeting₁ C B).card
  let q : ℕ := (teethDisjoint₁ C B).card
  have ht : C.numTeeth = p + q := (card_teethMeeting₁_add_card_teethDisjoint₁ C B).symm
  obtain ⟨m, hm_odd⟩ := C.odd_numTeeth
  have hpq : p < q := by omega
  have hq_pos : 0 < q := by omega
  rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
  · refine satisfiesComb_of_bipartite_margin C B hx ?_
    have hw₁ := toothlessHand₁_eq_empty_of_cover C B h_cover
    have hw₂ := toothlessHand₂_eq_empty_of_cover C B h_cover
    have hp_eq : (teethMeeting₁ C B).card = 0 := hp0
    have hq_eq : (teethDisjoint₁ C B).card = C.numTeeth := by
      change q = C.numTeeth
      omega
    have hsum_nonneg : (0 : ℝ) ≤
        ∑ i ∈ teethDisjoint₁ C B, (((handClass₂ C B ∩ C.tooth i).card - 1 : ℕ) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hthree : (3 : ℝ) ≤ (C.numTeeth : ℝ) := by exact_mod_cast C.three_le_numTeeth
    rw [hw₁, hw₂, Finset.card_empty, Nat.cast_zero, hp_eq, hq_eq, Nat.cast_zero]
    push_cast
    linarith
  · let σ : Fin C.numTeeth ≃ Fin C.numTeeth :=
      partitionEquiv (teethMeeting₁ C B) (teethDisjoint₁ C B)
        (teethMeeting₁_disjoint_teethDisjoint₁ C B)
        (teethMeeting₁_union_teethDisjoint₁ C B) rfl rfl ht
    let C' : Comb V := reindexComb C σ
    have ht' : C'.numTeeth = p + q := by rw [reindexComb_numTeeth, ht]
    have h_meet' : ∀ i : Fin C'.numTeeth, i.val < p →
        (handClass₁ C' B ∩ C'.tooth i).Nonempty := by
      intro i hi
      rw [handClass₁_reindexComb, reindexComb_tooth, ← mem_teethMeeting₁]
      exact partitionEquiv_mem_left (teethMeeting₁ C B) (teethDisjoint₁ C B)
        (teethMeeting₁_disjoint_teethDisjoint₁ C B)
        (teethMeeting₁_union_teethDisjoint₁ C B) rfl rfl ht hi
    have h_disj' : ∀ i : Fin C'.numTeeth, p ≤ i.val →
        Disjoint (handClass₁ C' B) (C'.tooth i) := by
      intro i hi
      rw [handClass₁_reindexComb, reindexComb_tooth, ← mem_teethDisjoint₁]
      exact partitionEquiv_mem_right (teethMeeting₁ C B) (teethDisjoint₁ C B)
        (teethMeeting₁_disjoint_teethDisjoint₁ C B)
        (teethMeeting₁_union_teethDisjoint₁ C B) rfl rfl ht hi
    have h_cover' : C'.hand ⊆ toothUnion C' := by
      rw [reindexComb_hand, toothUnion_reindexComb]
      exact h_cover
    have hcomb' := combInequality_of_bounded_class_cover B C' p q hp_pos hq_pos ht' hpq
      h_meet' h_disj' h_cover' hx
    exact (satisfiesComb_reindexComb G C σ x).mp hcomb'

/-- Explicit derivation of the covered single-intersection comb inequality from the covered
bounded-class-count comb inequality. -/
theorem single_inter_cover_of_bounded_class_cover
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (C : Comb V) (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1)
    (h_cover : C.hand ⊆ toothUnion C) {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x := by
  rcases le_total (teethMeeting₁ C B).card (teethDisjoint₁ C B).card with hle | hge
  · exact single_inter_cover_of_bounded_class_cover_le B C h_cover hle hx
  · have hsingle_class := disjoint_handClass_of_single_inter C B h_single
    have hle' : (teethMeeting₁ C B.symm).card ≤ (teethDisjoint₁ C B.symm).card := by
      rwa [teethMeeting₁_symm_of_single_class C B hsingle_class,
        teethDisjoint₁_symm_of_single_class C B hsingle_class]
    exact single_inter_cover_of_bounded_class_cover_le B.symm C h_cover hle' hx

/-- Explicit derivation of the general single-intersection comb inequality from the symmetric
single-class-per-tooth comb inequality. -/
theorem single_inter_of_forall_tooth_disjoint_class
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : BipartitePartition G)
    (C : Comb V) (h_single : ∀ i : Fin C.numTeeth, (C.hand ∩ C.tooth i).card = 1)
    {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    SatisfiesComb G C x :=
  combInequality_of_forall_tooth_disjoint_class B C
    (disjoint_handClass_of_single_inter C B h_single) hx

end Hierarchy

end Papers.arxiv_1703_10821
