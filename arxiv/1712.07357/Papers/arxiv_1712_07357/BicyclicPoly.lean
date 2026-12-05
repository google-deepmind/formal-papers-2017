module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Makowsky, R. X. Zhang, "On P-unique
   hypergraphs", arXiv:1712.07357, https://arxiv.org/abs/1712.07357. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1712_07357.BicyclicGluing

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Chromatic Polynomial, Cycle-Excess Recovery, and Supermodularity for $B_{p, p}^{2, 2}$

This module computes the exact closed-form chromatic polynomial of the $r$-uniform bicyclic
hypergraph $B_{p, p}^{2, 2}$ (`bicyclicUniform`, `bicyclicFin`, `gluedBicyclicUniform`) and
establishes the cycle-excess (`cycleExcess`) classification, quotient-polynomial recovery, and
supermodularity infrastructure used in `Papers.arxiv_1712_07357.Bicyclic` for the positive
direction of Proposition 2(ii) of J. A. Makowsky and R. X. Zhang, *On $P$-unique hypergraphs*
(`arXiv:1712.07357v1`, Section 1.2), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1712_07357.mul_X_chromaticPoly_bicyclicUniform`,
  `chromaticPoly_bicyclicUniform`, `chromaticPoly_bicyclicFin`,
  `chromaticPoly_gluedBicyclicUniform`, `coeff_one_chromaticPoly_bicyclicUniform`: closed-form
  chromatic polynomial of $B_{p, p}^{2, 2}$ in $\mathbb{Z}[X]$ for all $r, p \ge 3$ and its linear
  coefficient `-1`.
- `Papers.arxiv_1712_07357.excessCount`, `excessQuotPoly`, `mul_X_sub_one_excessQuotPoly`,
  `excessCount_eq_of_excessQuotPoly_eq`, `excessCount_bicyclic_lt_two`, `excessCount_bicyclic_lt_p`,
  `excessCount_bicyclic_eq_p`, `excessCount_bicyclic_eq_pred`, `cycleExcess_supermodular`:
  cycle-excess count recovery from the chromatic polynomial and supermodularity of `cycleExcess`.

## Source correspondence

- `Zhang-paper.tex` (`arXiv:1712.07357v1`):
  - Section 1.2, Proposition 2(ii) (lines 212–215): chromatic polynomial and excess-count
    infrastructure for $B_{p, p}^{2, 2}$.
-/

public section

open scoped Finset Hypergraph Polynomial
open Polynomial

namespace Papers.arxiv_1712_07357


universe u

/-! ### 1. `cycleExcess` Classification and Chromatic Polynomial of $B_{p, p}^{2, 2}$ -/

section ChromaticPolyBicyclic

private def centSet (r p : ℕ) : Set (BicyclicVert r p) :=
  (bicyclicCenterEdge r p : Set (BicyclicVert r p))

private def brSet (r p : ℕ) (hp : 3 ≤ p) (b : Bool) (j : Fin (p - 1)) : Set (BicyclicVert r p) :=
  (bicyclicBranchEdge r p hp b j : Set (BicyclicVert r p))

private def centChain (r p : ℕ) : Set (Set (BicyclicVert r p)) :=
  {centSet r p}

private def brChain (r p : ℕ) (hp : 3 ≤ p) (b : Bool) : Set (Set (BicyclicVert r p)) :=
  Set.range (brSet r p hp b)

private lemma brSet_injective (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    Function.Injective (fun q : Bool × Fin (p - 1) ↦ brSet r p hp q.1 q.2) :=
  fun _ _ h ↦ bicyclicBranchEdge_injective r p hr hp (Finset.coe_injective h)

private lemma centSet_ne_brSet (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool)
    (j : Fin (p - 1)) : centSet r p ≠ brSet r p hp b j := fun h ↦
  bicyclicCenterEdge_ne_bicyclicBranchEdge r p hr hp b j (Finset.coe_injective h)

private lemma centSet_notMem_brChain (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool) :
    centSet r p ∉ brChain r p hp b := by
  rintro ⟨j, hj⟩; exact centSet_ne_brSet r p hr hp b j hj.symm

private lemma disjoint_centChain_brChain (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool) :
    Disjoint (centChain r p) (brChain r p hp b) :=
  Set.disjoint_singleton_left.mpr (centSet_notMem_brChain r p hr hp b)

private lemma disjoint_brChain_false_true (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    Disjoint (brChain r p hp false) (brChain r p hp true) := by
  rw [Set.disjoint_left]; rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩
  exact Bool.false_ne_true
    (congrArg Prod.fst (brSet_injective r p hr hp (a₁ := (false, j₁)) (a₂ := (true, j₂)) hj.symm))

private lemma ncard_brChain (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool) :
    (brChain r p hp b).ncard = p - 1 := by
  have hinj : Function.Injective (brSet r p hp b) := fun j₁ j₂ h ↦
    (Prod.mk.inj (brSet_injective r p hr hp (a₁ := (b, j₁)) (a₂ := (b, j₂)) h)).2
  rw [brChain, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma edgeSet_bicyclicUniform_eq (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    E((bicyclicUniform r p hr hp).toHypergraph) =
      centChain r p ∪ brChain r p hp false ∪ brChain r p hp true := by
  ext e
  simp only [TauCeti.UniformHypergraph.toHypergraph_edgeSet, edges_bicyclicUniform,
    mem_bicyclicEdges_iff, Set.mem_ofPred_eq, centChain, brChain, centSet, brSet,
    Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨f, rfl | ⟨b, j, rfl⟩, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · cases b; exacts [Or.inl (Or.inr ⟨j, rfl⟩), Or.inr ⟨j, rfl⟩]
  · rintro ((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact ⟨bicyclicCenterEdge r p, Or.inl rfl, rfl⟩
    · exact ⟨bicyclicBranchEdge r p hp false j, Or.inr ⟨false, j, rfl⟩, rfl⟩
    · exact ⟨bicyclicBranchEdge r p hp true j, Or.inr ⟨true, j, rfl⟩, rfl⟩

private lemma centSet_mem_edgeSet (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    centSet r p ∈ E((bicyclicUniform r p hr hp).toHypergraph) := by
  rw [edgeSet_bicyclicUniform_eq]; exact Or.inl (Or.inl rfl)

private lemma brSet_mem_edgeSet (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool)
    (j : Fin (p - 1)) : brSet r p hp b j ∈ E((bicyclicUniform r p hr hp).toHypergraph) := by
  rw [edgeSet_bicyclicUniform_eq]
  cases b; exacts [Or.inl (Or.inr ⟨j, rfl⟩), Or.inr ⟨j, rfl⟩]

private lemma brChain_subset_edgeSet (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool) :
    brChain r p hp b ⊆ E((bicyclicUniform r p hr hp).toHypergraph) := by
  rintro _ ⟨j, rfl⟩; exact brSet_mem_edgeSet r p hr hp b j

private lemma edgeSet_sdiff_centChain (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    E((bicyclicUniform r p hr hp).toHypergraph) \ centChain r p =
      brChain r p hp false ∪ brChain r p hp true := by
  rw [edgeSet_bicyclicUniform_eq, Set.union_assoc]
  exact Set.union_sdiff_cancel_left
    (Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_union_right.mpr
      ⟨disjoint_centChain_brChain r p hr hp false,
        disjoint_centChain_brChain r p hr hp true⟩)).subset

/-- Full edge set of `bicyclicUniform r p hr hp` has `cycleExcess` equal to `2`. -/
lemma cycleExcess_bicyclicUniform_full (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    cycleExcess (bicyclicUniform r p hr hp).toHypergraph r
      E((bicyclicUniform r p hr hp).toHypergraph) = 2 := by
  set B := (bicyclicUniform r p hr hp).toHypergraph
  have hcomp := componentCount_add_mul_eq_order_add_cycleExcess
    (Set.toFinite V(B)) (bicyclicUniform r p hr hp).isUniform_toHypergraph Set.Subset.rfl
  rw [B.spanningSub_edgeSet_self,
    (Hypergraph.isConnected_iff_componentCount_eq_one B).mp (isConnected_bicyclicUniform r p hr hp),
    ← Hypergraph.size_def, size_bicyclicUniform r p hr hp, order_bicyclicUniform r p hr hp] at hcomp
  have hpos : 1 ≤ (2 * p - 1) * (r - 1) := Nat.mul_pos (by omega) (by omega)
  omega

private lemma eq_brSet_of_branchPriv_mem {r p : ℕ} {hr : 3 ≤ r} {hp : 3 ≤ p} {b : Bool}
    {j : Fin (p - 1)} {k : Fin (r - 2)} {f : Set (BicyclicVert r p)}
    (hf : f ∈ E((bicyclicUniform r p hr hp).toHypergraph))
    (hmem : BicyclicVert.branchPriv b j k ∈ f) : f = brSet r p hp b j := by
  rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet, edges_bicyclicUniform] at hf
  rcases hf with ⟨e, he, rfl⟩
  rcases mem_bicyclicEdges_iff.mp he with rfl | ⟨b', j', rfl⟩
  · rcases mem_bicyclicCenterEdge_iff.mp (Finset.mem_coe.mp hmem) with h | h | ⟨_, h⟩ <;> cases h
  · rcases mem_bicyclicBranchEdge_iff.mp (Finset.mem_coe.mp hmem) with h | h | ⟨_, h⟩
    · exact (bicyclicBranchEnd_ne_branchPriv h.symm).elim
    · exact (bicyclicBranchEnd_ne_branchPriv h.symm).elim
    · obtain ⟨rfl, rfl, -⟩ := BicyclicVert.branchPriv.inj h; rfl

private lemma eq_brSet_of_branchEnd_inner_mem {r p : ℕ} {hr : 3 ≤ r} {hp : 3 ≤ p} {b : Bool}
    {t : Fin p} (ht0 : 0 < t.1) (ht1 : t.1 < p - 1) {f : Set (BicyclicVert r p)}
    (hf : f ∈ E((bicyclicUniform r p hr hp).toHypergraph))
    (hmem : bicyclicBranchEnd r p hp b t ∈ f) :
    f = brSet r p hp b ⟨t.1 - 1, by omega⟩ ∨ f = brSet r p hp b ⟨t.1, ht1⟩ := by
  rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet, edges_bicyclicUniform] at hf
  rcases hf with ⟨e, he, rfl⟩
  rcases mem_bicyclicEdges_iff.mp he with rfl | ⟨b', j', rfl⟩
  · rw [bicyclicBranchEnd_inner r p hp b ht0 ht1] at hmem
    rcases mem_bicyclicCenterEdge_iff.mp (Finset.mem_coe.mp hmem) with h | h | ⟨_, h⟩ <;> cases h
  · rcases mem_bicyclicBranchEdge_iff.mp (Finset.mem_coe.mp hmem) with h1 | h2 | ⟨_, hk⟩
    · rcases bicyclicBranchEnd_eq_iff.mp h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, h⟩
      · omega
      · omega
      · exact Or.inr (congrArg (brSet r p hp b) (Fin.ext (congrArg Fin.val h).symm))
    · rcases bicyclicBranchEnd_eq_iff.mp h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, h⟩
      · omega
      · omega
      · have hv := congrArg Fin.val h; dsimp at hv
        exact Or.inl (congrArg (brSet r p hp b) (Fin.ext (by dsimp; omega)))
    · exact (bicyclicBranchEnd_ne_branchPriv hk).elim

private lemma cycleExcess_sdiff_brChain {r p : ℕ} (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool)
    {S : Set (Set (BicyclicVert r p))} (hS : S ⊆ E((bicyclicUniform r p hr hp).toHypergraph))
    (hnot : ¬ brChain r p hp b ⊆ S) :
    cycleExcess (bicyclicUniform r p hr hp).toHypergraph r (S \ brChain r p hp b) =
      cycleExcess (bicyclicUniform r p hr hp).toHypergraph r S := by
  classical
  set B := (bicyclicUniform r p hr hp).toHypergraph
  have hV : V(B).Finite := Set.toFinite _
  have hu : B.IsUniform r := (bicyclicUniform r p hr hp).isUniform_toHypergraph
  have hEfin : E(B).Finite := B.finite_edgeSet_of_finite_vertexSet hV
  suffices hkey : ∀ k : ℕ, ∀ T ⊆ E(B), ¬ brChain r p hp b ⊆ T →
      (T ∩ brChain r p hp b).ncard = k →
      cycleExcess B r (T \ brChain r p hp b) = cycleExcess B r T from
    hkey _ S hS hnot rfl
  intro k; induction k with
  | zero =>
    intro T hTE _ hk0
    have hemp : T ∩ brChain r p hp b = ∅ :=
      (Set.ncard_eq_zero ((hEfin.subset hTE).subset Set.inter_subset_left)).mp hk0
    rw [(Set.disjoint_iff_inter_eq_empty.mpr hemp).sdiff_eq_left]
  | succ k ih =>
    intro T hTE hTnot hk
    have hInter_fin : (T ∩ brChain r p hp b).Finite :=
      (hEfin.subset hTE).subset Set.inter_subset_left
    obtain ⟨j₀, hj₀_not⟩ : ∃ j₀ : Fin (p - 1), brSet r p hp b j₀ ∉ T := by
      by_contra hall; push Not at hall; exact hTnot fun e ⟨j, hj⟩ ↦ hj ▸ hall j
    obtain ⟨_, hj₁T, ⟨j₁, rfl⟩⟩ := (Set.ncard_pos hInter_fin).mp (by omega : 0 < _)
    let J : Finset (Fin (p - 1)) := Finset.univ.filter fun j ↦ brSet r p hp b j ∈ T
    let Jlt : Finset (Fin (p - 1)) := J.filter (· < j₀)
    obtain ⟨j, hjT, hle1⟩ :
        ∃ j : Fin (p - 1), brSet r p hp b j ∈ T ∧
          (brSet r p hp b j ∩ ⋃₀ (T \ {brSet r p hp b j})).ncard ≤ 1 := by
      by_cases hJlt : Jlt.Nonempty
      · let j := Jlt.max' hJlt
        obtain ⟨hjJ, hj_lt⟩ := Finset.mem_filter.mp (Finset.max'_mem Jlt hJlt)
        have hjT : brSet r p hp b j ∈ T := (Finset.mem_filter.mp hjJ).2
        have hj_succ_not : brSet r p hp b ⟨j.1 + 1, by omega⟩ ∉ T := fun hmem ↦ by
          by_cases heq : (⟨j.1 + 1, by omega⟩ : Fin (p - 1)) = j₀
          · exact hj₀_not (heq ▸ hmem)
          · have hlt0 : j.1 < j₀.1 := hj_lt
            have hne0 : j.1 + 1 ≠ j₀.1 := fun h ↦ heq (Fin.ext h)
            have hle : (⟨j.1 + 1, by omega⟩ : Fin (p - 1)).1 ≤ j.1 := Finset.le_max' Jlt _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩,
                Fin.lt_def.mpr (by dsimp; omega)⟩)
            dsimp at hle; omega
        have hsub : brSet r p hp b j ∩ ⋃₀ (T \ {brSet r p hp b j}) ⊆
            {bicyclicBranchEnd r p hp b ⟨j.1, by omega⟩} := by
          rintro v ⟨hve, f, ⟨hfT, hfe⟩, hvf⟩
          rcases mem_bicyclicBranchEdge_iff.mp (Finset.mem_coe.mp hve) with h1 | h2 | ⟨_, rfl⟩
          · exact Set.mem_singleton_iff.mpr h1
          · rw [h2] at hvf
            rcases eq_brSet_of_branchEnd_inner_mem (t := ⟨j.1 + 1, by omega⟩)
              (by dsimp; omega) (by dsimp; have := Fin.lt_def.mp hj_lt; omega) (hTE hfT) hvf
              with hf1 | hf2
            · exact (hfe (hf1.trans (congrArg (brSet r p hp b) (Fin.ext rfl)))).elim
            · exact (hj_succ_not (hf2 ▸ hfT)).elim
          · exact (hfe (eq_brSet_of_branchPriv_mem (hTE hfT) hvf)).elim
        exact ⟨j, hjT,
          (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)⟩
      · have hJgt : (J.filter (j₀ < ·)).Nonempty := by
          refine ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁T⟩, ?_⟩⟩
          rcases lt_trichotomy j₁ j₀ with hlt | rfl | hgt
          · exact (hJlt ⟨j₁, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁T⟩, hlt⟩⟩).elim
          · exact (hj₀_not hj₁T).elim
          · exact hgt
        let j := (J.filter (j₀ < ·)).min' hJgt
        obtain ⟨hjJ, hj_gt⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hJgt)
        have hjT : brSet r p hp b j ∈ T := (Finset.mem_filter.mp hjJ).2
        have hj_pos : 0 < j.1 := by have := Fin.lt_def.mp hj_gt; omega
        have hj_pred_not : brSet r p hp b ⟨j.1 - 1, by omega⟩ ∉ T := fun hmem ↦ by
          by_cases heq : (⟨j.1 - 1, by omega⟩ : Fin (p - 1)) = j₀
          · exact hj₀_not (heq ▸ hmem)
          · have hgt0 : j₀.1 < j.1 := hj_gt
            have hne0 : j.1 - 1 ≠ j₀.1 := fun h ↦ heq (Fin.ext h)
            have hle : j ≤ ⟨j.1 - 1, by omega⟩ :=
              Finset.min'_le (J.filter (j₀ < ·)) ⟨j.1 - 1, by omega⟩
                (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩,
                  Fin.lt_def.mpr (by dsimp; omega)⟩)
            have hle' := Fin.le_def.mp hle; dsimp at hle'; omega
        have hsub : brSet r p hp b j ∩ ⋃₀ (T \ {brSet r p hp b j}) ⊆
            {bicyclicBranchEnd r p hp b ⟨j.1 + 1, by omega⟩} := by
          rintro v ⟨hve, f, ⟨hfT, hfe⟩, hvf⟩
          rcases mem_bicyclicBranchEdge_iff.mp (Finset.mem_coe.mp hve) with h1 | h2 | ⟨_, rfl⟩
          · rw [h1] at hvf
            rcases eq_brSet_of_branchEnd_inner_mem (t := ⟨j.1, by omega⟩)
              (by dsimp; exact hj_pos) (by dsimp; exact j.2) (hTE hfT) hvf with hf1 | hf2
            · exact (hj_pred_not (hf1 ▸ hfT)).elim
            · exact (hfe (hf2.trans (congrArg (brSet r p hp b) (Fin.ext rfl)))).elim
          · exact Set.mem_singleton_iff.mpr h2
          · exact (hfe (eq_brSet_of_branchPriv_mem (hTE hfT) hvf)).elim
        exact ⟨j, hjT,
          (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)⟩
    have hex_step := cycleExcess_sdiff_singleton_eq_of_ncard_inter_sUnion_le_one hV hu hTE hjT hle1
    have hj_br : brSet r p hp b j ∈ brChain r p hp b := ⟨j, rfl⟩
    have hsdiff_eq : (T \ {brSet r p hp b j}) \ brChain r p hp b = T \ brChain r p hp b := by
      ext e; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨heT, _⟩, heB⟩ ↦ ⟨heT, heB⟩,
        fun ⟨heT, heB⟩ ↦ ⟨⟨heT, fun h ↦ heB (h ▸ hj_br)⟩, heB⟩⟩
    have hinter_eq : (T \ {brSet r p hp b j}) ∩ brChain r p hp b =
        (T ∩ brChain r p hp b) \ {brSet r p hp b j} := by
      ext e; simp [and_right_comm, and_assoc]
    have hcard' : ((T \ {brSet r p hp b j}) ∩ brChain r p hp b).ncard = k := by
      rw [hinter_eq, Set.ncard_sdiff_singleton_of_mem (Set.mem_inter hjT hj_br), hk]; omega
    rw [← hex_step, ← hsdiff_eq]
    exact ih (T \ {brSet r p hp b j}) (Set.sdiff_subset.trans hTE)
      (fun hsub ↦ hTnot (hsub.trans Set.sdiff_subset)) hcard'

private lemma cycleExcess_brChain (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool) :
    cycleExcess (bicyclicUniform r p hr hp).toHypergraph r (brChain r p hp b) = 0 := by
  set B := (bicyclicUniform r p hr hp).toHypergraph
  let e₀ := brSet r p hp b ⟨0, by omega⟩
  have he₀ : e₀ ∈ brChain r p hp b := ⟨⟨0, by omega⟩, rfl⟩
  have hsub : e₀ ∩ ⋃₀ (brChain r p hp b \ {e₀}) ⊆
      {bicyclicBranchEnd r p hp b ⟨1, by omega⟩} := by
    rintro v ⟨hve, f, ⟨⟨l, rfl⟩, hne⟩, hvf⟩
    have hl0 : l.1 ≠ 0 := fun h ↦ hne (congrArg (brSet r p hp b) (Fin.ext h))
    rcases mem_bicyclicBranchEdge_iff.mp (Finset.mem_coe.mp hve) with h1 | h2 | ⟨k, rfl⟩
    · rw [bicyclicBranchEnd_zero] at h1; subst h1
      rcases mem_bicyclicBranchEdge_iff.mp (Finset.mem_coe.mp hvf) with g1 | g2 | ⟨_, gk⟩
      · rw [← bicyclicBranchEnd_zero r p hp b] at g1
        exact (hl0 (congrArg Fin.val (bicyclicBranchEnd_injective r p hp b g1.symm))).elim
      · rw [← bicyclicBranchEnd_zero r p hp b] at g2
        have hv := congrArg Fin.val (bicyclicBranchEnd_injective r p hp b g2.symm)
        dsimp at hv; omega
      · cases gk
    · exact Set.mem_singleton_iff.mpr h2
    · exact (hne (eq_brSet_of_branchPriv_mem (brSet_mem_edgeSet r p hr hp b l) hvf)).elim
  have hle1 : (e₀ ∩ ⋃₀ (brChain r p hp b \ {e₀})).ncard ≤ 1 :=
    (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
  rw [← cycleExcess_sdiff_singleton_eq_of_ncard_inter_sUnion_le_one (Set.toFinite V(B))
    (bicyclicUniform r p hr hp).isUniform_toHypergraph
    (brChain_subset_edgeSet r p hr hp b) he₀ hle1]
  have hnot : ¬ brChain r p hp b ⊆ brChain r p hp b \ {e₀} := fun h ↦
    (h he₀).2 (Set.mem_singleton e₀)
  have htrim := cycleExcess_sdiff_brChain hr hp b
    (Set.sdiff_subset.trans (brChain_subset_edgeSet r p hr hp b)) hnot
  have hemp : (brChain r p hp b \ {e₀}) \ brChain r p hp b = ∅ := by ext e; simp
  rw [hemp, cycleExcess_empty] at htrim
  exact htrim.symm

private lemma componentOf_eq_singleton_of_forall_notMem {W : Type u} {H : Hypergraph W}
    {S : Set (Set W)} {u : W} (huV : u ∈ V(H)) (hnot : ∀ e ∈ S ∩ E(H), u ∉ e) :
    (H.spanningSub S).componentOf u = {u} := by
  ext x; simp only [Hypergraph.mem_componentOf_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, _, hrel⟩ ↦ ?_, ?_⟩
  · have hstep : ∀ a b, Relation.ReflTransGen (H.spanningSub S).Adj a b →
        (∀ e ∈ S ∩ E(H), a ∉ e) → a = b := by
      intro a b hr; induction hr with
      | refl => exact fun _ ↦ rfl
      | tail _ hadj ih =>
        intro ha; have hab := ih ha; subst hab
        obtain ⟨f, hf, haf, -⟩ := hadj
        exact (ha f (Hypergraph.mem_spanningSub_edgeSet_iff.mp hf) haf).elim
    exact (hstep u x hrel hnot).symm
  · rintro rfl; exact Hypergraph.VertReachable.refl (by simpa using huV)

private lemma ncard_components_inter_centSet {r p : ℕ} (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool)
    {S : Set (Set (BicyclicVert r p))}
    (hS_br : S ⊆ brChain r p hp false ∪ brChain r p hp true)
    (hb_sub : brChain r p hp b ⊆ S) :
    {K ∈ ((bicyclicUniform r p hr hp).toHypergraph.spanningSub S).components |
      (K ∩ centSet r p).Nonempty}.ncard = r - 1 := by
  set B := (bicyclicUniform r p hr hp).toHypergraph
  have hcentE : centSet r p ∈ E(B) := centSet_mem_edgeSet r p hr hp
  have himg_eq : {K ∈ (B.spanningSub S).components | (K ∩ centSet r p).Nonempty} =
      (B.spanningSub S).componentOf '' centSet r p := by
    ext K; simp only [Set.mem_sep_iff, Set.mem_image]
    refine ⟨fun ⟨hK, x, hxK, hxe⟩ ↦
      ⟨x, hxe, (B.spanningSub S).componentOf_eq_of_mem_components hK hxK⟩, ?_⟩
    rintro ⟨x, hxe, rfl⟩
    have hxV : x ∈ V(B.spanningSub S) := B.mem_vertexSet_of_mem_edgeSet hcentE hxe
    exact ⟨(B.spanningSub S).componentOf_mem_components hxV,
      x, (B.spanningSub S).mem_componentOf_self hxV, hxe⟩
  have hreach_end : ∀ (t : ℕ) (ht : t < p),
      (B.spanningSub S).VertReachable (.pole false) (bicyclicBranchEnd r p hp b ⟨t, ht⟩) := by
    intro t; induction t with
    | zero =>
      intro ht; rw [bicyclicBranchEnd_zero]; exact Hypergraph.VertReachable.refl (by simp [B])
    | succ t ih =>
      intro ht
      have he_mem : brSet r p hp b ⟨t, by omega⟩ ∈ E(B.spanningSub S) :=
        Hypergraph.mem_spanningSub_edgeSet_iff.mpr
          ⟨hb_sub ⟨⟨t, by omega⟩, rfl⟩, brSet_mem_edgeSet r p hr hp b ⟨t, by omega⟩⟩
      exact (ih (by omega)).trans <| Hypergraph.VertReachable.of_mem_edgeSet he_mem
        (Finset.mem_coe.mpr (mem_bicyclicBranchEdge_iff.mpr (Or.inl rfl)))
        (Finset.mem_coe.mpr (mem_bicyclicBranchEdge_iff.mpr (Or.inr (Or.inl rfl))))
  have hpole_eq : (B.spanningSub S).componentOf (.pole true) =
      (B.spanningSub S).componentOf (.pole false) := by
    have h := hreach_end (p - 1) (by omega)
    rw [bicyclicBranchEnd_last] at h
    exact ((B.spanningSub S).componentOf_eq_componentOf_iff (by simp [B])).mpr h.symm
  have hpriv_iso : ∀ k : Fin (r - 2),
      (B.spanningSub S).componentOf (.centerPriv k) = {.centerPriv k} := fun k ↦ by
    refine componentOf_eq_singleton_of_forall_notMem (by simp [B]) fun e ⟨heS, _⟩ hmem ↦ ?_
    rcases hS_br heS with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases mem_bicyclicBranchEdge_iff.mp (Finset.mem_coe.mp hmem) with h1 | h2 | ⟨_, hk⟩ <;>
      first | (rw [bicyclicBranchEnd_def] at h1; split_ifs at h1) |
        (rw [bicyclicBranchEnd_def] at h2; split_ifs at h2) | cases hk
  set K₀ := (B.spanningSub S).componentOf (.pole false)
  set PSet : Set (Set (BicyclicVert r p)) :=
    Set.range fun k : Fin (r - 2) ↦ ({BicyclicVert.centerPriv k} : Set (BicyclicVert r p))
  have himg_decomp : (B.spanningSub S).componentOf '' centSet r p = insert K₀ PSet := by
    ext K; simp only [Set.mem_image, centSet, Finset.mem_coe, mem_bicyclicCenterEdge_iff,
      Set.mem_insert_iff, PSet, Set.mem_range]
    constructor
    · rintro ⟨v, rfl | rfl | ⟨k, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl hpole_eq
      · exact Or.inr ⟨k, (hpriv_iso k).symm⟩
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨.pole false, Or.inl rfl, rfl⟩
      · exact ⟨.centerPriv k, Or.inr (Or.inr ⟨k, rfl⟩), hpriv_iso k⟩
  have hK₀_notMem : K₀ ∉ PSet := by
    rintro ⟨k, hk⟩
    have hpole_mem : BicyclicVert.pole false ∈ K₀ :=
      (B.spanningSub S).mem_componentOf_self (by simp [B])
    rw [← hk, Set.mem_singleton_iff] at hpole_mem
    cases hpole_mem
  have hPSet_inj : Function.Injective
      (fun k : Fin (r - 2) ↦ ({BicyclicVert.centerPriv k} : Set (BicyclicVert r p))) :=
    fun _ _ h ↦ BicyclicVert.centerPriv.inj (Set.singleton_injective h)
  rw [himg_eq, himg_decomp, Set.ncard_insert_of_notMem hK₀_notMem (Set.finite_range _),
    Set.ncard_range_of_injective hPSet_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

private lemma cycleExcess_centChain_union_brChain (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool) :
    cycleExcess (bicyclicUniform r p hr hp).toHypergraph r
      (centChain r p ∪ brChain r p hp b) = 1 := by
  set B := (bicyclicUniform r p hr hp).toHypergraph
  have hstep := cycleExcess_union_singleton_add_ncard (Set.toFinite V(B))
    (bicyclicUniform r p hr hp).isUniform_toHypergraph (by omega)
    (brChain_subset_edgeSet r p hr hp b) (centSet_mem_edgeSet r p hr hp)
    (centSet_notMem_brChain r p hr hp b)
  have hsub : brChain r p hp b ⊆ brChain r p hp false ∪ brChain r p hp true := by
    cases b; exacts [Set.subset_union_left, Set.subset_union_right]
  rw [ncard_components_inter_centSet hr hp b hsub Set.Subset.rfl,
    cycleExcess_brChain r p hr hp b, Set.union_comm] at hstep
  change cycleExcess B r (centChain r p ∪ brChain r p hp b) + (r - 1) = 0 + r at hstep
  omega

private lemma cycleExcess_brChain_union_brChain (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    cycleExcess (bicyclicUniform r p hr hp).toHypergraph r
      (brChain r p hp false ∪ brChain r p hp true) = 1 := by
  set B := (bicyclicUniform r p hr hp).toHypergraph
  set S := brChain r p hp false ∪ brChain r p hp true
  have hSE : S ⊆ E(B) := Set.union_subset (brChain_subset_edgeSet r p hr hp false)
    (brChain_subset_edgeSet r p hr hp true)
  have hnot : centSet r p ∉ S := fun h ↦
    h.elim (centSet_notMem_brChain r p hr hp false) (centSet_notMem_brChain r p hr hp true)
  have hstep := cycleExcess_union_singleton_add_ncard (Set.toFinite V(B))
    (bicyclicUniform r p hr hp).isUniform_toHypergraph (by omega)
    hSE (centSet_mem_edgeSet r p hr hp) hnot
  have hunion : S ∪ {centSet r p} = E(B) := by
    rw [edgeSet_bicyclicUniform_eq, centChain]
    ext e; simp only [S, Set.mem_union, Set.mem_singleton_iff]; tauto
  rw [hunion, cycleExcess_bicyclicUniform_full r p hr hp,
    ncard_components_inter_centSet hr hp false Set.Subset.rfl Set.subset_union_left] at hstep
  omega

private lemma cycleExcess_bicyclic_classify {r p : ℕ} (hr : 3 ≤ r) (hp : 3 ≤ p)
    {S : Set (Set (BicyclicVert r p))} (hS : S ⊆ E((bicyclicUniform r p hr hp).toHypergraph)) :
    (cycleExcess (bicyclicUniform r p hr hp).toHypergraph r S = 2 ↔
        S = E((bicyclicUniform r p hr hp).toHypergraph)) ∧
      (cycleExcess (bicyclicUniform r p hr hp).toHypergraph r S = 1 ↔
        S = E((bicyclicUniform r p hr hp).toHypergraph) \ centChain r p ∨
          (centChain r p ⊆ S ∧ brChain r p hp false ⊆ S ∧ ¬ brChain r p hp true ⊆ S) ∨
          (centChain r p ⊆ S ∧ brChain r p hp true ⊆ S ∧ ¬ brChain r p hp false ⊆ S)) := by
  set B := (bicyclicUniform r p hr hp).toHypergraph
  have hV : V(B).Finite := Set.toFinite _
  have hu : B.IsUniform r := (bicyclicUniform r p hr hp).isUniform_toHypergraph
  have hEB := edgeSet_bicyclicUniform_eq r p hr hp
  have hdf := disjoint_centChain_brChain r p hr hp false
  have hdt := disjoint_centChain_brChain r p hr hp true
  have hdft := disjoint_brChain_false_true r p hr hp
  let P2 : Prop := S = E(B)
  let P1 : Prop := S = E(B) \ centChain r p ∨
    (centChain r p ⊆ S ∧ brChain r p hp false ⊆ S ∧ ¬ brChain r p hp true ⊆ S) ∨
    (centChain r p ⊆ S ∧ brChain r p hp true ⊆ S ∧ ¬ brChain r p hp false ⊆ S)
  have htri : (P2 ∧ cycleExcess B r S = 2) ∨ (P1 ∧ cycleExcess B r S = 1) ∨
      (¬ P2 ∧ ¬ P1 ∧ cycleExcess B r S = 0) := by
    have hnsdiff : ∀ h : centChain r p ⊆ S, S ≠ E(B) \ centChain r p := fun hc heq ↦
      (heq ▸ hc (Set.mem_singleton (centSet r p))).2 (Set.mem_singleton _)
    have hnotE_of_not : ∀ (b : Bool), ¬ brChain r p hp b ⊆ S → S ≠ E(B) := fun b hnot heq ↦
      hnot (heq ▸ brChain_subset_edgeSet r p hr hp b)
    have hP1_of_branch : ∀ b : Bool, centChain r p ⊆ S → brChain r p hp b ⊆ S →
        ¬ brChain r p hp (!b) ⊆ S → P1 ∧ cycleExcess B r S = 1 := fun b hc hb hnb ↦ by
      have htrim := cycleExcess_sdiff_brChain hr hp (!b) hS hnb
      have hdisj : Disjoint (centChain r p ∪ brChain r p hp b) (brChain r p hp (!b)) :=
        Set.disjoint_union_left.mpr ⟨disjoint_centChain_brChain r p hr hp (!b), by
          cases b; exacts [hdft, hdft.symm]⟩
      have hsdiff_eq : S \ brChain r p hp (!b) = centChain r p ∪ brChain r p hp b := by
        refine Set.Subset.antisymm (fun e ⟨heS, henb⟩ ↦ ?_)
          (Set.subset_sdiff.mpr ⟨Set.union_subset hc hb, hdisj⟩)
        rcases hEB ▸ hS heS with (hec | hef) | het
        · exact Or.inl hec
        · cases b
          · exact Or.inr hef
          · exact (henb hef).elim
        · cases b
          · exact (henb het).elim
          · exact Or.inr het
      have hex1 : cycleExcess B r S = 1 := by
        rw [← htrim, hsdiff_eq, cycleExcess_centChain_union_brChain r p hr hp b]
      cases b
      · exact ⟨Or.inr (Or.inl ⟨hc, hb, hnb⟩), hex1⟩
      · exact ⟨Or.inr (Or.inr ⟨hc, hb, hnb⟩), hex1⟩
    by_cases hc : centChain r p ⊆ S
    · by_cases hf : brChain r p hp false ⊆ S
      · by_cases ht : brChain r p hp true ⊆ S
        · exact Or.inl ⟨Set.Subset.antisymm hS (hEB ▸ Set.union_subset (Set.union_subset hc hf) ht),
            (Set.Subset.antisymm hS (hEB ▸ Set.union_subset (Set.union_subset hc hf) ht)) ▸
              cycleExcess_bicyclicUniform_full r p hr hp⟩
        · exact Or.inr (Or.inl (hP1_of_branch false hc hf ht))
      · by_cases ht : brChain r p hp true ⊆ S
        · exact Or.inr (Or.inl (hP1_of_branch true hc ht hf))
        · have h1 := cycleExcess_sdiff_brChain hr hp false hS hf
          have hsdiff_sub : S \ brChain r p hp false ⊆ S := Set.sdiff_subset
          have h2 := cycleExcess_sdiff_brChain hr hp true (hsdiff_sub.trans hS)
            (fun h ↦ ht (h.trans hsdiff_sub))
          have hEq : (S \ brChain r p hp false) \ brChain r p hp true = centChain r p := by
            refine Set.Subset.antisymm (fun e ⟨⟨heS, hnf⟩, hnt⟩ ↦ ?_)
              (Set.subset_sdiff.mpr ⟨Set.subset_sdiff.mpr ⟨hc, hdf⟩, hdt⟩)
            rcases hEB ▸ hS heS with (hec | hef) | het
            · exact hec
            · exact (hnf hef).elim
            · exact (hnt het).elim
          have hex0 : cycleExcess B r S = 0 := by
            rw [← h1, ← h2, hEq, centChain,
              cycleExcess_singleton hV hu (centSet_mem_edgeSet r p hr hp)]
          exact Or.inr (Or.inr ⟨hnotE_of_not true ht, by
            rintro (h | ⟨_, h, _⟩ | ⟨_, h, _⟩); exacts [hnsdiff hc h, hf h, ht h], hex0⟩)
    · have hc_not : centSet r p ∉ S := fun h ↦ hc (Set.singleton_subset_iff.mpr h)
      have hnP2 : ¬ P2 := fun h ↦ hc_not (h ▸ centSet_mem_edgeSet r p hr hp)
      by_cases hft : brChain r p hp false ⊆ S ∧ brChain r p hp true ⊆ S
      · have hEq : S = E(B) \ centChain r p := by
          rw [edgeSet_sdiff_centChain r p hr hp]
          refine Set.Subset.antisymm (fun e heS ↦ ?_) (Set.union_subset hft.1 hft.2)
          rcases hEB ▸ hS heS with (hec | hef) | het
          · exact (hc_not ((Set.mem_singleton_iff.mp hec) ▸ heS)).elim
          · exact Or.inl hef
          · exact Or.inr het
        exact Or.inr (Or.inl ⟨Or.inl hEq, by
          rw [hEq, edgeSet_sdiff_centChain r p hr hp, cycleExcess_brChain_union_brChain]⟩)
      · have hex0_sub : ∀ {T : Set (Set (BicyclicVert r p))},
            T ⊆ brChain r p hp false ∪ brChain r p hp true →
            ¬ (brChain r p hp false ⊆ T ∧ brChain r p hp true ⊆ T) →
            cycleExcess B r T = 0 := fun {T} hT hnot ↦ by
          have trim_one : ∀ (b : Bool), ¬ brChain r p hp b ⊆ T → cycleExcess B r T = 0 :=
            fun b hnb ↦ by
            have hT_E : T ⊆ E(B) := hT.trans
              (Set.union_subset (brChain_subset_edgeSet r p hr hp false)
                (brChain_subset_edgeSet r p hr hp true))
            have h1 := cycleExcess_sdiff_brChain hr hp b hT_E hnb
            have hdisj : Disjoint (brChain r p hp (!b)) (brChain r p hp b) := by
              cases b; exacts [hdft.symm, hdft]
            have hsub' : T \ brChain r p hp b ⊆ brChain r p hp (!b) := fun e ⟨heT, henb⟩ ↦ by
              rcases hT heT with hef | het <;> cases b
              · exact (henb hef).elim
              · exact hef
              · exact het
              · exact (henb het).elim
            by_cases hn2 : brChain r p hp (!b) ⊆ T \ brChain r p hp b
            · have heq : T \ brChain r p hp b = brChain r p hp (!b) := Set.Subset.antisymm hsub' hn2
              rw [← h1, heq, cycleExcess_brChain]
            · have h2 := cycleExcess_sdiff_brChain hr hp (!b) (Set.sdiff_subset.trans hT_E) hn2
              have hemp : (T \ brChain r p hp b) \ brChain r p hp (!b) = ∅ :=
                Set.sdiff_eq_empty.mpr hsub'
              rw [← h1, ← h2, hemp, cycleExcess_empty]
          by_cases hf : brChain r p hp false ⊆ T
          · exact trim_one true fun ht ↦ hnot ⟨hf, ht⟩
          · exact trim_one false hf
        have hS_sub : S ⊆ brChain r p hp false ∪ brChain r p hp true := fun e heS ↦ by
          rcases hEB ▸ hS heS with (hec | hef) | het
          · exact (hc_not ((Set.mem_singleton_iff.mp hec) ▸ heS)).elim
          · exact Or.inl hef
          · exact Or.inr het
        refine Or.inr (Or.inr ⟨hnP2, ?_, hex0_sub hS_sub hft⟩)
        rintro (h | ⟨h, _, _⟩ | ⟨h, _, _⟩)
        · exact hft ⟨h ▸ (edgeSet_sdiff_centChain r p hr hp).symm ▸ Set.subset_union_left,
            h ▸ (edgeSet_sdiff_centChain r p hr hp).symm ▸ Set.subset_union_right⟩
        · exact hc h
        · exact hc h
  have h12 : ¬ (P2 ∧ P1) := by
    rintro ⟨hP2, h | ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
    · rw [hP2] at h; exact (h ▸ centSet_mem_edgeSet r p hr hp).2 (Set.mem_singleton _)
    · rw [hP2] at h; exact h (brChain_subset_edgeSet r p hr hp true)
    · rw [hP2] at h; exact h (brChain_subset_edgeSet r p hr hp false)
  rcases htri with ⟨hP2, hex⟩ | ⟨hP1, hex⟩ | ⟨hn2, hn1, hex⟩
  · exact ⟨⟨fun _ ↦ hP2, fun _ ↦ hex⟩,
      ⟨fun h ↦ by omega, fun hP1 ↦ (h12 ⟨hP2, hP1⟩).elim⟩⟩
  · exact ⟨⟨fun h ↦ by omega, fun hP2 ↦ (h12 ⟨hP2, hP1⟩).elim⟩,
      ⟨fun _ ↦ hP1, fun _ ↦ hex⟩⟩
  · exact ⟨⟨fun h ↦ by omega, fun hP2 ↦ (hn2 hP2).elim⟩,
      ⟨fun h ↦ by omega, fun hP1 ↦ (hn1 hP1).elim⟩⟩

private lemma pow_X_pow_sub_one_eq_sum_set_powerset {α : Type*} {U : Set α} (hU : U.Finite)
    {m a : ℕ} (hcard : U.ncard = m) :
    (X ^ a - 1 : ℤ[X]) ^ m =
      ∑ T ∈ hU.powerset.toFinset, (-1 : ℤ[X]) ^ T.ncard * X ^ ((m - T.ncard) * a) := by
  classical
  set U₀ := hU.toFinset
  have hU₀_card : #U₀ = m := by rw [← Set.ncard_eq_toFinset_card U hU, hcard]
  have h1 : (X ^ a - 1 : ℤ[X]) ^ m = ∏ _e ∈ U₀, ((-1 : ℤ[X]) + X ^ a) := by
    rw [Finset.prod_const, hU₀_card]; ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_nbij (fun F : Finset α ↦ (F : Set α))
    (fun F hF ↦ hU.powerset.mem_toFinset.mpr fun e he ↦
      hU.mem_toFinset.mp (Finset.mem_powerset.mp hF he))
    (fun _ _ _ _ h ↦ Finset.coe_injective h)
    (fun T hT ↦ by
      have hTU : T ⊆ U := hU.powerset.mem_toFinset.mp hT
      have hTfin : T.Finite := hU.subset hTU
      exact ⟨hTfin.toFinset, Finset.mem_powerset.mpr fun e he ↦
        hU.mem_toFinset.mpr (hTU (hTfin.mem_toFinset.mp he)), Set.Finite.coe_toFinset hTfin⟩)
    fun F hF ↦ by
      rw [Finset.prod_const, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hF), hU₀_card, ← pow_mul,
        mul_comm a, Set.ncard_coe_finset]

private lemma mul_X_chromaticPoly_sub_pow_eq_sum {W : Type u} {H : Hypergraph W}
    (hV : V(H).Finite) {r m : ℕ} (hu : H.IsUniform r) (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hord : V(H).ncard = m * (r - 1) - 1) (hsz : H.size = m) :
    X * chromaticPoly.evalPoly H - (X ^ (r - 1) - 1) ^ m =
      ∑ S ∈ (H.finite_edgeSet_of_finite_vertexSet hV).powerset.toFinset,
        (-1 : ℤ[X]) ^ S.ncard * X ^ ((m - S.ncard) * (r - 1)) *
          (X ^ cycleExcess H r S - 1) := by
  classical
  set hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  rw [chromaticPoly_eq_sum_powerset hV, Finset.mul_sum,
    pow_X_pow_sub_one_eq_sum_set_powerset hEfin (a := r - 1) hsz, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S hSP ↦ ?_
  have hSE : S ⊆ E(H) := hEfin.powerset.mem_toFinset.mp hSP
  have hle_m : S.ncard ≤ m := (Set.ncard_le_ncard hSE hEfin).trans_eq hsz
  have hcomp := componentCount_add_mul_eq_order_add_cycleExcess hV hu hSE
  rw [hord] at hcomp
  have hpos : 1 ≤ m * (r - 1) := Nat.mul_pos hm (by omega)
  have hmul : (m - S.ncard) * (r - 1) + S.ncard * (r - 1) = m * (r - 1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle_m]
  have hc_succ : (H.spanningSub S).componentCount + 1 =
      (m - S.ncard) * (r - 1) + cycleExcess H r S := by omega
  calc
    X * ((-1 : ℤ[X]) ^ S.ncard * X ^ (H.spanningSub S).componentCount) -
        (-1 : ℤ[X]) ^ S.ncard * X ^ ((m - S.ncard) * (r - 1))
      = (-1 : ℤ[X]) ^ S.ncard * X ^ ((H.spanningSub S).componentCount + 1) -
          (-1 : ℤ[X]) ^ S.ncard * X ^ ((m - S.ncard) * (r - 1)) := by rw [pow_succ]; ring
    _ = (-1 : ℤ[X]) ^ S.ncard * X ^ ((m - S.ncard) * (r - 1)) *
          (X ^ cycleExcess H r S - 1) := by rw [hc_succ, pow_add]; ring

private lemma sum_branch_family_eq {r p : ℕ} (hr : 3 ≤ r) (hp : 3 ≤ p) (b : Bool)
    {F : Finset (Set (Set (BicyclicVert r p)))}
    (hF : ∀ S, S ∈ F ↔ S ⊆ E((bicyclicUniform r p hr hp).toHypergraph) ∧
      centChain r p ⊆ S ∧ brChain r p hp b ⊆ S ∧ ¬ brChain r p hp (!b) ⊆ S) :
    ∑ S ∈ F, (-1 : ℤ[X]) ^ S.ncard * X ^ ((2 * p - 1 - S.ncard) * (r - 1)) =
      (-1 : ℤ[X]) ^ p * ((X ^ (r - 1) - 1) ^ (p - 1) - (-1 : ℤ[X]) ^ (p - 1)) := by
  classical
  set B := (bicyclicUniform r p hr hp).toHypergraph
  set hEfin := B.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)
  set U := brChain r p hp (!b)
  have hUE : U ⊆ E(B) := brChain_subset_edgeSet r p hr hp (!b)
  have hUfin : U.Finite := hEfin.subset hUE
  have hU_card : U.ncard = p - 1 := ncard_brChain r p hr hp (!b)
  set Base := centChain r p ∪ brChain r p hp b
  have hBaseE : Base ⊆ E(B) := Set.union_subset
    (Set.singleton_subset_iff.mpr (centSet_mem_edgeSet r p hr hp))
    (brChain_subset_edgeSet r p hr hp b)
  have hBase_fin : Base.Finite := hEfin.subset hBaseE
  have hdisj_BU : Disjoint Base U := Set.disjoint_union_left.mpr
    ⟨disjoint_centChain_brChain r p hr hp (!b), by
      cases b; exacts [disjoint_brChain_false_true r p hr hp,
        (disjoint_brChain_false_true r p hr hp).symm]⟩
  have hBase_card : Base.ncard = p := by
    rw [Set.ncard_union_eq (disjoint_centChain_brChain r p hr hp b)
      (Set.finite_singleton _) (hEfin.subset (brChain_subset_edgeSet r p hr hp b)),
      centChain, Set.ncard_singleton, ncard_brChain r p hr hp b]
    omega
  have hpow := pow_X_pow_sub_one_eq_sum_set_powerset hUfin (a := r - 1) hU_card
  have hU_mem : U ∈ hUfin.powerset.toFinset := hUfin.powerset.mem_toFinset.mpr Set.Subset.rfl
  rw [← Finset.sum_erase_add _ _ hU_mem, hU_card, Nat.sub_self, zero_mul, pow_zero, mul_one] at hpow
  have herase_sum : ∑ T ∈ hUfin.powerset.toFinset.erase U,
        (-1 : ℤ[X]) ^ T.ncard * X ^ ((p - 1 - T.ncard) * (r - 1)) =
      (X ^ (r - 1) - 1) ^ (p - 1) - (-1 : ℤ[X]) ^ (p - 1) := by rw [hpow]; ring
  rw [← herase_sum, Finset.mul_sum]; symm
  refine Finset.sum_nbij (fun T ↦ Base ∪ T)
    (fun T hT ↦ by
      obtain ⟨hTne, hTP⟩ := Finset.mem_erase.mp hT
      have hTU : T ⊆ U := hUfin.powerset.mem_toFinset.mp hTP
      refine (hF _).mpr ⟨Set.union_subset hBaseE (hTU.trans hUE),
        Set.subset_union_of_subset_left Set.subset_union_left _,
        Set.subset_union_of_subset_left Set.subset_union_right _, fun hUsub ↦ hTne ?_⟩
      refine Set.Subset.antisymm hTU fun e heU ↦ ?_
      exact (hUsub heU).elim (fun heB ↦ (Set.disjoint_left.mp hdisj_BU heB heU).elim) id)
    (fun T₁ hT₁ T₂ hT₂ hEq ↦ by
      have hTU₁ : T₁ ⊆ U := hUfin.powerset.mem_toFinset.mp (Finset.mem_erase.mp hT₁).2
      have hTU₂ : T₂ ⊆ U := hUfin.powerset.mem_toFinset.mp (Finset.mem_erase.mp hT₂).2
      ext e; refine ⟨fun he₁ ↦ ?_, fun he₂ ↦ ?_⟩
      · dsimp only at hEq
        have hmem : e ∈ Base ∪ T₂ := by rw [← hEq]; exact Set.mem_union_right Base he₁
        rcases hmem with heB | he₂
        · exact (Set.disjoint_left.mp hdisj_BU heB (hTU₁ he₁)).elim
        · exact he₂
      · dsimp only at hEq
        have hmem : e ∈ Base ∪ T₁ := by rw [hEq]; exact Set.mem_union_right Base he₂
        rcases hmem with heB | he₁
        · exact (Set.disjoint_left.mp hdisj_BU heB (hTU₂ he₂)).elim
        · exact he₁)
    (fun S hS ↦ by
      obtain ⟨hSE, hcS, hbS, hnotS⟩ := (hF S).mp hS
      have hSU_eq : Base ∪ (S ∩ U) = S := by
        refine Set.Subset.antisymm
          (Set.union_subset (Set.union_subset hcS hbS) Set.inter_subset_left)
          fun e heS ↦ ?_
        rcases (edgeSet_bicyclicUniform_eq r p hr hp) ▸ hSE heS with (hec | hef) | het
        · exact Or.inl (Or.inl hec)
        · cases b; exacts [Or.inl (Or.inr hef), Or.inr ⟨heS, hef⟩]
        · cases b; exacts [Or.inr ⟨heS, het⟩, Or.inl (Or.inr het)]
      exact ⟨S ∩ U, Finset.mem_erase.mpr ⟨fun h ↦ hnotS (h ▸ Set.inter_subset_left),
        hUfin.powerset.mem_toFinset.mpr Set.inter_subset_right⟩, hSU_eq⟩)
    fun T hT ↦ by
      have hTU : T ⊆ U := hUfin.powerset.mem_toFinset.mp (Finset.mem_erase.mp hT).2
      have hT_le : T.ncard ≤ p - 1 := (Set.ncard_le_ncard hTU hUfin).trans_eq hU_card
      have hcard_union : (Base ∪ T).ncard = p + T.ncard := by
        rw [Set.ncard_union_eq (hdisj_BU.mono_right hTU) hBase_fin (hUfin.subset hTU), hBase_card]
      rw [hcard_union, show 2 * p - 1 - (p + T.ncard) = p - 1 - T.ncard by omega, pow_add]; ring

/-- Exact identity for $X \cdot \chi(B_{p, p}^{2, 2}; X)$ (`3 ≤ r`, `3 ≤ p`) derived directly from
the `cycleExcess` powerset expansion. -/
theorem mul_X_chromaticPoly_bicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    X * chromaticPoly.evalUniform (bicyclicUniform r p hr hp) =
      (X ^ (r - 1) - 1) ^ (2 * p - 1) +
        2 * (-1 : ℤ[X]) ^ p * ((X ^ (r - 1) - 1) ^ (p - 1) - (-1 : ℤ[X]) ^ (p - 1)) * (X - 1) +
        X ^ (r - 1) * (X - 1) - (X ^ 2 - 1) := by
  classical
  set B := (bicyclicUniform r p hr hp).toHypergraph
  have hV : V(B).Finite := Set.toFinite _
  have hu : B.IsUniform r := (bicyclicUniform r p hr hp).isUniform_toHypergraph
  set hEfin := B.finite_edgeSet_of_finite_vertexSet hV
  set P₀ := hEfin.powerset.toFinset
  have hdiff := mul_X_chromaticPoly_sub_pow_eq_sum hV hu (by omega) (by omega : 1 ≤ 2 * p - 1)
    (order_bicyclicUniform r p hr hp) (size_bicyclicUniform r p hr hp)
  set F₀ := P₀.filter fun S ↦ S = E(B) \ centChain r p
  set F₁ := P₀.filter fun S ↦ centChain r p ⊆ S ∧ brChain r p hp false ⊆ S ∧
    ¬ brChain r p hp true ⊆ S
  set F₂ := P₀.filter fun S ↦ centChain r p ⊆ S ∧ brChain r p hp true ⊆ S ∧
    ¬ brChain r p hp false ⊆ S
  set G₁ := P₀.filter fun S ↦ cycleExcess B r S = 1
  set G₂ := P₀.filter fun S ↦ cycleExcess B r S = 2
  have hG₂_eq : G₂ = {E(B)} := by
    ext S; simp only [G₂, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hSP, hex2⟩ ↦ (cycleExcess_bicyclic_classify hr hp
        (hEfin.powerset.mem_toFinset.mp hSP)).1.mp hex2,
      fun hEq ↦ hEq ▸ ⟨hEfin.powerset.mem_toFinset.mpr Set.Subset.rfl,
        cycleExcess_bicyclicUniform_full r p hr hp⟩⟩
  have hG₁_union : G₁ = F₀ ∪ F₁ ∪ F₂ := by
    ext S; simp only [G₁, F₀, F₁, F₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hSP, hex1⟩
      rcases (cycleExcess_bicyclic_classify hr hp
        (hEfin.powerset.mem_toFinset.mp hSP)).2.mp hex1 with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hSP, h0⟩)
      · exact Or.inl (Or.inr ⟨hSP, h1⟩)
      · exact Or.inr ⟨hSP, h2⟩
    · rintro ((⟨hSP, h0⟩ | ⟨hSP, h1⟩) | ⟨hSP, h2⟩)
      · exact ⟨hSP, (cycleExcess_bicyclic_classify hr hp
          (hEfin.powerset.mem_toFinset.mp hSP)).2.mpr (Or.inl h0)⟩
      · exact ⟨hSP, (cycleExcess_bicyclic_classify hr hp
          (hEfin.powerset.mem_toFinset.mp hSP)).2.mpr (Or.inr (Or.inl h1))⟩
      · exact ⟨hSP, (cycleExcess_bicyclic_classify hr hp
          (hEfin.powerset.mem_toFinset.mp hSP)).2.mpr (Or.inr (Or.inr h2))⟩
  have hdisj_F₀_F₁ : Disjoint F₀ F₁ := Finset.disjoint_left.mpr fun S h₀ h₁ ↦ by
    have hEq := (Finset.mem_filter.mp h₀).2
    exact (hEq ▸ (Finset.mem_filter.mp h₁).2.1 (Set.mem_singleton (centSet r p))).2
      (Set.mem_singleton _)
  have hdisj_F₀₁_F₂ : Disjoint (F₀ ∪ F₁) F₂ := Finset.disjoint_left.mpr fun S h₀₁ h₂ ↦ by
    rcases Finset.mem_union.mp h₀₁ with h₀ | h₁
    · have hEq := (Finset.mem_filter.mp h₀).2
      exact (hEq ▸ (Finset.mem_filter.mp h₂).2.1 (Set.mem_singleton (centSet r p))).2
        (Set.mem_singleton _)
    · exact (Finset.mem_filter.mp h₂).2.2.2 (Finset.mem_filter.mp h₁).2.2.1
  have hF₀_eq : F₀ = {E(B) \ centChain r p} := by
    ext S; simp only [F₀, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hEfin.powerset.mem_toFinset.mpr Set.sdiff_subset, h⟩⟩
  have hsdiff_card : (E(B) \ centChain r p).ncard = 2 * p - 2 := by
    rw [edgeSet_sdiff_centChain r p hr hp,
      Set.ncard_union_eq (disjoint_brChain_false_true r p hr hp)
        (hEfin.subset (brChain_subset_edgeSet r p hr hp false))
        (hEfin.subset (brChain_subset_edgeSet r p hr hp true)),
      ncard_brChain r p hr hp false, ncard_brChain r p hr hp true]
    omega
  have hsum_split :
      ∑ S ∈ P₀, (-1 : ℤ[X]) ^ S.ncard * X ^ ((2 * p - 1 - S.ncard) * (r - 1)) *
          (X ^ cycleExcess B r S - 1) =
        (∑ S ∈ G₁, (-1 : ℤ[X]) ^ S.ncard * X ^ ((2 * p - 1 - S.ncard) * (r - 1))) * (X - 1) +
          ∑ S ∈ G₂, (-1 : ℤ[X]) ^ S.ncard * X ^ ((2 * p - 1 - S.ncard) * (r - 1)) *
            (X ^ 2 - 1) := by
    rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hSP ↦ ?_
    have hSE : S ⊆ E(B) := hEfin.powerset.mem_toFinset.mp hSP
    have hle2 : cycleExcess B r S ≤ 2 :=
      cycleExcess_bicyclicUniform_full r p hr hp ▸ cycleExcess_mono hV hu hSE Set.Subset.rfl
    rcases (by omega : cycleExcess B r S = 0 ∨ cycleExcess B r S = 1 ∨ cycleExcess B r S = 2)
      with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · simp [h2]
  have hsum1 := sum_branch_family_eq hr hp false (F := F₁) fun S ↦ by simp [B, F₁, P₀]
  have hsum2 := sum_branch_family_eq hr hp true (F := F₂) fun S ↦ by simp [B, F₂, P₀]
  have hG₁_sum : ∑ S ∈ G₁, (-1 : ℤ[X]) ^ S.ncard * X ^ ((2 * p - 1 - S.ncard) * (r - 1)) =
      X ^ (r - 1) +
        2 * (-1 : ℤ[X]) ^ p * ((X ^ (r - 1) - 1) ^ (p - 1) - (-1 : ℤ[X]) ^ (p - 1)) := by
    rw [hG₁_union, Finset.sum_union hdisj_F₀₁_F₂, Finset.sum_union hdisj_F₀_F₁, hF₀_eq,
      Finset.sum_singleton, hsdiff_card,
      show 2 * p - 1 - (2 * p - 2) = 1 by omega, one_mul,
      show 2 * p - 2 = 2 * (p - 1) by omega, pow_mul, neg_one_sq, one_pow, one_mul,
      hsum1, hsum2]
    ring
  have hG₂_sum : ∑ S ∈ G₂, (-1 : ℤ[X]) ^ S.ncard * X ^ ((2 * p - 1 - S.ncard) * (r - 1)) *
        (X ^ 2 - 1) = -(X ^ 2 - 1) := by
    rw [hG₂_eq, Finset.sum_singleton, ← Hypergraph.size_def, size_bicyclicUniform r p hr hp,
      Nat.sub_self, zero_mul, pow_zero, mul_one,
      show 2 * p - 1 = 2 * (p - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow]; ring
  rw [hsum_split, hG₁_sum, hG₂_sum] at hdiff
  rw [HypergraphPolynomial.evalUniform_def]
  calc
    X * chromaticPoly.evalPoly B =
        (X ^ (r - 1) - 1) ^ (2 * p - 1) +
          (X * chromaticPoly.evalPoly B - (X ^ (r - 1) - 1) ^ (2 * p - 1)) := by ring
    _ = (X ^ (r - 1) - 1) ^ (2 * p - 1) +
          2 * (-1 : ℤ[X]) ^ p * ((X ^ (r - 1) - 1) ^ (p - 1) - (-1 : ℤ[X]) ^ (p - 1)) * (X - 1) +
          X ^ (r - 1) * (X - 1) - (X ^ 2 - 1) := by rw [hdiff]; ring

private lemma add_one_mul_alternating_sum (Y : ℤ[X]) (N : ℕ) :
    (Y + 1) * (∑ i ∈ Finset.range N, (-1 : ℤ[X]) ^ i * Y ^ (N - 1 - i)) =
      Y ^ N - (-1 : ℤ[X]) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ k ∈ Finset.range N, (-1 : ℤ[X]) ^ (k + 1) * Y ^ (N + 1 - 1 - (k + 1)) =
        -(∑ k ∈ Finset.range N, (-1 : ℤ[X]) ^ k * Y ^ (N - 1 - k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt := Finset.mem_range.mp hk
      rw [show N + 1 - 1 - (k + 1) = N - 1 - k by omega, pow_succ]; ring
    rw [hshift, pow_zero, one_mul, show N + 1 - 1 - 0 = N by omega]
    calc
      (Y + 1) * (-(∑ k ∈ Finset.range N, (-1 : ℤ[X]) ^ k * Y ^ (N - 1 - k)) + Y ^ N)
          = (Y + 1) * Y ^ N -
              (Y + 1) * ∑ k ∈ Finset.range N, (-1 : ℤ[X]) ^ k * Y ^ (N - 1 - k) := by ring
      _ = (Y + 1) * Y ^ N - (Y ^ N - (-1 : ℤ[X]) ^ N) := by rw [ih]
      _ = Y ^ (N + 1) - (-1 : ℤ[X]) ^ (N + 1) := by
        rw [pow_succ Y N, pow_succ (-1 : ℤ[X]) N]; ring

/-- Closed-form chromatic polynomial in $\mathbb{Z}[X]$ of the $r$-uniform bicyclic hypergraph
$B_{p, p}^{2, 2}$ (`bicyclicUniform r p hr hp`) for all `3 ≤ r` and `3 ≤ p`. -/
theorem chromaticPoly_bicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    chromaticPoly.evalUniform (bicyclicUniform r p hr hp) =
      X ^ (r - 2) *
        ((∑ i ∈ Finset.range (2 * p - 1),
            (-1 : ℤ[X]) ^ i * (X ^ (r - 1) - 1) ^ (2 * p - 2 - i)) +
          2 * (-1 : ℤ[X]) ^ p * (X - 1) *
            (∑ i ∈ Finset.range (p - 1),
              (-1 : ℤ[X]) ^ i * (X ^ (r - 1) - 1) ^ (p - 2 - i)) +
          (X - 1)) - X := by
  refine mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ)) ?_
  rw [mul_X_chromaticPoly_bicyclicUniform r p hr hp]
  set Y : ℤ[X] := X ^ (r - 1) - 1
  have hXX : X * X ^ (r - 2) = Y + 1 := by
    calc X * X ^ (r - 2) = X ^ ((r - 2) + 1) := by rw [pow_succ, mul_comm]
      _ = X ^ (r - 1) := by rw [show (r - 2) + 1 = r - 1 by omega]
      _ = Y + 1 := by simp [Y]
  have htel1 := add_one_mul_alternating_sum Y (2 * p - 1)
  rw [show 2 * p - 1 - 1 = 2 * p - 2 by omega,
    show (-1 : ℤ[X]) ^ (2 * p - 1) = -1 by
      rw [show 2 * p - 1 = 2 * (p - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq,
        one_pow, one_mul]] at htel1
  have htel2 := add_one_mul_alternating_sum Y (p - 1)
  rw [show p - 1 - 1 = p - 2 by omega] at htel2
  set S₁ := ∑ i ∈ Finset.range (2 * p - 1), (-1 : ℤ[X]) ^ i * Y ^ (2 * p - 2 - i)
  set S₂ := ∑ i ∈ Finset.range (p - 1), (-1 : ℤ[X]) ^ i * Y ^ (p - 2 - i)
  calc
    Y ^ (2 * p - 1) + 2 * (-1 : ℤ[X]) ^ p * (Y ^ (p - 1) - (-1 : ℤ[X]) ^ (p - 1)) * (X - 1) +
        X ^ (r - 1) * (X - 1) - (X ^ 2 - 1)
      = (Y ^ (2 * p - 1) - (-1 : ℤ[X])) +
          2 * (-1 : ℤ[X]) ^ p * (X - 1) * (Y ^ (p - 1) - (-1 : ℤ[X]) ^ (p - 1)) +
          (Y + 1) * (X - 1) - X * X := by
        rw [show X ^ (r - 1) = Y + 1 by simp [Y]]; ring
    _ = (Y + 1) * S₁ + 2 * (-1 : ℤ[X]) ^ p * (X - 1) * ((Y + 1) * S₂) +
          (Y + 1) * (X - 1) - X * X := by rw [← htel1, ← htel2]
    _ = (X * X ^ (r - 2)) * (S₁ + 2 * (-1 : ℤ[X]) ^ p * (X - 1) * S₂ + (X - 1)) - X * X := by
      rw [hXX]; ring
    _ = X * (X ^ (r - 2) * (S₁ + 2 * (-1 : ℤ[X]) ^ p * (X - 1) * S₂ + (X - 1)) - X) := by ring

/-- Closed-form chromatic polynomial of `bicyclicFin r p hr hp` on
`Fin ((2 * p - 1) * (r - 1) - 1)`. -/
theorem chromaticPoly_bicyclicFin (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    chromaticPoly.evalUniform (bicyclicFin r p hr hp) =
      X ^ (r - 2) *
        ((∑ i ∈ Finset.range (2 * p - 1),
            (-1 : ℤ[X]) ^ i * (X ^ (r - 1) - 1) ^ (2 * p - 2 - i)) +
          2 * (-1 : ℤ[X]) ^ p * (X - 1) *
            (∑ i ∈ Finset.range (p - 1),
              (-1 : ℤ[X]) ^ i * (X ^ (r - 1) - 1) ^ (p - 2 - i)) +
          (X - 1)) - X := by
  rw [← chromaticPoly.evalUniform_eq_of_isIso
    (TauCeti.UniformHypergraph.isIso_iff.mpr ⟨isoBicyclicUniformFin r p hr hp⟩),
    chromaticPoly_bicyclicUniform]

/-- Closed-form chromatic polynomial of the literal extremity quotient gluing
`gluedBicyclicUniform r p hr hp`. -/
theorem chromaticPoly_gluedBicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    chromaticPoly.evalUniform (gluedBicyclicUniform r p hr hp) =
      X ^ (r - 2) *
        ((∑ i ∈ Finset.range (2 * p - 1),
            (-1 : ℤ[X]) ^ i * (X ^ (r - 1) - 1) ^ (2 * p - 2 - i)) +
          2 * (-1 : ℤ[X]) ^ p * (X - 1) *
            (∑ i ∈ Finset.range (p - 1),
              (-1 : ℤ[X]) ^ i * (X ^ (r - 1) - 1) ^ (p - 2 - i)) +
          (X - 1)) - X := by
  rw [chromaticPoly.evalUniform_eq_of_isIso
    (TauCeti.UniformHypergraph.isIso_iff.mpr ⟨isoGluedBicyclicUniform r p hr hp⟩),
    chromaticPoly_bicyclicUniform]

/-- Linear coefficient `[X^1] χ(B_{p, p}^{2, 2}; X)` equals `-1` (`≠ 0`) for `3 ≤ r`, `3 ≤ p`. -/
lemma coeff_one_chromaticPoly_bicyclicUniform (r p : ℕ) (hr : 3 ≤ r) (hp : 3 ≤ p) :
    (chromaticPoly.evalUniform (bicyclicUniform r p hr hp)).coeff 1 = -1 := by
  rw [chromaticPoly_bicyclicUniform r p hr hp]
  set G : ℤ[X] :=
    (∑ i ∈ Finset.range (2 * p - 1),
        (-1 : ℤ[X]) ^ i * (X ^ (r - 1) - 1) ^ (2 * p - 2 - i)) +
      2 * (-1 : ℤ[X]) ^ p * (X - 1) *
        (∑ i ∈ Finset.range (p - 1),
          (-1 : ℤ[X]) ^ i * (X ^ (r - 1) - 1) ^ (p - 2 - i)) +
      (X - 1)
  rw [coeff_sub, coeff_X_one, mul_comm (X ^ (r - 2)) G, coeff_mul_X_pow']
  split_ifs with hle
  · have hr3 : r = 3 := by omega
    rw [show 1 - (r - 2) = 0 by omega, coeff_zero_eq_eval_zero]
    have hevalY : (X ^ (r - 1) - 1 : ℤ[X]).eval 0 = -1 := by rw [hr3]; simp
    have hsum1 : (∑ i ∈ Finset.range (2 * p - 1),
          (-1 : ℤ[X]) ^ i * (X ^ (r - 1) - 1) ^ (2 * p - 2 - i)).eval 0 = (2 * p - 1 : ℤ) := by
      rw [eval_finsetSum, Finset.sum_congr rfl fun i hi ↦ by
        have hi_lt := Finset.mem_range.mp hi
        rw [eval_mul, eval_pow, eval_pow, eval_neg, eval_one, hevalY, ← pow_add,
          show i + (2 * p - 2 - i) = 2 * (p - 1) by omega, pow_mul, neg_one_sq, one_pow]]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; omega
    have hsum2 : (2 * (-1 : ℤ[X]) ^ p * (X - 1) *
          ∑ i ∈ Finset.range (p - 1),
            (-1 : ℤ[X]) ^ i * (X ^ (r - 1) - 1) ^ (p - 2 - i)).eval 0 = -2 * (p - 1 : ℤ) := by
      rw [eval_mul, eval_mul, eval_mul, eval_ofNat, eval_pow, eval_neg, eval_one,
        eval_sub, eval_X, eval_one, eval_finsetSum, Finset.sum_congr rfl fun i hi ↦ by
          have hi_lt := Finset.mem_range.mp hi
          rw [eval_mul, eval_pow, eval_pow, eval_neg, eval_one, hevalY, ← pow_add,
            show i + (p - 2 - i) = p - 2 by omega],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsign : (-1 : ℤ) ^ p * (0 - 1) * (-1 : ℤ) ^ (p - 2) = -1 := by
        calc (-1 : ℤ) ^ p * (0 - 1) * (-1 : ℤ) ^ (p - 2)
            = (-1 : ℤ) ^ p * (-1 : ℤ) ^ 1 * (-1 : ℤ) ^ (p - 2) := by ring
          _ = (-1 : ℤ) ^ (p + 1 + (p - 2)) := by rw [← pow_add, ← pow_add]
          _ = (-1 : ℤ) ^ (2 * (p - 1) + 1) := by congr 1; omega
          _ = -1 := by rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      calc 2 * (-1 : ℤ) ^ p * (0 - 1) * (((p - 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (p - 2))
          = 2 * ((p - 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ p * (0 - 1) * (-1 : ℤ) ^ (p - 2)) := by ring
        _ = 2 * ((p - 1 : ℕ) : ℤ) * (-1) := by rw [hsign]
        _ = -2 * (p - 1 : ℤ) := by omega
    have hevalG : G.eval 0 = 0 := by
      simp only [G, eval_add]; rw [hsum1, hsum2, eval_sub, eval_X, eval_one]; ring
    rw [hevalG]; ring
  · ring

end ChromaticPolyBicyclic

/-! ### 2. Excess-Count Recovery, Supermodularity, and Two-Cycle Decomposition -/

section ExcessRecoveryAndSupermodularity

/-- Number of `k`-edge subsets `S ⊆ E(H)` with `cycleExcess H r S = c`. -/
@[expose] noncomputable def excessCount {W : Type u} (H : Hypergraph W) (r k c : ℕ) : ℕ :=
  {S : Set (Set W) | S ⊆ E(H) ∧ S.ncard = k ∧ cycleExcess H r S = c}.ncard

/-- Definitional unfolding of `excessCount`. -/
lemma excessCount_def {W : Type u} (H : Hypergraph W) (r k c : ℕ) :
    excessCount H r k c =
      {S : Set (Set W) | S ⊆ E(H) ∧ S.ncard = k ∧ cycleExcess H r S = c}.ncard := rfl

/-- Quotient polynomial encoding `excessCount H r k 1` and `excessCount H r k 2`. -/
@[expose] noncomputable def excessQuotPoly {W : Type u} (H : Hypergraph W) (r m : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (m + 1),
    (-1 : ℤ[X]) ^ k * X ^ ((m - k) * (r - 1)) *
      (C ((excessCount H r k 1 : ℤ) + (excessCount H r k 2 : ℤ)) +
        C (excessCount H r k 2 : ℤ) * X)

/-- Definitional unfolding of `excessQuotPoly`. -/
lemma excessQuotPoly_def {W : Type u} (H : Hypergraph W) (r m : ℕ) :
    excessQuotPoly H r m =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ[X]) ^ k * X ^ ((m - k) * (r - 1)) *
          (C ((excessCount H r k 1 : ℤ) + (excessCount H r k 2 : ℤ)) +
            C (excessCount H r k 2 : ℤ) * X) := rfl

/-- Factorization `(X - 1) * excessQuotPoly H r m = X * χ(H; X) - (X^(r - 1) - 1)^m`. -/
lemma mul_X_sub_one_excessQuotPoly {W : Type u} {H : Hypergraph W}
    (hV : V(H).Finite) {r m : ℕ} (hu : H.IsUniform r) (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hord : V(H).ncard = m * (r - 1) - 1) (hsz : H.size = m)
    (hexE : cycleExcess H r E(H) = 2) :
    (X - 1) * excessQuotPoly H r m =
      X * chromaticPoly.evalPoly H - (X ^ (r - 1) - 1) ^ m := by
  classical
  rw [mul_X_chromaticPoly_sub_pow_eq_sum hV hu hr hm hord hsz]
  set hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  set P₀ := hEfin.powerset.toFinset
  have hmaps : ∀ S ∈ P₀, S.ncard ∈ Finset.range (m + 1) := fun S hSP ↦
    Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
      (Set.ncard_le_ncard (hEfin.powerset.mem_toFinset.mp hSP) hEfin).trans_eq hsz
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, excessQuotPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfiber : ∑ S ∈ P₀.filter (fun S ↦ S.ncard = k),
        (-1 : ℤ[X]) ^ S.ncard * X ^ ((m - S.ncard) * (r - 1)) *
          (X ^ cycleExcess H r S - 1) =
      (X - 1) * ((-1 : ℤ[X]) ^ k * X ^ ((m - k) * (r - 1)) *
        ∑ S ∈ P₀.filter (fun S ↦ S.ncard = k),
          (if cycleExcess H r S = 1 then (1 : ℤ[X])
           else if cycleExcess H r S = 2 then 1 + X else 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    obtain ⟨hSP, hSk⟩ := Finset.mem_filter.mp hS
    have hle2 : cycleExcess H r S ≤ 2 :=
      hexE ▸ cycleExcess_mono hV hu (hEfin.powerset.mem_toFinset.mp hSP) Set.Subset.rfl
    rw [hSk]
    rcases (by omega : cycleExcess H r S = 0 ∨ cycleExcess H r S = 1 ∨ cycleExcess H r S = 2)
      with h0 | h1 | h2
    · simp [h0]
    · simp [h1]; ring
    · simp [h2]; ring
  rw [hfiber]; congr 2
  have hsplit : (∑ S ∈ P₀.filter (fun S ↦ S.ncard = k),
        (if cycleExcess H r S = 1 then (1 : ℤ[X])
         else if cycleExcess H r S = 2 then 1 + X else 0)) =
      (∑ S ∈ P₀.filter (fun S ↦ S.ncard = k),
        if cycleExcess H r S = 1 then (1 : ℤ[X]) else 0) +
      (∑ S ∈ P₀.filter (fun S ↦ S.ncard = k),
        if cycleExcess H r S = 2 then (1 + X : ℤ[X]) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases h1 : cycleExcess H r S = 1 <;> by_cases h2 : cycleExcess H r S = 2 <;> simp [h1, h2]
  have hcard_eq : ∀ c : ℕ,
      #(P₀.filter fun S ↦ S.ncard = k ∧ cycleExcess H r S = c) = excessCount H r k c := fun c ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext S
    simp [P₀, hEfin.powerset.mem_toFinset]
  rw [hsplit, ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter, Finset.filter_filter,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard_eq 1, hcard_eq 2,
    ← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast, map_add]
  ring

private lemma coeff_excessQuotTerm {W : Type u} (H : Hypergraph W) (r m j d : ℕ) :
    ((-1 : ℤ[X]) ^ j * X ^ ((m - j) * (r - 1)) *
      (C ((excessCount H r j 1 : ℤ) + (excessCount H r j 2 : ℤ)) +
        C (excessCount H r j 2 : ℤ) * X)).coeff d =
      (if d = (m - j) * (r - 1) then
        (-1 : ℤ) ^ j * ((excessCount H r j 1 : ℤ) + (excessCount H r j 2 : ℤ)) else 0) +
      (if d = (m - j) * (r - 1) + 1 then
        (-1 : ℤ) ^ j * (excessCount H r j 2 : ℤ) else 0) := by
  have hpoly : (-1 : ℤ[X]) ^ j * X ^ ((m - j) * (r - 1)) *
      (C ((excessCount H r j 1 : ℤ) + (excessCount H r j 2 : ℤ)) +
        C (excessCount H r j 2 : ℤ) * X) =
      C ((-1 : ℤ) ^ j * ((excessCount H r j 1 : ℤ) + (excessCount H r j 2 : ℤ))) *
          X ^ ((m - j) * (r - 1)) +
        C ((-1 : ℤ) ^ j * (excessCount H r j 2 : ℤ)) *
          X ^ ((m - j) * (r - 1) + 1) := by
    rw [show (-1 : ℤ[X]) = C (-1) by simp, ← map_pow, map_mul, map_mul, pow_succ]; ring
  rw [hpoly, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow, mul_ite, mul_ite,
    mul_one, mul_zero, mul_one, mul_zero]

private lemma coeff_excessQuotPoly_succ {W : Type u} (H : Hypergraph W) {r m k : ℕ}
    (hr : 3 ≤ r) (hk : k ≤ m) :
    (excessQuotPoly H r m).coeff ((m - k) * (r - 1) + 1) =
      (-1 : ℤ) ^ k * (excessCount H r k 2 : ℤ) := by
  rw [excessQuotPoly, finsetSum_coeff, Finset.sum_eq_single k]
  · rw [coeff_excessQuotTerm, ite_eq_right (by omega), ite_eq_left rfl, zero_add]
  · intro j hj hjk
    have hj_le : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h1 : (m - k) * (r - 1) + 1 ≠ (m - j) * (r - 1) := fun heq ↦ by
      have hm1 := congrArg (· % (r - 1)) heq
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < r - 1),
        Nat.mul_mod_left] at hm1
      omega
    have h2 : (m - k) * (r - 1) + 1 ≠ (m - j) * (r - 1) + 1 := fun heq ↦ hjk <| by
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) (Nat.add_right_cancel heq); omega
    rw [coeff_excessQuotTerm, ite_eq_right h1, ite_eq_right h2, add_zero]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

private lemma coeff_excessQuotPoly_base {W : Type u} (H : Hypergraph W) {r m k : ℕ}
    (hr : 3 ≤ r) (hk : k ≤ m) :
    (excessQuotPoly H r m).coeff ((m - k) * (r - 1)) =
      (-1 : ℤ) ^ k * ((excessCount H r k 1 : ℤ) + (excessCount H r k 2 : ℤ)) := by
  rw [excessQuotPoly, finsetSum_coeff, Finset.sum_eq_single k]
  · rw [coeff_excessQuotTerm, ite_eq_left rfl, ite_eq_right (by omega), add_zero]
  · intro j hj hjk
    have hj_le : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h1 : (m - k) * (r - 1) ≠ (m - j) * (r - 1) := fun heq ↦ hjk <| by
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) heq; omega
    have h2 : (m - k) * (r - 1) ≠ (m - j) * (r - 1) + 1 := fun heq ↦ by
      have hm1 := congrArg (· % (r - 1)) heq
      rw [Nat.mul_mod_left, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega : 1 < r - 1)] at hm1
      omega
    rw [coeff_excessQuotTerm, ite_eq_right h1, ite_eq_right h2, add_zero]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

/-- Equal `excessQuotPoly` implies equal `excessCount` values for `c = 1, 2`. -/
lemma excessCount_eq_of_excessQuotPoly_eq {W₁ : Type u} {W₂ : Type*}
    {H₁ : Hypergraph W₁} {H₂ : Hypergraph W₂} {r m : ℕ} (hr : 3 ≤ r)
    (hq : excessQuotPoly H₁ r m = excessQuotPoly H₂ r m) :
    ∀ k ≤ m, excessCount H₁ r k 1 = excessCount H₂ r k 1 ∧
      excessCount H₁ r k 2 = excessCount H₂ r k 2 := by
  intro k hk
  have hs := congrArg (fun p : ℤ[X] ↦ p.coeff ((m - k) * (r - 1) + 1)) hq
  rw [coeff_excessQuotPoly_succ H₁ hr hk, coeff_excessQuotPoly_succ H₂ hr hk] at hs
  have hb : excessCount H₁ r k 2 = excessCount H₂ r k 2 :=
    Nat.cast_injective (mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℤ) ≠ 0)) hs)
  have hb0 := congrArg (fun p : ℤ[X] ↦ p.coeff ((m - k) * (r - 1))) hq
  rw [coeff_excessQuotPoly_base H₁ hr hk, coeff_excessQuotPoly_base H₂ hr hk, hb] at hb0
  exact ⟨Nat.cast_injective (add_right_cancel
    (mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℤ) ≠ 0)) hb0)), hb⟩

/-- No proper subset of `E(B_{p, p}^{2, 2})` has `cycleExcess` equal to `2`. -/
lemma excessCount_bicyclic_lt_two {r p k : ℕ} (hr : 3 ≤ r) (hp : 3 ≤ p)
    (hk : k < 2 * p - 1) :
    excessCount (bicyclicUniform r p hr hp).toHypergraph r k 2 = 0 := by
  set B := (bicyclicUniform r p hr hp).toHypergraph
  have hfin : {S : Set (Set (BicyclicVert r p)) |
      S ⊆ E(B) ∧ S.ncard = k ∧ cycleExcess B r S = 2}.Finite :=
    (B.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(B))).powerset.subset
      fun _ h ↦ h.1
  rw [excessCount, Set.ncard_eq_zero hfin]
  ext S; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hSE, hSk, hex2⟩
  rw [(cycleExcess_bicyclic_classify hr hp hSE).1.mp hex2,
    ← Hypergraph.size_def, size_bicyclicUniform r p hr hp] at hSk
  omega

/-- No subset of `E(B_{p, p}^{2, 2})` of size `< p` has `cycleExcess` equal to `1`. -/
lemma excessCount_bicyclic_lt_p {r p k : ℕ} (hr : 3 ≤ r) (hp : 3 ≤ p) (hk : k < p) :
    excessCount (bicyclicUniform r p hr hp).toHypergraph r k 1 = 0 := by
  set B := (bicyclicUniform r p hr hp).toHypergraph
  have hEfin := B.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(B))
  have hfin : {S : Set (Set (BicyclicVert r p)) |
      S ⊆ E(B) ∧ S.ncard = k ∧ cycleExcess B r S = 1}.Finite :=
    hEfin.powerset.subset fun _ h ↦ h.1
  rw [excessCount, Set.ncard_eq_zero hfin]
  ext S; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hSE, hSk, hex1⟩
  have hle : p ≤ S.ncard := by
    rcases (cycleExcess_bicyclic_classify hr hp hSE).2.mp hex1 with
        rfl | ⟨hc, hf, _⟩ | ⟨hc, ht, _⟩
    · have hds := Set.ncard_sdiff_add_ncard_of_subset
        (Set.singleton_subset_iff.mpr (centSet_mem_edgeSet r p hr hp)) hEfin
      change (E(B) \ centChain r p).ncard + (centChain r p).ncard = E(B).ncard at hds
      have hcc : (centChain r p).ncard = 1 := Set.ncard_singleton _
      rw [hcc, ← Hypergraph.size_def, size_bicyclicUniform r p hr hp] at hds
      dsimp only [B] at hds
      omega
    · have hcard : (centChain r p ∪ brChain r p hp false).ncard = p := by
        rw [Set.ncard_union_eq (disjoint_centChain_brChain r p hr hp false)
          (Set.finite_singleton _) (hEfin.subset (brChain_subset_edgeSet r p hr hp false)),
          centChain, Set.ncard_singleton, ncard_brChain r p hr hp false]; omega
      exact hcard.symm.trans_le (Set.ncard_le_ncard (Set.union_subset hc hf) (hEfin.subset hSE))
    · have hcard : (centChain r p ∪ brChain r p hp true).ncard = p := by
        rw [Set.ncard_union_eq (disjoint_centChain_brChain r p hr hp true)
          (Set.finite_singleton _) (hEfin.subset (brChain_subset_edgeSet r p hr hp true)),
          centChain, Set.ncard_singleton, ncard_brChain r p hr hp true]; omega
      exact hcard.symm.trans_le (Set.ncard_le_ncard (Set.union_subset hc ht) (hEfin.subset hSE))
  omega

/-- Exactly `2` subsets of `E(B_{p, p}^{2, 2})` of size `p` have `cycleExcess` equal to `1`. -/
lemma excessCount_bicyclic_eq_p {r p : ℕ} (hr : 3 ≤ r) (hp : 3 ≤ p) :
    excessCount (bicyclicUniform r p hr hp).toHypergraph r p 1 = 2 := by
  set B := (bicyclicUniform r p hr hp).toHypergraph
  have hEfin := B.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(B))
  set S_f := centChain r p ∪ brChain r p hp false
  set S_t := centChain r p ∪ brChain r p hp true
  have hcard_b : ∀ b : Bool, (centChain r p ∪ brChain r p hp b).ncard = p := fun b ↦ by
    rw [Set.ncard_union_eq (disjoint_centChain_brChain r p hr hp b)
      (Set.finite_singleton _) (hEfin.subset (brChain_subset_edgeSet r p hr hp b)),
      centChain, Set.ncard_singleton, ncard_brChain r p hr hp b]; omega
  have heq : {S : Set (Set (BicyclicVert r p)) | S ⊆ E(B) ∧ S.ncard = p ∧ cycleExcess B r S = 1} =
      {S_f, S_t} := by
    ext S; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hSE, hSp, hex1⟩
      rcases (cycleExcess_bicyclic_classify hr hp hSE).2.mp hex1 with
          rfl | ⟨hc, hf, _⟩ | ⟨hc, ht, _⟩
      · have hds := Set.ncard_sdiff_add_ncard_of_subset
          (Set.singleton_subset_iff.mpr (centSet_mem_edgeSet r p hr hp)) hEfin
        change (E(B) \ centChain r p).ncard + (centChain r p).ncard = E(B).ncard at hds
        have hcc : (centChain r p).ncard = 1 := Set.ncard_singleton _
        rw [hcc, ← Hypergraph.size_def, size_bicyclicUniform r p hr hp] at hds
        dsimp only [B] at hds
        omega
      · exact Or.inl (Set.eq_of_subset_of_ncard_le (Set.union_subset hc hf)
          (by rw [hcard_b false, hSp]) (hEfin.subset hSE)).symm
      · exact Or.inr (Set.eq_of_subset_of_ncard_le (Set.union_subset hc ht)
          (by rw [hcard_b true, hSp]) (hEfin.subset hSE)).symm
    · rintro (rfl | rfl)
      · exact ⟨Set.union_subset (Set.singleton_subset_iff.mpr (centSet_mem_edgeSet r p hr hp))
          (brChain_subset_edgeSet r p hr hp false), hcard_b false,
          cycleExcess_centChain_union_brChain r p hr hp false⟩
      · exact ⟨Set.union_subset (Set.singleton_subset_iff.mpr (centSet_mem_edgeSet r p hr hp))
          (brChain_subset_edgeSet r p hr hp true), hcard_b true,
          cycleExcess_centChain_union_brChain r p hr hp true⟩
  have hne : S_f ≠ S_t := fun h ↦ by
    have hmem : brSet r p hp false ⟨0, by omega⟩ ∈ S_t := h ▸ Or.inr ⟨⟨0, by omega⟩, rfl⟩
    rcases hmem with h1 | h2
    · exact centSet_ne_brSet r p hr hp false ⟨0, by omega⟩ (Set.mem_singleton_iff.mp h1).symm
    · exact Set.disjoint_left.mp (disjoint_brChain_false_true r p hr hp) ⟨⟨0, by omega⟩, rfl⟩ h2
  rw [excessCount, heq, Set.ncard_pair hne]

/-- Number of `(m - 1)`-element subsets of an `m`-element finite set `U` equals `m`. -/
lemma ncard_sdiff_singleton_powerset {α : Type*} {U : Set α} (hU : U.Finite) {m : ℕ}
    (hcard : U.ncard = m) (hm : 1 ≤ m) :
    {S : Set α | S ⊆ U ∧ S.ncard = m - 1}.ncard = m := by
  have heq : {S : Set α | S ⊆ U ∧ S.ncard = m - 1} = (fun e ↦ U \ {e}) '' U := by
    ext S; simp only [Set.mem_image]
    constructor
    · rintro ⟨hSU, hSc⟩
      have hdiff := Set.ncard_sdiff_add_ncard_of_subset hSU hU
      rw [hcard, hSc] at hdiff
      obtain ⟨e, heS⟩ := Set.ncard_eq_one.mp (by omega : (U \ S).ncard = 1)
      have heU' : e ∈ U := (heS ▸ Set.mem_singleton e).1
      refine ⟨e, heU', ?_⟩
      ext x; constructor
      · rintro ⟨hxU, hxn⟩; by_contra hxS
        have hmem : x ∈ U \ S := ⟨hxU, hxS⟩
        rw [heS, Set.mem_singleton_iff] at hmem; exact hxn hmem
      · intro hx; refine ⟨hSU hx, fun hxe ↦ ?_⟩
        exact ((heS ▸ Set.mem_singleton e) : e ∈ U \ S).2 (hxe ▸ hx)
    · rintro ⟨e, heU, rfl⟩
      refine ⟨Set.sdiff_subset, ?_⟩
      have hd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr heU) hU
      rw [hcard, Set.ncard_singleton] at hd; omega
  have hinj : Set.InjOn (fun e ↦ U \ {e}) U := fun e₁ he₁ e₂ he₂ h ↦ by
    by_contra hne
    have hmem : e₁ ∈ U \ {e₂} := ⟨he₁, hne⟩
    dsimp only at h; rw [← h] at hmem; exact hmem.2 rfl
  rw [heq, hinj.ncard_image, hcard]

/-- Every `(2 * p - 2)`-element subset of `E(B_{p, p}^{2, 2})` has `cycleExcess` equal to `1`. -/
lemma excessCount_bicyclic_eq_pred {r p : ℕ} (hr : 3 ≤ r) (hp : 3 ≤ p) :
    excessCount (bicyclicUniform r p hr hp).toHypergraph r (2 * p - 2) 1 = 2 * p - 1 := by
  set B := (bicyclicUniform r p hr hp).toHypergraph
  have hEfin := B.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(B))
  have hsz : E(B).ncard = 2 * p - 1 := size_bicyclicUniform r p hr hp
  have heq : {S : Set (Set (BicyclicVert r p)) |
        S ⊆ E(B) ∧ S.ncard = 2 * p - 2 ∧ cycleExcess B r S = 1} =
      {S : Set (Set (BicyclicVert r p)) | S ⊆ E(B) ∧ S.ncard = 2 * p - 2} := by
    ext S
    refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨hSE, hSc⟩ ↦ ⟨hSE, hSc, ?_⟩⟩
    have hdiff := Set.ncard_sdiff_add_ncard_of_subset hSE hEfin
    rw [hsz, hSc] at hdiff
    obtain ⟨e, heS⟩ := Set.ncard_eq_one.mp (by omega : (E(B) \ S).ncard = 1)
    have heE : e ∈ E(B) := (heS ▸ Set.mem_singleton e).1
    have hS_eq : S = E(B) \ {e} := by
      ext f; constructor
      · intro hf; exact ⟨hSE hf, fun hfe ↦ (heS ▸ Set.mem_singleton e).2 (hfe ▸ hf)⟩
      · rintro ⟨hfE, hfn⟩; by_contra hfS
        have hmem : f ∈ E(B) \ S := ⟨hfE, hfS⟩
        rw [heS, Set.mem_singleton_iff] at hmem; exact hfn hmem
    refine (cycleExcess_bicyclic_classify hr hp hSE).2.mpr ?_
    rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet, edges_bicyclicUniform] at heE
    rcases heE with ⟨e', he', rfl⟩
    rcases mem_bicyclicEdges_iff.mp he' with rfl | ⟨b, j, rfl⟩
    · exact Or.inl (hS_eq.trans rfl)
    · have hcent : centChain r p ⊆ S := Set.singleton_subset_iff.mpr <| hS_eq ▸
        ⟨centSet_mem_edgeSet r p hr hp, centSet_ne_brSet r p hr hp b j⟩
      have hnb : ¬ brChain r p hp b ⊆ S := fun hsub ↦
        (hS_eq ▸ hsub ⟨j, rfl⟩).2 rfl
      have hob : brChain r p hp (!b) ⊆ S := by
        rintro _ ⟨j', rfl⟩
        refine hS_eq ▸ ⟨brSet_mem_edgeSet r p hr hp (!b) j', fun hEq ↦ ?_⟩
        have hbEq := congrArg Prod.fst
          (brSet_injective r p hr hp (a₁ := (!b, j')) (a₂ := (b, j)) hEq)
        cases b <;> simp at hbEq
      cases b
      · exact Or.inr (Or.inr ⟨hcent, hob, hnb⟩)
      · exact Or.inr (Or.inl ⟨hcent, hob, hnb⟩)
  rw [excessCount, heq]
  simpa [show 2 * p - 1 - 1 = 2 * p - 2 by omega] using
    ncard_sdiff_singleton_powerset hEfin hsz (by omega)

private lemma cycleExcess_union_singleton_supermod {W : Type u} {H : Hypergraph W} {r : ℕ}
    {X Y : Set (Set W)} {e : Set W} (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 1 ≤ r)
    (hXY : X ⊆ Y) (hY : Y ⊆ E(H)) (he : e ∈ E(H)) (heY : e ∉ Y) :
    cycleExcess H r (X ∪ {e}) + cycleExcess H r Y ≤
      cycleExcess H r X + cycleExcess H r (Y ∪ {e}) := by
  have heX : e ∉ X := fun h ↦ heY (hXY h)
  have h1 := cycleExcess_union_singleton_add_ncard hV hu hr (hXY.trans hY) he heX
  have h2 := cycleExcess_union_singleton_add_ncard hV hu hr hY he heY
  have himg : ∀ S : Set (Set W),
      {C ∈ (H.spanningSub S).components | (C ∩ e).Nonempty} =
        (H.spanningSub S).componentOf '' e := fun S ↦ by
    ext C; simp only [Set.mem_sep_iff, Set.mem_image]
    refine ⟨fun ⟨hC, x, hxC, hxe⟩ ↦
      ⟨x, hxe, (H.spanningSub S).componentOf_eq_of_mem_components hC hxC⟩, ?_⟩
    rintro ⟨x, hxe, rfl⟩
    have hxV : x ∈ V(H.spanningSub S) := H.mem_vertexSet_of_mem_edgeSet he hxe
    exact ⟨(H.spanningSub S).componentOf_mem_components hxV,
      x, (H.spanningSub S).mem_componentOf_self hxV, hxe⟩
  rw [himg X] at h1; rw [himg Y] at h2
  let g : Set W → Set W := fun C ↦ ⋃ u ∈ C, (H.spanningSub Y).componentOf u
  have hg_eq : (H.spanningSub Y).componentOf '' e = g '' ((H.spanningSub X).componentOf '' e) := by
    rw [← Set.image_comp]
    refine Set.image_congr fun x hxe ↦ ?_
    have hxV : x ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hxe
    ext w; simp only [Function.comp_apply, g, Set.mem_iUnion, Hypergraph.mem_componentOf_iff]
    refine ⟨fun hxw ↦ ⟨x, Hypergraph.VertReachable.refl hxV, hxw⟩, fun ⟨u, hxu, huw⟩ ↦ ?_⟩
    exact (hxu.mono_edgeSet (H₁ := H.spanningSub X) (H₂ := H.spanningSub Y) rfl
      (Set.inter_subset_inter_left E(H) hXY)).trans huw
  have hle_ncard : ((H.spanningSub Y).componentOf '' e).ncard ≤
      ((H.spanningSub X).componentOf '' e).ncard := by
    rw [hg_eq]; exact Set.ncard_image_le ((hu.finite_of_mem he).image _)
  omega

/-- Supermodularity of `cycleExcess`: `β₁(A) + β₁(D) ≤ β₁(A ∪ D) + β₁(A ∩ D)`. -/
lemma cycleExcess_supermodular {W : Type u} {H : Hypergraph W} {r : ℕ}
    {A D : Set (Set W)} (hV : V(H).Finite) (hu : H.IsUniform r) (hr : 1 ≤ r)
    (hA : A ⊆ E(H)) (hD : D ⊆ E(H)) :
    cycleExcess H r A + cycleExcess H r D ≤
      cycleExcess H r (A ∪ D) + cycleExcess H r (A ∩ D) := by
  classical
  have key : ∀ T : Finset (Set W), (T : Set (Set W)) ⊆ E(H) → Disjoint A (T : Set (Set W)) →
      cycleExcess H r A + cycleExcess H r ((A ∩ D) ∪ (T : Set (Set W))) ≤
        cycleExcess H r (A ∪ (T : Set (Set W))) + cycleExcess H r (A ∩ D) := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert e F heF ih =>
      intro hinsE hdisj
      have heE : e ∈ E(H) := hinsE (Finset.mem_coe.mpr (Finset.mem_insert_self e F))
      have hsubF : (F : Set (Set W)) ⊆ (insert e F : Finset (Set W)) :=
        Finset.coe_subset.mpr (Finset.subset_insert e F)
      have hFE : (F : Set (Set W)) ⊆ E(H) := hsubF.trans hinsE
      have heAF : e ∉ A ∪ (F : Set (Set W)) := fun h ↦ h.elim
        (Set.disjoint_right.mp hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self e F)))
        (Finset.mem_coe.not.mpr heF)
      have hih := ih hFE (hdisj.mono_right hsubF)
      have hstep := cycleExcess_union_singleton_supermod hV hu hr
        (Set.union_subset_union_left (F : Set (Set W))
          (Set.inter_subset_left (s := A) (t := D)))
        (Set.union_subset hA hFE) heE heAF
      have hu1 : (A ∩ D) ∪ ((insert e F : Finset (Set W)) : Set (Set W)) =
          ((A ∩ D) ∪ (F : Set (Set W))) ∪ {e} := by
        rw [Finset.coe_insert, ← Set.union_singleton, ← Set.union_assoc]
      have hu2 : A ∪ ((insert e F : Finset (Set W)) : Set (Set W)) =
          (A ∪ (F : Set (Set W))) ∪ {e} := by
        rw [Finset.coe_insert, ← Set.union_singleton, ← Set.union_assoc]
      rw [hu1, hu2]; omega
  have hDA_fin : (D \ A).Finite :=
    ((H.finite_edgeSet_of_finite_vertexSet hV).subset hD).subset Set.sdiff_subset
  have h := key hDA_fin.toFinset
    (by rw [Set.Finite.coe_toFinset]; exact Set.sdiff_subset.trans hD)
    (by rw [Set.Finite.coe_toFinset]; exact Set.disjoint_sdiff_right)
  rw [Set.Finite.coe_toFinset, Set.inter_comm A D, Set.inter_union_sdiff D A,
    Set.union_sdiff_self, Set.inter_comm D A] at h
  exact h

end ExcessRecoveryAndSupermodularity
end Papers.arxiv_1712_07357
