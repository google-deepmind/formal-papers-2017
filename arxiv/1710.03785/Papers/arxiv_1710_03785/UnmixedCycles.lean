module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriko Pitones, Enrique Reyes, Jonathan
   Toledo, "Monomial ideals of weighted oriented graphs", arXiv:1710.03785v1,
   https://arxiv.org/abs/1710.03785v1, DOI: https://doi.org/10.37236/8479. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_1710_03785.MinimalStrong
public import Papers.arxiv_1710_03785.Unmixed
public import Papers.arxiv_1710_03785.VertexCovers
public import Papers.arxiv_1710_03785.WellCoveredGraphs

import Mathlib.Data.Fintype.Card

/-!
# Cycle Characterization of the Minimal-Strong Property and Unmixed Weighted Oriented Cycles

This module formalizes the cycle results of Section 4 (including Figure 1 templates
`D₁, D₂, D₃, D₄`) of Pitones, Reyes, and Toledo, *Monomial ideals of weighted oriented graphs*
(`arXiv:1710.03785v1`), completely under standard Lean axioms:

1. **Sink criterion (Lemma 4.18)**: if every heavy vertex of a loopless weighted digraph is a sink,
   then `(D, w)` has the minimal-strong property.
2. **Long cycles (Lemma 4.19)**: for `n ≥ 6`, a source-normalized weighted oriented `n`-cycle has
   the minimal-strong property if and only if every heavy vertex is a sink.
3. **Figure 1 5-cycle templates (`IsCycleFiveD1`–`IsCycleFiveD4`)**: the four forbidden/exceptional
   weighted oriented 5-cycle configurations from Figure 1.
4. **Combinatorial cycle characterization (Theorem 4.20)**: exact characterization of
   `HasMinimalStrongProperty D w` on oriented `n`-cycles for `n = 3, 4, 5` and of
   `D.toSimpleGraphInclusive.IsWellCovered ∧ HasMinimalStrongProperty D w` for all `n ≥ 3`.

## Source correspondence

- `main.tex` (Section 4, lines 583–721):
  - Lemma 4.18 (`\label{lem1-cycle}`): `hasMinimalStrongProperty_of_heavyVertices_isSink`.
  - Lemma 4.19 (`\label{lem2-cycle}`): `hasMinimalStrongProperty_cycle_iff_of_six_le`.
  - Figure 1 (`\label{fig:1}`): `IsCycleFiveD1`, `IsCycleFiveD2`, `IsCycleFiveD3`, `IsCycleFiveD4`.
  - Theorem 4.20: `hasMinimalStrongProperty_cycle3_iff`, `hasMinimalStrongProperty_cycle4_iff`,
    `hasMinimalStrongProperty_cycle5_iff`, `isWellCovered_and_hasMinimalStrongProperty_cycle_iff`.
-/

public section

namespace Papers.arxiv_1710_03785

open Function

/-! ### Private Cycle-Graph Helpers -/

section CycleHelpers

private theorem cycleGraph_adj_iff_sub_one {n : ℕ} (hn : 3 ≤ n) [NeZero n] {i j : Fin n} :
    (SimpleGraph.cycleGraph n).Adj i j ↔ j = i + 1 ∨ j = i - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [SimpleGraph.cycleGraph_adj]
  constructor
  · rintro (h | h)
    · exact .inr (by rw [← h]; abel)
    · exact .inl (by rw [← h]; abel)
  · rintro (rfl | rfl)
    · exact .inr (by abel)
    · exact .inl (by abel)

private def cycleShiftIso {n : ℕ} (hn : 3 ≤ n) [NeZero n] (a : Fin n) :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n where
  toEquiv := Equiv.addLeft a
  map_rel_iff' := by
    intro i j
    change (SimpleGraph.cycleGraph n).Adj (a + i) (a + j) ↔ (SimpleGraph.cycleGraph n).Adj i j
    rw [cycleGraph_adj_iff_sub_one hn, cycleGraph_adj_iff_sub_one hn]
    constructor
    · rintro (h | h)
      · exact .inl (by
          have : a + j = a + (i + 1) := by simpa [add_assoc] using h
          exact add_left_cancel this)
      · exact .inr (by
          have : a + j = a + (i - 1) := by simpa [add_sub_assoc] using h
          exact add_left_cancel this)
    · rintro (rfl | rfl)
      · exact .inl (by abel)
      · exact .inr (by abel)

private theorem cycleShiftIso_apply {n : ℕ} (hn : 3 ≤ n) [NeZero n] (a i : Fin n) :
    cycleShiftIso hn a i = a + i := rfl

private def cycleReflectIso {n : ℕ} (hn : 3 ≤ n) [NeZero n] (a : Fin n) :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n where
  toEquiv := (Equiv.neg (Fin n)).trans (Equiv.addLeft a)
  map_rel_iff' := by
    intro i j
    change (SimpleGraph.cycleGraph n).Adj (a + -i) (a + -j) ↔ (SimpleGraph.cycleGraph n).Adj i j
    rw [cycleGraph_adj_iff_sub_one hn, cycleGraph_adj_iff_sub_one hn]
    constructor
    · rintro (h | h)
      · refine .inr ?_
        have h' : -j = -i + 1 := add_left_cancel (a := a) (by simpa [add_assoc] using h)
        have h'' := congrArg Neg.neg h'
        simpa [sub_eq_add_neg, add_comm] using h''
      · refine .inl ?_
        have h' : -j = -i - 1 := add_left_cancel (a := a) (by simpa [add_sub_assoc] using h)
        have h'' := congrArg Neg.neg h'
        simpa [sub_eq_add_neg, add_comm] using h''
    · rintro (rfl | rfl)
      · exact .inr (by abel)
      · exact .inl (by abel)

private theorem cycleReflectIso_apply {n : ℕ} (hn : 3 ≤ n) [NeZero n] (a i : Fin n) :
    cycleReflectIso hn a i = a + -i := rfl

private theorem trans_reflect_eq {V : Type*} {D : Digraph V} {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    (φ : SimpleGraph.cycleGraph n ≃g D.toSimpleGraphInclusive) (a i j : Fin n)
    (h : a + -i = j) : ((cycleReflectIso hn a).trans φ) i = φ j := by
  change φ (a + -i) = φ j; rw [h]

private theorem exists_cycle_iso_of_simple_adj {V : Type*} {D : Digraph V} {n : ℕ} (hn : 3 ≤ n)
    [NeZero n] (φ : D.toSimpleGraphInclusive ≃g SimpleGraph.cycleGraph n) {u v : V}
    (huv : D.toSimpleGraphInclusive.Adj u v) (a : Fin n) :
    ∃ ψ : SimpleGraph.cycleGraph n ≃g D.toSimpleGraphInclusive, ψ a = u ∧ ψ (a + 1) = v := by
  have hadj : (SimpleGraph.cycleGraph n).Adj (φ u) (φ v) := φ.map_rel_iff.mpr huv
  rcases (cycleGraph_adj_iff_sub_one hn).mp hadj with hv | hv
  · refine ⟨(cycleShiftIso hn (φ u - a)).trans φ.symm, ?_, ?_⟩
    · change φ.symm ((φ u - a) + a) = u
      simp [sub_add_cancel]
    · change φ.symm ((φ u - a) + (a + 1)) = v
      have h1 : (φ u - a) + (a + 1) = φ v := by rw [hv]; abel
      rw [h1, φ.symm_apply_apply]
  · refine ⟨(cycleReflectIso hn (φ u + a)).trans φ.symm, ?_, ?_⟩
    · change φ.symm ((φ u + a) + -a) = u
      simp
    · change φ.symm ((φ u + a) + -(a + 1)) = v
      have h1 : (φ u + a) + -(a + 1) = φ v := by rw [hv]; abel
      rw [h1, φ.symm_apply_apply]

private theorem cycle_adj_add_one {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i (i + 1) :=
  (cycleGraph_adj_iff_sub_one hn).mpr (.inl rfl)

private theorem cycle_adj_sub_one {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i (i - 1) :=
  (cycleGraph_adj_iff_sub_one hn).mpr (.inr rfl)

private theorem cycle_or_adj_of_iso {V : Type*} {D : Digraph V} {n : ℕ}
    (ψ : SimpleGraph.cycleGraph n ≃g D.toSimpleGraphInclusive) {i j : Fin n}
    (hij : (SimpleGraph.cycleGraph n).Adj i j) : D.Adj (ψ i) (ψ j) ∨ D.Adj (ψ j) (ψ i) :=
  (ψ.map_rel_iff.mpr hij).2

private theorem cycle_mem_neighbors_iff {V : Type*} {D : Digraph V} (hD : D.IsLoopless) {n : ℕ}
    (hn : 3 ≤ n) [NeZero n] (ψ : SimpleGraph.cycleGraph n ≃g D.toSimpleGraphInclusive)
    (i : Fin n) (x : V) :
    x ∈ neighborhood D (ψ i) ↔ x = ψ (i + 1) ∨ x = ψ (i - 1) := by
  rw [neighborhood_eq_neighborSet hD, SimpleGraph.mem_neighborSet]
  conv_lhs => rw [← ψ.apply_symm_apply x]
  rw [ψ.map_rel_iff, cycleGraph_adj_iff_sub_one hn]
  constructor
  · rintro (h | h)
    · exact .inl (by rw [← h, ψ.apply_symm_apply])
    · exact .inr (by rw [← h, ψ.apply_symm_apply])
  · rintro (rfl | rfl)
    · exact .inl (ψ.symm_apply_apply _)
    · exact .inr (ψ.symm_apply_apply _)

private theorem cycle_adj_sub_one_of_adj_add_one {V : Type*} {D : Digraph V} (hD : D.IsOriented)
    {w : V → ℕ} (hnorm : IsSourceNormalized D w) {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    (ψ : SimpleGraph.cycleGraph n ≃g D.toSimpleGraphInclusive) {i : Fin n}
    (hw : w (ψ i) ≠ 1) (hadj : D.Adj (ψ i) (ψ (i + 1))) : D.Adj (ψ (i - 1)) (ψ i) := by
  obtain ⟨u, hui⟩ := hnorm.exists_adj_of_mem_heavyVertices (mem_heavyVertices_iff.mpr hw)
  have hmem : u ∈ neighborhood D (ψ i) := mem_neighborhood_iff.mpr (.inr hui)
  rcases (cycle_mem_neighbors_iff hD.isLoopless hn ψ i u).mp hmem with rfl | rfl
  · exact (hD hadj hui).elim
  · exact hui

private theorem cycle_adj_add_one_of_adj_sub_one {V : Type*} {D : Digraph V} (hD : D.IsOriented)
    {w : V → ℕ} (hnorm : IsSourceNormalized D w) {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    (ψ : SimpleGraph.cycleGraph n ≃g D.toSimpleGraphInclusive) {i : Fin n}
    (hw : w (ψ i) ≠ 1) (hadj : D.Adj (ψ i) (ψ (i - 1))) : D.Adj (ψ (i + 1)) (ψ i) := by
  obtain ⟨u, hui⟩ := hnorm.exists_adj_of_mem_heavyVertices (mem_heavyVertices_iff.mpr hw)
  have hmem : u ∈ neighborhood D (ψ i) := mem_neighborhood_iff.mpr (.inr hui)
  rcases (cycle_mem_neighbors_iff hD.isLoopless hn ψ i u).mp hmem with rfl | rfl
  · exact hui
  · exact (hD hadj hui).elim

private theorem cycle_mem_coverL2_of_sub {V : Type*} {D : Digraph V} (hD : D.IsOriented) {n : ℕ}
    (hn : 3 ≤ n) [NeZero n] (ψ : SimpleGraph.cycleGraph n ≃g D.toSimpleGraphInclusive)
    {C : Set V} {i : Fin n} (hi : ψ i ∈ C) (hp : ψ (i + 1) ∈ C) (hm : ψ (i - 1) ∉ C)
    (hin : D.Adj (ψ (i - 1)) (ψ i)) : ψ i ∈ coverL2 D C := by
  rw [mem_coverL2_iff]
  refine ⟨hi, fun y hiy ↦ ?_, ψ (i - 1), hin, hm⟩
  have hmem : y ∈ neighborhood D (ψ i) := mem_neighborhood_iff.mpr (.inl hiy)
  rcases (cycle_mem_neighbors_iff hD.isLoopless hn ψ i y).mp hmem with rfl | rfl
  · exact hp
  · exact (hD hin hiy).elim

private theorem cycle_mem_coverL2_of_add {V : Type*} {D : Digraph V} (hD : D.IsOriented) {n : ℕ}
    (hn : 3 ≤ n) [NeZero n] (ψ : SimpleGraph.cycleGraph n ≃g D.toSimpleGraphInclusive)
    {C : Set V} {i : Fin n} (hi : ψ i ∈ C) (hm : ψ (i - 1) ∈ C) (hp : ψ (i + 1) ∉ C)
    (hin : D.Adj (ψ (i + 1)) (ψ i)) : ψ i ∈ coverL2 D C := by
  rw [mem_coverL2_iff]
  refine ⟨hi, fun y hiy ↦ ?_, ψ (i + 1), hin, hp⟩
  have hmem : y ∈ neighborhood D (ψ i) := mem_neighborhood_iff.mpr (.inl hiy)
  rcases (cycle_mem_neighbors_iff hD.isLoopless hn ψ i y).mp hmem with rfl | rfl
  · exact (hD hin hiy).elim
  · exact hm

private theorem isVertexCover_compl_singleton {V : Type*} {D : Digraph V} (hD : D.IsLoopless)
    (x : V) : IsVertexCover D ({x}ᶜ) := by
  rw [isVertexCover_iff]
  intro u v huv
  by_cases hu : u = x
  · subst hu; exact .inr (fun hv ↦ hD u (hv ▸ huv))
  · exact .inl hu

private theorem cycle_mem_coverL3_iff {V : Type*} {D : Digraph V} (hD : D.IsLoopless) {n : ℕ}
    (hn : 3 ≤ n) [NeZero n] (ψ : SimpleGraph.cycleGraph n ≃g D.toSimpleGraphInclusive)
    {C : Set V} {i : Fin n} :
    ψ i ∈ coverL3 D C ↔ ψ i ∈ C ∧ ψ (i + 1) ∈ C ∧ ψ (i - 1) ∈ C := by
  rw [coverL3_eq, Set.mem_sep_iff]
  refine and_congr_right fun _ ↦ ⟨fun hsub ↦ ⟨?_, ?_⟩, fun ⟨hp, hm⟩ x hx ↦ ?_⟩
  · exact hsub ((cycle_mem_neighbors_iff hD hn ψ i _).mpr (.inl rfl))
  · exact hsub ((cycle_mem_neighbors_iff hD hn ψ i _).mpr (.inr rfl))
  · rcases (cycle_mem_neighbors_iff hD hn ψ i x).mp hx with rfl | rfl
    · exact hp
    · exact hm

end CycleHelpers

/-! ### Section 1: Lemmas 4.18 and 4.19 -/

section Lemmas

/-- **Lemma 4.18** (`\label{lem1-cycle}`): if every heavy vertex of a loopless weighted digraph
`D` is a sink, then `(D, w)` has the minimal-strong property. -/
theorem hasMinimalStrongProperty_of_heavyVertices_isSink {V : Type*} {D : Digraph V}
    (hD : D.IsLoopless) {w : V → ℕ} (hsink : ∀ x ∈ heavyVertices w, D.IsSink x) :
    HasMinimalStrongProperty D w := by
  rw [hasMinimalStrongProperty_iff_coverL3_empty hD]
  intro C hC
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨z, hzy, _, hzw⟩ := (isStrongVertexCover_iff.mp hC).2 y hy
  exact hsink z hzw y hzy

/-- **Lemma 4.19** (`\label{lem2-cycle}`): for `n ≥ 6`, a source-normalized weighted oriented
`n`-cycle has the minimal-strong property if and only if every heavy vertex is a sink. -/
theorem hasMinimalStrongProperty_cycle_iff_of_six_le {V : Type*} {D : Digraph V}
    (hD : D.IsOriented) {w : V → ℕ} (hnorm : IsSourceNormalized D w) {n : ℕ} (hn : 6 ≤ n)
    (hiso : Nonempty (D.toSimpleGraphInclusive ≃g SimpleGraph.cycleGraph n)) :
    HasMinimalStrongProperty D w ↔ ∀ x ∈ heavyVertices w, D.IsSink x := by
  refine ⟨fun hMS ↦ ?_, hasMinimalStrongProperty_of_heavyVertices_isSink hD.isLoopless⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨z, hzw, hnsink⟩ := hnot
  rw [Digraph.isSink_iff] at hnsink
  push Not at hnsink
  obtain ⟨y, hzy⟩ := hnsink
  obtain ⟨φ⟩ := hiso
  have : NeZero n := ⟨by omega⟩
  have h3 : 3 ≤ n := by omega
  have hneg1 : (-1 : Fin n).val = n - 1 := by
    have h : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
      apply Fin.ext; simp [Fin.val_add, show n - 1 + 1 = n by omega]
    have h' : (-1 : Fin n) = ⟨n - 1, by omega⟩ := (eq_neg_of_add_eq_zero_left h).symm
    rw [h']
  have hsub_val : ∀ i : Fin n, (i - 1).val = if i.val = 0 then n - 1 else i.val - 1 := by
    intro i
    split_ifs with h0
    · have : i = 0 := Fin.ext h0
      rw [this, zero_sub, hneg1]
    · have h : (⟨i.val - 1, by omega⟩ : Fin n) + 1 = i := by
        apply Fin.ext
        simp [Fin.val_add, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
      have h' : i - 1 = ⟨i.val - 1, by omega⟩ :=
        calc i - 1 = (⟨i.val - 1, by omega⟩ + 1) - 1 := by rw [h]
          _ = ⟨i.val - 1, by omega⟩ := by abel
      rw [h']
  have hadd_val : ∀ i : Fin n, (i + 1).val = if i.val = n - 1 then 0 else i.val + 1 := by
    intro i
    split_ifs with hlast
    · simp [Fin.val_add, hlast, show n - 1 + 1 = n by omega]
    · simp [Fin.val_add, Nat.mod_eq_of_lt (show i.val + 1 < n by omega)]
  have hyz_s : D.toSimpleGraphInclusive.Adj y z := ⟨(hD.isLoopless.ne_of_adj hzy).symm, .inr hzy⟩
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let v3 : Fin n := ⟨3, by omega⟩
  have hv1_add : v1 + 1 = v2 := by
    apply Fin.ext; simp [v1, v2, Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n)]
  have hv2_add : v2 + 1 = v3 := by
    apply Fin.ext; simp [v2, v3, Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < n)]
  have hv2_sub : v2 - 1 = v1 := by rw [← hv1_add]; abel
  have hv1_sub : v1 - 1 = v0 := by
    have h01 : v0 + 1 = v1 := by
      apply Fin.ext; simp [v0, v1, Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [← h01]; abel
  obtain ⟨ψ, hψ1, hψ2'⟩ := exists_cycle_iso_of_simple_adj h3 φ hyz_s v1
  have hψ2 : ψ v2 = z := by rwa [← hv1_add]
  have h21 : D.Adj (ψ v2) (ψ v1) := by rw [hψ2, hψ1]; exact hzy
  have hw2 : w (ψ v2) ≠ 1 := by rw [hψ2]; exact mem_heavyVertices_iff.mp hzw
  have h32 : D.Adj (ψ v3) (ψ v2) := by
    rw [← hv2_add]
    exact cycle_adj_add_one_of_adj_sub_one hD hnorm h3 ψ hw2 (by rwa [hv2_sub])
  let S : Set (Fin n) :=
    if n % 2 = 0 then {i : Fin n | i.val % 2 = 0 ∨ i.val = 1}
    else {i : Fin n | (i.val % 2 = 0 ∧ i.val < n - 1) ∨ i.val = 1 ∨ i.val = n - 2}
  let C : Set V := ψ '' S
  have hmemC : ∀ i : Fin n, ψ i ∈ C ↔ i ∈ S := fun i ↦ ψ.injective.mem_set_image
  have h0S : v0 ∈ S := by dsimp [S, v0]; split_ifs <;> simp; omega
  have h1S : v1 ∈ S := by dsimp [S, v1]; split_ifs <;> simp
  have h2S : v2 ∈ S := by dsimp [S, v2]; split_ifs <;> simp; omega
  have h3S : v3 ∉ S := by dsimp [S, v3]; split_ifs <;> simp; omega
  have hS_cov : ∀ i j : Fin n, (SimpleGraph.cycleGraph n).Adj i j → i ∈ S ∨ j ∈ S := by
    intro i j hij
    have hval : i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val = n - 1) ∨ (j.val = 0 ∧ i.val = n - 1) := by
      have hi_lt := i.isLt
      rcases (cycleGraph_adj_iff_sub_one h3).mp hij with rfl | rfl
      · have hp := hadd_val i
        split_ifs at hp <;> omega
      · have hm := hsub_val i
        split_ifs at hm <;> omega
    dsimp [S]
    split_ifs with heven <;> simp only [Set.mem_ofPred_eq] <;> omega
  have hC_cov : IsVertexCover D C := by
    rw [isVertexCover_iff]
    intro u v huv
    have hadj : (SimpleGraph.cycleGraph n).Adj (ψ.symm u) (ψ.symm v) :=
      ψ.symm.map_rel_iff.mpr ⟨hD.isLoopless.ne_of_adj huv, .inl huv⟩
    rcases hS_cov _ _ hadj with hu | hv
    · exact .inl ⟨ψ.symm u, hu, ψ.apply_symm_apply u⟩
    · exact .inr ⟨ψ.symm v, hv, ψ.apply_symm_apply v⟩
  have hL3_sub : ∀ x ∈ coverL3 D C, x = ψ v1 := by
    intro x hx
    obtain ⟨i, rfl⟩ := ψ.surjective x
    rw [cycle_mem_coverL3_iff hD.isLoopless h3 ψ, hmemC, hmemC, hmemC] at hx
    rcases hx with ⟨hiS, hipS, himS⟩
    by_contra hne
    have hi1 : i.val ≠ 1 := fun heq ↦ hne (congrArg ψ (Fin.ext heq))
    have hi_lt := i.isLt
    dsimp [S] at hiS hipS himS
    split_ifs at hiS hipS himS <;>
      simp only [Set.mem_ofPred_eq, hadd_val, hsub_val] at hiS hipS himS <;>
      split_ifs at hipS himS <;> omega
  have hC_strong : IsStrongVertexCover D w C := by
    rw [isStrongVertexCover_iff]
    refine ⟨hC_cov, fun x hx ↦ ?_⟩
    rw [hL3_sub x hx]
    refine ⟨ψ v2, h21, .inl ?_, mem_heavyVertices_iff.mpr hw2⟩
    exact cycle_mem_coverL2_of_add hD h3 ψ ((hmemC v2).mpr h2S)
      (by rw [hv2_sub, hmemC]; exact h1S)
      (by rw [hv2_add, hmemC]; exact h3S)
      (by rwa [hv2_add])
  have h1L3 : ψ v1 ∈ coverL3 D C := by
    rw [cycle_mem_coverL3_iff hD.isLoopless h3 ψ, hv1_add, hv1_sub, hmemC, hmemC, hmemC]
    exact ⟨h1S, h2S, h0S⟩
  have hempty := (hasMinimalStrongProperty_iff_coverL3_empty hD.isLoopless).mp hMS C hC_strong
  rw [hempty] at h1L3
  exact h1L3

end Lemmas

/-! ### Section 2: Figure 1 Weighted Oriented 5-Cycle Templates -/

section FigureOne
variable {V : Type*}

/-- Template $D_1$ of Figure 1 (`\label{fig:1}`): a weighted oriented 5-cycle with arcs
`1 → 0`, `4 → 0`, `3 → 4`, `3 → 2`, `2 → 1` and heavy vertices `{2, 4}` (in 0-based `Fin 5`
indexing corresponding to `x₁, x₂, x₃, x₄, x₅`). -/
def IsCycleFiveD1 (D : Digraph V) (w : V → ℕ) : Prop :=
  ∃ φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
    D.Adj (φ 1) (φ 0) ∧ D.Adj (φ 4) (φ 0) ∧ D.Adj (φ 3) (φ 4) ∧
    D.Adj (φ 3) (φ 2) ∧ D.Adj (φ 2) (φ 1) ∧
    w (φ 0) = 1 ∧ w (φ 1) = 1 ∧ w (φ 2) ≠ 1 ∧ w (φ 3) = 1 ∧ w (φ 4) ≠ 1

/-- Definitional unfolding of `IsCycleFiveD1`. -/
lemma isCycleFiveD1_def (D : Digraph V) (w : V → ℕ) :
    IsCycleFiveD1 D w =
      ∃ φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
        D.Adj (φ 1) (φ 0) ∧ D.Adj (φ 4) (φ 0) ∧ D.Adj (φ 3) (φ 4) ∧
        D.Adj (φ 3) (φ 2) ∧ D.Adj (φ 2) (φ 1) ∧
        w (φ 0) = 1 ∧ w (φ 1) = 1 ∧ w (φ 2) ≠ 1 ∧ w (φ 3) = 1 ∧ w (φ 4) ≠ 1 := by rfl

/-- Characterization of `IsCycleFiveD1`. -/
@[grind =] theorem isCycleFiveD1_iff {D : Digraph V} {w : V → ℕ} :
    IsCycleFiveD1 D w ↔
      ∃ φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
        D.Adj (φ 1) (φ 0) ∧ D.Adj (φ 4) (φ 0) ∧ D.Adj (φ 3) (φ 4) ∧
        D.Adj (φ 3) (φ 2) ∧ D.Adj (φ 2) (φ 1) ∧
        w (φ 0) = 1 ∧ w (φ 1) = 1 ∧ w (φ 2) ≠ 1 ∧ w (φ 3) = 1 ∧ w (φ 4) ≠ 1 := by rfl

/-- Template $D_2$ of Figure 1 (`\label{fig:1}`): a weighted oriented 5-cycle with required arcs
`0 → 4`, `1 → 0`, `2 → 1` (edges `{4, 3}` and `{3, 2}` arbitrarily oriented) and heavy vertices
`{0, 1}`. -/
def IsCycleFiveD2 (D : Digraph V) (w : V → ℕ) : Prop :=
  ∃ φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
    D.Adj (φ 0) (φ 4) ∧ D.Adj (φ 1) (φ 0) ∧ D.Adj (φ 2) (φ 1) ∧
    w (φ 0) ≠ 1 ∧ w (φ 1) ≠ 1 ∧ w (φ 2) = 1 ∧ w (φ 3) = 1 ∧ w (φ 4) = 1

/-- Definitional unfolding of `IsCycleFiveD2`. -/
lemma isCycleFiveD2_def (D : Digraph V) (w : V → ℕ) :
    IsCycleFiveD2 D w =
      ∃ φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
        D.Adj (φ 0) (φ 4) ∧ D.Adj (φ 1) (φ 0) ∧ D.Adj (φ 2) (φ 1) ∧
        w (φ 0) ≠ 1 ∧ w (φ 1) ≠ 1 ∧ w (φ 2) = 1 ∧ w (φ 3) = 1 ∧ w (φ 4) = 1 := by rfl

/-- Characterization of `IsCycleFiveD2`. -/
@[grind =] theorem isCycleFiveD2_iff {D : Digraph V} {w : V → ℕ} :
    IsCycleFiveD2 D w ↔
      ∃ φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
        D.Adj (φ 0) (φ 4) ∧ D.Adj (φ 1) (φ 0) ∧ D.Adj (φ 2) (φ 1) ∧
        w (φ 0) ≠ 1 ∧ w (φ 1) ≠ 1 ∧ w (φ 2) = 1 ∧ w (φ 3) = 1 ∧ w (φ 4) = 1 := by rfl

/-- Template $D_3$ of Figure 1 (`\label{fig:1}`): a weighted oriented 5-cycle with required arcs
`0 → 4`, `4 → 3`, `3 → 2` (edges `{1, 0}` and `{2, 1}` arbitrarily oriented) and heavy vertices
`{2, 3, 4}`. -/
def IsCycleFiveD3 (D : Digraph V) (w : V → ℕ) : Prop :=
  ∃ φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
    D.Adj (φ 0) (φ 4) ∧ D.Adj (φ 4) (φ 3) ∧ D.Adj (φ 3) (φ 2) ∧
    w (φ 0) = 1 ∧ w (φ 1) = 1 ∧ w (φ 2) ≠ 1 ∧ w (φ 3) ≠ 1 ∧ w (φ 4) ≠ 1

/-- Definitional unfolding of `IsCycleFiveD3`. -/
lemma isCycleFiveD3_def (D : Digraph V) (w : V → ℕ) :
    IsCycleFiveD3 D w =
      ∃ φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
        D.Adj (φ 0) (φ 4) ∧ D.Adj (φ 4) (φ 3) ∧ D.Adj (φ 3) (φ 2) ∧
        w (φ 0) = 1 ∧ w (φ 1) = 1 ∧ w (φ 2) ≠ 1 ∧ w (φ 3) ≠ 1 ∧ w (φ 4) ≠ 1 := by rfl

/-- Characterization of `IsCycleFiveD3`. -/
@[grind =] theorem isCycleFiveD3_iff {D : Digraph V} {w : V → ℕ} :
    IsCycleFiveD3 D w ↔
      ∃ φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
        D.Adj (φ 0) (φ 4) ∧ D.Adj (φ 4) (φ 3) ∧ D.Adj (φ 3) (φ 2) ∧
        w (φ 0) = 1 ∧ w (φ 1) = 1 ∧ w (φ 2) ≠ 1 ∧ w (φ 3) ≠ 1 ∧ w (φ 4) ≠ 1 := by rfl

/-- Template $D_4$ of Figure 1 (`\label{fig:1}`): a weighted oriented 5-cycle with required arcs
`0 → 1`, `1 → 2`, `3 → 2`, `3 → 4` (edge `{4, 0}` arbitrarily oriented) and heavy vertices
`{1, 2, 4}`. -/
def IsCycleFiveD4 (D : Digraph V) (w : V → ℕ) : Prop :=
  ∃ φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
    D.Adj (φ 0) (φ 1) ∧ D.Adj (φ 1) (φ 2) ∧ D.Adj (φ 3) (φ 2) ∧ D.Adj (φ 3) (φ 4) ∧
    w (φ 0) = 1 ∧ w (φ 1) ≠ 1 ∧ w (φ 2) ≠ 1 ∧ w (φ 3) = 1 ∧ w (φ 4) ≠ 1

/-- Definitional unfolding of `IsCycleFiveD4`. -/
lemma isCycleFiveD4_def (D : Digraph V) (w : V → ℕ) :
    IsCycleFiveD4 D w =
      ∃ φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
        D.Adj (φ 0) (φ 1) ∧ D.Adj (φ 1) (φ 2) ∧ D.Adj (φ 3) (φ 2) ∧ D.Adj (φ 3) (φ 4) ∧
        w (φ 0) = 1 ∧ w (φ 1) ≠ 1 ∧ w (φ 2) ≠ 1 ∧ w (φ 3) = 1 ∧ w (φ 4) ≠ 1 := by rfl

/-- Characterization of `IsCycleFiveD4`. -/
@[grind =] theorem isCycleFiveD4_iff {D : Digraph V} {w : V → ℕ} :
    IsCycleFiveD4 D w ↔
      ∃ φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
        D.Adj (φ 0) (φ 1) ∧ D.Adj (φ 1) (φ 2) ∧ D.Adj (φ 3) (φ 2) ∧ D.Adj (φ 3) (φ 4) ∧
        w (φ 0) = 1 ∧ w (φ 1) ≠ 1 ∧ w (φ 2) ≠ 1 ∧ w (φ 3) = 1 ∧ w (φ 4) ≠ 1 := by rfl

end FigureOne

/-! ### Section 3: Minimal-Strong Property on 3-, 4-, and 5-Cycles and Theorem 4.20 -/

section SmallCycles

/-- On a source-normalized weighted oriented 3-cycle, the minimal-strong property holds if and only
if at least one vertex has weight `1`. -/
theorem hasMinimalStrongProperty_cycle3_iff {V : Type*} {D : Digraph V} (hD : D.IsOriented)
    {w : V → ℕ} (hnorm : IsSourceNormalized D w)
    (hiso : Nonempty (D.toSimpleGraphInclusive ≃g SimpleGraph.cycleGraph 3)) :
    HasMinimalStrongProperty D w ↔ ∃ x : V, w x = 1 := by
  obtain ⟨φ⟩ := hiso
  have : Nonempty V := ⟨φ.symm 0⟩
  constructor
  · intro hMS
    by_contra h
    push Not at h
    have hheavy : heavyVertices w = Set.univ := by ext x; simp [h x]
    exact not_hasMinimalStrongProperty_of_heavyVertices_eq_univ hD.isLoopless hnorm hheavy hMS
  · rintro ⟨x₀, hx₀⟩
    rw [hasMinimalStrongProperty_iff_coverL3_empty hD.isLoopless]
    intro C hC
    by_cases hU : C = Set.univ
    · subst hU
      have huniv := (isStrongVertexCover_univ_iff D w).mp hC
      let a : V := φ.symm (φ x₀ + 1)
      let b : V := φ.symm (φ x₀ + 2)
      have ha_ne : a ≠ x₀ := fun h ↦ by
        have h' := congrArg φ h; simp only [a, φ.apply_symm_apply] at h'
        have : (1 : Fin 3) = 0 := by simpa using congrArg (· - φ x₀) h'
        exact absurd this (by decide)
      have hb_ne : b ≠ x₀ := fun h ↦ by
        have h' := congrArg φ h; simp only [b, φ.apply_symm_apply] at h'
        have : (2 : Fin 3) = 0 := by simpa using congrArg (· - φ x₀) h'
        exact absurd this (by decide)
      have htri : ∀ u : V, u = x₀ ∨ u = a ∨ u = b := fun u ↦ by
        have h3 : φ u - φ x₀ = 0 ∨ φ u - φ x₀ = 1 ∨ φ u - φ x₀ = 2 := by
          generalize φ u - φ x₀ = t; fin_cases t <;> simp
        rcases h3 with h | h | h
        · left; exact φ.injective (sub_eq_zero.mp h)
        · right; left; exact φ.injective (by simp [a, eq_add_of_sub_eq' h])
        · right; right; exact φ.injective (by simp [b, eq_add_of_sub_eq' h])
      obtain ⟨u, hua', huw'⟩ := huniv a
      have hua : D.Adj u a := by simpa [Digraph.inNeighborSet_def] using hua'
      have huw : w u ≠ 1 := mem_heavyVertices_iff.mp huw'
      have hub : u = b := by
        rcases htri u with rfl | rfl | rfl
        · exact (huw hx₀).elim
        · exact (hD.isLoopless a hua).elim
        · rfl
      subst hub
      obtain ⟨v, hvb', hvw'⟩ := huniv b
      have hvb : D.Adj v b := by simpa [Digraph.inNeighborSet_def] using hvb'
      have hvw : w v ≠ 1 := mem_heavyVertices_iff.mp hvw'
      have hva : v = a := by
        rcases htri v with rfl | rfl | rfl
        · exact (hvw hx₀).elim
        · rfl
        · exact (hD.isLoopless b hvb).elim
      subst hva
      exact (hD hua hvb).elim
    · have hne : Cᶜ.Nonempty := Set.nonempty_compl.mpr hU
      obtain ⟨z, hzC⟩ := hne
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      rw [coverL3_eq, Set.mem_sep_iff] at hy
      have hyz : y ≠ z := fun h ↦ hzC (h ▸ hy.1)
      have hadj3 : (SimpleGraph.cycleGraph 3).Adj (φ y) (φ z) := by
        have hne' : φ y ≠ φ z := fun h ↦ hyz (φ.injective h)
        rw [cycleGraph_adj_iff_sub_one (by omega)]
        revert hne'; generalize φ y = i; generalize φ z = j
        decide +revert
      have hz_nbhd : z ∈ neighborhood D y := by
        rw [neighborhood_eq_neighborSet hD.isLoopless, SimpleGraph.mem_neighborSet]
        exact φ.map_rel_iff.mp hadj3
      exact hzC (hy.2 hz_nbhd)

/-- On a source-normalized weighted oriented 4-cycle, the minimal-strong property holds if and only
if every heavy vertex is a sink. -/
theorem hasMinimalStrongProperty_cycle4_iff {V : Type*} {D : Digraph V} (hD : D.IsOriented)
    {w : V → ℕ} (hnorm : IsSourceNormalized D w)
    (hiso : Nonempty (D.toSimpleGraphInclusive ≃g SimpleGraph.cycleGraph 4)) :
    HasMinimalStrongProperty D w ↔ ∀ x ∈ heavyVertices w, D.IsSink x := by
  refine ⟨fun hMS ↦ ?_, hasMinimalStrongProperty_of_heavyVertices_isSink hD.isLoopless⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨z, hzw, hnsink⟩ := hnot
  rw [Digraph.isSink_iff] at hnsink
  push Not at hnsink
  obtain ⟨y, hzy⟩ := hnsink
  obtain ⟨φ⟩ := hiso
  have hzy_s : D.toSimpleGraphInclusive.Adj z y := ⟨hD.isLoopless.ne_of_adj hzy, .inl hzy⟩
  obtain ⟨ψ, hψ0, hψ1⟩ := exists_cycle_iso_of_simple_adj (by omega) φ hzy_s (0 : Fin 4)
  have hψ1' : ψ 1 = y := by simpa using hψ1
  have h01 : D.Adj (ψ 0) (ψ 1) := by rw [hψ0, hψ1']; exact hzy
  have hw0 : w (ψ 0) ≠ 1 := by rw [hψ0]; exact mem_heavyVertices_iff.mp hzw
  have h30 : D.Adj (ψ 3) (ψ 0) :=
    cycle_adj_sub_one_of_adj_add_one hD hnorm (by omega) ψ hw0 h01
  let C : Set V := ({ψ 3}ᶜ)
  have hC_cov : IsVertexCover D C := isVertexCover_compl_singleton hD.isLoopless (ψ 3)
  have hL3_sub : ∀ x ∈ coverL3 D C, x = ψ 1 := by
    intro x hx
    obtain ⟨i, rfl⟩ := ψ.surjective x
    rw [cycle_mem_coverL3_iff hD.isLoopless (by omega) ψ] at hx
    rcases hx with ⟨hi, hip, him⟩
    simp only [C, Set.mem_compl_iff, Set.mem_singleton_iff, ψ.injective.eq_iff] at hi hip him
    have hi1 : i = 1 := by
      revert hi hip him; decide +revert
    rw [hi1]
  have h0_L2 : ψ 0 ∈ coverL2 D C :=
    cycle_mem_coverL2_of_sub hD (by omega) ψ
      (by simp [C, ψ.injective.eq_iff]) (by simp [C, ψ.injective.eq_iff])
      (by simp only [C, Set.mem_compl_iff, Set.mem_singleton_iff, not_not, ψ.injective.eq_iff]
          decide) h30
  have hC_strong : IsStrongVertexCover D w C := by
    rw [isStrongVertexCover_iff]
    refine ⟨hC_cov, fun x hx ↦ ?_⟩
    rw [hL3_sub x hx]
    exact ⟨ψ 0, h01, .inl h0_L2, mem_heavyVertices_iff.mpr hw0⟩
  have h1_L3 : ψ 1 ∈ coverL3 D C := by
    rw [cycle_mem_coverL3_iff hD.isLoopless (by omega) ψ]
    simp [C, ψ.injective.eq_iff]
  have hempty := (hasMinimalStrongProperty_iff_coverL3_empty hD.isLoopless).mp hMS C hC_strong
  rw [hempty] at h1_L3
  exact h1_L3

private theorem coverL3_compl_singleton_cycle5 {V : Type*} {D : Digraph V} (hD : D.IsLoopless)
    (φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive) (k : Fin 5) :
    coverL3 D ({φ k}ᶜ) = {φ (k + 2), φ (k + 3)} := by
  ext x
  obtain ⟨i, rfl⟩ := φ.surjective x
  rw [cycle_mem_coverL3_iff hD (by omega) φ]
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff, φ.injective.eq_iff]
  fin_cases k <;> fin_cases i <;> decide

private theorem not_hasMinimalStrongProperty_cycle5_iff {V : Type*} {D : Digraph V}
    (hD : D.IsLoopless) {w : V → ℕ}
    (φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive) :
    ¬ HasMinimalStrongProperty D w ↔
      IsStrongVertexCover D w Set.univ ∨ ∃ k : Fin 5, IsStrongVertexCover D w ({φ k}ᶜ) := by
  have : Nonempty V := ⟨φ 0⟩
  constructor
  · intro hnot
    rw [hasMinimalStrongProperty_iff_coverL3_empty hD] at hnot
    push Not at hnot
    obtain ⟨C, hC, hL3ne⟩ := hnot
    by_cases hU : C = Set.univ
    · exact .inl (hU ▸ hC)
    · right
      obtain ⟨x, hxC⟩ := Set.nonempty_compl.mpr hU
      let k : Fin 5 := φ.symm x
      have hkC : φ k ∉ C := by simpa [k] using hxC
      refine ⟨k, ?_⟩
      have hCeq : C = ({φ k}ᶜ) := by
        ext y
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        refine ⟨fun hy heq ↦ hkC (heq ▸ hy), fun hne ↦ ?_⟩
        by_contra hyC
        let j : Fin 5 := φ.symm y
        have hjC : φ j ∉ C := by simpa [j] using hyC
        have hjk : j ≠ k := fun h ↦ hne (by rw [← φ.apply_symm_apply y, show φ.symm y = j from rfl,
          h])
        have hnotadj : ¬ (SimpleGraph.cycleGraph 5).Adj j k := fun hadj ↦ by
          rcases cycle_or_adj_of_iso φ hadj with h | h
          · exact (isVertexCover_iff.mp hC.isVertexCover h).elim hjC hkC
          · exact (isVertexCover_iff.mp hC.isVertexCover h).elim hkC hjC
        have hL3empty : coverL3 D C = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro z hz
          obtain ⟨i, rfl⟩ := φ.surjective z
          rw [cycle_mem_coverL3_iff hD (by omega) φ] at hz
          have hpair_all : ∀ a b c : Fin 5, b ≠ a → ¬ (a = b + 1 ∨ a = b - 1) →
              c = a ∨ c + 1 = a ∨ c - 1 = a ∨ c = b ∨ c + 1 = b ∨ c - 1 = b := by decide
          rcases hpair_all k j i hjk ((cycleGraph_adj_iff_sub_one (by omega)).not.mp hnotadj) with
            rfl | h | h | rfl | h | h
          · exact hkC hz.1
          · exact hkC (h ▸ hz.2.1)
          · exact hkC (h ▸ hz.2.2)
          · exact hjC hz.1
          · exact hjC (h ▸ hz.2.1)
          · exact hjC (h ▸ hz.2.2)
        exact hL3ne.ne_empty hL3empty
      rwa [← hCeq]
  · rintro (hU | ⟨k, hk⟩)
    · exact not_hasMinimalStrongProperty_of_isStrongVertexCover_univ hD hU
    · intro hMS
      have hempty := (hasMinimalStrongProperty_iff_coverL3_empty hD).mp hMS _ hk
      rw [coverL3_compl_singleton_cycle5 hD φ k] at hempty
      exact (Set.insert_nonempty _ _).ne_empty hempty

private theorem not_isCycleFiveD1_of_hasMinimalStrong {V : Type*} {D : Digraph V}
    (hD : D.IsOriented) {w : V → ℕ} (hMS : HasMinimalStrongProperty D w) :
    ¬ IsCycleFiveD1 D w := by
  rintro ⟨φ, h10, h40, h34, h32, h21, _, _, hw2, _, hw4⟩
  have hS : IsStrongVertexCover D w ({φ 3}ᶜ) := by
    rw [isStrongVertexCover_iff]
    refine ⟨isVertexCover_compl_singleton hD.isLoopless (φ 3), fun x hx ↦ ?_⟩
    rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ 3] at hx
    rcases hx with rfl | rfl
    · refine ⟨φ 4, h40, .inl ?_, mem_heavyVertices_iff.mpr hw4⟩
      exact cycle_mem_coverL2_of_sub hD (by omega) φ
        (by simp [φ.injective.eq_iff]) (by simp [φ.injective.eq_iff]) (by simp) h34
    · refine ⟨φ 2, h21, .inl ?_, mem_heavyVertices_iff.mpr hw2⟩
      exact cycle_mem_coverL2_of_add hD (by omega) φ
        (by simp [φ.injective.eq_iff]) (by simp [φ.injective.eq_iff]) (by simp) h32
  exact (not_hasMinimalStrongProperty_cycle5_iff hD.isLoopless φ).mpr (.inr ⟨3, hS⟩) hMS

private theorem not_isCycleFiveD2_of_hasMinimalStrong {V : Type*} {D : Digraph V}
    (hD : D.IsOriented) {w : V → ℕ} (hMS : HasMinimalStrongProperty D w) :
    ¬ IsCycleFiveD2 D w := by
  rintro ⟨φ, h04, h10, h21, hw0, hw1, _, _, _⟩
  have hS : IsStrongVertexCover D w ({φ 2}ᶜ) := by
    rw [isStrongVertexCover_iff]
    refine ⟨isVertexCover_compl_singleton hD.isLoopless (φ 2), fun x hx ↦ ?_⟩
    rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ 2] at hx
    rcases hx with rfl | rfl
    · refine ⟨φ 0, h04, .inr ?_, mem_heavyVertices_iff.mpr hw0⟩
      rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ 2]; exact .inr rfl
    · refine ⟨φ 1, h10, .inl ?_, mem_heavyVertices_iff.mpr hw1⟩
      exact cycle_mem_coverL2_of_add hD (by omega) φ
        (by simp [φ.injective.eq_iff]) (by simp [φ.injective.eq_iff]) (by simp) h21
  exact (not_hasMinimalStrongProperty_cycle5_iff hD.isLoopless φ).mpr (.inr ⟨2, hS⟩) hMS

private theorem not_isCycleFiveD3_of_hasMinimalStrong {V : Type*} {D : Digraph V}
    (hD : D.IsOriented) {w : V → ℕ} (hMS : HasMinimalStrongProperty D w) :
    ¬ IsCycleFiveD3 D w := by
  rintro ⟨φ, h04, h43, h32, _, _, _, hw3, hw4⟩
  have hS : IsStrongVertexCover D w ({φ 0}ᶜ) := by
    rw [isStrongVertexCover_iff]
    refine ⟨isVertexCover_compl_singleton hD.isLoopless (φ 0), fun x hx ↦ ?_⟩
    rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ 0] at hx
    rcases hx with rfl | rfl
    · refine ⟨φ 3, h32, .inr ?_, mem_heavyVertices_iff.mpr hw3⟩
      rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ 0]; exact .inr rfl
    · refine ⟨φ 4, h43, .inl ?_, mem_heavyVertices_iff.mpr hw4⟩
      exact cycle_mem_coverL2_of_add hD (by omega) φ
        (by simp [φ.injective.eq_iff]) (by simp [φ.injective.eq_iff]) (by simp) h04
  exact (not_hasMinimalStrongProperty_cycle5_iff hD.isLoopless φ).mpr (.inr ⟨0, hS⟩) hMS

private theorem not_hasMinimalStrong_of_four_heavy_cycle5 {V : Type*} {D : Digraph V}
    (hD : D.IsOriented) {w : V → ℕ} (hnorm : IsSourceNormalized D w)
    (φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive)
    (hw1 : w (φ 1) ≠ 1) (hw2 : w (φ 2) ≠ 1) (hw3 : w (φ 3) ≠ 1) (hw4 : w (φ 4) ≠ 1) :
    ¬ HasMinimalStrongProperty D w := by
  have hstep : ∀ ψ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
      w (ψ 1) ≠ 1 → w (ψ 2) ≠ 1 → D.Adj (ψ 2) (ψ 3) → ¬ HasMinimalStrongProperty D w := by
    intro ψ h1 h2 h23
    have h12 : D.Adj (ψ 1) (ψ 2) :=
      cycle_adj_sub_one_of_adj_add_one hD hnorm (by omega) ψ h2 h23
    have h01 : D.Adj (ψ 0) (ψ 1) :=
      cycle_adj_sub_one_of_adj_add_one hD hnorm (by omega) ψ h1 h12
    have hS : IsStrongVertexCover D w ({ψ 0}ᶜ) := by
      rw [isStrongVertexCover_iff]
      refine ⟨isVertexCover_compl_singleton hD.isLoopless (ψ 0), fun x hx ↦ ?_⟩
      rw [coverL3_compl_singleton_cycle5 hD.isLoopless ψ 0] at hx
      rcases hx with rfl | rfl
      · refine ⟨ψ 1, h12, .inl ?_, mem_heavyVertices_iff.mpr h1⟩
        exact cycle_mem_coverL2_of_sub hD (by omega) ψ
          (by simp [ψ.injective.eq_iff]) (by simp [ψ.injective.eq_iff]) (by simp) h01
      · refine ⟨ψ 2, h23, .inr ?_, mem_heavyVertices_iff.mpr h2⟩
        rw [coverL3_compl_singleton_cycle5 hD.isLoopless ψ 0]; exact .inl rfl
    exact (not_hasMinimalStrongProperty_cycle5_iff hD.isLoopless ψ).mpr (.inr ⟨0, hS⟩)
  rcases cycle_or_adj_of_iso φ (cycle_adj_add_one (by omega) (2 : Fin 5)) with h23 | h32
  · exact hstep φ hw1 hw2 h23
  · let ψ := (cycleReflectIso (by omega) (0 : Fin 5)).trans φ
    have h1 : ψ 1 = φ 4 := trans_reflect_eq _ φ 0 1 4 (by decide)
    have h2 : ψ 2 = φ 3 := trans_reflect_eq _ φ 0 2 3 (by decide)
    have h3 : ψ 3 = φ 2 := trans_reflect_eq _ φ 0 3 2 (by decide)
    exact hstep ψ (by rwa [h1]) (by rwa [h2]) (by rwa [h2, h3])

private theorem hasMinimalStrong_of_isCycleFiveD4 {V : Type*} {D : Digraph V} (hD : D.IsOriented)
    {w : V → ℕ} (hD4 : IsCycleFiveD4 D w) : HasMinimalStrongProperty D w := by
  rcases hD4 with ⟨φ, h01, h12, h32, h34, hw0, _, _, hw3, _⟩
  have hno1 : ∀ y : V, D.Adj y (φ 1) → w y = 1 := fun y hy ↦ by
    have hmem : y ∈ neighborhood D (φ 1) := mem_neighborhood_iff.mpr (.inr hy)
    rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) φ 1 y).mp hmem with rfl | rfl
    · exact (hD h12 hy).elim
    · exact hw0
  have hno4 : ∀ y : V, D.Adj y (φ 4) → w y = 1 := fun y hy ↦ by
    have hmem : y ∈ neighborhood D (φ 4) := mem_neighborhood_iff.mpr (.inr hy)
    rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) φ 4 y).mp hmem with rfl | rfl
    · exact hw0
    · exact hw3
  have hno3 : ∀ y : V, ¬ D.Adj y (φ 3) := fun y hy ↦ by
    have hmem : y ∈ neighborhood D (φ 3) := mem_neighborhood_iff.mpr (.inr hy)
    rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) φ 3 y).mp hmem with rfl | rfl
    · exact hD h34 hy
    · exact hD h32 hy
  by_contra hnot
  rcases (not_hasMinimalStrongProperty_cycle5_iff hD.isLoopless φ).mp hnot with hU | ⟨k, hk⟩
  · obtain ⟨y, hy4, hyw⟩ := (isStrongVertexCover_univ_iff D w).mp hU (φ 4)
    exact (mem_heavyVertices_iff.mp hyw) (hno4 y (by simpa [Digraph.inNeighborSet_def] using hy4))
  · fin_cases k
    · obtain ⟨y, hy3, _, _⟩ := (isStrongVertexCover_iff.mp hk).2 (φ 3)
        (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ _]; exact .inr rfl)
      exact hno3 y hy3
    · obtain ⟨y, hy4, _, hyw⟩ := (isStrongVertexCover_iff.mp hk).2 (φ 4)
        (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ _]; exact .inr rfl)
      exact (mem_heavyVertices_iff.mp hyw) (hno4 y hy4)
    · obtain ⟨y, hy4, _, hyw⟩ := (isStrongVertexCover_iff.mp hk).2 (φ 4)
        (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ _]; exact .inl rfl)
      exact (mem_heavyVertices_iff.mp hyw) (hno4 y hy4)
    · obtain ⟨y, hy1, _, hyw⟩ := (isStrongVertexCover_iff.mp hk).2 (φ 1)
        (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ _]; exact .inr rfl)
      exact (mem_heavyVertices_iff.mp hyw) (hno1 y hy1)
    · obtain ⟨y, hy1, _, hyw⟩ := (isStrongVertexCover_iff.mp hk).2 (φ 1)
        (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ _]; exact .inl rfl)
      exact (mem_heavyVertices_iff.mp hyw) (hno1 y hy1)

private theorem isCycleFiveD2_of_strong_compl_two {V : Type*} {D : Digraph V} (hD : D.IsOriented)
    {w : V → ℕ} (hnorm : IsSourceNormalized D w)
    (φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive)
    (hw0 : w (φ 0) = 1) (hw1 : w (φ 1) = 1) (hw2 : w (φ 2) = 1)
    (hS : IsStrongVertexCover D w ({φ 2}ᶜ)) : IsCycleFiveD2 D w := by
  have h0L3 : φ 0 ∈ coverL3 D ({φ 2}ᶜ) := by
    rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ 2]; exact .inr rfl
  have h4L3 : φ 4 ∈ coverL3 D ({φ 2}ᶜ) := by
    rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ 2]; exact .inl rfl
  obtain ⟨y, hy0, _, hyw'⟩ := (isStrongVertexCover_iff.mp hS).2 (φ 0) h0L3
  have hyw : w y ≠ 1 := mem_heavyVertices_iff.mp hyw'
  have hy4 : y = φ 4 := by
    have hmem : y ∈ neighborhood D (φ 0) := mem_neighborhood_iff.mpr (.inr hy0)
    rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) φ 0 y).mp hmem with rfl | rfl
    · exact (hyw hw1).elim
    · rfl
  subst hy4
  obtain ⟨z, hz4, _, hzw'⟩ := (isStrongVertexCover_iff.mp hS).2 (φ 4) h4L3
  have hzw : w z ≠ 1 := mem_heavyVertices_iff.mp hzw'
  have hz3 : z = φ 3 := by
    have hmem : z ∈ neighborhood D (φ 4) := mem_neighborhood_iff.mpr (.inr hz4)
    rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) φ 4 z).mp hmem with rfl | rfl
    · exact (hD hy0 hz4).elim
    · rfl
  subst hz3
  have h23 : D.Adj (φ 2) (φ 3) :=
    cycle_adj_sub_one_of_adj_add_one hD hnorm (by omega) φ hzw hz4
  let ψ := (cycleReflectIso (by omega) (4 : Fin 5)).trans φ
  have hψ0 : ψ 0 = φ 4 := trans_reflect_eq _ φ 4 0 4 (by decide)
  have hψ1 : ψ 1 = φ 3 := trans_reflect_eq _ φ 4 1 3 (by decide)
  have hψ2 : ψ 2 = φ 2 := trans_reflect_eq _ φ 4 2 2 (by decide)
  have hψ3 : ψ 3 = φ 1 := trans_reflect_eq _ φ 4 3 1 (by decide)
  have hψ4 : ψ 4 = φ 0 := trans_reflect_eq _ φ 4 4 0 (by decide)
  exact ⟨ψ, by rwa [hψ0, hψ4], by rwa [hψ1, hψ0], by rwa [hψ2, hψ1],
    by rwa [hψ0], by rwa [hψ1], by rwa [hψ2], by rwa [hψ3], by rwa [hψ4]⟩

private theorem hasMinimalStrong_of_cond3_cycle5 {V : Type*} {D : Digraph V} (hD : D.IsOriented)
    {w : V → ℕ} (hnorm : IsSourceNormalized D w)
    (φ₀ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive)
    (hadj1 : ∃ x y : V, D.Adj x y ∧ w x = 1 ∧ w y = 1)
    (hnD1 : ¬ IsCycleFiveD1 D w) (hnD2 : ¬ IsCycleFiveD2 D w) (hnD3 : ¬ IsCycleFiveD3 D w) :
    HasMinimalStrongProperty D w := by
  obtain ⟨x, y, hxy, hwx, hwy⟩ := hadj1
  have hxy_s : D.toSimpleGraphInclusive.Adj x y := ⟨hD.isLoopless.ne_of_adj hxy, .inl hxy⟩
  obtain ⟨φ, hφ0, hφ1⟩ := exists_cycle_iso_of_simple_adj (by omega) φ₀.symm hxy_s (0 : Fin 5)
  have hφ1' : φ 1 = y := by simpa using hφ1
  have hw0 : w (φ 0) = 1 := by rw [hφ0]; exact hwx
  have hw1 : w (φ 1) = 1 := by rw [hφ1']; exact hwy
  have hcase3 : ∀ ψ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
      w (ψ 0) = 1 → w (ψ 1) = 1 → w (ψ 2) = 1 → HasMinimalStrongProperty D w := by
    intro ψ h0 h1 h2
    have hno1 : ∀ u : V, D.Adj u (ψ 1) → w u = 1 := fun u hu ↦ by
      have hmem : u ∈ neighborhood D (ψ 1) := mem_neighborhood_iff.mpr (.inr hu)
      rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) ψ 1 u).mp hmem with rfl | rfl
      · exact h2
      · exact h0
    by_contra hnot
    rcases (not_hasMinimalStrongProperty_cycle5_iff hD.isLoopless ψ).mp hnot with hU | ⟨k, hk⟩
    · obtain ⟨u, hu1, huw⟩ := (isStrongVertexCover_univ_iff D w).mp hU (ψ 1)
      exact (mem_heavyVertices_iff.mp huw) (hno1 u (by simpa [Digraph.inNeighborSet_def] using hu1))
    · fin_cases k
      · let ψ' := (cycleReflectIso (by omega) (2 : Fin 5)).trans ψ
        have h0' : ψ' 0 = ψ 2 := trans_reflect_eq _ ψ 2 0 2 (by decide)
        have h1' : ψ' 1 = ψ 1 := trans_reflect_eq _ ψ 2 1 1 (by decide)
        have h2' : ψ' 2 = ψ 0 := trans_reflect_eq _ ψ 2 2 0 (by decide)
        have hS' : IsStrongVertexCover D w ({ψ' 2}ᶜ) := by rw [h2']; exact hk
        exact hnD2 (isCycleFiveD2_of_strong_compl_two hD hnorm ψ'
          (by rwa [h0']) (by rwa [h1']) (by rwa [h2']) hS')
      · rcases cycle_or_adj_of_iso ψ (cycle_adj_add_one (by omega) (3 : Fin 5)) with h34 | h43
        · obtain ⟨u, hu3, _, huw⟩ := (isStrongVertexCover_iff.mp hk).2 (ψ 3)
            (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless ψ _]; exact .inl rfl)
          have hmem : u ∈ neighborhood D (ψ 3) := mem_neighborhood_iff.mpr (.inr hu3)
          rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) ψ 3 u).mp hmem with rfl | rfl
          · exact hD h34 hu3
          · exact (mem_heavyVertices_iff.mp huw) h2
        · obtain ⟨u, hu4, _, huw⟩ := (isStrongVertexCover_iff.mp hk).2 (ψ 4)
            (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless ψ _]; exact .inr rfl)
          have hmem : u ∈ neighborhood D (ψ 4) := mem_neighborhood_iff.mpr (.inr hu4)
          rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) ψ 4 u).mp hmem with rfl | rfl
          · exact (mem_heavyVertices_iff.mp huw) h0
          · exact hD h43 hu4
      · exact hnD2 (isCycleFiveD2_of_strong_compl_two hD hnorm ψ h0 h1 h2 hk)
      · obtain ⟨u, hu1, _, huw⟩ := (isStrongVertexCover_iff.mp hk).2 (ψ 1)
          (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless ψ _]; exact .inr rfl)
        exact (mem_heavyVertices_iff.mp huw) (hno1 u hu1)
      · obtain ⟨u, hu1, _, huw⟩ := (isStrongVertexCover_iff.mp hk).2 (ψ 1)
          (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless ψ _]; exact .inl rfl)
        exact (mem_heavyVertices_iff.mp huw) (hno1 u hu1)
  by_cases hw2 : w (φ 2) = 1
  · exact hcase3 φ hw0 hw1 hw2
  by_cases hw4 : w (φ 4) = 1
  · let ψ := (cycleShiftIso (by omega) (4 : Fin 5)).trans φ
    exact hcase3 ψ (by simpa [ψ, cycleShiftIso_apply] using hw4)
      (by simpa [ψ, cycleShiftIso_apply] using hw0)
      (by simpa [ψ, cycleShiftIso_apply] using hw1)
  by_cases hw3 : w (φ 3) = 1
  · have hno2 : ∀ u : V, D.Adj u (φ 2) → w u = 1 := fun u hu ↦ by
      have hmem : u ∈ neighborhood D (φ 2) := mem_neighborhood_iff.mpr (.inr hu)
      rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) φ 2 u).mp hmem with rfl | rfl
      · exact hw3
      · exact hw1
    have hno4 : ∀ u : V, D.Adj u (φ 4) → w u = 1 := fun u hu ↦ by
      have hmem : u ∈ neighborhood D (φ 4) := mem_neighborhood_iff.mpr (.inr hu)
      rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) φ 4 u).mp hmem with rfl | rfl
      · exact hw0
      · exact hw3
    by_contra hnot
    rcases (not_hasMinimalStrongProperty_cycle5_iff hD.isLoopless φ).mp hnot with hU | ⟨k, hk⟩
    · obtain ⟨u, hu2, huw⟩ := (isStrongVertexCover_univ_iff D w).mp hU (φ 2)
      exact (mem_heavyVertices_iff.mp huw) (hno2 u (by simpa [Digraph.inNeighborSet_def] using hu2))
    · fin_cases k
      · obtain ⟨u, hu2, _, huw⟩ := (isStrongVertexCover_iff.mp hk).2 (φ 2)
          (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ _]; exact .inl rfl)
        exact (mem_heavyVertices_iff.mp huw) (hno2 u hu2)
      · obtain ⟨u, hu4, _, huw⟩ := (isStrongVertexCover_iff.mp hk).2 (φ 4)
          (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ _]; exact .inr rfl)
        exact (mem_heavyVertices_iff.mp huw) (hno4 u hu4)
      · obtain ⟨u, hu4, _, huw⟩ := (isStrongVertexCover_iff.mp hk).2 (φ 4)
          (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ _]; exact .inl rfl)
        exact (mem_heavyVertices_iff.mp huw) (hno4 u hu4)
      · obtain ⟨u, hu0, _, huw⟩ := (isStrongVertexCover_iff.mp hk).2 (φ 0)
          (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ _]; exact .inl rfl)
        have h40 : D.Adj (φ 4) (φ 0) := by
          have hmem : u ∈ neighborhood D (φ 0) := mem_neighborhood_iff.mpr (.inr hu0)
          rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) φ 0 u).mp hmem with rfl | rfl
          · exact ((mem_heavyVertices_iff.mp huw) hw1).elim
          · exact hu0
        obtain ⟨v, hv1, _, hvw⟩ := (isStrongVertexCover_iff.mp hk).2 (φ 1)
          (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ _]; exact .inr rfl)
        have h21 : D.Adj (φ 2) (φ 1) := by
          have hmem : v ∈ neighborhood D (φ 1) := mem_neighborhood_iff.mpr (.inr hv1)
          rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) φ 1 v).mp hmem with rfl | rfl
          · exact hv1
          · exact ((mem_heavyVertices_iff.mp hvw) hw0).elim
        have h34 : D.Adj (φ 3) (φ 4) :=
          cycle_adj_sub_one_of_adj_add_one hD hnorm (by omega) φ hw4 h40
        have h32 : D.Adj (φ 3) (φ 2) :=
          cycle_adj_add_one_of_adj_sub_one hD hnorm (by omega) φ hw2 h21
        rcases cycle_or_adj_of_iso φ (cycle_adj_add_one (by omega) (0 : Fin 5)) with h01 | h10
        · let ψ := (cycleReflectIso (by omega) (1 : Fin 5)).trans φ
          have hψ0 : ψ 0 = φ 1 := trans_reflect_eq _ φ 1 0 1 (by decide)
          have hψ1 : ψ 1 = φ 0 := trans_reflect_eq _ φ 1 1 0 (by decide)
          have hψ2 : ψ 2 = φ 4 := trans_reflect_eq _ φ 1 2 4 (by decide)
          have hψ3 : ψ 3 = φ 3 := trans_reflect_eq _ φ 1 3 3 (by decide)
          have hψ4 : ψ 4 = φ 2 := trans_reflect_eq _ φ 1 4 2 (by decide)
          exact hnD1 ⟨ψ, by rwa [hψ1, hψ0], by rwa [hψ4, hψ0], by rwa [hψ3, hψ4],
            by rwa [hψ3, hψ2], by rwa [hψ2, hψ1], by rwa [hψ0], by rwa [hψ1],
            by rwa [hψ2], by rwa [hψ3], by rwa [hψ4]⟩
        · exact hnD1 ⟨φ, h10, h40, h34, h32, h21, hw0, hw1, hw2, hw3, hw4⟩
      · obtain ⟨u, hu2, _, huw⟩ := (isStrongVertexCover_iff.mp hk).2 (φ 2)
          (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless φ _]; exact .inr rfl)
        exact (mem_heavyVertices_iff.mp huw) (hno2 u hu2)
  · have hstep : ∀ ψ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
        w (ψ 0) = 1 → w (ψ 1) = 1 → w (ψ 2) ≠ 1 → w (ψ 3) ≠ 1 → w (ψ 4) ≠ 1 →
        D.Adj (ψ 4) (ψ 3) → HasMinimalStrongProperty D w := by
      intro ψ h0 h1 h2 h3 h4 h43
      have h04 : D.Adj (ψ 0) (ψ 4) :=
        cycle_adj_add_one_of_adj_sub_one hD hnorm (by omega) ψ h4 h43
      rcases cycle_or_adj_of_iso ψ (cycle_adj_add_one (by omega) (2 : Fin 5)) with h23 | h32
      · have h12 : D.Adj (ψ 1) (ψ 2) :=
          cycle_adj_sub_one_of_adj_add_one hD hnorm (by omega) ψ h2 h23
        have hno0 : ∀ u : V, D.Adj u (ψ 0) → w u = 1 := fun u hu ↦ by
          have hmem : u ∈ neighborhood D (ψ 0) := mem_neighborhood_iff.mpr (.inr hu)
          rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) ψ 0 u).mp hmem with rfl | rfl
          · exact h1
          · exact (hD h04 hu).elim
        have hno1 : ∀ u : V, D.Adj u (ψ 1) → w u = 1 := fun u hu ↦ by
          have hmem : u ∈ neighborhood D (ψ 1) := mem_neighborhood_iff.mpr (.inr hu)
          rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) ψ 1 u).mp hmem with rfl | rfl
          · exact (hD h12 hu).elim
          · exact h0
        have hno2 : ∀ u : V, D.Adj u (ψ 2) → w u = 1 := fun u hu ↦ by
          have hmem : u ∈ neighborhood D (ψ 2) := mem_neighborhood_iff.mpr (.inr hu)
          rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) ψ 2 u).mp hmem with rfl | rfl
          · exact (hD h23 hu).elim
          · exact h1
        have hno4 : ∀ u : V, D.Adj u (ψ 4) → w u = 1 := fun u hu ↦ by
          have hmem : u ∈ neighborhood D (ψ 4) := mem_neighborhood_iff.mpr (.inr hu)
          rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) ψ 4 u).mp hmem with rfl | rfl
          · exact h0
          · exact (hD h43 hu).elim
        by_contra hnot
        rcases (not_hasMinimalStrongProperty_cycle5_iff hD.isLoopless ψ).mp hnot with hU | ⟨k, hk⟩
        · obtain ⟨u, hu0, huw⟩ := (isStrongVertexCover_univ_iff D w).mp hU (ψ 0)
          exact (mem_heavyVertices_iff.mp huw)
            (hno0 u (by simpa [Digraph.inNeighborSet_def] using hu0))
        · fin_cases k
          · obtain ⟨u, hu2, _, huw⟩ := (isStrongVertexCover_iff.mp hk).2 (ψ 2)
              (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless ψ _]; exact .inl rfl)
            exact (mem_heavyVertices_iff.mp huw) (hno2 u hu2)
          · obtain ⟨u, hu4, _, huw⟩ := (isStrongVertexCover_iff.mp hk).2 (ψ 4)
              (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless ψ _]; exact .inr rfl)
            exact (mem_heavyVertices_iff.mp huw) (hno4 u hu4)
          · obtain ⟨u, hu4, _, huw⟩ := (isStrongVertexCover_iff.mp hk).2 (ψ 4)
              (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless ψ _]; exact .inl rfl)
            exact (mem_heavyVertices_iff.mp huw) (hno4 u hu4)
          · obtain ⟨u, hu0, _, huw⟩ := (isStrongVertexCover_iff.mp hk).2 (ψ 0)
              (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless ψ _]; exact .inl rfl)
            exact (mem_heavyVertices_iff.mp huw) (hno0 u hu0)
          · obtain ⟨u, hu1, _, huw⟩ := (isStrongVertexCover_iff.mp hk).2 (ψ 1)
              (by rw [coverL3_compl_singleton_cycle5 hD.isLoopless ψ _]; exact .inl rfl)
            exact (mem_heavyVertices_iff.mp huw) (hno1 u hu1)
      · exact (hnD3 ⟨ψ, h04, h43, h32, h0, h1, h2, h3, h4⟩).elim
    obtain ⟨u, hu3⟩ := hnorm.exists_adj_of_mem_heavyVertices (mem_heavyVertices_iff.mpr hw3)
    have hmem : u ∈ neighborhood D (φ 3) := mem_neighborhood_iff.mpr (.inr hu3)
    rcases (cycle_mem_neighbors_iff hD.isLoopless (by omega) φ 3 u).mp hmem with rfl | rfl
    · exact hstep φ hw0 hw1 hw2 hw3 hw4 hu3
    · let ψ := (cycleReflectIso (by omega) (1 : Fin 5)).trans φ
      have hψ0 : ψ 0 = φ 1 := trans_reflect_eq _ φ 1 0 1 (by decide)
      have hψ1 : ψ 1 = φ 0 := trans_reflect_eq _ φ 1 1 0 (by decide)
      have hψ2 : ψ 2 = φ 4 := trans_reflect_eq _ φ 1 2 4 (by decide)
      have hψ3 : ψ 3 = φ 3 := trans_reflect_eq _ φ 1 3 3 (by decide)
      have hψ4 : ψ 4 = φ 2 := trans_reflect_eq _ φ 1 4 2 (by decide)
      exact hstep ψ (by rwa [hψ0]) (by rwa [hψ1]) (by rwa [hψ2])
        (by rwa [hψ3]) (by rwa [hψ4]) (by rwa [hψ4, hψ3])

/-- On a source-normalized weighted oriented 5-cycle, the minimal-strong property holds if and only
if every heavy vertex is a sink, or there are two adjacent weight-1 vertices and `(D, w)` avoids
templates `D₁, D₂, D₃`, or `(D, w)` matches template `D₄`. -/
theorem hasMinimalStrongProperty_cycle5_iff {V : Type*} {D : Digraph V} (hD : D.IsOriented)
    {w : V → ℕ} (hnorm : IsSourceNormalized D w)
    (hiso : Nonempty (D.toSimpleGraphInclusive ≃g SimpleGraph.cycleGraph 5)) :
    HasMinimalStrongProperty D w ↔
      (∀ x ∈ heavyVertices w, D.IsSink x) ∨
        ((∃ x y : V, D.Adj x y ∧ w x = 1 ∧ w y = 1) ∧
          ¬ IsCycleFiveD1 D w ∧ ¬ IsCycleFiveD2 D w ∧ ¬ IsCycleFiveD3 D w) ∨
        IsCycleFiveD4 D w := by
  obtain ⟨φ₀⟩ := hiso
  let φ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive := φ₀.symm
  constructor
  · intro hMS
    have hnD1 := not_isCycleFiveD1_of_hasMinimalStrong hD hMS
    have hnD2 := not_isCycleFiveD2_of_hasMinimalStrong hD hMS
    have hnD3 := not_isCycleFiveD3_of_hasMinimalStrong hD hMS
    by_cases hadj1 : ∃ x y : V, D.Adj x y ∧ w x = 1 ∧ w y = 1
    · exact .inr (.inl ⟨hadj1, hnD1, hnD2, hnD3⟩)
    · right; right
      have hno_adj1 : ∀ i : Fin 5, ¬ (w (φ i) = 1 ∧ w (φ (i + 1)) = 1) := by
        intro i ⟨hi, hip⟩
        rcases cycle_or_adj_of_iso φ (cycle_adj_add_one (by omega) i) with h | h
        · exact hadj1 ⟨φ i, φ (i + 1), h, hi, hip⟩
        · exact hadj1 ⟨φ (i + 1), φ i, h, hip, hi⟩
      have hpattern :
          (∃ a : Fin 5, w (φ (a + 1)) ≠ 1 ∧ w (φ (a + 2)) ≠ 1 ∧
            w (φ (a + 3)) ≠ 1 ∧ w (φ (a + 4)) ≠ 1) ∨
          (∃ a : Fin 5, w (φ a) = 1 ∧ w (φ (a + 3)) = 1 ∧
            w (φ (a + 1)) ≠ 1 ∧ w (φ (a + 2)) ≠ 1 ∧ w (φ (a + 4)) ≠ 1) := by
        by_cases h0 : w (φ 0) = 1
        · have h1 : w (φ 1) ≠ 1 := fun h ↦ hno_adj1 0 ⟨h0, h⟩
          have h4 : w (φ 4) ≠ 1 := fun h ↦ hno_adj1 4 ⟨h, h0⟩
          by_cases h2 : w (φ 2) = 1
          · have h3 : w (φ 3) ≠ 1 := fun h ↦ hno_adj1 2 ⟨h2, h⟩
            exact .inr ⟨2, h2, h0, h3, h4, h1⟩
          · by_cases h3 : w (φ 3) = 1
            · exact .inr ⟨0, h0, h3, h1, h2, h4⟩
            · exact .inl ⟨0, h1, h2, h3, h4⟩
        · by_cases h1 : w (φ 1) = 1
          · have h2 : w (φ 2) ≠ 1 := fun h ↦ hno_adj1 1 ⟨h1, h⟩
            by_cases h3 : w (φ 3) = 1
            · have h4 : w (φ 4) ≠ 1 := fun h ↦ hno_adj1 3 ⟨h3, h⟩
              exact .inr ⟨3, h3, h1, h4, h0, h2⟩
            · by_cases h4 : w (φ 4) = 1
              · exact .inr ⟨1, h1, h4, h2, h3, h0⟩
              · exact .inl ⟨1, h2, h3, h4, h0⟩
          · by_cases h2 : w (φ 2) = 1
            · have h3 : w (φ 3) ≠ 1 := fun h ↦ hno_adj1 2 ⟨h2, h⟩
              by_cases h4 : w (φ 4) = 1
              · exact .inr ⟨4, h4, h2, h0, h1, h3⟩
              · exact .inl ⟨2, h3, h4, h0, h1⟩
            · by_cases h3 : w (φ 3) = 1
              · have h4 : w (φ 4) ≠ 1 := fun h ↦ hno_adj1 3 ⟨h3, h⟩
                exact .inl ⟨3, h4, h0, h1, h2⟩
              · exact .inl ⟨4, h0, h1, h2, h3⟩
      rcases hpattern with ⟨a, h1, h2, h3, h4⟩ | ⟨a, h0, h3, h1, h2, h4⟩
      · let ψ := (cycleShiftIso (by omega) a).trans φ
        exact (not_hasMinimalStrong_of_four_heavy_cycle5 hD hnorm ψ
          (by simpa [ψ, cycleShiftIso_apply] using h1)
          (by simpa [ψ, cycleShiftIso_apply] using h2)
          (by simpa [ψ, cycleShiftIso_apply] using h3)
          (by simpa [ψ, cycleShiftIso_apply] using h4) hMS).elim
      · have hbuild : ∀ ψ : SimpleGraph.cycleGraph 5 ≃g D.toSimpleGraphInclusive,
            w (ψ 0) = 1 → w (ψ 3) = 1 → w (ψ 1) ≠ 1 → w (ψ 2) ≠ 1 → w (ψ 4) ≠ 1 →
            D.Adj (ψ 1) (ψ 2) → IsCycleFiveD4 D w := by
          intro ψ g0 g3 g1 g2 g4 h12
          have h01 : D.Adj (ψ 0) (ψ 1) :=
            cycle_adj_sub_one_of_adj_add_one hD hnorm (by omega) ψ g1 h12
          have h1L2 : ψ 1 ∈ coverL2 D ({ψ 0}ᶜ) :=
            cycle_mem_coverL2_of_sub hD (by omega) ψ
              (by simp [ψ.injective.eq_iff]) (by simp [ψ.injective.eq_iff]) (by simp) h01
          have h32 : D.Adj (ψ 3) (ψ 2) := by
            rcases cycle_or_adj_of_iso ψ (cycle_adj_add_one (by omega) (2 : Fin 5)) with h23 | h32
            · exfalso
              have hS : IsStrongVertexCover D w ({ψ 0}ᶜ) := by
                rw [isStrongVertexCover_iff]
                refine ⟨isVertexCover_compl_singleton hD.isLoopless (ψ 0), fun x hx ↦ ?_⟩
                rw [coverL3_compl_singleton_cycle5 hD.isLoopless ψ 0] at hx
                rcases hx with rfl | rfl
                · exact ⟨ψ 1, h12, .inl h1L2, mem_heavyVertices_iff.mpr g1⟩
                · refine ⟨ψ 2, h23, .inr ?_, mem_heavyVertices_iff.mpr g2⟩
                  rw [coverL3_compl_singleton_cycle5 hD.isLoopless ψ 0]; exact .inl rfl
              exact (not_hasMinimalStrongProperty_cycle5_iff hD.isLoopless ψ).mpr (.inr ⟨0, hS⟩) hMS
            · exact h32
          have h34 : D.Adj (ψ 3) (ψ 4) := by
            rcases cycle_or_adj_of_iso ψ (cycle_adj_add_one (by omega) (3 : Fin 5)) with h34 | h43
            · exact h34
            · exfalso
              have h04 : D.Adj (ψ 0) (ψ 4) :=
                cycle_adj_add_one_of_adj_sub_one hD hnorm (by omega) ψ g4 h43
              have h4L2 : ψ 4 ∈ coverL2 D ({ψ 0}ᶜ) :=
                cycle_mem_coverL2_of_add hD (by omega) ψ
                  (by simp [ψ.injective.eq_iff]) (by simp [ψ.injective.eq_iff]) (by simp) h04
              have hS : IsStrongVertexCover D w ({ψ 0}ᶜ) := by
                rw [isStrongVertexCover_iff]
                refine ⟨isVertexCover_compl_singleton hD.isLoopless (ψ 0), fun x hx ↦ ?_⟩
                rw [coverL3_compl_singleton_cycle5 hD.isLoopless ψ 0] at hx
                rcases hx with rfl | rfl
                · exact ⟨ψ 1, h12, .inl h1L2, mem_heavyVertices_iff.mpr g1⟩
                · exact ⟨ψ 4, h43, .inl h4L2, mem_heavyVertices_iff.mpr g4⟩
              exact (not_hasMinimalStrongProperty_cycle5_iff hD.isLoopless ψ).mpr (.inr ⟨0, hS⟩) hMS
          exact ⟨ψ, h01, h12, h32, h34, g0, g1, g2, g3, g4⟩
        let ψ := (cycleShiftIso (by omega) a).trans φ
        rcases cycle_or_adj_of_iso ψ (cycle_adj_add_one (by omega) (1 : Fin 5)) with h12 | h21
        · exact hbuild ψ (by simpa [ψ, cycleShiftIso_apply] using h0)
            (by simpa [ψ, cycleShiftIso_apply] using h3)
            (by simpa [ψ, cycleShiftIso_apply] using h1)
            (by simpa [ψ, cycleShiftIso_apply] using h2)
            (by simpa [ψ, cycleShiftIso_apply] using h4) h12
        · let ψ' := (cycleReflectIso (by omega) (3 : Fin 5)).trans ψ
          have h0' : ψ' 0 = ψ 3 := trans_reflect_eq _ ψ 3 0 3 (by decide)
          have h1' : ψ' 1 = ψ 2 := trans_reflect_eq _ ψ 3 1 2 (by decide)
          have h2' : ψ' 2 = ψ 1 := trans_reflect_eq _ ψ 3 2 1 (by decide)
          have h3' : ψ' 3 = ψ 0 := trans_reflect_eq _ ψ 3 3 0 (by decide)
          have h4' : ψ' 4 = ψ 4 := trans_reflect_eq _ ψ 3 4 4 (by decide)
          exact hbuild ψ' (by rw [h0']; simpa [ψ, cycleShiftIso_apply] using h3)
            (by rw [h3']; simpa [ψ, cycleShiftIso_apply] using h0)
            (by rw [h1']; simpa [ψ, cycleShiftIso_apply] using h2)
            (by rw [h2']; simpa [ψ, cycleShiftIso_apply] using h1)
            (by rw [h4']; simpa [ψ, cycleShiftIso_apply] using h4)
            (by rwa [h1', h2'])
  · rintro (hsink | ⟨hadj1, hnD1, hnD2, hnD3⟩ | hD4)
    · exact hasMinimalStrongProperty_of_heavyVertices_isSink hD.isLoopless hsink
    · exact hasMinimalStrong_of_cond3_cycle5 hD hnorm φ hadj1 hnD1 hnD2 hnD3
    · exact hasMinimalStrong_of_isCycleFiveD4 hD hD4

/-- If `(D, w)` matches template `D₄` and its underlying simple graph is an `n`-cycle, then
`n = 5`. -/
theorem IsCycleFiveD4.eq_five_of_iso_cycleGraph {V : Type*} {D : Digraph V} {w : V → ℕ}
    (hD4 : IsCycleFiveD4 D w) {n : ℕ}
    (hiso : Nonempty (D.toSimpleGraphInclusive ≃g SimpleGraph.cycleGraph n)) : n = 5 := by
  rcases hD4 with ⟨φ₁, _⟩
  obtain ⟨φ₂⟩ := hiso
  have heq : Fintype.card (Fin 5) = Fintype.card (Fin n) :=
    Fintype.card_congr (φ₁.toEquiv.trans φ₂.toEquiv)
  simpa using heq.symm

/-- **Theorem 4.20** (combinatorial characterization): for a source-normalized weighted oriented
`n`-cycle (`n ≥ 3`), the underlying cycle is well-covered and `(D, w)` has the minimal-strong
property if and only if one of the four conditions of Theorem 4.20 holds. -/
theorem isWellCovered_and_hasMinimalStrongProperty_cycle_iff {V : Type*} {D : Digraph V}
    (hD : D.IsOriented) {w : V → ℕ} (hnorm : IsSourceNormalized D w) {n : ℕ} (hn : 3 ≤ n)
    (hiso : Nonempty (D.toSimpleGraphInclusive ≃g SimpleGraph.cycleGraph n)) :
    D.toSimpleGraphInclusive.IsWellCovered ∧ HasMinimalStrongProperty D w ↔
      (n = 3 ∧ ∃ x : V, w x = 1) ∨
        ((n = 4 ∨ n = 5 ∨ n = 7) ∧ ∀ x ∈ heavyVertices w, D.IsSink x) ∨
        (n = 5 ∧ (∃ x y : V, D.Adj x y ∧ w x = 1 ∧ w y = 1) ∧
          ¬ IsCycleFiveD1 D w ∧ ¬ IsCycleFiveD2 D w ∧ ¬ IsCycleFiveD3 D w) ∨
        IsCycleFiveD4 D w := by
  obtain ⟨φ⟩ := hiso
  have hwc : D.toSimpleGraphInclusive.IsWellCovered ↔ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 7 := by
    rw [φ.isWellCovered_iff, isWellCovered_cycleGraph_iff hn]
  constructor
  · rintro ⟨hW, hMS⟩
    rcases hwc.mp hW with rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, (hasMinimalStrongProperty_cycle3_iff hD hnorm ⟨φ⟩).mp hMS⟩
    · exact .inr (.inl ⟨.inl rfl, (hasMinimalStrongProperty_cycle4_iff hD hnorm ⟨φ⟩).mp hMS⟩)
    · rcases (hasMinimalStrongProperty_cycle5_iff hD hnorm ⟨φ⟩).mp hMS with h | h | h
      · exact .inr (.inl ⟨.inr (.inl rfl), h⟩)
      · exact .inr (.inr (.inl ⟨rfl, h⟩))
      · exact .inr (.inr (.inr h))
    · exact .inr (.inl ⟨.inr (.inr rfl),
        (hasMinimalStrongProperty_cycle_iff_of_six_le hD hnorm (by omega) ⟨φ⟩).mp hMS⟩)
  · rintro (⟨rfl, hx⟩ | ⟨hn457, hsink⟩ | ⟨rfl, h3⟩ | hD4)
    · exact ⟨hwc.mpr (.inl rfl), (hasMinimalStrongProperty_cycle3_iff hD hnorm ⟨φ⟩).mpr hx⟩
    · refine ⟨hwc.mpr ?_, hasMinimalStrongProperty_of_heavyVertices_isSink hD.isLoopless hsink⟩
      rcases hn457 with rfl | rfl | rfl <;> simp
    · exact ⟨hwc.mpr (.inr (.inr (.inl rfl))),
        (hasMinimalStrongProperty_cycle5_iff hD hnorm ⟨φ⟩).mpr (.inr (.inl h3))⟩
    · have hn5 : n = 5 := hD4.eq_five_of_iso_cycleGraph ⟨φ⟩
      subst hn5
      exact ⟨hwc.mpr (.inr (.inr (.inl rfl))),
        (hasMinimalStrongProperty_cycle5_iff hD hnorm ⟨φ⟩).mpr (.inr (.inr hD4))⟩

/-- Ideal-theoretic characterization of unmixedness for weighted oriented cycles (Theorem 4.20):
over any field `K`, a source-normalized weighted oriented cycle `D` with underlying graph
isomorphic to `C_n` (`n ≥ 3`) has unmixed edge ideal `I(D)` if and only if one of the four
combinatorial conditions holds. -/
theorem isUnmixedIdeal_weightedEdgeIdeal_cycle_iff (K : Type*) [Field K] {V : Type*} [Finite V]
    {D : Digraph V} (hD : D.IsOriented) {w : V → ℕ} (hw : IsPosWeight w)
    (hnorm : IsSourceNormalized D w) {n : ℕ} (hn : 3 ≤ n)
    (hiso : Nonempty (D.toSimpleGraphInclusive ≃g SimpleGraph.cycleGraph n)) :
    IsUnmixedIdeal (MvPolynomial.weightedEdgeIdeal K D w) ↔
      (n = 3 ∧ ∃ x : V, w x = 1) ∨
        ((n = 4 ∨ n = 5 ∨ n = 7) ∧ ∀ x ∈ heavyVertices w, D.IsSink x) ∨
        (n = 5 ∧ (∃ x y : V, D.Adj x y ∧ w x = 1 ∧ w y = 1) ∧
          ¬ IsCycleFiveD1 D w ∧ ¬ IsCycleFiveD2 D w ∧ ¬ IsCycleFiveD3 D w) ∨
        IsCycleFiveD4 D w := by
  rw [isUnmixedIdeal_weightedEdgeIdeal_iff K hD.isLoopless hw,
    isWellCovered_and_hasMinimalStrongProperty_cycle_iff hD hnorm hn hiso]

end SmallCycles

end Papers.arxiv_1710_03785
