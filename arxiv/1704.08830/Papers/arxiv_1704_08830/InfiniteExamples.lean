module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "On partitioning the edges of
   an infinite digraph into directed cycles", arXiv:1704.08830 (v5),
   https://arxiv.org/abs/1704.08830. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_1704_08830.CountablePartition

/-!
# Intended-Domain Uncountable and Infinite-Cut Sharpness Witnesses

This module constructs two explicit infinite multigraph and digraph witnesses on canonical
`Graph α β` and `G.Orientation` carriers under standard Lean axioms:

1. **Connected uncountable bouquet of directed 3-cycles** (`uncountableHubGraph`,
   `uncountableHubOrientation`): an uncountably infinite connected multigraph indexed by `Set ℕ`
   in which `2 ^ ℵ₀` edge-disjoint directed triangles share a single central hub vertex `none`.
   Both `#E(uncountableHubGraph)` and the singleton hub cut
   `#(outEdgeSet uncountableHubOrientation {none})` strictly exceed `ℵ₀`, placing this witness
   strictly beyond the countable peeling regime while explicitly satisfying
   `HasDicyclePartition`, `IsCutBalanced`, `HasCyclePartition`, and `IsCutEvenOrInfinite`.
2. **Two-way infinite directed line on `ℤ`** (`intLineGraph`, `intLineOrientation`): a connected
   infinite digraph in which every singleton vertex `{n}` has balanced finite in-degree and
   out-degree equal to `1`, yet the infinite ray `{n : ℤ | 0 ≤ n}` is overloaded (`outEdgeSet = ∅`
   and `inEdgeSet = {-1}`), witnessing the sharpness of quantifying cut-balance over infinite
   vertex subsets as well as finite ones.

## Main declarations

* `Papers.arxiv_1704_08830.uncountableHubGraph`,
  `Papers.arxiv_1704_08830.uncountableHubOrientation`: connected uncountable bouquet of directed
  triangles over `Set ℕ`.
* `Papers.arxiv_1704_08830.uncountableHubGraph_connected`,
  `Papers.arxiv_1704_08830.aleph0_lt_card_outEdgeSet_hub`,
  `Papers.arxiv_1704_08830.aleph0_lt_card_edgeSet_uncountableHubGraph`,
  `Papers.arxiv_1704_08830.hasDicyclePartition_uncountableHubOrientation`,
  `Papers.arxiv_1704_08830.isCutBalanced_uncountableHubOrientation`,
  `Papers.arxiv_1704_08830.hasCyclePartition_uncountableHubGraph`,
  `Papers.arxiv_1704_08830.isCutEvenOrInfinite_uncountableHubGraph`: connectivity, uncountability
  of the edge set and hub cut, and explicit directed/undirected cycle partitions.
* `Papers.arxiv_1704_08830.intLineGraph`,
  `Papers.arxiv_1704_08830.intLineOrientation`: two-way infinite directed line on `ℤ`.
* `Papers.arxiv_1704_08830.intLineGraph_connected`,
  `Papers.arxiv_1704_08830.card_inEdgeSet_eq_card_outEdgeSet_singleton_intLine`,
  `Papers.arxiv_1704_08830.isOverloaded_nonneg_intLineOrientation`,
  `Papers.arxiv_1704_08830.not_isCutBalanced_intLineOrientation`,
  `Papers.arxiv_1704_08830.not_hasDicyclePartition_intLineOrientation`: connectivity, singleton
  degree balance, overloaded infinite ray, and failure of cut-balance and dicycle partitionability.

## Source correspondence

Source file: `Dicycle_Partition.tex` (`arXiv:1704.08830v5`):

* Section 1, Theorem 1 (lines 117--119) and Theorem 2 (lines 125--128): intended-domain
  uncountable connected witness (`uncountableHubGraph`, `uncountableHubOrientation`) and
  infinite-cut sharpness witness (`intLineGraph`, `intLineOrientation`).
-/

public section

namespace Papers.arxiv_1704_08830

open Cardinal Function Set
open scoped Graph

/-! ### Section 1: Connected Uncountable Bouquet of Directed 3-Cycles -/

section UncountableBouquet

private def hubTail (e : Set ℕ × Fin 3) : Option (Set ℕ × Bool) :=
  match e.2.1 with
  | 0 => none
  | 1 => some (e.1, false)
  | _ => some (e.1, true)

private def hubHead (e : Set ℕ × Fin 3) : Option (Set ℕ × Bool) :=
  match e.2.1 with
  | 0 => some (e.1, false)
  | 1 => some (e.1, true)
  | _ => none

/-- Connected uncountable multigraph formed by a bouquet of triangles indexed by `Set ℕ` sharing a
single central hub vertex `none`. For each `s : Set ℕ`, edges `(s, 0)`, `(s, 1)`, and `(s, 2)`
link `none` to `some (s, false)`, `some (s, false)` to `some (s, true)`, and `some (s, true)` back
to `none`. -/
def uncountableHubGraph : Graph (Option (Set ℕ × Bool)) (Set ℕ × Fin 3) where
  vertexSet := univ
  edgeSet := univ
  IsLink e x y := (x = hubTail e ∧ y = hubHead e) ∨ (x = hubHead e ∧ y = hubTail e)
  isLink_symm := fun _ _ ↦
    ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ .inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ .inl ⟨hy, hx⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink := fun e ↦
    ⟨fun _ ↦ ⟨hubTail e, hubHead e, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ mem_univ e⟩
  left_mem_of_isLink := fun _ x _ _ ↦ mem_univ x

@[simp]
theorem vertexSet_uncountableHubGraph : V(uncountableHubGraph) = univ := by
  rfl

@[simp]
theorem edgeSet_uncountableHubGraph : E(uncountableHubGraph) = univ := by
  rfl

@[simp]
theorem uncountableHubGraph_isLink_zero (s : Set ℕ) (x y : Option (Set ℕ × Bool)) :
    uncountableHubGraph.IsLink (s, 0) x y ↔
      (x = none ∧ y = some (s, false)) ∨ (x = some (s, false) ∧ y = none) := by
  exact Iff.rfl

@[simp]
theorem uncountableHubGraph_isLink_one (s : Set ℕ) (x y : Option (Set ℕ × Bool)) :
    uncountableHubGraph.IsLink (s, 1) x y ↔
      (x = some (s, false) ∧ y = some (s, true)) ∨
        (x = some (s, true) ∧ y = some (s, false)) := by
  exact Iff.rfl

@[simp]
theorem uncountableHubGraph_isLink_two (s : Set ℕ) (x y : Option (Set ℕ × Bool)) :
    uncountableHubGraph.IsLink (s, 2) x y ↔
      (x = some (s, true) ∧ y = none) ∨ (x = none ∧ y = some (s, true)) := by
  exact Iff.rfl

/-- Canonical orientation of `uncountableHubGraph` directing each triangle around the cycle
`none → some (s, false) → some (s, true) → none`. -/
def uncountableHubOrientation : uncountableHubGraph.Orientation where
  tail e := ⟨hubTail e.1, mem_univ _⟩
  head e := ⟨hubHead e.1, mem_univ _⟩
  isLink _ := .inl ⟨rfl, rfl⟩

@[simp]
theorem uncountableHubOrientation_tail_zero (s : Set ℕ)
    (he : (s, 0) ∈ E(uncountableHubGraph)) :
    (uncountableHubOrientation.tail ⟨(s, 0), he⟩ : Option (Set ℕ × Bool)) = none := by
  rfl

@[simp]
theorem uncountableHubOrientation_head_zero (s : Set ℕ)
    (he : (s, 0) ∈ E(uncountableHubGraph)) :
    (uncountableHubOrientation.head ⟨(s, 0), he⟩ : Option (Set ℕ × Bool)) = some (s, false) := by
  rfl

@[simp]
theorem uncountableHubOrientation_tail_one (s : Set ℕ)
    (he : (s, 1) ∈ E(uncountableHubGraph)) :
    (uncountableHubOrientation.tail ⟨(s, 1), he⟩ : Option (Set ℕ × Bool)) = some (s, false) := by
  rfl

@[simp]
theorem uncountableHubOrientation_head_one (s : Set ℕ)
    (he : (s, 1) ∈ E(uncountableHubGraph)) :
    (uncountableHubOrientation.head ⟨(s, 1), he⟩ : Option (Set ℕ × Bool)) = some (s, true) := by
  rfl

@[simp]
theorem uncountableHubOrientation_tail_two (s : Set ℕ)
    (he : (s, 2) ∈ E(uncountableHubGraph)) :
    (uncountableHubOrientation.tail ⟨(s, 2), he⟩ : Option (Set ℕ × Bool)) = some (s, true) := by
  rfl

@[simp]
theorem uncountableHubOrientation_head_two (s : Set ℕ)
    (he : (s, 2) ∈ E(uncountableHubGraph)) :
    (uncountableHubOrientation.head ⟨(s, 2), he⟩ : Option (Set ℕ × Bool)) = none := by
  rfl

private theorem reachable_none_uncountableHubGraph (x : Option (Set ℕ × Bool)) :
    uncountableHubGraph.Reachable none x := by
  rcases x with _ | ⟨s, b⟩
  · exact Graph.Reachable.refl (mem_univ none)
  · cases b
    · exact (show uncountableHubGraph.IsLink (s, 0) none (some (s, false)) from
        .inl ⟨rfl, rfl⟩).reachable
    · exact (show uncountableHubGraph.IsLink (s, 2) none (some (s, true)) from
        .inr ⟨rfl, rfl⟩).reachable

/-- The uncountable bouquet `uncountableHubGraph` is connected: every vertex is within distance
at most `1` of the central hub vertex `none`. -/
theorem uncountableHubGraph_connected : uncountableHubGraph.Connected :=
  Graph.connected_iff_forall_reachable.mpr ⟨⟨none, mem_univ none⟩, fun x y _ _ ↦
    (reachable_none_uncountableHubGraph x).symm.trans (reachable_none_uncountableHubGraph y)⟩

/-- The outgoing edge set of `{none}` under `uncountableHubOrientation` is uncountably infinite
(`ℵ₀ < #(outEdgeSet uncountableHubOrientation {none})`). -/
theorem aleph0_lt_card_outEdgeSet_hub :
    ℵ₀ < #(outEdgeSet uncountableHubOrientation {none}) := by
  have hmem (s : Set ℕ) : (s, (0 : Fin 3)) ∈ outEdgeSet uncountableHubOrientation {none} := by
    rw [mem_outEdgeSet_iff]
    exact ⟨mem_univ _, rfl, nofun⟩
  have hinj : Injective (fun s : Set ℕ ↦
      (⟨(s, (0 : Fin 3)), hmem s⟩ : outEdgeSet uncountableHubOrientation {none})) := by
    intro s₁ s₂ h
    have hval := congrArg Subtype.val h
    exact congrArg Prod.fst hval
  have hcantor : ℵ₀ < #(Set ℕ) := by
    simpa only [Cardinal.mk_set, Cardinal.mk_nat] using Cardinal.cantor ℵ₀
  exact hcantor.trans_le (Cardinal.mk_le_of_injective hinj)

/-- The edge set of `uncountableHubGraph` is uncountably infinite
(`ℵ₀ < #E(uncountableHubGraph)`). -/
theorem aleph0_lt_card_edgeSet_uncountableHubGraph : ℵ₀ < #E(uncountableHubGraph) :=
  aleph0_lt_card_outEdgeSet_hub.trans_le
    (Cardinal.mk_le_mk_of_subset (outEdgeSet_subset_edgeSet uncountableHubOrientation {none}))

private def hubTriangle (s : Set ℕ) : Set (Set ℕ × Fin 3) :=
  {(s, 0), (s, 1), (s, 2)}

private theorem mem_hubTriangle_iff {s : Set ℕ} {e : Set ℕ × Fin 3} :
    e ∈ hubTriangle s ↔ e.1 = s := by
  rcases e with ⟨t, ⟨_ | _ | _ | n, hi⟩⟩
  · have h0 : (⟨0, hi⟩ : Fin 3) = 0 := rfl
    simp [hubTriangle, h0]
  · have h1 : (⟨1, hi⟩ : Fin 3) = 1 := rfl
    simp [hubTriangle, h1]
  · have h2 : (⟨2, hi⟩ : Fin 3) = 2 := rfl
    simp [hubTriangle, h2]
  · omega

private theorem isDicycleEdgeSet_hubTriangle (s : Set ℕ) :
    IsDicycleEdgeSet uncountableHubOrientation (hubTriangle s) := by
  have h₀ : uncountableHubGraph.IsLink (s, 0) none (some (s, false)) := .inl ⟨rfl, rfl⟩
  have h₁ : uncountableHubGraph.IsLink (s, 1) (some (s, false)) (some (s, true)) := .inl ⟨rfl, rfl⟩
  have h₂ : uncountableHubGraph.IsLink (s, 2) (some (s, true)) none := .inl ⟨rfl, rfl⟩
  let p : uncountableHubGraph.Walk none none :=
    .cons (s, 0) h₀ (.cons (s, 1) h₁ (.cons (s, 2) h₂ .nil))
  refine isDicycleEdgeSet_iff.mpr ⟨none, mem_univ none, p, ?_, ?_, ?_⟩
  · simp [p, Graph.Walk.followsOrientation_cons, Graph.Walk.followsOrientation_nil]
  · simp [p, Graph.Walk.isPath_def]
  · ext e
    simp [p, hubTriangle]

/-- `uncountableHubOrientation` admits an explicit partition of its uncountable edge set into
directed 3-cycles `{ {(s, 0), (s, 1), (s, 2)} | s : Set ℕ }`. -/
theorem hasDicyclePartition_uncountableHubOrientation :
    HasDicyclePartition uncountableHubOrientation := by
  rw [hasDicyclePartition_iff]
  refine ⟨range hubTriangle, ?_, ?_, ?_⟩
  · rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hne
    refine disjoint_left.mpr fun e he₁ he₂ ↦ hne (congrArg hubTriangle ?_)
    exact (mem_hubTriangle_iff.mp he₁).symm.trans (mem_hubTriangle_iff.mp he₂)
  · ext e
    simp only [mem_sUnion, mem_range, exists_exists_eq_and, mem_hubTriangle_iff,
      edgeSet_uncountableHubGraph, mem_univ, iff_true]
    exact ⟨e.1, rfl⟩
  · rintro _ ⟨s, rfl⟩
    exact isDicycleEdgeSet_hubTriangle s

/-- `uncountableHubOrientation` is cut-balanced. -/
theorem isCutBalanced_uncountableHubOrientation : IsCutBalanced uncountableHubOrientation :=
  hasDicyclePartition_uncountableHubOrientation.isCutBalanced

/-- `uncountableHubGraph` admits an explicit partition of its uncountable edge set into cycles. -/
theorem hasCyclePartition_uncountableHubGraph : HasCyclePartition uncountableHubGraph := by
  obtain ⟨𝒞, hdisj, hcov, hcyc⟩ :=
    hasDicyclePartition_iff.mp hasDicyclePartition_uncountableHubOrientation
  refine hasCyclePartition_iff.mpr ⟨𝒞, hdisj, hcov, fun C hC ↦ ?_⟩
  obtain ⟨x, hx, p, _, hp_cyc, rfl⟩ := isDicycleEdgeSet_iff.mp (hcyc C hC)
  exact isCycleEdgeSet_iff.mpr ⟨x, hx, p, hp_cyc, rfl⟩

/-- Every edge cut of `uncountableHubGraph` is either finite of even cardinality or infinite. -/
theorem isCutEvenOrInfinite_uncountableHubGraph : IsCutEvenOrInfinite uncountableHubGraph :=
  hasCyclePartition_uncountableHubGraph.isCutEvenOrInfinite

end UncountableBouquet

/-! ### Section 2: Two-Way Infinite Directed Line on `ℤ` (Infinite-Cut Sharpness) -/

section IntLine

/-- Two-way infinite path multigraph on vertex set `ℤ` and edge set `ℤ`, where edge `n : ℤ` links
`n` and `n + 1`. -/
def intLineGraph : Graph ℤ ℤ where
  vertexSet := univ
  edgeSet := univ
  IsLink e x y := (x = e ∧ y = e + 1) ∨ (x = e + 1 ∧ y = e)
  isLink_symm := fun _ _ ↦
    ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ .inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ .inl ⟨hy, hx⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink := fun e ↦
    ⟨fun _ ↦ ⟨e, e + 1, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ mem_univ e⟩
  left_mem_of_isLink := fun _ x _ _ ↦ mem_univ x

@[simp]
theorem vertexSet_intLineGraph : V(intLineGraph) = univ := by
  rfl

@[simp]
theorem edgeSet_intLineGraph : E(intLineGraph) = univ := by
  rfl

@[simp]
theorem intLineGraph_isLink_iff (e x y : ℤ) :
    intLineGraph.IsLink e x y ↔ (x = e ∧ y = e + 1) ∨ (x = e + 1 ∧ y = e) := by
  exact Iff.rfl

/-- Canonical orientation of `intLineGraph` directing every edge `n : ℤ` from `tail = n` to
`head = n + 1`. -/
def intLineOrientation : intLineGraph.Orientation where
  tail e := ⟨e.1, mem_univ _⟩
  head e := ⟨e.1 + 1, mem_univ _⟩
  isLink _ := .inl ⟨rfl, rfl⟩

@[simp]
theorem intLineOrientation_tail (e : E(intLineGraph)) :
    (intLineOrientation.tail e : ℤ) = e.1 := by
  rfl

@[simp]
theorem intLineOrientation_head (e : E(intLineGraph)) :
    (intLineOrientation.head e : ℤ) = e.1 + 1 := by
  rfl

private theorem reachable_zero_intLineGraph (n : ℤ) : intLineGraph.Reachable 0 n := by
  induction n using Int.induction_on with
  | zero => exact Graph.Reachable.refl (mem_univ 0)
  | succ k ih =>
    exact ih.trans ((intLineGraph_isLink_iff (k : ℤ) (k : ℤ) ((k : ℤ) + 1)).mpr
      (.inl ⟨rfl, rfl⟩)).reachable
  | pred k ih =>
    have hlink : intLineGraph.IsLink (-(k : ℤ) - 1) (-(k : ℤ)) (-(k : ℤ) - 1) :=
      (intLineGraph_isLink_iff _ _ _).mpr (.inr ⟨by omega, rfl⟩)
    exact ih.trans hlink.reachable

/-- The two-way infinite line `intLineGraph` on `ℤ` is connected. -/
theorem intLineGraph_connected : intLineGraph.Connected :=
  Graph.connected_iff_forall_reachable.mpr ⟨⟨0, mem_univ 0⟩, fun x y _ _ ↦
    (reachable_zero_intLineGraph x).symm.trans (reachable_zero_intLineGraph y)⟩

@[simp]
theorem inEdgeSet_singleton_intLineOrientation (n : ℤ) :
    inEdgeSet intLineOrientation {n} = {n - 1} := by
  ext e
  simp only [mem_inEdgeSet_iff, edgeSet_intLineGraph, mem_univ, intLineOrientation_tail,
    intLineOrientation_head, mem_singleton_iff, exists_true_left]
  omega

@[simp]
theorem outEdgeSet_singleton_intLineOrientation (n : ℤ) :
    outEdgeSet intLineOrientation {n} = {n} := by
  ext e
  simp only [mem_outEdgeSet_iff, edgeSet_intLineGraph, mem_univ, intLineOrientation_tail,
    intLineOrientation_head, mem_singleton_iff, exists_true_left]
  omega

/-- Every singleton vertex `{n}` in `intLineOrientation` has ingoing edge cardinality `1`. -/
theorem card_inEdgeSet_singleton_intLine (n : ℤ) :
    #(inEdgeSet intLineOrientation {n}) = 1 := by
  simp

/-- Every singleton vertex `{n}` in `intLineOrientation` has outgoing edge cardinality `1`. -/
theorem card_outEdgeSet_singleton_intLine (n : ℤ) :
    #(outEdgeSet intLineOrientation {n}) = 1 := by
  simp

/-- Every singleton vertex `{n}` in `intLineOrientation` has equal ingoing and outgoing edge
cardinalities (both equal to `1`). -/
theorem card_inEdgeSet_eq_card_outEdgeSet_singleton_intLine (n : ℤ) :
    #(inEdgeSet intLineOrientation {n}) = #(outEdgeSet intLineOrientation {n}) := by
  simp

@[simp]
theorem outEdgeSet_nonneg_intLineOrientation :
    outEdgeSet intLineOrientation {n : ℤ | 0 ≤ n} = ∅ := by
  ext e
  simp only [mem_outEdgeSet_iff, edgeSet_intLineGraph, mem_univ, intLineOrientation_tail,
    intLineOrientation_head, mem_ofPred_eq, exists_true_left, mem_empty_iff_false, iff_false,
    not_and, not_not]
  omega

@[simp]
theorem inEdgeSet_nonneg_intLineOrientation :
    inEdgeSet intLineOrientation {n : ℤ | 0 ≤ n} = {-1} := by
  ext e
  simp only [mem_inEdgeSet_iff, edgeSet_intLineGraph, mem_univ, intLineOrientation_tail,
    intLineOrientation_head, mem_ofPred_eq, exists_true_left, mem_singleton_iff]
  omega

/-- Although every singleton vertex of `intLineOrientation` is degree-balanced, the infinite ray
`{n : ℤ | 0 ≤ n}` is overloaded (`#(outEdgeSet) = 0 < 1 = #(inEdgeSet)`). -/
theorem isOverloaded_nonneg_intLineOrientation :
    IsOverloaded intLineOrientation {n : ℤ | 0 ≤ n} := by
  simp [isOverloaded_iff]

/-- `intLineOrientation` is not cut-balanced. -/
theorem not_isCutBalanced_intLineOrientation : ¬ IsCutBalanced intLineOrientation :=
  fun h ↦ isCutBalanced_iff.mp h {n : ℤ | 0 ≤ n} isOverloaded_nonneg_intLineOrientation

/-- `intLineOrientation` does not admit a partition of its edges into directed cycles. -/
theorem not_hasDicyclePartition_intLineOrientation : ¬ HasDicyclePartition intLineOrientation :=
  fun h ↦ not_isCutBalanced_intLineOrientation h.isCutBalanced

end IntLine

end Papers.arxiv_1704_08830
