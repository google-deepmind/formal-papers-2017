module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, I. Vinod Reddy, "The
   Parameterized Complexity of Happy Colorings", arXiv:1708.03853v1,
   https://arxiv.org/abs/1708.03853v1. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1708_03853.CliqueModulatorLemma
public import Papers.arxiv_1708_03853.Defs

import Mathlib.Data.Finset.Card

/-!
# Concrete Non-Degenerate Witnesses for Happy Coloring Problems

Constructs concrete, non-degenerate instances (`≥ 4` vertices, partial precolorings, both YES and
NO instances) witnessing non-vacuity of the main decision problems (`MaxHappyVertices`,
`MaxHappyEdges`, and their bipartite, split, and cograph restrictions), clique modulators, and all
joint hypotheses of Lemma 1 (`cliqueUncolored_monochromatic_of_optimal`).

## Main definitions

* `Papers.arxiv_1708_03853.witnessC4Graph`, `Papers.arxiv_1708_03853.witnessC4Instance`:
  a partially precolored `4`-cycle (`C₄`), simultaneously bipartite and a cograph.
* `Papers.arxiv_1708_03853.witnessSplitGraph`, `Papers.arxiv_1708_03853.witnessSplitInstance`:
  a partially precolored `4`-vertex split graph (`K₃` with a pendant vertex).
* `Papers.arxiv_1708_03853.witnessLemma1Graph`, `Papers.arxiv_1708_03853.witnessLemma1Mod`,
  `Papers.arxiv_1708_03853.witnessLemma1Precolor`,
  `Papers.arxiv_1708_03853.witnessLemma1OptColoring`:
  a `6`-vertex graph with clique modulator `|X| = 2` and `|C_U| = 4 > 2 + 1` jointly inhabiting
  all hypotheses of Lemma 1.

## Main results

* `Papers.arxiv_1708_03853.witnessC4_mem_MaxHappyVerticesBipartite`,
  `Papers.arxiv_1708_03853.witnessC4_mem_MaxHappyVerticesCograph`,
  `Papers.arxiv_1708_03853.witnessC4_not_mem_MaxHappyVertices`:
  sharp YES (`k = 1`) and NO (`k = 2`) witnesses for `MHV` on bipartite graphs and cographs.
* `Papers.arxiv_1708_03853.witnessC4_mem_MaxHappyEdgesBipartite`,
  `Papers.arxiv_1708_03853.witnessC4_not_mem_MaxHappyEdges`:
  sharp YES (`k = 2`) and NO (`k = 3`) witnesses for `MHE` on bipartite graphs.
* `Papers.arxiv_1708_03853.witnessSplit_mem_MaxHappyVerticesSplit`,
  `Papers.arxiv_1708_03853.witnessSplit_mem_MaxHappyEdgesSplit`,
  `Papers.arxiv_1708_03853.witnessSplit_cliqueModulatorNum_le_one`:
  sharp split-graph YES/NO witnesses and clique-modulator bound.
* `Papers.arxiv_1708_03853.witnessLemma1_monochromatic`:
  joint non-vacuity witness exercising `cliqueUncolored_monochromatic_of_optimal`.

## References

* Neeldhara Misra, I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings*,
  arXiv:1708.03853 (2017).
-/

public section

namespace Papers.arxiv_1708_03853

open Cslib.Complexity

/-! ### 1. Bipartite and cograph witness (`C₄`) -/

/-- The `4`-cycle `C₄` encoded as a `Graph` on vertices `[0, 1, 2, 3]`. -/
def witnessC4Graph : Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]⟩

/-- A `2`-color partial precoloring of `C₄` with vertices `0 ↦ 0` and `2 ↦ 1` precolored and
vertices `1, 3` uncolored, with target `k`. -/
def witnessC4Instance (k : ℕ) : HappyColoringInstance :=
  ⟨witnessC4Graph, 2, [some 0, none, some 1, none], k⟩

private theorem witnessC4_adj_iff (u v : {w // w ∈ witnessC4Graph.vertices}) :
    witnessC4Graph.induced.Adj u v ↔
      (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
      (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) ∨
      (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2) ∨
      (u.1 = 3 ∧ v.1 = 0) ∨ (u.1 = 0 ∧ v.1 = 3) := by
  rcases u with ⟨u, _⟩
  rcases v with ⟨v, _⟩
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp only [witnessC4Graph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h⟩
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- `witnessC4Graph.induced` is bipartite. -/
theorem witnessC4_isBipartite : witnessC4Graph.induced.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v.1 = 0 ∨ v.1 = 2 then (0 : Fin 2) else 1) ?_⟩
  intro u v hadj
  rw [witnessC4_adj_iff] at hadj
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

private def witnessC4IsoCycle4 : witnessC4Graph.induced ≃g SimpleGraph.cycleGraph 4 where
  toFun v := ⟨v.1, by
    have hv := v.2
    simp only [witnessC4Graph, List.mem_cons, List.not_mem_nil, or_false] at hv
    omega⟩
  invFun i := ⟨i.1, by
    simp only [witnessC4Graph, List.mem_cons, List.not_mem_nil, or_false]
    omega⟩
  left_inv v := Subtype.ext rfl
  right_inv i := Fin.ext rfl
  map_rel_iff' {u v} := by
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    simp only [witnessC4Graph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rw [witnessC4_adj_iff]
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      · simp only [Equiv.coe_fn_mk, SimpleGraph.cycleGraph_adj]
        decide +revert

/-- `witnessC4Graph.induced` is a cograph (`P₄`-free). -/
theorem witnessC4_isCograph : witnessC4Graph.induced.IsCograph :=
  (SimpleGraph.Iso.isCograph_iff witnessC4IsoCycle4).mpr SimpleGraph.isCograph_cycleGraph_four

private def witnessC4Coloring : {v // v ∈ witnessC4Graph.vertices} → Fin 2 :=
  fun v => if v.1 = 2 then 1 else 0

private theorem witnessC4Coloring_extends (k : ℕ) :
    (witnessC4Instance k).ExtendsPrecoloring witnessC4Coloring := by
  intro ⟨v, hv⟩ col hpc
  simp only [witnessC4Instance, witnessC4Graph, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · change some 0 = some col at hpc
    exact Option.some.inj hpc
  · change none = some col at hpc
    cases hpc
  · change some 1 = some col at hpc
    exact Option.some.inj hpc
  · change none = some col at hpc
    cases hpc

/-- `witnessC4Instance 1` is a YES-instance of `MaxHappyVerticesBipartite`. -/
theorem witnessC4_mem_MaxHappyVerticesBipartite :
    witnessC4Instance 1 ∈ MaxHappyVerticesBipartite := by
  unfold witnessC4Instance
  refine ⟨witnessC4_isBipartite, witnessC4Coloring, witnessC4Coloring_extends 1, ?_⟩
  rw [← card_happyVertices]
  have hv0 : (⟨0, by simp [witnessC4Graph]⟩ : {v // v ∈ witnessC4Graph.vertices}) ∈
      happyVertices witnessC4Graph.induced witnessC4Coloring := by
    rw [mem_happyVertices]
    intro u hadj
    rw [witnessC4_adj_iff] at hadj
    rcases hadj with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
      ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp_all [witnessC4Coloring]
  exact Finset.one_le_card.mpr ⟨_, hv0⟩

/-- `witnessC4Instance 1` is a YES-instance of `MaxHappyVerticesCograph`. -/
theorem witnessC4_mem_MaxHappyVerticesCograph :
    witnessC4Instance 1 ∈ MaxHappyVerticesCograph :=
  ⟨witnessC4_isCograph, witnessC4_mem_MaxHappyVerticesBipartite.2⟩

/-- `witnessC4Instance 2` is a NO-instance of `MaxHappyVertices` (at most one vertex can be
happy). -/
theorem witnessC4_not_mem_MaxHappyVertices :
    witnessC4Instance 2 ∉ MaxHappyVertices := by
  unfold witnessC4Instance
  rintro ⟨c, hext, hcnt⟩
  rw [← card_happyVertices] at hcnt
  dsimp only at hcnt
  let v0 : {v // v ∈ witnessC4Graph.vertices} := ⟨0, by simp [witnessC4Graph]⟩
  let v1 : {v // v ∈ witnessC4Graph.vertices} := ⟨1, by simp [witnessC4Graph]⟩
  let v2 : {v // v ∈ witnessC4Graph.vertices} := ⟨2, by simp [witnessC4Graph]⟩
  let v3 : {v // v ∈ witnessC4Graph.vertices} := ⟨3, by simp [witnessC4Graph]⟩
  have hc0 : (c v0).1 = 0 := hext v0 0 (by
    simp [HappyColoringInstance.precolorAt_eq_getD, witnessC4Graph, v0])
  have hc2 : (c v2).1 = 1 := hext v2 1 (by
    simp [HappyColoringInstance.precolorAt_eq_getD, witnessC4Graph, v2])
  have hne02 : c v0 ≠ c v2 := fun h => by have := congrArg Fin.val h; omega
  have ha01 : witnessC4Graph.induced.Adj v0 v1 := (witnessC4_adj_iff v0 v1).mpr (by simp [v0, v1])
  have ha12 : witnessC4Graph.induced.Adj v1 v2 := (witnessC4_adj_iff v1 v2).mpr (by simp [v1, v2])
  have ha23 : witnessC4Graph.induced.Adj v2 v3 := (witnessC4_adj_iff v2 v3).mpr (by simp [v2, v3])
  have ha30 : witnessC4Graph.induced.Adj v3 v0 := (witnessC4_adj_iff v3 v0).mpr (by simp [v3, v0])
  have h1_not : v1 ∉ happyVertices witnessC4Graph.induced c := by
    intro h
    have hh := mem_happyVertices.mp h
    exact hne02 ((hh v0 ha01.symm).trans (hh v2 ha12).symm)
  have h3_not : v3 ∉ happyVertices witnessC4Graph.induced c := by
    intro h
    have hh := mem_happyVertices.mp h
    exact hne02 ((hh v0 ha30).trans (hh v2 ha23.symm).symm)
  have h02_not : ¬ (v0 ∈ happyVertices witnessC4Graph.induced c ∧
      v2 ∈ happyVertices witnessC4Graph.induced c) := by
    rintro ⟨h0, h2⟩
    have h0' := mem_happyVertices.mp h0 v1 ha01
    have h2' := mem_happyVertices.mp h2 v1 ha12.symm
    exact hne02 (h0'.symm.trans h2')
  have hcard : (happyVertices witnessC4Graph.induced c).card ≤ 1 := by
    by_cases h0 : v0 ∈ happyVertices witnessC4Graph.induced c
    · have h2 : v2 ∉ happyVertices witnessC4Graph.induced c := fun h => h02_not ⟨h0, h⟩
      have hsub : happyVertices witnessC4Graph.induced c ⊆ {v0} := by
        intro ⟨u, hu⟩ hmem
        simp only [witnessC4Graph, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact Finset.mem_singleton.mpr (Subtype.ext rfl)
        · exact absurd hmem h1_not
        · exact absurd hmem h2
        · exact absurd hmem h3_not
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton v0)
    · have hsub : happyVertices witnessC4Graph.induced c ⊆ {v2} := by
        intro ⟨u, hu⟩ hmem
        simp only [witnessC4Graph, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact absurd hmem h0
        · exact absurd hmem h1_not
        · exact Finset.mem_singleton.mpr (Subtype.ext rfl)
        · exact absurd hmem h3_not
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton v2)
  omega

/-- `witnessC4Instance 2` is a YES-instance of `MaxHappyEdgesBipartite`. -/
theorem witnessC4_mem_MaxHappyEdgesBipartite :
    witnessC4Instance 2 ∈ MaxHappyEdgesBipartite := by
  unfold witnessC4Instance
  refine ⟨witnessC4_isBipartite, witnessC4Coloring, witnessC4Coloring_extends 2, ?_⟩
  rw [← card_happyEdges]
  let v0 : {v // v ∈ witnessC4Graph.vertices} := ⟨0, by simp [witnessC4Graph]⟩
  let v1 : {v // v ∈ witnessC4Graph.vertices} := ⟨1, by simp [witnessC4Graph]⟩
  let v3 : {v // v ∈ witnessC4Graph.vertices} := ⟨3, by simp [witnessC4Graph]⟩
  have he1 : s(v0, v1) ∈ happyEdges witnessC4Graph.induced witnessC4Coloring := by
    rw [mem_happyEdges, isHappyEdge_mk_iff]
    exact ⟨(witnessC4_adj_iff v0 v1).mpr (by simp [v0, v1]), by simp [witnessC4Coloring, v0, v1]⟩
  have he2 : s(v3, v0) ∈ happyEdges witnessC4Graph.induced witnessC4Coloring := by
    rw [mem_happyEdges, isHappyEdge_mk_iff]
    exact ⟨(witnessC4_adj_iff v3 v0).mpr (by simp [v3, v0]), by simp [witnessC4Coloring, v3, v0]⟩
  have hne : s(v0, v1) ≠ s(v3, v0) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · have := congrArg Subtype.val h1; simp [v0, v3] at this
    · have := congrArg Subtype.val h2; simp [v1, v3] at this
  have hsub : ({s(v0, v1), s(v3, v0)} : Finset _) ⊆
      happyEdges witnessC4Graph.induced witnessC4Coloring := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | h
    · exact he1
    · exact (Finset.mem_singleton.mp h) ▸ he2
  exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)

/-- `witnessC4Instance 3` is a NO-instance of `MaxHappyEdges` (at most two edges can be happy). -/
theorem witnessC4_not_mem_MaxHappyEdges :
    witnessC4Instance 3 ∉ MaxHappyEdges := by
  unfold witnessC4Instance
  rintro ⟨c, hext, hcnt⟩
  rw [← card_happyEdges] at hcnt
  dsimp only at hcnt
  let v0 : {v // v ∈ witnessC4Graph.vertices} := ⟨0, by simp [witnessC4Graph]⟩
  let v1 : {v // v ∈ witnessC4Graph.vertices} := ⟨1, by simp [witnessC4Graph]⟩
  let v2 : {v // v ∈ witnessC4Graph.vertices} := ⟨2, by simp [witnessC4Graph]⟩
  let v3 : {v // v ∈ witnessC4Graph.vertices} := ⟨3, by simp [witnessC4Graph]⟩
  have hc0 : (c v0).1 = 0 := hext v0 0 (by
    simp [HappyColoringInstance.precolorAt_eq_getD, witnessC4Graph, v0])
  have hc2 : (c v2).1 = 1 := hext v2 1 (by
    simp [HappyColoringInstance.precolorAt_eq_getD, witnessC4Graph, v2])
  have hne02 : c v0 ≠ c v2 := fun h => by have := congrArg Fin.val h; omega
  let e1 : Sym2 {v // v ∈ witnessC4Graph.vertices} :=
    if c v1 = c v0 then s(v0, v1) else s(v1, v2)
  let e2 : Sym2 {v // v ∈ witnessC4Graph.vertices} :=
    if c v3 = c v0 then s(v3, v0) else s(v2, v3)
  have hsub : happyEdges witnessC4Graph.induced c ⊆ {e1, e2} := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      rw [mem_happyEdges, isHappyEdge_mk_iff, witnessC4_adj_iff] at he
      rcases he with ⟨hadj, hcol⟩
      rcases u with ⟨u, hu⟩
      rcases w with ⟨w, hw⟩
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h10 : c v1 = c v0 := hcol.symm
        exact Finset.mem_insert.mpr (Or.inl (by simp only [e1, h10, ↓reduceIte]; rfl))
      · have h10 : c v1 = c v0 := hcol
        exact Finset.mem_insert.mpr
          (Or.inl (by simp only [e1, h10, ↓reduceIte]; exact Sym2.eq_swap))
      · have h10 : c v1 ≠ c v0 := fun h => hne02 (h.symm.trans hcol)
        exact Finset.mem_insert.mpr (Or.inl (by simp only [e1, h10, ↓reduceIte]; rfl))
      · have h10 : c v1 ≠ c v0 := fun h => hne02 (h.symm.trans hcol.symm)
        exact Finset.mem_insert.mpr
          (Or.inl (by simp only [e1, h10, ↓reduceIte]; exact Sym2.eq_swap))
      · have h30 : c v3 ≠ c v0 := fun h => hne02 (h.symm.trans hcol.symm)
        exact Finset.mem_insert_of_mem
          (Finset.mem_singleton.mpr (by simp only [e2, h30, ↓reduceIte]; rfl))
      · have h30 : c v3 ≠ c v0 := fun h => hne02 (h.symm.trans hcol)
        exact Finset.mem_insert_of_mem
          (Finset.mem_singleton.mpr (by simp only [e2, h30, ↓reduceIte]; exact Sym2.eq_swap))
      · have h30 : c v3 = c v0 := hcol
        exact Finset.mem_insert_of_mem
          (Finset.mem_singleton.mpr (by simp only [e2, h30, ↓reduceIte]; rfl))
      · have h30 : c v3 = c v0 := hcol.symm
        exact Finset.mem_insert_of_mem
          (Finset.mem_singleton.mpr (by simp only [e2, h30, ↓reduceIte]; exact Sym2.eq_swap))
  have hle : (happyEdges witnessC4Graph.induced c).card ≤ 2 :=
    (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

/-! ### 2. Split graph and clique-modulator witness (`K₃` with pendant edge) -/

/-- A `4`-vertex split graph: triangle `K₃` on `{0, 1, 2}` plus pendant edge `(0, 3)`. -/
def witnessSplitGraph : Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (1, 2), (0, 3)]⟩

/-- A `2`-color partial precoloring of `witnessSplitGraph` with `0 ↦ 0` and `3 ↦ 1` precolored and
`1, 2` uncolored, with target `k`. -/
def witnessSplitInstance (k : ℕ) : HappyColoringInstance :=
  ⟨witnessSplitGraph, 2, [some 0, none, none, some 1], k⟩

private theorem witnessSplit_adj_iff (u v : {w // w ∈ witnessSplitGraph.vertices}) :
    witnessSplitGraph.induced.Adj u v ↔
      (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
      (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) ∨
      (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) ∨
      (u.1 = 0 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 0) := by
  rcases u with ⟨u, _⟩
  rcases v with ⟨v, _⟩
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp only [witnessSplitGraph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h⟩
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- `witnessSplitGraph.induced` is a split graph (`K = {0, 1, 2}`, `I = {3}`). -/
theorem witnessSplit_isSplit : witnessSplitGraph.induced.IsSplit := by
  rw [SimpleGraph.isSplit_iff_exists_union_eq_univ]
  refine ⟨{v | v.1 < 3}, {v | 3 ≤ v.1}, ?_, ?_, ?_⟩
  · ext v; simp [lt_or_ge]
  · intro ⟨u, hu⟩ huK ⟨v, hv⟩ hvK hne
    simp only [Set.mem_ofPred_eq] at huK hvK
    simp only [witnessSplitGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    have hne' : u ≠ v := fun h => hne (Subtype.ext h)
    rw [witnessSplit_adj_iff]
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> simp_all
  · intro ⟨u, hu⟩ huI ⟨v, hv⟩ hvI hne _
    simp only [Set.mem_ofPred_eq] at huI hvI
    simp only [witnessSplitGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    have hne' : u ≠ v := fun h => hne (Subtype.ext h)
    omega

/-- `witnessSplitGraph` has clique modulator number at most `1` (removing `{3}` leaves `K₃`). -/
theorem witnessSplit_cliqueModulatorNum_le_one : cliqueModulatorNum witnessSplitGraph ≤ 1 := by
  rw [cliqueModulatorNum_le_iff]
  refine ⟨{⟨3, by simp [witnessSplitGraph]⟩}, by simp, ?_⟩
  intro ⟨u, hu⟩ huC ⟨v, hv⟩ hvC hne
  simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff] at huC hvC
  simp only [witnessSplitGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
  have hne' : u ≠ v := fun h => hne (Subtype.ext h)
  have hu3 : u ≠ 3 := fun h => huC (Subtype.ext h)
  have hv3 : v ≠ 3 := fun h => hvC (Subtype.ext h)
  rw [witnessSplit_adj_iff]
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> simp_all

private def witnessSplitColoring : {v // v ∈ witnessSplitGraph.vertices} → Fin 2 :=
  fun v => if v.1 = 3 then 1 else 0

private theorem witnessSplitColoring_extends (k : ℕ) :
    (witnessSplitInstance k).ExtendsPrecoloring witnessSplitColoring := by
  intro ⟨v, hv⟩ col hpc
  simp only [witnessSplitInstance, witnessSplitGraph, List.mem_cons, List.not_mem_nil,
    or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · change some 0 = some col at hpc
    exact Option.some.inj hpc
  · change none = some col at hpc
    cases hpc
  · change none = some col at hpc
    cases hpc
  · change some 1 = some col at hpc
    exact Option.some.inj hpc

/-- `witnessSplitInstance 2` is a YES-instance of `MaxHappyVerticesSplit`. -/
theorem witnessSplit_mem_MaxHappyVerticesSplit :
    witnessSplitInstance 2 ∈ MaxHappyVerticesSplit := by
  unfold witnessSplitInstance
  refine ⟨witnessSplit_isSplit, witnessSplitColoring, witnessSplitColoring_extends 2, ?_⟩
  rw [← card_happyVertices]
  let v1 : {v // v ∈ witnessSplitGraph.vertices} := ⟨1, by simp [witnessSplitGraph]⟩
  let v2 : {v // v ∈ witnessSplitGraph.vertices} := ⟨2, by simp [witnessSplitGraph]⟩
  have hv1 : v1 ∈ happyVertices witnessSplitGraph.induced witnessSplitColoring := by
    rw [mem_happyVertices]
    intro u hadj
    rw [witnessSplit_adj_iff] at hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all [witnessSplitColoring, v1]
  have hv2 : v2 ∈ happyVertices witnessSplitGraph.induced witnessSplitColoring := by
    rw [mem_happyVertices]
    intro u hadj
    rw [witnessSplit_adj_iff] at hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all [witnessSplitColoring, v2]
  have hne : v1 ≠ v2 := fun h => by have := congrArg Subtype.val h; simp [v1, v2] at this
  have hsub : ({v1, v2} : Finset _) ⊆
      happyVertices witnessSplitGraph.induced witnessSplitColoring := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | h
    · exact hv1
    · exact (Finset.mem_singleton.mp h) ▸ hv2
  exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)

/-- `witnessSplitInstance 3` is a NO-instance of `MaxHappyVertices`. -/
theorem witnessSplit_not_mem_MaxHappyVertices :
    witnessSplitInstance 3 ∉ MaxHappyVertices := by
  unfold witnessSplitInstance
  rintro ⟨c, hext, hcnt⟩
  rw [← card_happyVertices] at hcnt
  dsimp only at hcnt
  let v0 : {v // v ∈ witnessSplitGraph.vertices} := ⟨0, by simp [witnessSplitGraph]⟩
  let v1 : {v // v ∈ witnessSplitGraph.vertices} := ⟨1, by simp [witnessSplitGraph]⟩
  let v2 : {v // v ∈ witnessSplitGraph.vertices} := ⟨2, by simp [witnessSplitGraph]⟩
  let v3 : {v // v ∈ witnessSplitGraph.vertices} := ⟨3, by simp [witnessSplitGraph]⟩
  have hc0 : (c v0).1 = 0 := hext v0 0 (by
    simp [HappyColoringInstance.precolorAt_eq_getD, witnessSplitGraph, v0])
  have hc3 : (c v3).1 = 1 := hext v3 1 (by
    simp [HappyColoringInstance.precolorAt_eq_getD, witnessSplitGraph, v3])
  have hne03 : c v0 ≠ c v3 := fun h => by have := congrArg Fin.val h; omega
  have ha03 : witnessSplitGraph.induced.Adj v0 v3 :=
    (witnessSplit_adj_iff v0 v3).mpr (by simp [v0, v3])
  have hsub : happyVertices witnessSplitGraph.induced c ⊆ {v1, v2} := by
    intro ⟨u, hu⟩ hmem
    simp only [witnessSplitGraph, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact absurd ((mem_happyVertices.mp hmem) v3 ha03).symm hne03
    · exact Finset.mem_insert_self v1 _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v2)
    · exact absurd ((mem_happyVertices.mp hmem) v0 ha03.symm) hne03
  have hle : (happyVertices witnessSplitGraph.induced c).card ≤ 2 :=
    (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

/-- `witnessSplitInstance 3` is a YES-instance of `MaxHappyEdgesSplit`. -/
theorem witnessSplit_mem_MaxHappyEdgesSplit :
    witnessSplitInstance 3 ∈ MaxHappyEdgesSplit := by
  unfold witnessSplitInstance
  refine ⟨witnessSplit_isSplit, witnessSplitColoring, witnessSplitColoring_extends 3, ?_⟩
  rw [← card_happyEdges]
  let v0 : {v // v ∈ witnessSplitGraph.vertices} := ⟨0, by simp [witnessSplitGraph]⟩
  let v1 : {v // v ∈ witnessSplitGraph.vertices} := ⟨1, by simp [witnessSplitGraph]⟩
  let v2 : {v // v ∈ witnessSplitGraph.vertices} := ⟨2, by simp [witnessSplitGraph]⟩
  have he01 : s(v0, v1) ∈ happyEdges witnessSplitGraph.induced witnessSplitColoring := by
    rw [mem_happyEdges, isHappyEdge_mk_iff]
    exact ⟨(witnessSplit_adj_iff v0 v1).mpr (by simp [v0, v1]),
      by simp [witnessSplitColoring, v0, v1]⟩
  have he02 : s(v0, v2) ∈ happyEdges witnessSplitGraph.induced witnessSplitColoring := by
    rw [mem_happyEdges, isHappyEdge_mk_iff]
    exact ⟨(witnessSplit_adj_iff v0 v2).mpr (by simp [v0, v2]),
      by simp [witnessSplitColoring, v0, v2]⟩
  have he12 : s(v1, v2) ∈ happyEdges witnessSplitGraph.induced witnessSplitColoring := by
    rw [mem_happyEdges, isHappyEdge_mk_iff]
    exact ⟨(witnessSplit_adj_iff v1 v2).mpr (by simp [v1, v2]),
      by simp [witnessSplitColoring, v1, v2]⟩
  have hne1 : s(v0, v1) ≠ s(v0, v2) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, hb⟩ | ⟨ha, _⟩
    · have := congrArg Subtype.val hb; simp [v1, v2] at this
    · have := congrArg Subtype.val ha; simp [v0, v2] at this
  have hne2 : s(v0, v1) ≠ s(v1, v2) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
    · have := congrArg Subtype.val ha; simp [v0, v1] at this
    · have := congrArg Subtype.val ha; simp [v0, v2] at this
  have hne3 : s(v0, v2) ≠ s(v1, v2) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
    · have := congrArg Subtype.val ha; simp [v0, v1] at this
    · have := congrArg Subtype.val ha; simp [v0, v2] at this
  have hsub : ({s(v0, v1), s(v0, v2), s(v1, v2)} : Finset _) ⊆
      happyEdges witnessSplitGraph.induced witnessSplitColoring := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | h
    · exact he01
    · rcases Finset.mem_insert.mp h with rfl | h'
      · exact he02
      · exact (Finset.mem_singleton.mp h') ▸ he12
  have hcard : ({s(v0, v1), s(v0, v2), s(v1, v2)} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne3]
    simp [hne1, hne2]
  exact hcard ▸ Finset.card_le_card hsub

/-- `witnessSplitInstance 4` is a NO-instance of `MaxHappyEdges`. -/
theorem witnessSplit_not_mem_MaxHappyEdges :
    witnessSplitInstance 4 ∉ MaxHappyEdges := by
  unfold witnessSplitInstance
  rintro ⟨c, hext, hcnt⟩
  rw [← card_happyEdges] at hcnt
  dsimp only at hcnt
  let v0 : {v // v ∈ witnessSplitGraph.vertices} := ⟨0, by simp [witnessSplitGraph]⟩
  let v1 : {v // v ∈ witnessSplitGraph.vertices} := ⟨1, by simp [witnessSplitGraph]⟩
  let v2 : {v // v ∈ witnessSplitGraph.vertices} := ⟨2, by simp [witnessSplitGraph]⟩
  let v3 : {v // v ∈ witnessSplitGraph.vertices} := ⟨3, by simp [witnessSplitGraph]⟩
  have hc0 : (c v0).1 = 0 := hext v0 0 (by
    simp [HappyColoringInstance.precolorAt_eq_getD, witnessSplitGraph, v0])
  have hc3 : (c v3).1 = 1 := hext v3 1 (by
    simp [HappyColoringInstance.precolorAt_eq_getD, witnessSplitGraph, v3])
  have hne03 : c v0 ≠ c v3 := fun h => by have := congrArg Fin.val h; omega
  have hsub : happyEdges witnessSplitGraph.induced c ⊆ {s(v0, v1), s(v0, v2), s(v1, v2)} := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      rw [mem_happyEdges, isHappyEdge_mk_iff, witnessSplit_adj_iff] at he
      rcases he with ⟨hadj, hcol⟩
      rcases u with ⟨u, hu⟩
      rcases w with ⟨w, hw⟩
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert.mpr (Or.inl Sym2.eq_swap)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl Sym2.eq_swap))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr Sym2.eq_swap))
      · exact absurd hcol hne03
      · exact absurd hcol.symm hne03
  have hle : (happyEdges witnessSplitGraph.induced c).card ≤ 3 :=
    (Finset.card_le_card hsub).trans Finset.card_le_three
  omega

/-! ### 3. Joint-hypothesis non-vacuity witness for Lemma 1 (`Fin 6`) -/

/-- A `6`-vertex simple graph consisting of a `K₄` clique `{2, 3, 4, 5}`, a `2`-vertex modulator
`X = {0, 1}`, and two cross edges `(0, 2)` and `(1, 3)`. -/
def witnessLemma1Graph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧
    ((2 ≤ u.1 ∧ 2 ≤ v.1) ∨
     (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) ∨
     (u.1 = 1 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 1))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The `2`-vertex clique modulator `X = {0, 1}` of `witnessLemma1Graph`. -/
def witnessLemma1Mod : Finset (Fin 6) := {0, 1}

/-- Partial `2`-coloring of `witnessLemma1Graph`: `0 ↦ 0`, `1 ↦ 1`, and `{2, 3, 4, 5}` uncolored. -/
def witnessLemma1Precolor : Fin 6 → Option (Fin 2) :=
  fun v => if v = 0 then some 0 else if v = 1 then some 1 else none

/-- Optimal `MHE` coloring of `witnessLemma1Graph` extending `witnessLemma1Precolor`: colors
`1 ↦ 1` and every other vertex (`0, 2, 3, 4, 5`) with `0` (achieving `7` of `8` edges happy). -/
def witnessLemma1OptColoring : Fin 6 → Fin 2 :=
  fun v => if v = 1 then 1 else 0

/-- `witnessLemma1Mod` is a clique modulator of `witnessLemma1Graph`. -/
theorem witnessLemma1_isCliqueModulator :
    IsCliqueModulator witnessLemma1Graph (witnessLemma1Mod : Set (Fin 6)) := by
  intro u hu v hv hne
  simp only [witnessLemma1Mod, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu hv
  have hu2 : 2 ≤ u.1 := by
    have h0 : u.1 ≠ 0 := fun h => hu.1 (Fin.ext h)
    have h1 : u.1 ≠ 1 := fun h => hu.2 (Fin.ext h)
    omega
  have hv2 : 2 ≤ v.1 := by
    have h0 : v.1 ≠ 0 := fun h => hv.1 (Fin.ext h)
    have h1 : v.1 ≠ 1 := fun h => hv.2 (Fin.ext h)
    omega
  exact ⟨hne, Or.inl ⟨hu2, hv2⟩⟩

/-- `witnessLemma1OptColoring` extends `witnessLemma1Precolor`. -/
theorem witnessLemma1_extends :
    ∀ v col, witnessLemma1Precolor v = some col → witnessLemma1OptColoring v = col := by
  intro v col hpc
  unfold witnessLemma1Precolor at hpc
  unfold witnessLemma1OptColoring
  by_cases h0 : v = 0
  · subst h0
    simp only [↓reduceIte, Option.some.injEq] at hpc
    subst hpc; decide
  · by_cases h1 : v = 1
    · subst h1
      simp only [h0, ↓reduceIte, Option.some.injEq] at hpc
      subst hpc; rfl
    · simp only [h0, h1, ↓reduceIte, reduceCtorEq] at hpc

/-- `witnessLemma1OptColoring` maximizes `happyEdgeCount` among all extensions of
`witnessLemma1Precolor`. -/
theorem witnessLemma1_optimal :
    ∀ c' : Fin 6 → Fin 2,
      (∀ v col, witnessLemma1Precolor v = some col → c' v = col) →
      happyEdgeCount witnessLemma1Graph c' ≤
        happyEdgeCount witnessLemma1Graph witnessLemma1OptColoring := by
  classical
  intro c' hc'
  have he13 : s((1 : Fin 6), (3 : Fin 6)) ∈ witnessLemma1Graph.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    exact ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have hopt_eq : happyEdges witnessLemma1Graph witnessLemma1OptColoring =
      witnessLemma1Graph.edgeFinset.erase s((1 : Fin 6), (3 : Fin 6)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_happyEdges, isHappyEdge_mk_iff, Finset.mem_erase,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨hadj, hcol⟩
        refine ⟨?_, hadj⟩
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [witnessLemma1OptColoring] at hcol
      · rintro ⟨hne, hadj⟩
        refine ⟨hadj, ?_⟩
        by_cases hu : u = 1
        · subst hu
          rcases hadj with ⟨_, h⟩
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · simp at h1
          · simp at h1
          · simp at h1
          · exact absurd (by rw [show v = 3 from Fin.ext h2]) hne
          · simp at h1
        · by_cases hv : v = 1
          · subst hv
            rcases hadj with ⟨_, h⟩
            rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
            · simp at h2
            · simp at h2
            · simp at h2
            · simp at h2
            · exact absurd (by rw [show u = 3 from Fin.ext h1]; exact Sym2.eq_swap) hne
          · simp [witnessLemma1OptColoring, hu, hv]
  have hc0 : c' 0 = 0 := hc' 0 0 (by simp [witnessLemma1Precolor])
  have hc1 : c' 1 = 1 := hc' 1 1 (by simp [witnessLemma1Precolor])
  have hex_bad : ∃ e ∈ witnessLemma1Graph.edgeFinset, e ∉ happyEdges witnessLemma1Graph c' := by
    by_cases h02 : c' 0 = c' 2
    · by_cases h13 : c' 1 = c' 3
      · refine ⟨s((2 : Fin 6), (3 : Fin 6)), ?_, ?_⟩
        · rw [SimpleGraph.mem_edgeFinset]
          exact ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
        · rw [mem_happyEdges, isHappyEdge_mk_iff]
          intro h
          have h01 : (0 : Fin 2) = 1 := hc0.symm.trans (h02.trans (h.2.trans (h13.symm.trans hc1)))
          exact absurd h01 (by decide)
      · refine ⟨s((1 : Fin 6), (3 : Fin 6)), he13, ?_⟩
        rw [mem_happyEdges, isHappyEdge_mk_iff]
        exact fun h => h13 h.2
    · refine ⟨s((0 : Fin 6), (2 : Fin 6)), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        exact ⟨by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · rw [mem_happyEdges, isHappyEdge_mk_iff]
        exact fun h => h02 h.2
  obtain ⟨e, he_in, he_not⟩ := hex_bad
  have hsub : happyEdges witnessLemma1Graph c' ⊆ witnessLemma1Graph.edgeFinset.erase e := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨fun hxe => he_not (hxe ▸ hx), ?_⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact (mem_happyEdges.mp hx).1
  rw [← card_happyEdges, ← card_happyEdges, hopt_eq, Finset.card_erase_of_mem he13]
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem he_in)

/-- In `witnessLemma1Graph`, `|C_U| = 4 > 3 = |X| + 1`. -/
theorem witnessLemma1_card_gt :
    witnessLemma1Mod.card + 1 <
      (Finset.univ.filter fun v => v ∉ witnessLemma1Mod ∧ witnessLemma1Precolor v = none).card := by
  have hmod : witnessLemma1Mod.card = 2 := by
    unfold witnessLemma1Mod
    exact Finset.card_pair (by decide)
  have hcu : (Finset.univ.filter fun v =>
      v ∉ witnessLemma1Mod ∧ witnessLemma1Precolor v = none) = {2, 3, 4, 5} := by
    ext v
    fin_cases v <;> simp [witnessLemma1Mod, witnessLemma1Precolor]
  rw [hmod, hcu]
  decide

/-- Concrete instantiation of Lemma 1 (`cliqueUncolored_monochromatic_of_optimal`) on the
non-degenerate `6`-vertex graph `witnessLemma1Graph`, confirming joint non-vacuity of all
hypotheses. -/
theorem witnessLemma1_monochromatic :
    ∀ u ∈ Finset.univ.filter (fun v => v ∉ witnessLemma1Mod ∧ witnessLemma1Precolor v = none),
      ∀ v ∈ Finset.univ.filter (fun v => v ∉ witnessLemma1Mod ∧ witnessLemma1Precolor v = none),
        witnessLemma1OptColoring u = witnessLemma1OptColoring v :=
  cliqueUncolored_monochromatic_of_optimal witnessLemma1Graph witnessLemma1Mod
    witnessLemma1_isCliqueModulator witnessLemma1Precolor witnessLemma1OptColoring
    witnessLemma1_extends witnessLemma1_optimal witnessLemma1_card_gt

end Papers.arxiv_1708_03853
