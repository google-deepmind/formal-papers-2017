module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom C. van der Zanden, Hans L. Bodlaender,
   "Computing Treewidth on the GPU", arXiv:1709.09990, https://arxiv.org/abs/1709.09990.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_09990.BloomFilter
public import Papers.arxiv_1709_09990.LoopUnnesting
public import Papers.arxiv_1709_09990.MinorMinWidth
public import Papers.arxiv_1709_09990.Optimizations

/-!
# Concrete Non-Degenerate Witnesses and Joint Non-Vacuity

This module provides concrete, unconditional, non-degenerate intended-domain witnesses exercising
the main definitions and theorems of `Papers.arxiv_1709_09990`:

- **4-cycle `c4Graph`** (`Fin 4`, non-chordal): `treewidth = 2`, exact `computeTreewidthFin = 2`,
  fill-in degree after eliminating vertex `0`, and `(x, y)`-loop unnesting agreement across all
  five Table 6 configurations `(1, 1)`, `(3, 2)`, `(1, ∞)`, `(∞, 1)`, `(∞, ∞)`.
- **Diamond graph `witnessDiamondGraph`** (`Fin 4`, non-complete with triangle clique `{0, 1, 2}`):
  witnesses clique-suffix skipping (`computeTreewidthWithCliqueAdj`), early termination, and
  common-neighbor contraction degree updates (`degree_contractEdge_merged`,
  `degree_contractEdge_other_of_common_neighbor`).
- **Complete bipartite graph `k23Graph`** ($K_{2,3}$ on `Fin 5`): non-adjacent vertices `0, 1`
  joined by `3 = 2 + 1` internally vertex-disjoint paths, witnessing strict safe edge addition
  (`hasTreewidthLe_sup_edge_of_disjoint_paths`, `disjointPathAugment_treewidth_le_iff`).
- **Paw graph `pawGraph`** (triangle + pendant edge on `Fin 4`): witnesses the strict separation
  `minDegree = 1 < 2 = secondMinDegree = treewidth` (`main.tex:173`).
- **Bloom filter & Monte Carlo witnesses**: concrete `NoFalseNegatives` trace, genuine collision
  false-positive witness, true-negative witness, `paper_bloom_fp_bound` at `(m, n) = (2400, 100)`,
  and a strictly pruned `PrunedWavefrontSeq` witness on `c4Graph`.

## Main definitions

- `Papers.arxiv_1709_09990.c4Graph`, `Papers.arxiv_1709_09990.witnessDiamondGraph`,
  `Papers.arxiv_1709_09990.k23Graph`, `Papers.arxiv_1709_09990.pawGraph`,
  `Papers.arxiv_1709_09990.demoBloomHash`

## Main results

- `Papers.arxiv_1709_09990.c4Graph_witness`
- `Papers.arxiv_1709_09990.witnessDiamondGraph_clique_witness`
- `Papers.arxiv_1709_09990.k23Graph_disjointPaths_witness`
- `Papers.arxiv_1709_09990.pawGraph_secondMinDegree_strict_witness`
- `Papers.arxiv_1709_09990.witnessDiamondGraph_contraction_witness`
- `Papers.arxiv_1709_09990.bloomFilter_nonvacuity_witness`
- `Papers.arxiv_1709_09990.c4Graph_loopUnnesting_witness`
-/

public section

namespace Papers.arxiv_1709_09990

open SimpleGraph
open Cslib.DataStructure.ApproximateMembership

section ConcreteGraphs

/-- Concrete 4-cycle graph $C_4$ on `Fin 4` (`0 - 1 - 2 - 3 - 0`). -/
@[expose] def c4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by omega⟩

instance instDecidableRelC4Graph : DecidableRel c4Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val))

/-- Concrete diamond graph on `Fin 4`: $K_4$ minus edge `{0, 3}`, containing the triangle clique
`{0, 1, 2}` and non-adjacent pair `(0, 3)` whose two common neighbors are `1` and `2`. -/
@[expose] def witnessDiamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
  symm := ⟨fun _ _ ⟨hne, hno⟩ ↦
    ⟨hne.symm, fun h ↦ hno (h.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩)
      (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

instance instDecidableRelDiamondGraph : DecidableRel witnessDiamondGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))))

/-- Concrete complete bipartite graph $K_{2,3}$ on `Fin 5` with parts `{0, 1}` and `{2, 3, 4}`. -/
@[expose] def k23Graph : SimpleGraph (Fin 5) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h ↦ by omega⟩

instance instDecidableRelK23Graph : DecidableRel k23Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)))

/-- Concrete paw graph on `Fin 4`: triangle `{0, 1, 2}` with pendant edge `2 - 3`, having degree
sequence `(1, 2, 2, 3)`. -/
@[expose] def pawGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u ≠ v ∧ u.val < 3 ∧ v.val < 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, hu, hv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨hne.symm, hv, hu⟩
    · exact .inr (.inr ⟨rfl, rfl⟩)
    · exact .inr (.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hne, _, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne rfl
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2⟩

instance instDecidableRelPawGraph : DecidableRel pawGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u ≠ v ∧ u.val < 3 ∧ v.val < 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- Concrete 2-hash family on `Fin 4` used in the Bloom-filter collision witness. -/
@[expose] def demoBloomHash (i : Fin 2) (x : Fin 4) : Fin 4 :=
  if i.val = 0 then x else ⟨(x.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

end ConcreteGraphs

section EliminationAndAlgorithmWitnesses

private lemma treewidth_le_two_of_fin4_deg_le {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj]
    (v₀ : Fin 4) (hdeg : G.degree v₀ ≤ 2) : G.treewidth ≤ 2 := by
  rw [treewidth_le_iff_exists_elimOrdering]
  let σ : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := Equiv.swap 0 v₀
  refine ⟨σ, elimWidth_le_iff.mpr fun i ↦ ?_⟩
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, by decide⟩ := Fin.ext hi
    subst hi0
    have hpre : prefixSet σ ⟨0, by decide⟩ = ∅ := by
      ext u; rw [mem_prefixSet_iff]; simp
    have hσ0 : σ ⟨0, by decide⟩ = v₀ := Equiv.swap_apply_left 0 v₀
    rw [hpre, hσ0, elimDeg_empty]
    exact hdeg
  · have hv : σ i ∉ prefixSet σ i := by rw [mem_prefixSet_iff]; simp
    have hle := elimDeg_le_card_sdiff_sub_one G (prefixSet σ i) hv
    have hcard4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    rw [card_prefixSet] at hle
    omega

private lemma c4Graph_deg (v : Fin 4) : c4Graph.degree v = 2 := by
  fin_cases v <;> decide

private lemma c4Graph_minDegree : c4Graph.minDegree = 2 := by
  apply le_antisymm
  · exact (c4Graph.minDegree_le_degree 0).trans (le_of_eq (c4Graph_deg 0))
  · obtain ⟨v, hv⟩ := c4Graph.exists_minimal_degree_vertex
    rw [hv, c4Graph_deg v]

private lemma c4Graph_elimDeg_singleton_one : elimDeg c4Graph {0} 1 = 2 := by
  rw [← card_elimReachableFinset]
  have hset : elimReachableFinset c4Graph {0} 1 = {2, 3} := by
    ext w
    rw [mem_elimReachableFinset, mem_elimReachable_iff]
    fin_cases w <;> dsimp only
    · simp
    · simp
    · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, by decide,
        Walk.cons (by decide : c4Graph.Adj 1 2) Walk.nil, ?_⟩⟩
      intro u hu
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hu
      rcases hu with rfl | rfl <;> simp
    · have h10 : c4Graph.Adj 1 0 := by decide
      have h03 : c4Graph.Adj 0 3 := by decide
      refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, by decide,
        Walk.cons h10 (Walk.cons h03 Walk.nil), ?_⟩⟩
      intro u hu
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hu
      rcases hu with rfl | rfl | rfl <;> simp
  rw [hset]
  decide

/-- **4-cycle witness (`Elimination.lean` & `Algorithm.lean`)**:
`c4Graph` has `treewidth = 2`, `computeTreewidthFin c4Graph = 2`, fill-in degree `2` for vertex `1`
after eliminating `{0}`, and nonempty early-termination wavefront at level `4 - 1 - 2 = 1`. -/
theorem c4Graph_witness :
    c4Graph.treewidth = 2 ∧
    computeTreewidthFin c4Graph = 2 ∧
    elimDeg c4Graph {0} 1 = 2 ∧
    (wavefront c4Graph 2 (Fintype.card (Fin 4) - 1 - 2)).Nonempty := by
  have htw_le : c4Graph.treewidth ≤ 2 :=
    treewidth_le_two_of_fin4_deg_le 0 (le_of_eq (c4Graph_deg 0))
  have htw_ge : 2 ≤ c4Graph.treewidth := by
    rw [← c4Graph_minDegree]
    exact minDegree_le_treewidth c4Graph
  have htw : c4Graph.treewidth = 2 := le_antisymm htw_le htw_ge
  refine ⟨htw, ?_, c4Graph_elimDeg_singleton_one, ?_⟩
  · rw [computeTreewidthFin_eq_treewidth, htw]
  · exact wavefront_early_nonempty_iff.mpr htw_le

end EliminationAndAlgorithmWitnesses

section OptimizationWitnesses

private lemma witnessDiamondGraph_deg_0 : witnessDiamondGraph.degree 0 = 2 := by decide
private lemma witnessDiamondGraph_deg_1 : witnessDiamondGraph.degree 1 = 3 := by decide
private lemma witnessDiamondGraph_deg_2 : witnessDiamondGraph.degree 2 = 3 := by decide
private lemma witnessDiamondGraph_deg_3 : witnessDiamondGraph.degree 3 = 2 := by decide

private lemma witnessDiamondGraph_minDegree : witnessDiamondGraph.minDegree = 2 := by
  apply le_antisymm
  · exact (witnessDiamondGraph.minDegree_le_degree 0).trans (le_of_eq witnessDiamondGraph_deg_0)
  · obtain ⟨v, hv⟩ := witnessDiamondGraph.exists_minimal_degree_vertex
    rw [hv]
    fin_cases v <;> simp [witnessDiamondGraph_deg_0, witnessDiamondGraph_deg_1,
      witnessDiamondGraph_deg_2,
      witnessDiamondGraph_deg_3]

/-- **Optimization 1 & 3 witness (`Optimizations.lean`)**:
`witnessDiamondGraph` is non-complete (`witnessDiamondGraph ≠ ⊤`), `{0, 1, 2}` is a 3-clique,
`witnessDiamondGraph.treewidth = 2`, clique-skipping wavefront search is nonempty at level
`4 - 1 - 2 = 1`, and
`computeTreewidthWithCliqueAdj (finAdjList witnessDiamondGraph) {0, 1, 2} = 2`. -/
theorem witnessDiamondGraph_clique_witness :
    witnessDiamondGraph ≠ ⊤ ∧
    witnessDiamondGraph.IsClique (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∧
    witnessDiamondGraph.treewidth = 2 ∧
    (wavefrontAvoiding witnessDiamondGraph {0, 1, 2} 2 (Fintype.card (Fin 4) - 1 - 2)).Nonempty ∧
    computeTreewidthWithCliqueAdj (finAdjList witnessDiamondGraph) {0, 1, 2} = 2 := by
  have hne_top : witnessDiamondGraph ≠ ⊤ := by
    intro h
    have hadj : witnessDiamondGraph.Adj 0 3 := by rw [h]; decide
    exact (by decide : ¬witnessDiamondGraph.Adj 0 3) hadj
  have hcl : witnessDiamondGraph.IsClique (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | decide
  have htw_le : witnessDiamondGraph.treewidth ≤ 2 :=
    treewidth_le_two_of_fin4_deg_le 0 (le_of_eq witnessDiamondGraph_deg_0)
  have htw_ge : 2 ≤ witnessDiamondGraph.treewidth := by
    rw [← witnessDiamondGraph_minDegree]
    exact minDegree_le_treewidth witnessDiamondGraph
  have htw : witnessDiamondGraph.treewidth = 2 := le_antisymm htw_le htw_ge
  refine ⟨hne_top, hcl, htw, (wavefrontAvoiding_early_nonempty_iff hcl).mpr htw_le, ?_⟩
  rw [computeTreewidthWithCliqueAdj_eq_treewidth (G := witnessDiamondGraph)
    (fun u w ↦ mem_finAdjList_iff witnessDiamondGraph u w) hcl, htw]

private lemma k23Graph_minDegree : k23Graph.minDegree = 2 := by
  have hdeg2 : k23Graph.degree 2 = 2 := by decide
  apply le_antisymm
  · exact (k23Graph.minDegree_le_degree 2).trans (le_of_eq hdeg2)
  · obtain ⟨v, hv⟩ := k23Graph.exists_minimal_degree_vertex
    rw [hv]
    fin_cases v <;> decide

private def k23Path (i : Fin 3) : k23Graph.Walk 0 1 :=
  Walk.cons (Or.inl ⟨by decide, by simp⟩ : k23Graph.Adj 0 ⟨i.val + 2, by omega⟩)
    (Walk.cons (Or.inr ⟨by simp, by decide⟩ : k23Graph.Adj ⟨i.val + 2, by omega⟩ 1) Walk.nil)

private lemma k23Path_support (i : Fin 3) :
    (k23Path i).support = [0, ⟨i.val + 2, by omega⟩, 1] := rfl

private lemma k23Graph_disjointPaths : HasInternallyDisjointPaths k23Graph 0 1 3 := by
  rw [hasInternallyDisjointPaths_iff]
  refine ⟨k23Path, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [Walk.isPath_def, k23Path_support]
    fin_cases i <;> decide
  · have hsup := congrArg Walk.support hij
    rw [k23Path_support, k23Path_support] at hsup
    simp only [List.cons.injEq, and_true, true_and] at hsup
    have hval := congrArg Fin.val hsup
    dsimp at hval
    exact Fin.ext (by omega)
  · rw [Walk.internallyDisjoint_def]
    intro w hw₁ hw₂
    rw [k23Path_support] at hw₁ hw₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
    rcases hw₁ with rfl | rfl | rfl
    · exact .inl rfl
    · rcases hw₂ with h | h | h
      · have hv := congrArg Fin.val h; dsimp at hv; omega
      · exfalso
        have hv := congrArg Fin.val h; dsimp at hv
        exact hij (Fin.ext (by omega))
      · have hv := congrArg Fin.val h; dsimp at hv; omega
    · exact .inr rfl

private def k23ElimOrder : Fin 5 ≃ Fin 5 where
  toFun i := ⟨(i.val + 2) % 5, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(i.val + 3) % 5, Nat.mod_lt _ (by decide)⟩
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

private lemma k23Graph_elimDeg_partB (S : Finset (Fin 5)) (hS : S ⊆ {2, 3, 4})
    (v : Fin 5) (hv : v ∈ ({2, 3, 4} : Finset (Fin 5))) : elimDeg k23Graph S v ≤ 2 := by
  rw [← card_elimReachableFinset]
  have hsub : elimReachableFinset k23Graph S v ⊆ {0, 1} := by
    intro w hw
    rw [mem_elimReachableFinset, mem_elimReachable_iff] at hw
    rcases hw with ⟨hwS, hne, p, hp⟩
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ u _ hvu p' =>
      have hv_ge : 2 ≤ v.val := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> decide
      have hu_lt : u.val < 2 := by
        rcases hvu with ⟨hlt, _⟩ | ⟨_, hlt⟩
        · omega
        · exact hlt
      have hu01 : u = 0 ∨ u = 1 := by
        rcases (by omega : u.val = 0 ∨ u.val = 1) with h | h
        · exact .inl (Fin.ext h)
        · exact .inr (Fin.ext h)
      have hu_not_S : u ∉ S := fun huS ↦ by
        have hmem := hS huS
        rcases hu01 with rfl | rfl <;> simp at hmem
      have hu_eq : u = v ∨ u = w ∨ u ∈ S := hp u (by simp)
      rcases hu_eq with rfl | rfl | huS
      · exact (hvu.ne rfl).elim
      · rcases hu01 with rfl | rfl <;> simp
      · exact (hu_not_S huS).elim
  exact (Finset.card_le_card hsub).trans (by decide)

/-- **Optimization 2 witness (`Optimizations.lean`)**:
in $K_{2,3}$ (`k23Graph`), vertices `0` and `1` are non-adjacent, are joined by `3 = 2 + 1`
internally vertex-disjoint paths, `k23Graph.treewidth = 2`, adding edge `s(0, 1)` preserves
`HasTreewidthLe 2`, and `disjointPathAugment k23Graph 2` strictly adds edge `0 - 1` while keeping
`treewidth = 2`. -/
theorem k23Graph_disjointPaths_witness :
    ¬ k23Graph.Adj 0 1 ∧
    HasInternallyDisjointPaths k23Graph 0 1 3 ∧
    k23Graph.treewidth = 2 ∧
    (k23Graph ⊔ SimpleGraph.fromEdgeSet {s(0, 1)}).HasTreewidthLe 2 ∧
    (disjointPathAugment k23Graph 2).Adj 0 1 ∧
    (disjointPathAugment k23Graph 2).treewidth = 2 := by
  have hnotAdj : ¬ k23Graph.Adj 0 1 := by decide
  have htw_le : k23Graph.treewidth ≤ 2 := by
    rw [treewidth_le_iff_exists_elimOrdering]
    let σ : Fin (Fintype.card (Fin 5)) ≃ Fin 5 := k23ElimOrder
    refine ⟨σ, elimWidth_le_iff.mpr fun i ↦ ?_⟩
    by_cases hi : i.val < 3
    · apply k23Graph_elimDeg_partB
      · intro x hx
        rw [mem_prefixSet_iff] at hx
        have hlt : (σ.symm x).val < 3 := lt_trans hx hi
        have hlt' : (x.val + 3) % 5 < 3 := hlt
        fin_cases x <;> simp_all
      · have hval : (σ i).val = (i.val + 2) % 5 := rfl
        have hlt : i.val < 3 := hi
        have hge : 2 ≤ (σ i).val := by omega
        have hmem : σ i = 2 ∨ σ i = 3 ∨ σ i = 4 := by
          have : (σ i).val < 5 := (σ i).isLt
          rcases (by omega : (σ i).val = 2 ∨ (σ i).val = 3 ∨ (σ i).val = 4) with h | h | h
          · exact .inl (Fin.ext h)
          · exact .inr (.inl (Fin.ext h))
          · exact .inr (.inr (Fin.ext h))
        rcases hmem with h | h | h <;> simp [h]
    · have hv : σ i ∉ prefixSet σ i := by rw [mem_prefixSet_iff]; simp
      have hle := elimDeg_le_card_sdiff_sub_one k23Graph (prefixSet σ i) hv
      have hcard5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
      rw [card_prefixSet] at hle
      omega
  have htw_ge : 2 ≤ k23Graph.treewidth := by
    rw [← k23Graph_minDegree]
    exact minDegree_le_treewidth k23Graph
  have htw : k23Graph.treewidth = 2 := le_antisymm htw_le htw_ge
  have hsup : (k23Graph ⊔ SimpleGraph.fromEdgeSet {s(0, 1)}).HasTreewidthLe 2 :=
    hasTreewidthLe_sup_edge_of_disjoint_paths k23Graph_disjointPaths (treewidth_le_iff.mp htw_le)
  have haug_adj : (disjointPathAugment k23Graph 2).Adj 0 1 :=
    disjointPathAugment_adj_iff.mpr (.inr ⟨by decide, k23Graph_disjointPaths⟩)
  have haug_le : (disjointPathAugment k23Graph 2).treewidth ≤ 2 :=
    disjointPathAugment_treewidth_le_iff.mpr htw_le
  have haug_ge : 2 ≤ (disjointPathAugment k23Graph 2).treewidth :=
    htw.symm.trans_le (treewidth_mono (le_disjointPathAugment k23Graph 2))
  exact ⟨hnotAdj, k23Graph_disjointPaths, htw, hsup, haug_adj, le_antisymm haug_le haug_ge⟩

end OptimizationWitnesses

section MinorMinWidthWitnesses

/-- **Second-smallest-degree strict improvement witness (`MinorMinWidth.lean`, `main.tex:173`)**:
on `pawGraph` (triangle `{0, 1, 2}` + pendant edge `2 - 3`),
`pawGraph.minDegree = 1 < 2 = secondMinDegree pawGraph = pawGraph.treewidth`. -/
theorem pawGraph_secondMinDegree_strict_witness :
    pawGraph.minDegree = 1 ∧
    secondMinDegree pawGraph = 2 ∧
    pawGraph.treewidth = 2 ∧
    pawGraph.minDegree < secondMinDegree pawGraph ∧
    (wavefrontPruned pawGraph (elimMMWSecond pawGraph) 2
      (Fintype.card (Fin 4) - 1 - 2)).Nonempty := by
  have hd0 : pawGraph.degree 0 = 2 := by decide
  have hd1 : pawGraph.degree 1 = 2 := by decide
  have hd2 : pawGraph.degree 2 = 3 := by decide
  have hd3 : pawGraph.degree 3 = 1 := by decide
  have hmin : pawGraph.minDegree = 1 := by
    apply le_antisymm
    · exact (pawGraph.minDegree_le_degree 3).trans (le_of_eq hd3)
    · obtain ⟨v, hv⟩ := pawGraph.exists_minimal_degree_vertex
      rw [hv]
      fin_cases v <;> simp [hd0, hd1, hd2, hd3]
  have hcard2 : 2 ≤ Fintype.card (Fin 4) := by decide
  have hsec_le : secondMinDegree pawGraph ≤ 2 :=
    (secondMinDegree_le_iff hcard2).mpr ⟨0, 3, by decide, by rw [hd0], by rw [hd3]; omega⟩
  have hsec_ge : 2 ≤ secondMinDegree pawGraph := by
    by_contra hlt
    push Not at hlt
    have hle1 : secondMinDegree pawGraph ≤ 1 := by omega
    obtain ⟨u, v, huv, hu, hv⟩ := (secondMinDegree_le_iff hcard2).mp hle1
    fin_cases u <;> fin_cases v <;> simp_all
  have hsec : secondMinDegree pawGraph = 2 := le_antisymm hsec_le hsec_ge
  have htw_le : pawGraph.treewidth ≤ 2 :=
    treewidth_le_two_of_fin4_deg_le 3 (by rw [hd3]; omega)
  have htw_ge : 2 ≤ pawGraph.treewidth := by
    rw [← hsec]
    exact secondMinDegree_le_treewidth hcard2
  have htw : pawGraph.treewidth = 2 := le_antisymm htw_le htw_ge
  refine ⟨hmin, hsec, htw, by omega, ?_⟩
  exact (wavefrontPruned_early_nonempty_iff (isSoundElimLowerBound_elimMMWSecond pawGraph)).mpr
    htw_le

/-- **Contraction degree-update & implicit-contraction witness (`MinorMinWidth.lean`)**:
in `witnessDiamondGraph`, contracting diagonal edge `1 - 2` (which has two common neighbors
`0` and `3`) reduces the merged vertex degree from `3 + 3` to `2` and each common neighbor's
degree from `2` to `1`, while `implicitContractedGraphIso` witnesses exact isomorphism with the
quotient of `elimGraph c4Graph {0}`. -/
theorem witnessDiamondGraph_contraction_witness :
    let _ := Classical.decEq (Quotient (edgeSetoid (s((1 : Fin 4), (2 : Fin 4)))))
    let _ : Fintype (Quotient (edgeSetoid (s((1 : Fin 4), (2 : Fin 4))))) :=
      Fintype.ofFinite _
    let _ : DecidableRel (witnessDiamondGraph.contractEdge s((1 : Fin 4), (2 : Fin 4))).Adj :=
      Classical.decRel _
    (witnessDiamondGraph.contractEdge s((1 : Fin 4), (2 : Fin 4))).degree
        (contractProj s((1 : Fin 4), (2 : Fin 4)) 2) = 2 ∧
    (witnessDiamondGraph.contractEdge s((1 : Fin 4), (2 : Fin 4))).degree
        (contractProj s((1 : Fin 4), (2 : Fin 4)) 0) = 1 ∧
    Nonempty (implicitContractedGraph c4Graph {0}
        (Cslib.DataStructure.DisjointSet.Partition.discrete 4) ≃g
      (elimGraph c4Graph (({0} : Finset (Fin 4)) : Set (Fin 4))).quotientGraph
        (activeSetoid {0} (Cslib.DataStructure.DisjointSet.Partition.discrete 4))) := by
  classical
  let _instFin : Fintype (Quotient (edgeSetoid (s((1 : Fin 4), (2 : Fin 4))))) :=
    Fintype.ofFinite _
  let _instDec : DecidableRel (witnessDiamondGraph.contractEdge s((1 : Fin 4), (2 : Fin 4))).Adj :=
    Classical.decRel _
  have h12 : witnessDiamondGraph.Adj 1 2 := by decide
  have h20 : witnessDiamondGraph.Adj 2 0 := by decide
  have h10 : witnessDiamondGraph.Adj 1 0 := by decide
  have hmerged := degree_contractEdge_merged (H := witnessDiamondGraph) h12
  have hcommon := degree_contractEdge_other_of_common_neighbor (H :=
    witnessDiamondGraph) h12 h20 h10
  have hinter : (witnessDiamondGraph.neighborFinset 2 ∩ witnessDiamondGraph.neighborFinset 1).card =
    2 := by
    decide
  rw [hinter, witnessDiamondGraph_deg_2, witnessDiamondGraph_deg_1] at hmerged
  rw [witnessDiamondGraph_deg_0] at hcommon
  exact ⟨by omega, by omega,
    ⟨implicitContractedGraphIso c4Graph {0}
      (Cslib.DataStructure.DisjointSet.Partition.discrete 4)⟩⟩

end MinorMinWidthWitnesses

section BloomAndUnnestingWitnesses

/-- **Bloom filter & Monte Carlo non-vacuity witness (`BloomFilter.lean`)**:
exhibits (1) `NoFalseNegatives` on a concrete operation trace, (2) a true-negative query after
inserting `[0]`, (3) a genuine collision false positive where `3 ∉ [0, 2]` queries `true`,
(4) `paper_bloom_fp_bound` at `(m, n) = (2400, 100)`, and (5) a strictly pruned
`PrunedWavefrontSeq` on `c4Graph` witnessing `treewidth_le_of_prunedWavefront_nonempty`. -/
theorem bloomFilter_nonvacuity_witness :
    let ops : List (Op 4) := [.insert 0, .insert 2, .query 0, .query 2, .query 3]
    NoFalseNegatives ops (bloomRunTrace demoBloomHash ops) ∧
    ((BloomFilter.empty 4).insertList demoBloomHash [0]).mem demoBloomHash 2 = false ∧
    (3 : Fin 4) ∉ ([0, 2] : List (Fin 4)) ∧
    ((BloomFilter.empty 4).insertList demoBloomHash [0, 2]).mem demoBloomHash 3 = true ∧
    (1 - Real.exp (-(17 : ℝ) * 100 / 2400)) ^ 17 ≤ 1 / 100000 ∧
    ∃ W : ℕ → Finset (Finset (Fin 4)),
      PrunedWavefrontSeq c4Graph 2 W ∧ (W 1).Nonempty ∧ W 1 ⊂ wavefront c4Graph 2 1 := by
  refine ⟨bloomTrace_noFalseNegatives demoBloomHash _, ?_, by decide, ?_,
    paper_bloom_fp_bound (by norm_num : (0 : ℝ) < 100) (by norm_num : (24 : ℝ) ≤ 2400 / 100), ?_⟩
  · rw [Bool.eq_false_iff]
    intro htrue
    have hbit := (BloomFilter.mem_eq_true_iff.mp htrue) 0
    rw [BloomFilter.bits_insertList_eq_true_iff] at hbit
    simp only [BloomFilter.bits_empty, Bool.false_eq_true, false_or, List.mem_singleton] at hbit
    rcases hbit with ⟨x, rfl, i, hi⟩
    fin_cases i <;> simp [demoBloomHash] at hi
  · rw [BloomFilter.mem_eq_true_iff]
    intro i
    rw [BloomFilter.bits_insertList_eq_true_iff]
    right
    fin_cases i
    · exact ⟨2, by simp, 1, by decide⟩
    · exact ⟨0, by simp, 0, by decide⟩
  · let W : ℕ → Finset (Finset (Fin 4))
      | 0 => {∅}
      | 1 => {{0}}
      | _ => ∅
    have h0_mem : ({0} : Finset (Fin 4)) ∈ wavefront c4Graph 2 1 := by
      rw [mem_wavefront_iff]
      refine ⟨by decide, FeasiblePrefix.insert FeasiblePrefix.empty (by simp) ?_⟩
      rw [elimDeg_empty, c4Graph_deg 0]
    have h1_mem : ({1} : Finset (Fin 4)) ∈ wavefront c4Graph 2 1 := by
      rw [mem_wavefront_iff]
      refine ⟨by decide, FeasiblePrefix.insert FeasiblePrefix.empty (by simp) ?_⟩
      rw [elimDeg_empty, c4Graph_deg 1]
    have hW_pruned : PrunedWavefrontSeq c4Graph 2 W := by
      rw [prunedWavefrontSeq_iff]
      refine ⟨Finset.Subset.rfl, fun i ↦ ?_⟩
      cases i with
      | zero =>
        intro S hS
        simp only [W, Finset.mem_singleton] at hS
        subst hS
        simpa [W, wavefront_succ, wavefront_zero] using h0_mem
      | succ i =>
        exact Finset.empty_subset _
    have hstrict : W 1 ⊂ wavefront c4Graph 2 1 := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun S hS ↦ ?_, fun hEq ↦ ?_⟩
      · simp only [W, Finset.mem_singleton] at hS
        subst hS
        exact h0_mem
      · have h1W : ({1} : Finset (Fin 4)) ∈ W 1 := hEq ▸ h1_mem
        simp [W] at h1W
    exact ⟨W, hW_pruned, ⟨{0}, by simp [W]⟩, hstrict⟩

/-- **$(x, y)$-Loop Unnesting Table 6 witness (`LoopUnnesting.lean`, `main.tex:414-421`)**:
on `c4Graph` with `S = {0}` and `k = 2`, all five Table 6 budget configurations `(1, 1)`, `(3, 2)`,
`(1, ∞)`, `(∞, 1)`, and `(∞, ∞)` agree identically and equal `wavefrontStep c4Graph 2 {{0}}`. -/
theorem c4Graph_loopUnnesting_witness :
    let adj := finAdjList c4Graph
    let verts := List.finRange 4
    let b1 : LoopBudget := .finite 1 (by decide)
    let b2 : LoopBudget := .finite 2 (by decide)
    let b3 : LoopBudget := .finite 3 (by decide)
    let bInf : LoopBudget := .unbounded
    runUnnested {0} adj 2 b1 b1 verts = wavefrontStep c4Graph 2 {{0}} ∧
    runUnnested {0} adj 2 b3 b2 verts = wavefrontStep c4Graph 2 {{0}} ∧
    runUnnested {0} adj 2 b1 bInf verts = wavefrontStep c4Graph 2 {{0}} ∧
    runUnnested {0} adj 2 bInf b1 verts = wavefrontStep c4Graph 2 {{0}} ∧
    runUnnested {0} adj 2 bInf bInf verts = wavefrontStep c4Graph 2 {{0}} ∧
    ({0, 1} : Finset (Fin 4)) ∈ wavefrontStep c4Graph 2 {{0}} := by
  have hadj : ∀ u w, w ∈ finAdjList c4Graph u ↔ c4Graph.Adj u w := mem_finAdjList_iff c4Graph
  have hverts : ∀ v : Fin 4, v ∈ List.finRange 4 := List.mem_finRange
  have h01 : ({0, 1} : Finset (Fin 4)) ∈ wavefrontStep c4Graph 2 {{0}} := by
    rw [← wavefrontStepAdj_eq hadj, wavefrontStepAdj_singleton]
    refine Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by decide, ?_⟩, ?_⟩
    · rw [dfsElimDegAdj_eq_elimDeg hadj, c4Graph_elimDeg_singleton_one]
    · ext x; fin_cases x <;> decide
  exact ⟨runUnnested_eq_wavefrontStep hadj {0} 2 _ _ hverts,
    runUnnested_eq_wavefrontStep hadj {0} 2 _ _ hverts,
    runUnnested_eq_wavefrontStep hadj {0} 2 _ _ hverts,
    runUnnested_eq_wavefrontStep hadj {0} 2 _ _ hverts,
    runUnnested_eq_wavefrontStep hadj {0} 2 _ _ hverts, h01⟩

end BloomAndUnnestingWitnesses

end Papers.arxiv_1709_09990
