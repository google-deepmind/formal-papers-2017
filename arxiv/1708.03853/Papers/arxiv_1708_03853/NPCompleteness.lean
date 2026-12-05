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

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_1708_03853.Defs

import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Problems.Graph.VertexColors
import CslibFrontier.Computability.Complexity.Problems.IndependentSet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# NP Membership and NP-Completeness of `MHV` on Bipartite and Split Graphs

This module proves `NP` membership for the bipartite and split graph restrictions of `MHV` and
`MHE`, provides shared canonical-edge and happy-edge counting helpers for graph-gadget reductions,
and proves the `MHV` half of Theorem 4 of Misra–Reddy (`arXiv:1708.03853`): `MHV` is `NP`-complete
on bipartite graphs and on split graphs, by polynomial-time reduction from `IndependentSet`.

## Main results

* `Papers.«arxiv-1708.03853».maxHappyVerticesBipartite_mem_NP`,
  `Papers.«arxiv-1708.03853».maxHappyEdgesBipartite_mem_NP`,
  `Papers.«arxiv-1708.03853».maxHappyVerticesSplit_mem_NP`,
  `Papers.«arxiv-1708.03853».maxHappyEdgesSplit_mem_NP`: `NP` membership of the restricted classes.
* `Papers.«arxiv-1708.03853».maxHappyVerticesBipartite_npComplete`: `MHV` on bipartite graphs is
  `NP`-complete (Theorem 4).
* `Papers.«arxiv-1708.03853».maxHappyVerticesSplit_npComplete`: `MHV` on split graphs is
  `NP`-complete (Theorem 4).
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### NP membership for bipartite and split graph restrictions -/

section RestrictedNP

private def checkBipartiteColors (x : HappyColoringInstance) (cs : List ℕ) : Bool :=
  x.graph.distinctVertices.all fun u =>
    x.graph.distinctVertices.all fun v =>
      !x.graph.adjBool u v || decide ((colorOf x.graph cs u == 0) != (colorOf x.graph cs v == 0))

private def checkSplitColors (x : HappyColoringInstance) (cs : List ℕ) : Bool :=
  x.graph.distinctVertices.all fun u =>
    x.graph.distinctVertices.all fun v =>
      decide (u = v) ||
        if colorOf x.graph cs u == 0 then
          if colorOf x.graph cs v == 0 then x.graph.adjBool u v else true
        else
          if colorOf x.graph cs v == 0 then true else !x.graph.adjBool u v

private theorem computableInPolyTime_checkBipartiteColors :
    ComputableInPolyTime (fun p : HappyColoringInstance × List ℕ => checkBipartiteColors p.1 p.2)
      (encPair encHappyColoringInstance (encList encNat)) encBool := by
  unfold checkBipartiteColors
  have hV : ComputableInPolyTime
      (fun p : HappyColoringInstance × List ℕ => p.1.graph.distinctVertices)
      (encPair encHappyColoringInstance (encList encNat)) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp
      (computableInPolyTime_graph.comp (ComputableInPolyTime.fst _ _))
  refine ComputableInPolyTime.allWithInput hV ?_
  have hV' : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => q.1.1.graph.distinctVertices)
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) (encList encNat) :=
    hV.comp (ComputableInPolyTime.fst _ _)
  refine ComputableInPolyTime.allWithInput hV' ?_
  let encR := encPair (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encNat
  have hG : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => r.1.1.1.graph) encR encGraph :=
    computableInPolyTime_graph.comp
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hcs : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => r.1.1.2) encR (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hu : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => r.1.2) encR encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hv : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => r.2) encR encNat :=
    ComputableInPolyTime.snd _ _
  have hadj : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => r.1.1.1.graph.adjBool r.1.2 r.2)
      encR encBool :=
    Graph.computableInPolyTime_adjBool_comp hG hu hv
  have hcu : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => colorOf r.1.1.1.graph r.1.1.2 r.1.2)
      encR encNat :=
    computableInPolyTime_colorOf.comp ((hG.prod hcs).prod hu)
  have hcv : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => colorOf r.1.1.1.graph r.1.1.2 r.2)
      encR encNat :=
    computableInPolyTime_colorOf.comp ((hG.prod hcs).prod hv)
  have hcu0 : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
        colorOf r.1.1.1.graph r.1.1.2 r.1.2 == 0) encR encBool :=
    ComputableInPolyTime.beq hcu (ComputableInPolyTime.const 0)
  have hcv0 : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
        colorOf r.1.1.1.graph r.1.1.2 r.2 == 0) encR encBool :=
    ComputableInPolyTime.beq hcv (ComputableInPolyTime.const 0)
  have hneq : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
        decide ((colorOf r.1.1.1.graph r.1.1.2 r.1.2 == 0) !=
          (colorOf r.1.1.1.graph r.1.1.2 r.2 == 0))) encR encBool :=
    (ComputableInPolyTime.bool_xor.comp (hcu0.prod hcv0)).of_enc_eq fun r => by
      dsimp only [Function.comp_apply]
      cases (colorOf r.1.1.1.graph r.1.1.2 r.1.2 == 0) <;>
        cases (colorOf r.1.1.1.graph r.1.1.2 r.2 == 0) <;> rfl
  exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hadj) hneq

private theorem computableInPolyTime_checkSplitColors :
    ComputableInPolyTime (fun p : HappyColoringInstance × List ℕ => checkSplitColors p.1 p.2)
      (encPair encHappyColoringInstance (encList encNat)) encBool := by
  unfold checkSplitColors
  have hV : ComputableInPolyTime
      (fun p : HappyColoringInstance × List ℕ => p.1.graph.distinctVertices)
      (encPair encHappyColoringInstance (encList encNat)) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp
      (computableInPolyTime_graph.comp (ComputableInPolyTime.fst _ _))
  refine ComputableInPolyTime.allWithInput hV ?_
  have hV' : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => q.1.1.graph.distinctVertices)
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) (encList encNat) :=
    hV.comp (ComputableInPolyTime.fst _ _)
  refine ComputableInPolyTime.allWithInput hV' ?_
  let encR := encPair (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encNat
  have hG : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => r.1.1.1.graph) encR encGraph :=
    computableInPolyTime_graph.comp
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hcs : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => r.1.1.2) encR (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hu : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => r.1.2) encR encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hv : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => r.2) encR encNat :=
    ComputableInPolyTime.snd _ _
  have heq : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => decide (r.1.2 = r.2)) encR encBool :=
    ComputableInPolyTime.decide_eq' hu hv
  have hadj : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => r.1.1.1.graph.adjBool r.1.2 r.2)
      encR encBool :=
    Graph.computableInPolyTime_adjBool_comp hG hu hv
  have hcu : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => colorOf r.1.1.1.graph r.1.1.2 r.1.2)
      encR encNat :=
    computableInPolyTime_colorOf.comp ((hG.prod hcs).prod hu)
  have hcv : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => colorOf r.1.1.1.graph r.1.1.2 r.2)
      encR encNat :=
    computableInPolyTime_colorOf.comp ((hG.prod hcs).prod hv)
  have hcu0 : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
        colorOf r.1.1.1.graph r.1.1.2 r.1.2 == 0) encR encBool :=
    ComputableInPolyTime.beq hcu (ComputableInPolyTime.const 0)
  have hcv0 : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
        colorOf r.1.1.1.graph r.1.1.2 r.2 == 0) encR encBool :=
    ComputableInPolyTime.beq hcv (ComputableInPolyTime.const 0)
  have hthen := ComputableInPolyTime.ite hcv0 hadj (ComputableInPolyTime.const true)
  have helse := ComputableInPolyTime.ite hcv0 (ComputableInPolyTime.const true)
    (ComputableInPolyTime.bool_not.comp hadj)
  exact ComputableInPolyTime.bool_or' heq (ComputableInPolyTime.ite hcu0 hthen helse)

private theorem isBipartite_mem_NP :
    {x : HappyColoringInstance | x.graph.induced.IsBipartite} ∈ NP encHappyColoringInstance := by
  refine mem_NP_of_colorOf HappyColoringInstance.graph computableInPolyTime_checkBipartiteColors
    length_vertices_le_encHappyColoringInstance ?_ ?_
  · intro x cs h
    change x.graph.induced.IsBipartite
    rw [SimpleGraph.isBipartite_iff_exists_isBipartiteWith]
    refine ⟨{v | colorOf x.graph cs v.1 = 0}, {v | colorOf x.graph cs v.1 ≠ 0}, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro v hv1 hv2
      exact hv2 hv1
    · intro u v hadj
      have hmem := List.all_eq_true.mp (List.all_eq_true.mp h u.1
        (Graph.mem_distinctVertices.mpr u.2)) v.1 (Graph.mem_distinctVertices.mpr v.2)
      have hadjB : x.graph.adjBool u.1 v.1 = true :=
        (x.graph.adjBool_eq_true_iff u.1 v.1).mpr (Graph.induced_adj.mp hadj)
      simp only [hadjB, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hmem
      by_cases hu0 : colorOf x.graph cs u.1 = 0
      · left
        refine ⟨hu0, fun hv0 => ?_⟩
        simp [hu0, hv0] at hmem
      · right
        refine ⟨hu0, ?_⟩
        by_contra hv0
        have : colorOf x.graph cs v.1 = 0 := by simpa [hu0] using hmem
        exact hv0 this
  · intro x hx
    classical
    obtain ⟨s, t, hst⟩ := hx.exists_isBipartiteWith
    let g : ℕ → ℕ := fun v => if hv : v ∈ x.graph.vertices then if ⟨v, hv⟩ ∈ s then 0 else 1 else 0
    refine ⟨g, fun v hv => ?_, ?_⟩
    · have hpos : 1 ≤ x.graph.vertices.length := List.length_pos_of_mem hv
      simp only [g, hv, ↓reduceDIte]
      split_ifs <;> omega
    · unfold checkBipartiteColors
      refine List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun v hv => ?_
      have hu' : u ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hu
      have hv' : v ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hv
      cases hadj : x.graph.adjBool u v with
      | false => simp
      | true =>
        have hadjG : x.graph.induced.Adj ⟨u, hu'⟩ ⟨v, hv'⟩ :=
          Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff u v).mp hadj)
        rw [colorOf_map hu', colorOf_map hv']
        simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, g, hu', hv', ↓reduceDIte]
        rcases hst.mem_of_adj hadjG with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
        · have hvns : ⟨v, hv'⟩ ∉ s := Set.disjoint_right.mp hst.disjoint hvt
          simp [hus, hvns]
        · have huns : ⟨u, hu'⟩ ∉ s := Set.disjoint_right.mp hst.disjoint hut
          simp [huns, hvs]

private theorem isSplit_mem_NP :
    {x : HappyColoringInstance | x.graph.induced.IsSplit} ∈ NP encHappyColoringInstance := by
  refine mem_NP_of_colorOf HappyColoringInstance.graph computableInPolyTime_checkSplitColors
    length_vertices_le_encHappyColoringInstance ?_ ?_
  · intro x cs h
    change x.graph.induced.IsSplit
    rw [SimpleGraph.isSplit_iff_exists_union_eq_univ]
    refine ⟨{v | colorOf x.graph cs v.1 = 0}, {v | colorOf x.graph cs v.1 ≠ 0}, ?_, ?_, ?_⟩
    · ext v; simp [em]
    · intro u hu v hv hne
      have hmem := List.all_eq_true.mp (List.all_eq_true.mp h u.1
        (Graph.mem_distinctVertices.mpr u.2)) v.1 (Graph.mem_distinctVertices.mpr v.2)
      have hne' : u.1 ≠ v.1 := fun heq => hne (Subtype.ext heq)
      simp only [Set.mem_ofPred_eq] at hu hv
      simp only [hne', decide_false, Bool.false_or, hu, hv, beq_self_eq_true, ↓reduceIte] at hmem
      exact Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff u.1 v.1).mp hmem)
    · intro u hu v hv hne hadj
      have hmem := List.all_eq_true.mp (List.all_eq_true.mp h u.1
        (Graph.mem_distinctVertices.mpr u.2)) v.1 (Graph.mem_distinctVertices.mpr v.2)
      have hne' : u.1 ≠ v.1 := fun heq => hne (Subtype.ext heq)
      simp only [Set.mem_ofPred_eq] at hu hv
      have hu0 : (colorOf x.graph cs u.1 == 0) = false := beq_false_of_ne hu
      have hv0 : (colorOf x.graph cs v.1 == 0) = false := beq_false_of_ne hv
      simp only [hne', decide_false, Bool.false_or, hu0, hv0, Bool.false_eq_true, ↓reduceIte,
        Bool.not_eq_true'] at hmem
      exact (x.graph.adjBool_eq_false_iff u.1 v.1).mp hmem (Graph.induced_adj.mp hadj)
  · intro x hx
    classical
    obtain ⟨K, I, hKI, hK, hI⟩ := SimpleGraph.isSplit_iff_exists_union_eq_univ.mp hx
    let g : ℕ → ℕ := fun v => if hv : v ∈ x.graph.vertices then if ⟨v, hv⟩ ∈ K then 0 else 1 else 0
    refine ⟨g, fun v hv => ?_, ?_⟩
    · have hpos : 1 ≤ x.graph.vertices.length := List.length_pos_of_mem hv
      simp only [g, hv, ↓reduceDIte]
      split_ifs <;> omega
    · unfold checkSplitColors
      refine List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun v hv => ?_
      have hu' : u ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hu
      have hv' : v ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hv
      by_cases huv : u = v
      · simp [huv]
      · rw [colorOf_map hu', colorOf_map hv']
        have hne : (⟨u, hu'⟩ : {w // w ∈ x.graph.vertices}) ≠ ⟨v, hv'⟩ :=
          fun h => huv (congrArg Subtype.val h)
        simp only [huv, decide_false, Bool.false_or, g, hu', hv', ↓reduceDIte]
        by_cases huK : ⟨u, hu'⟩ ∈ K <;> by_cases hvK : ⟨v, hv'⟩ ∈ K
        · simp only [huK, hvK, ↓reduceIte, beq_self_eq_true]
          exact (x.graph.adjBool_eq_true_iff u v).mpr (Graph.induced_adj.mp (hK huK hvK hne))
        · simp [huK, hvK]
        · simp [huK, hvK]
        · simp only [huK, hvK, ↓reduceIte]
          have huI : ⟨u, hu'⟩ ∈ I := by
            have : ⟨u, hu'⟩ ∈ K ∪ I := by rw [hKI]; trivial
            exact this.resolve_left huK
          have hvI : ⟨v, hv'⟩ ∈ I := by
            have : ⟨v, hv'⟩ ∈ K ∪ I := by rw [hKI]; trivial
            exact this.resolve_left hvK
          have hnot : ¬ x.graph.toSimpleGraph.Adj u v := fun hadj =>
            hI huI hvI hne (Graph.induced_adj.mpr hadj)
          simp [(x.graph.adjBool_eq_false_iff u v).mpr hnot]

/-- **`MaxHappyVerticesBipartite` is in `NP`.** -/
theorem maxHappyVerticesBipartite_mem_NP :
    MaxHappyVerticesBipartite ∈ NP encHappyColoringInstance :=
  inter_mem_NP isBipartite_mem_NP maxHappyVertices_mem_NP

/-- **`MaxHappyEdgesBipartite` is in `NP`.** -/
theorem maxHappyEdgesBipartite_mem_NP :
    MaxHappyEdgesBipartite ∈ NP encHappyColoringInstance :=
  inter_mem_NP isBipartite_mem_NP maxHappyEdges_mem_NP

/-- **`MaxHappyVerticesSplit` is in `NP`.** -/
theorem maxHappyVerticesSplit_mem_NP :
    MaxHappyVerticesSplit ∈ NP encHappyColoringInstance :=
  inter_mem_NP isSplit_mem_NP maxHappyVertices_mem_NP

/-- **`MaxHappyEdgesSplit` is in `NP`.** -/
theorem maxHappyEdgesSplit_mem_NP :
    MaxHappyEdgesSplit ∈ NP encHappyColoringInstance :=
  inter_mem_NP isSplit_mem_NP maxHappyEdges_mem_NP

end RestrictedNP

/-! ### Canonical edge enumeration and ordered-edge happy-edge counting -/

section CanonicalEdges

/-- Canonical list of unordered edges of `G`, represented as index pairs `(i, j)` with
`i < j < G.distinctVertices.length` such that `G.distinctVertices[i]` and `G.distinctVertices[j]`
are adjacent in `G`. -/
def canonicalEdges (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j =>
      decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0)).map fun j => (i, j)

theorem mem_canonicalEdges_iff {G : Graph} {p : ℕ × ℕ} :
    p ∈ canonicalEdges G ↔
      p.1 < p.2 ∧ p.2 < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD p.1 0) (G.distinctVertices.getD p.2 0) := by
  unfold canonicalEdges
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, G.adjBool_eq_true_iff]
  constructor
  · rintro ⟨i, _, j, ⟨hj, hij, hadj⟩, rfl⟩
    exact ⟨hij, hj, hadj⟩
  · rintro ⟨hij, hj, hadj⟩
    exact ⟨p.1, hij.trans hj, p.2, ⟨hj, hij, hadj⟩, rfl⟩

theorem nodup_canonicalEdges (G : Graph) : (canonicalEdges G).Nodup := by
  unfold canonicalEdges
  refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2
  · refine List.nodup_range.imp_of_mem fun {i₁ i₂} _ _ hne => ?_
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro p hp1 hp2
    simp only [List.mem_map] at hp1 hp2
    obtain ⟨j₁, _, rfl⟩ := hp1
    obtain ⟨j₂, _, h⟩ := hp2
    exact hne (Prod.mk.inj h).1.symm

theorem computableInPolyTime_canonicalEdges :
    ComputableInPolyTime canonicalEdges encGraph (encList (encPair encNat encNat)) := by
  unfold canonicalEdges
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hnU : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hrngU : ComputableInPolyTime (fun G : Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) :=
    ComputableInPolyTime.range.comp hnU
  have hrng : ComputableInPolyTime (fun G : Graph => List.range G.distinctVertices.length)
      encGraph (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hrngU).of_enc_eq
      fun _ => by simp
  refine ComputableInPolyTime.flatMapWithInput hrng ?_
  have hrng' : ComputableInPolyTime
      (fun p : Graph × ℕ => List.range p.1.distinctVertices.length)
      (encPair encGraph encNat) (encList encNat) :=
    hrng.comp (ComputableInPolyTime.fst _ _)
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (List.range p.1.distinctVertices.length).filter fun j =>
          decide (p.2 < j) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
      (encPair encGraph encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hrng' ?_
    let encQ := encPair (encPair encGraph encNat) encNat
    have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1) encQ encGraph :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2) encQ encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hj : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2) encQ encNat :=
      ComputableInPolyTime.snd _ _
    have hlt : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => decide (q.1.2 < q.2)) encQ encBool :=
      ComputableInPolyTime.binary_lt.comp (hi.prod hj)
    have hVi : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.1.2 0) encQ encNat :=
      ComputableInPolyTime.listGetD_binary 0 (hV.comp hG) hi
    have hVj : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.2 0) encQ encNat :=
      ComputableInPolyTime.listGetD_binary 0 (hV.comp hG) hj
    have hadj := Graph.computableInPolyTime_adjBool_comp hG hVi hVj
    exact ComputableInPolyTime.bool_and' hlt hadj
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  exact ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
    (ComputableInPolyTime.snd _ _)

/-- Helper to construct a `Graph` in polynomial time from vertex and edge lists. -/
theorem computableInPolyTime_mkGraph {γ : Type} {enc : γ ↪ List Bool}
    {vs : γ → List ℕ} {es : γ → List (ℕ × ℕ)}
    (hvs : ComputableInPolyTime vs enc (encList encNat))
    (hes : ComputableInPolyTime es enc (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun a => Graph.mk (vs a) (es a)) enc encGraph := by
  have hmk : ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) => Graph.mk p.1 p.2)
      (encPair (encList encNat) (encList (encPair encNat encNat))) encGraph :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (hmk.comp (hvs.prod hes)).of_enc_eq fun _ => rfl

/-- When `x.graph.vertices = List.range N` and `v < N`, `x.precolorAt v` reads position `v`. -/
theorem precolorAt_range {x : HappyColoringInstance} {N v : ℕ}
    (hV : x.graph.vertices = List.range N) (hv : v < N) :
    x.precolorAt v = x.precolor.getD v none := by
  rw [HappyColoringInstance.precolorAt_eq_getD, hV]
  have hidx : (List.range N).idxOf v = v := by
    have hmem : v ∈ List.range N := List.mem_range.mpr hv
    have hlt := List.idxOf_lt_length_of_mem hmem
    have hget := List.getElem_idxOf hlt
    rw [List.getElem_range] at hget
    exact hget
  rw [hidx]

theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- When `H.vertices = List.range N` and `H.edges` is a duplicate-free list of ordered pairs
`(u, v)` with `u < v < N`, `happyEdgeCount H.induced c` equals the number of edges in `H.edges`
whose endpoints receive the same color under `c`. -/
theorem happyEdgeCount_eq_countP_edges {N ℓ : ℕ} {es : List (ℕ × ℕ)}
    (hord : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < N)
    (hnodup : es.Nodup)
    (c : {v // v ∈ (Graph.mk (List.range N) es).vertices} → Fin ℓ)
    (f : ℕ → Fin ℓ)
    (hf : ∀ v (hv : v < N), f v = c ⟨v, List.mem_range.mpr hv⟩) :
    happyEdgeCount (Graph.mk (List.range N) es).induced c =
      es.countP (fun e => decide (f e.1 = f e.2)) := by
  classical
  let H : Graph := ⟨List.range N, es⟩
  have hcount : es.countP (fun e => decide (f e.1 = f e.2)) =
      (es.filter fun e => decide (f e.1 = f e.2)).toFinset.card := by
    rw [List.countP_eq_length_filter, List.toFinset_card_of_nodup (hnodup.filter _)]
  rw [hcount, ← card_happyEdges]
  symm
  refine Finset.card_bij
    (fun e he =>
      let hmem := (List.mem_filter.mp (List.mem_toFinset.mp he)).1
      s(⟨e.1, List.mem_range.mpr ((hord e hmem).1.trans (hord e hmem).2)⟩,
        ⟨e.2, List.mem_range.mpr (hord e hmem).2⟩)) ?_ ?_ ?_
  · intro e he
    have hfilt := List.mem_filter.mp (List.mem_toFinset.mp he)
    have hlt := hord e hfilt.1
    rw [mem_happyEdges, isHappyEdge_mk_iff]
    refine ⟨Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr ⟨hlt.1.ne, Or.inl hfilt.1⟩), ?_⟩
    have hfeq : f e.1 = f e.2 := of_decide_eq_true hfilt.2
    rw [← hf e.1 (hlt.1.trans hlt.2), ← hf e.2 hlt.2]
    exact hfeq
  · intro e₁ he₁ e₂ he₂ heq
    have h1 := hord e₁ (List.mem_filter.mp (List.mem_toFinset.mp he₁)).1
    have h2 := hord e₂ (List.mem_filter.mp (List.mem_toFinset.mp he₂)).1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)
    · have ha' : e₁.1 = e₂.2 := congrArg Subtype.val ha
      have hb' : e₁.2 = e₂.1 := congrArg Subtype.val hb
      omega
  · intro s hs
    rw [mem_happyEdges] at hs
    induction s using Sym2.ind with
    | _ u v =>
      rw [isHappyEdge_mk_iff] at hs
      have hadj := Graph.toSimpleGraph_adj.mp (Graph.induced_adj.mp hs.1)
      have hu : u.1 < N := List.mem_range.mp u.2
      have hv : v.1 < N := List.mem_range.mp v.2
      rcases hadj.2 with hmem | hmem
      · refine ⟨(u.1, v.1), List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmem, ?_⟩), rfl⟩
        rw [decide_eq_true_eq, hf u.1 hu, hf v.1 hv]
        exact hs.2
      · refine ⟨(v.1, u.1), List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmem, ?_⟩), Sym2.eq_swap⟩
        rw [decide_eq_true_eq, hf v.1 hv, hf u.1 hu]
        exact hs.2.symm

end CanonicalEdges

/-! ### Theorem 4 (`MHV` part): NP-completeness of `MHV` on bipartite and split graphs -/

section MHVHardness

/-- Unified reduction from `IndependentSet` to `MHV` on bipartite (`makeBClique = false`) or split
(`makeBClique = true`) graphs. -/
def indepToMHV (makeBClique : Bool) (inst : IndependentSetInstance) : HappyColoringInstance :=
  let G := inst.graph
  let n := G.distinctVertices.length
  let E := canonicalEdges G
  let m := E.length
  let edgesAB : List (ℕ × ℕ) :=
    (List.range m).flatMap fun idx =>
      let e := E.getD idx (0, 0)
      [(e.1, n + idx), (e.2, n + idx)]
  let edgesBB : List (ℕ × ℕ) :=
    if makeBClique then
      (List.range m).flatMap fun i =>
        ((List.range m).filter fun j => decide (i < j)).map fun j => (n + i, n + j)
    else []
  let precolor : List (Option ℕ) :=
    (List.range n).map some ++ List.replicate m none
  ⟨⟨List.range (n + m), edgesAB ++ edgesBB⟩, n + 1, precolor, inst.m⟩

private theorem indepToMHV_isBipartite (inst : IndependentSetInstance) :
    (indepToMHV false inst).graph.induced.IsBipartite := by
  set n := inst.graph.distinctVertices.length
  rw [SimpleGraph.isBipartite_iff_exists_isBipartiteWith]
  refine ⟨{v | v.1 < n}, {v | n ≤ v.1}, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v hv1 hv2
    exact not_lt_of_ge (Set.mem_ofPred_eq.mp hv2) (Set.mem_ofPred_eq.mp hv1)
  · intro u v hadj
    have hmem := (Graph.toSimpleGraph_adj.mp (Graph.induced_adj.mp hadj)).2
    have hedge : ∀ p ∈ (indepToMHV false inst).graph.edges, p.1 < n ∧ n ≤ p.2 := by
      intro p hp
      simp only [indepToMHV, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_flatMap,
        List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨idx, hidx, hp'⟩ := hp
      have he : (canonicalEdges inst.graph).getD idx (0, 0) ∈ canonicalEdges inst.graph := by
        rw [list_getD_eq_getElem _ _ _ hidx]
        exact List.getElem_mem hidx
      have hord := mem_canonicalEdges_iff.mp he
      rcases hp' with rfl | rfl
      · exact ⟨hord.1.trans hord.2.1, Nat.le_add_right n idx⟩
      · exact ⟨hord.2.1, Nat.le_add_right n idx⟩
    rcases hmem with h1 | h2
    · left; exact hedge (u.1, v.1) h1
    · right
      have h := hedge (v.1, u.1) h2
      exact ⟨h.2, h.1⟩

private theorem indepToMHV_isSplit (inst : IndependentSetInstance) :
    (indepToMHV true inst).graph.induced.IsSplit := by
  set n := inst.graph.distinctVertices.length
  set m := (canonicalEdges inst.graph).length
  rw [SimpleGraph.isSplit_iff_exists_union_eq_univ]
  refine ⟨{v | n ≤ v.1}, {v | v.1 < n}, ?_, ?_, ?_⟩
  · ext v; simp [le_or_gt]
  · intro u hu v hv hne
    have hu' : u.1 < n + m := List.mem_range.mp u.2
    have hv' : v.1 < n + m := List.mem_range.mp v.2
    have hne' : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
    simp only [Set.mem_ofPred_eq] at hu hv
    refine Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr ⟨hne', ?_⟩)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · left
      simp only [indepToMHV, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      right
      refine ⟨u.1 - n, by omega, v.1 - n, ⟨by omega, by omega⟩, ?_⟩
      ext <;> dsimp only <;> omega
    · right
      simp only [indepToMHV, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      right
      refine ⟨v.1 - n, by omega, u.1 - n, ⟨by omega, by omega⟩, ?_⟩
      ext <;> dsimp only <;> omega
  · intro u hu v hv _ hadj
    simp only [Set.mem_ofPred_eq] at hu hv
    have hmem := (Graph.toSimpleGraph_adj.mp (Graph.induced_adj.mp hadj)).2
    have hedge : ∀ p ∈ (indepToMHV true inst).graph.edges, n ≤ p.2 := by
      intro p hp
      simp only [indepToMHV, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_filter] at hp
      rcases hp with ⟨idx, _, rfl | rfl⟩ | ⟨i, _, j, _, rfl⟩
      · exact Nat.le_add_right n idx
      · exact Nat.le_add_right n idx
      · exact Nat.le_add_right n j
    rcases hmem with h1 | h2
    · exact not_lt_of_ge (hedge (u.1, v.1) h1) hv
    · exact not_lt_of_ge (hedge (v.1, u.1) h2) hu

private theorem indepToMHV_precolorAt_lt {b : Bool} {inst : IndependentSetInstance} {i : ℕ}
    (hi : i < inst.graph.distinctVertices.length) :
    (indepToMHV b inst).precolorAt i = some i := by
  set n := inst.graph.distinctVertices.length
  set m := (canonicalEdges inst.graph).length
  rw [precolorAt_range (N := n + m) rfl (lt_of_lt_of_le hi (Nat.le_add_right n m))]
  simp only [indepToMHV, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [n, hi]), List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem indepToMHV_precolorAt_ge {b : Bool} {inst : IndependentSetInstance} {idx : ℕ}
    (hidx : idx < (canonicalEdges inst.graph).length) :
    (indepToMHV b inst).precolorAt (inst.graph.distinctVertices.length + idx) = none := by
  let n := inst.graph.distinctVertices.length
  let m := (canonicalEdges inst.graph).length
  rw [precolorAt_range (N := n + m) rfl (Nat.add_lt_add_left hidx n)]
  simp only [indepToMHV, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [n]), List.length_map, List.length_range,
    Nat.add_sub_cancel_left, List.getElem?_replicate]
  simp [hidx]

private theorem indepToMHV_mem_iff (b : Bool) (inst : IndependentSetInstance) :
    indepToMHV b inst ∈ MaxHappyVertices ↔ inst ∈ IndependentSet := by
  classical
  set G := inst.graph
  set V := G.distinctVertices
  set n := V.length
  set E := canonicalEdges G
  set m := E.length
  set x := indepToMHV b inst
  have hn_eq : n = inst.graph.distinctVertices.length := rfl
  have hm_eq : m = (canonicalEdges inst.graph).length := rfl
  constructor
  · rintro ⟨c, hext, hcnt⟩
    have hcA : ∀ i (hi : i < n), (c ⟨i, List.mem_range.mpr (lt_of_lt_of_le hi
        (Nat.le_add_right n m))⟩).1 = i := fun i hi =>
      hext _ i (indepToMHV_precolorAt_lt hi)
    have hB_unhappy : ∀ v : {v // v ∈ x.graph.vertices}, n ≤ v.1 →
        ¬ IsHappyVertex x.graph.induced c v := by
      intro v hv hhappy
      have hv_lt : v.1 < n + m := List.mem_range.mp v.2
      set idx := v.1 - n
      have hidx : idx < m := by omega
      have hv_eq : v.1 = n + idx := by omega
      set e := E.getD idx (0, 0)
      have he_mem : e ∈ E := by
        dsimp only [e]
        rw [list_getD_eq_getElem _ _ _ hidx]
        exact List.getElem_mem hidx
      have hord := mem_canonicalEdges_iff.mp he_mem
      have hi_lt : e.1 < n := hord.1.trans hord.2.1
      have hj_lt : e.2 < n := hord.2.1
      have hadj1 : x.graph.induced.Adj v
          ⟨e.1, List.mem_range.mpr (lt_of_lt_of_le hi_lt (Nat.le_add_right n m))⟩ := by
        refine Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr ⟨by dsimp only; omega, Or.inr ?_⟩)
        simp only [x, indepToMHV, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        left
        refine ⟨idx, hidx, Or.inl ?_⟩
        exact Prod.ext rfl (hv_eq.trans (congrArg (· + idx) hn_eq))
      have hadj2 : x.graph.induced.Adj v
          ⟨e.2, List.mem_range.mpr (lt_of_lt_of_le hj_lt (Nat.le_add_right n m))⟩ := by
        refine Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr ⟨by dsimp only; omega, Or.inr ?_⟩)
        simp only [x, indepToMHV, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        left
        refine ⟨idx, hidx, Or.inr ?_⟩
        exact Prod.ext rfl (hv_eq.trans (congrArg (· + idx) hn_eq))
      have h1 : (c v).1 = e.1 := by
        have := congrArg Fin.val (hhappy _ hadj1)
        rw [hcA e.1 hi_lt] at this
        exact this.symm
      have h2 : (c v).1 = e.2 := by
        have := congrArg Fin.val (hhappy _ hadj2)
        rw [hcA e.2 hj_lt] at this
        exact this.symm
      omega
    let Hset := happyVertices x.graph.induced c
    let S : Finset ℕ := Hset.image fun v => V.getD v.1 0
    have hSV : ∀ w ∈ S, w ∈ G.vertices := by
      intro w hw
      obtain ⟨v, hvH, rfl⟩ := Finset.mem_image.mp hw
      have hv_lt : v.1 < n := by
        by_contra hge
        exact hB_unhappy v (Nat.le_of_not_lt hge) ((mem_happyVertices).mp hvH)
      rw [list_getD_eq_getElem _ _ _ hv_lt]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hv_lt)
    have hScard : S.card = Hset.card := by
      refine Finset.card_image_of_injOn fun u hu v hv heq => ?_
      have hu_lt : u.1 < n := by
        by_contra hge
        exact hB_unhappy u (Nat.le_of_not_lt hge) ((mem_happyVertices).mp hu)
      have hv_lt : v.1 < n := by
        by_contra hge
        exact hB_unhappy v (Nat.le_of_not_lt hge) ((mem_happyVertices).mp hv)
      rw [list_getD_eq_getElem _ _ _ hu_lt, list_getD_eq_getElem _ _ _ hv_lt] at heq
      have hidx_eq := (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp heq
      exact Subtype.ext hidx_eq
    have hSindep : G.toSimpleGraph.IsIndepSet (S : Set ℕ) := by
      intro w₁ hw₁ w₂ hw₂ hne hadjG
      obtain ⟨u, huH, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨v, hvH, rfl⟩ := Finset.mem_image.mp hw₂
      have hu_lt : u.1 < n := by
        by_contra hge
        exact hB_unhappy u (Nat.le_of_not_lt hge) ((mem_happyVertices).mp huH)
      have hv_lt : v.1 < n := by
        by_contra hge
        exact hB_unhappy v (Nat.le_of_not_lt hge) ((mem_happyVertices).mp hvH)
      have huv_ne : u.1 ≠ v.1 := fun h => hne (by rw [h])
      have hpair : (min u.1 v.1, max u.1 v.1) ∈ E := by
        rw [mem_canonicalEdges_iff]
        rcases lt_or_gt_of_ne huv_ne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          exact ⟨hlt, hv_lt, hadjG⟩
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          exact ⟨hgt, hu_lt, hadjG.symm⟩
      obtain ⟨idx, hidx, he_eq⟩ := List.mem_iff_getElem.mp hpair
      let bV : {w // w ∈ x.graph.vertices} :=
        ⟨n + idx, List.mem_range.mpr (Nat.add_lt_add_left hidx n)⟩
      have hgetE : E.getD idx (0, 0) = (min u.1 v.1, max u.1 v.1) := by
        rw [list_getD_eq_getElem _ _ _ hidx, he_eq]
      have hmin_lt : min u.1 v.1 < n + m := by omega
      have hmax_lt : max u.1 v.1 < n + m := by omega
      have hadj_min : x.graph.induced.Adj
          ⟨min u.1 v.1, List.mem_range.mpr (by rw [← hn_eq, ← hm_eq]; exact hmin_lt)⟩ bV := by
        refine Graph.induced_adj.mpr
          (Graph.toSimpleGraph_adj.mpr ⟨by dsimp only [bV]; omega, Or.inl ?_⟩)
        simp only [x, indepToMHV, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        left
        exact ⟨idx, hidx, Or.inl (by rw [hgetE])⟩
      have hadj_max : x.graph.induced.Adj
          ⟨max u.1 v.1, List.mem_range.mpr (by rw [← hn_eq, ← hm_eq]; exact hmax_lt)⟩ bV := by
        refine Graph.induced_adj.mpr
          (Graph.toSimpleGraph_adj.mpr ⟨by dsimp only [bV]; omega, Or.inl ?_⟩)
        simp only [x, indepToMHV, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        left
        exact ⟨idx, hidx, Or.inr (by rw [hgetE])⟩
      have hu_hap := (mem_happyVertices).mp huH
      have hv_hap := (mem_happyVertices).mp hvH
      have hc_eq : (c u).1 = (c v).1 := by
        rcases lt_or_gt_of_ne huv_ne with hlt | hgt
        · have hmin : (⟨min u.1 v.1, List.mem_range.mpr (by rw [← hn_eq, ← hm_eq]; exact hmin_lt)⟩ :
              {w // w ∈ x.graph.vertices}) = u := Subtype.ext (min_eq_left hlt.le)
          have hmax : (⟨max u.1 v.1, List.mem_range.mpr (by rw [← hn_eq, ← hm_eq]; exact hmax_lt)⟩ :
              {w // w ∈ x.graph.vertices}) = v := Subtype.ext (max_eq_right hlt.le)
          rw [hmin] at hadj_min
          rw [hmax] at hadj_max
          have h1 := hu_hap bV hadj_min
          have h2 := hv_hap bV hadj_max
          rw [← h1, h2]
        · have hmin : (⟨min u.1 v.1, List.mem_range.mpr (by rw [← hn_eq, ← hm_eq]; exact hmin_lt)⟩ :
              {w // w ∈ x.graph.vertices}) = v := Subtype.ext (min_eq_right hgt.le)
          have hmax : (⟨max u.1 v.1, List.mem_range.mpr (by rw [← hn_eq, ← hm_eq]; exact hmax_lt)⟩ :
              {w // w ∈ x.graph.vertices}) = u := Subtype.ext (max_eq_left hgt.le)
          rw [hmin] at hadj_min
          rw [hmax] at hadj_max
          have h1 := hv_hap bV hadj_min
          have h2 := hu_hap bV hadj_max
          rw [← h2, h1]
      rw [hcA u.1 hu_lt, hcA v.1 hv_lt] at hc_eq
      exact huv_ne hc_eq
    have hle : inst.m ≤ S.card := by
      rw [hScard, card_happyVertices]; exact hcnt
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hle
    rw [mem_IndependentSet_iff]
    refine ⟨S', fun w hw => hSV w (hS'sub hw), ?_, hS'card⟩
    exact hSindep.mono (Finset.coe_subset.mpr hS'sub)
  · intro hIS
    rw [mem_IndependentSet_iff] at hIS
    obtain ⟨S, hSV, hSindep, hScard⟩ := hIS
    let colFun : ℕ → Fin (n + 1) := fun v =>
      if hv : v < n then ⟨v, Nat.lt_succ_of_lt hv⟩
      else
        let idx := v - n
        if hidx : idx < m then
          let e := E.getD idx (0, 0)
          have he : e ∈ E := by
            dsimp only [e]
            rw [list_getD_eq_getElem _ _ _ hidx]; exact List.getElem_mem hidx
          have hord := mem_canonicalEdges_iff.mp he
          if V.getD e.1 0 ∈ S then ⟨e.1, Nat.lt_succ_of_lt (hord.1.trans hord.2.1)⟩
          else if V.getD e.2 0 ∈ S then ⟨e.2, Nat.lt_succ_of_lt hord.2.1⟩
          else ⟨0, Nat.zero_lt_succ n⟩
        else ⟨0, Nat.zero_lt_succ n⟩
    let c : {v // v ∈ x.graph.vertices} → Fin (n + 1) := fun v => colFun v.1
    refine ⟨c, ?_, ?_⟩
    · intro v col hpc
      have hv_lt : v.1 < n + m := List.mem_range.mp v.2
      by_cases hlt : v.1 < n
      · rw [indepToMHV_precolorAt_lt hlt] at hpc
        have hcol : col = v.1 := (Option.some.inj hpc).symm
        subst hcol
        simp [c, colFun, hlt]
      · have hidx : v.1 - n < m := by omega
        have hv_eq : v.1 = n + (v.1 - n) := by omega
        have hnone : x.precolorAt v.1 = none := by
          rw [hv_eq]; exact indepToMHV_precolorAt_ge hidx
        rw [hnone] at hpc
        cases hpc
    · have hS_happy : ∀ w ∈ S, ∃ i : ℕ, ∃ hi : i < n, V.getD i 0 = w ∧
          IsHappyVertex x.graph.induced c
            ⟨i, List.mem_range.mpr (lt_of_lt_of_le hi (Nat.le_add_right n m))⟩ := by
        intro w hw
        have hwV : w ∈ V := Graph.mem_distinctVertices.mpr (hSV w hw)
        obtain ⟨i, hi, hVi⟩ := List.mem_iff_getElem.mp hwV
        have hi_n : i < n := hi
        have hget : V.getD i 0 = w := by rw [list_getD_eq_getElem _ _ _ hi, hVi]
        refine ⟨i, hi_n, hget, ?_⟩
        intro u hadj
        have hmem := (Graph.toSimpleGraph_adj.mp (Graph.induced_adj.mp hadj)).2
        have hAB : ∀ p ∈ x.graph.edges, p.1 = i ∨ p.2 = i →
            ∃ idx < m, ((E.getD idx (0, 0)).1 = i ∨ (E.getD idx (0, 0)).2 = i) ∧
              (p = (i, n + idx)) := by
          intro p hp hpi
          simp only [x, indepToMHV, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with ⟨idx, hidx, rfl | rfl⟩ | hbb
          · rcases hpi with h1 | h2
            · exact ⟨idx, hidx, Or.inl h1, Prod.ext h1 rfl⟩
            · dsimp only at h2; omega
          · rcases hpi with h1 | h2
            · exact ⟨idx, hidx, Or.inr h1, Prod.ext h1 rfl⟩
            · dsimp only at h2; omega
          · cases b with
            | false => simp at hbb
            | true =>
              simp only [↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_map,
                List.mem_filter] at hbb
              obtain ⟨i₁, _, i₂, _, rfl⟩ := hbb
              dsimp only at hpi
              omega
        have hex : ∃ idx < m, ((E.getD idx (0, 0)).1 = i ∨ (E.getD idx (0, 0)).2 = i) ∧
            u.1 = n + idx := by
          rcases hmem with h1 | h2
          · obtain ⟨idx, hidx, hdisj, heq⟩ := hAB (i, u.1) h1 (Or.inl rfl)
            exact ⟨idx, hidx, hdisj, (Prod.mk.inj heq).2⟩
          · obtain ⟨idx, hidx, _, heq⟩ := hAB (u.1, i) h2 (Or.inr rfl)
            have : i = n + idx := (Prod.mk.inj heq).2
            omega
        obtain ⟨idx, hidx, hdisj, hu_eq⟩ := hex
        set e := E.getD idx (0, 0)
        have he_mem : e ∈ E := by
          dsimp only [e]
          rw [list_getD_eq_getElem _ _ _ hidx]; exact List.getElem_mem hidx
        have hord := mem_canonicalEdges_iff.mp he_mem
        have hc_i : c ⟨i, List.mem_range.mpr (lt_of_lt_of_le hi_n (Nat.le_add_right n m))⟩ =
            ⟨i, Nat.lt_succ_of_lt hi_n⟩ := by
          simp only [c, colFun, hi_n, ↓reduceDIte]
        rw [hc_i]
        have hu_nlt : ¬ u.1 < n := by omega
        have hu_sub : u.1 - n = idx := by omega
        simp only [c, colFun, hu_nlt, ↓reduceDIte, hu_sub, hidx]
        rcases hdisj with he1 | he2
        · have h1S : V.getD e.1 0 ∈ S := by rw [he1, hget]; exact hw
          simp only [e] at h1S he1
          simp only [h1S, ↓reduceIte]
          exact Fin.ext he1
        · have h1nS : V.getD e.1 0 ∉ S := by
            intro h1S
            have h2S : V.getD e.2 0 ∈ S := by rw [he2, hget]; exact hw
            have hne12 : V.getD e.1 0 ≠ V.getD e.2 0 := hord.2.2.ne
            exact hSindep h1S h2S hne12 hord.2.2
          have h2S : V.getD e.2 0 ∈ S := by rw [he2, hget]; exact hw
          simp only [e] at h1nS h2S he2
          simp only [h1nS, h2S, ↓reduceIte]
          exact Fin.ext he2
      let emb : {w // w ∈ S} → {v // v ∈ x.graph.vertices} := fun w =>
        let hw := hS_happy w.1 w.2
        ⟨hw.choose, List.mem_range.mpr
          (lt_of_lt_of_le hw.choose_spec.choose (Nat.le_add_right n m))⟩
      have hcard_le : S.card ≤ happyVertexCount x.graph.induced c := by
        rw [← card_happyVertices, ← Finset.card_attach (s := S)]
        refine Finset.card_le_card_of_injOn (fun w => emb w) ?_ ?_
        · intro w _
          exact mem_happyVertices.mpr (hS_happy w.1 w.2).choose_spec.choose_spec.2
        · intro w₁ _ w₂ _ heq
          have hidx_eq : (hS_happy w₁.1 w₁.2).choose = (hS_happy w₂.1 w₂.2).choose :=
            congrArg Subtype.val heq
          have h1 := (hS_happy w₁.1 w₁.2).choose_spec.choose_spec.1
          have h2 := (hS_happy w₂.1 w₂.2).choose_spec.choose_spec.1
          rw [hidx_eq] at h1
          exact Subtype.ext (h1.symm.trans h2)
      change inst.m ≤ happyVertexCount x.graph.induced c
      rwa [← hScard]

private theorem computableInPolyTime_indepToMHV (b : Bool) :
    ComputableInPolyTime (indepToMHV b) encIndependentSetInstance encHappyColoringInstance := by
  unfold indepToMHV
  have hG : ComputableInPolyTime IndependentSetInstance.graph
      encIndependentSetInstance encGraph :=
    encIndependentSetInstance_graph_polyTime ComputableInPolyTime.id'
  have hmT : ComputableInPolyTime IndependentSetInstance.m
      encIndependentSetInstance encNat :=
    encIndependentSetInstance_m_polyTime ComputableInPolyTime.id'
  have hnU : ComputableInPolyTime
      (fun inst : IndependentSetInstance => inst.graph.distinctVertices.length)
      encIndependentSetInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hnB : ComputableInPolyTime
      (fun inst : IndependentSetInstance => inst.graph.distinctVertices.length)
      encIndependentSetInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp hnU
  have hE : ComputableInPolyTime
      (fun inst : IndependentSetInstance => canonicalEdges inst.graph)
      encIndependentSetInstance (encList (encPair encNat encNat)) :=
    computableInPolyTime_canonicalEdges.comp hG
  have hmU : ComputableInPolyTime
      (fun inst : IndependentSetInstance => (canonicalEdges inst.graph).length)
      encIndependentSetInstance encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hE
  have hnmU : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        inst.graph.distinctVertices.length + (canonicalEdges inst.graph).length)
      encIndependentSetInstance encUnary :=
    ComputableInPolyTime.unary_add' hnU hmU
  have hverts : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        List.range (inst.graph.distinctVertices.length + (canonicalEdges inst.graph).length))
      encIndependentSetInstance (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hnmU)).of_enc_eq fun _ => by simp
  have hrngMU : ComputableInPolyTime
      (fun inst : IndependentSetInstance => List.range (canonicalEdges inst.graph).length)
      encIndependentSetInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp hmU
  have hrngM : ComputableInPolyTime
      (fun inst : IndependentSetInstance => List.range (canonicalEdges inst.graph).length)
      encIndependentSetInstance (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hrngMU).of_enc_eq
      fun _ => by simp
  have hedgesAB : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        (List.range (canonicalEdges inst.graph).length).flatMap fun idx =>
          let e := (canonicalEdges inst.graph).getD idx (0, 0)
          [(e.1, inst.graph.distinctVertices.length + idx),
           (e.2, inst.graph.distinctVertices.length + idx)])
      encIndependentSetInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrngM ?_
    let encP := encPair encIndependentSetInstance encNat
    have he : ComputableInPolyTime
        (fun p : IndependentSetInstance × ℕ => (canonicalEdges p.1.graph).getD p.2 (0, 0))
        encP (encPair encNat encNat) :=
      ComputableInPolyTime.listGetD_binary (0, 0)
        (hE.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
    have hni : ComputableInPolyTime
        (fun p : IndependentSetInstance × ℕ => p.1.graph.distinctVertices.length + p.2)
        encP encNat :=
      ComputableInPolyTime.binary_add'
        (hnB.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
    have hp1 : ComputableInPolyTime
        (fun p : IndependentSetInstance × ℕ =>
          (((canonicalEdges p.1.graph).getD p.2 (0, 0)).1,
            p.1.graph.distinctVertices.length + p.2))
        encP (encPair encNat encNat) :=
      ((ComputableInPolyTime.fst _ _).comp he).prod hni
    have hp2 : ComputableInPolyTime
        (fun p : IndependentSetInstance × ℕ =>
          (((canonicalEdges p.1.graph).getD p.2 (0, 0)).2,
            p.1.graph.distinctVertices.length + p.2))
        encP (encPair encNat encNat) :=
      ((ComputableInPolyTime.snd _ _).comp he).prod hni
    exact ComputableInPolyTime.cons' hp1
      (ComputableInPolyTime.cons' hp2 (ComputableInPolyTime.const []))
  have hedgesBB : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        if b then
          (List.range (canonicalEdges inst.graph).length).flatMap fun i =>
            ((List.range (canonicalEdges inst.graph).length).filter fun j =>
              decide (i < j)).map fun j =>
                (inst.graph.distinctVertices.length + i,
                 inst.graph.distinctVertices.length + j)
        else [])
      encIndependentSetInstance (encList (encPair encNat encNat)) := by
    cases b with
    | false => exact ComputableInPolyTime.const []
    | true =>
      refine ComputableInPolyTime.flatMapWithInput hrngM ?_
      have hrngM' : ComputableInPolyTime
          (fun p : IndependentSetInstance × ℕ => List.range (canonicalEdges p.1.graph).length)
          (encPair encIndependentSetInstance encNat) (encList encNat) :=
        hrngM.comp (ComputableInPolyTime.fst _ _)
      have hfilt : ComputableInPolyTime
          (fun p : IndependentSetInstance × ℕ =>
            (List.range (canonicalEdges p.1.graph).length).filter fun j => decide (p.2 < j))
          (encPair encIndependentSetInstance encNat) (encList encNat) := by
        refine ComputableInPolyTime.filterWithInput hrngM' ?_
        exact ComputableInPolyTime.binary_lt.comp
          (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.snd _ _))
      refine ComputableInPolyTime.mapWithInput hfilt ?_
      let encQ := encPair (encPair encIndependentSetInstance encNat) encNat
      have hn' : ComputableInPolyTime
          (fun q : (IndependentSetInstance × ℕ) × ℕ => q.1.1.graph.distinctVertices.length)
          encQ encNat :=
        hnB.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hi' : ComputableInPolyTime
          (fun q : (IndependentSetInstance × ℕ) × ℕ => q.1.2) encQ encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hj' : ComputableInPolyTime
          (fun q : (IndependentSetInstance × ℕ) × ℕ => q.2) encQ encNat :=
        ComputableInPolyTime.snd _ _
      exact (ComputableInPolyTime.binary_add' hn' hi').prod
        (ComputableInPolyTime.binary_add' hn' hj')
  have hgraph := computableInPolyTime_mkGraph hverts
    (ComputableInPolyTime.listAppend' hedgesAB hedgesBB)
  have hcols : ComputableInPolyTime
      (fun inst : IndependentSetInstance => inst.graph.distinctVertices.length + 1)
      encIndependentSetInstance encNat :=
    ComputableInPolyTime.binary_add' hnB (ComputableInPolyTime.const 1)
  have hrngN : ComputableInPolyTime
      (fun inst : IndependentSetInstance => List.range inst.graph.distinctVertices.length)
      encIndependentSetInstance (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hnU)).of_enc_eq fun _ => by simp
  have hpre1 : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        (List.range inst.graph.distinctVertices.length).map some)
      encIndependentSetInstance (encList (encOption encNat)) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.optionSome encNat)).comp hrngN
  have hpre2 : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        List.replicate (canonicalEdges inst.graph).length (none : Option ℕ))
      encIndependentSetInstance (encList (encOption encNat)) :=
    ComputableInPolyTime.replicate hmU (ComputableInPolyTime.const none)
  exact computableInPolyTime_mkHappy hgraph hcols
    (ComputableInPolyTime.listAppend' hpre1 hpre2) hmT

/-- **Theorem 4 (`MHV` on bipartite graphs, Misra–Reddy `arXiv:1708.03853`)**:
`MaxHappyVerticesBipartite` is `NP`-complete. -/
theorem maxHappyVerticesBipartite_npComplete :
    NPComplete encHappyColoringInstance MaxHappyVerticesBipartite := by
  refine ⟨maxHappyVerticesBipartite_mem_NP, IndependentSet_npComplete.2.trans ?_⟩
  refine ⟨indepToMHV false, computableInPolyTime_indepToMHV false, fun inst => ?_⟩
  simp only [mem_maxHappyVerticesBipartite_iff, indepToMHV_isBipartite, true_and]
  exact (indepToMHV_mem_iff false inst).symm

/-- **Theorem 4 (`MHV` on split graphs, Misra–Reddy `arXiv:1708.03853`)**:
`MaxHappyVerticesSplit` is `NP`-complete. -/
theorem maxHappyVerticesSplit_npComplete :
    NPComplete encHappyColoringInstance MaxHappyVerticesSplit := by
  refine ⟨maxHappyVerticesSplit_mem_NP, IndependentSet_npComplete.2.trans ?_⟩
  refine ⟨indepToMHV true, computableInPolyTime_indepToMHV true, fun inst => ?_⟩
  simp only [mem_maxHappyVerticesSplit_iff, indepToMHV_isSplit, true_and]
  exact (indepToMHV_mem_iff true inst).symm

end MHVHardness

end

end Papers.arxiv_1708_03853
