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
public import Papers.arxiv_1708_03853.NPCompleteness
public import Papers.arxiv_1708_03853.NPCompletenessMHE

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# NP-Completeness of `MHE` on Bipartite and Split Graphs (Theorem 4)

This module proves the `MHE` half of Theorem 4 of Misra–Reddy (`arXiv:1708.03853`):
`MaxHappyEdgesBipartite` and `MaxHappyEdgesSplit` are both `NP`-complete, by polynomial-time
reduction from `MaxHappyEdges`.

## Main results

* `Papers.«arxiv-1708.03853».maxHappyEdgesBipartite_npComplete`
* `Papers.«arxiv-1708.03853».maxHappyEdgesSplit_npComplete`
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Part 2: Theorem 4 (`MHE` on bipartite and split graphs) -/

section BipartiteSplitMHE

/-- Polynomial-time edge-subdivision reduction from general `MHE` to `MHE` on bipartite graphs
(`main.tex:602-609`). -/
def mheToBipartite (x : HappyColoringInstance) : HappyColoringInstance :=
  let G := x.graph
  let V := G.distinctVertices
  let n := V.length
  let E := canonicalEdges G
  let m := E.length
  let edgesAB : List (ℕ × ℕ) :=
    (List.range m).flatMap fun idx =>
      let e := E.getD idx (0, 0)
      [(e.1, n + idx), (e.2, n + idx)]
  let precolor : List (Option ℕ) :=
    V.map x.precolorAt ++ List.replicate m none
  ⟨⟨List.range (n + m), edgesAB⟩, x.numColors, precolor, m + x.target⟩

private theorem mheToBipartite_isBipartite (x : HappyColoringInstance) :
    (mheToBipartite x).graph.induced.IsBipartite := by
  set n := x.graph.distinctVertices.length
  rw [SimpleGraph.isBipartite_iff_exists_isBipartiteWith]
  refine ⟨{v | v.1 < n}, {v | n ≤ v.1}, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v hv1 hv2
    exact not_lt_of_ge (Set.mem_ofPred_eq.mp hv2) (Set.mem_ofPred_eq.mp hv1)
  · intro u v hadj
    have hmem := (Graph.toSimpleGraph_adj.mp (Graph.induced_adj.mp hadj)).2
    have hedge : ∀ p ∈ (mheToBipartite x).graph.edges, p.1 < n ∧ n ≤ p.2 := by
      intro p hp
      simp only [mheToBipartite, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      obtain ⟨idx, hidx, hp'⟩ := hp
      have he : (canonicalEdges x.graph).getD idx (0, 0) ∈ canonicalEdges x.graph := by
        rw [list_getD_eq_getElem _ _ _ hidx]; exact List.getElem_mem hidx
      have hord := mem_canonicalEdges_iff.mp he
      rcases hp' with rfl | rfl
      · exact ⟨hord.1.trans hord.2.1, Nat.le_add_right n idx⟩
      · exact ⟨hord.2.1, Nat.le_add_right n idx⟩
    rcases hmem with h1 | h2
    · left; exact hedge (u.1, v.1) h1
    · right; have h := hedge (v.1, u.1) h2; exact ⟨h.2, h.1⟩

private theorem mheToBipartite_edges_ordered (x : HappyColoringInstance) :
    let n := x.graph.distinctVertices.length
    let m := (canonicalEdges x.graph).length
    ∀ e ∈ (mheToBipartite x).graph.edges, e.1 < e.2 ∧ e.2 < n + m := by
  intro n m e he
  simp only [mheToBipartite, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at he
  obtain ⟨idx, hidx, he'⟩ := he
  have hmem : (canonicalEdges x.graph).getD idx (0, 0) ∈ canonicalEdges x.graph := by
    rw [list_getD_eq_getElem _ _ _ hidx]; exact List.getElem_mem hidx
  have hord := mem_canonicalEdges_iff.mp hmem
  rcases he' with rfl | rfl
  · exact ⟨by have := hord.1.trans hord.2.1; omega, by omega⟩
  · exact ⟨by have := hord.2.1; omega, by omega⟩

private theorem mheToBipartite_edges_nodup (x : HappyColoringInstance) :
    (mheToBipartite x).graph.edges.Nodup := by
  let n := x.graph.distinctVertices.length
  let E := canonicalEdges x.graph
  let m := E.length
  unfold mheToBipartite
  dsimp only
  refine List.nodup_flatMap.mpr ⟨fun idx hidx => ?_, ?_⟩
  · have hidx' : idx < m := List.mem_range.mp hidx
    have he : E.getD idx (0, 0) ∈ E := by
      rw [list_getD_eq_getElem _ _ _ hidx']; exact List.getElem_mem hidx'
    have hord := mem_canonicalEdges_iff.mp he
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      List.nodup_nil, and_true]
    exact ⟨by intro h; dsimp only [E] at hord; omega, id⟩
  · refine List.nodup_range.imp_of_mem fun {idx₁ idx₂} _ _ hne => ?_
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro p hp1 hp2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;>
      have := (Prod.mk.inj h).2 <;> omega

private theorem happyEdgeCount_eq_sum_canonicalEdges {x : HappyColoringInstance}
    (c : {v // v ∈ x.graph.vertices} → Fin x.numColors) :
    happyEdgeCount x.graph.induced c =
      ∑ idx ∈ Finset.range (canonicalEdges x.graph).length,
        let e := (canonicalEdges x.graph).getD idx (0, 0)
        if h1 : e.1 < x.graph.distinctVertices.length then
          if h2 : e.2 < x.graph.distinctVertices.length then
            if c (x.graph.vertexEquiv ⟨e.1, h1⟩) = c (x.graph.vertexEquiv ⟨e.2, h2⟩)
            then 1 else 0
          else 0
        else 0 := by
  classical
  let G := x.graph
  let V := G.distinctVertices
  let E := canonicalEdges G
  rw [← card_happyEdges]
  have hsum : (∑ idx ∈ Finset.range E.length,
      let e := E.getD idx (0, 0)
      if h1 : e.1 < V.length then
        if h2 : e.2 < V.length then
          if c (G.vertexEquiv ⟨e.1, h1⟩) = c (G.vertexEquiv ⟨e.2, h2⟩) then 1 else 0
        else 0
      else 0) =
      ((Finset.range E.length).filter fun idx =>
        let e := E.getD idx (0, 0)
        ∃ (h1 : e.1 < V.length) (h2 : e.2 < V.length),
          c (G.vertexEquiv ⟨e.1, h1⟩) = c (G.vertexEquiv ⟨e.2, h2⟩)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun idx _ => ?_
    change (if h1 : (E.getD idx (0, 0)).1 < V.length then
        if h2 : (E.getD idx (0, 0)).2 < V.length then
          if c (G.vertexEquiv ⟨(E.getD idx (0, 0)).1, h1⟩) =
              c (G.vertexEquiv ⟨(E.getD idx (0, 0)).2, h2⟩) then 1 else 0
        else 0
      else 0) =
      if ∃ (h1 : (E.getD idx (0, 0)).1 < V.length) (h2 : (E.getD idx (0, 0)).2 < V.length),
          c (G.vertexEquiv ⟨(E.getD idx (0, 0)).1, h1⟩) =
            c (G.vertexEquiv ⟨(E.getD idx (0, 0)).2, h2⟩) then 1 else 0
    set e := E.getD idx (0, 0)
    by_cases h1 : e.1 < V.length
    · by_cases h2 : e.2 < V.length
      · by_cases hc : c (G.vertexEquiv ⟨e.1, h1⟩) = c (G.vertexEquiv ⟨e.2, h2⟩)
        · simp [h1, h2, hc]
        · simp [h1, h2, hc]
      · simp [h1, h2]
    · simp [h1]
  rw [hsum]
  symm
  refine Finset.card_bij
    (fun idx hidx =>
      let hlt := Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
      let e := E.getD idx (0, 0)
      have he : e ∈ E := by
        dsimp only [e]; rw [list_getD_eq_getElem _ _ _ hlt]; exact List.getElem_mem hlt
      have hord := mem_canonicalEdges_iff.mp he
      s(G.vertexEquiv ⟨e.1, hord.1.trans hord.2.1⟩, G.vertexEquiv ⟨e.2, hord.2.1⟩)) ?_ ?_ ?_
  · intro idx hidx
    have hfilt := Finset.mem_filter.mp hidx
    have hlt := Finset.mem_range.mp hfilt.1
    obtain ⟨_, _, hcol⟩ := hfilt.2
    have he : E.getD idx (0, 0) ∈ E := by
      rw [list_getD_eq_getElem _ _ _ hlt]; exact List.getElem_mem hlt
    have hord := mem_canonicalEdges_iff.mp he
    rw [mem_happyEdges, isHappyEdge_mk_iff]
    refine ⟨Graph.induced_adj.mpr ?_, hcol⟩
    simpa only [Graph.vertexEquiv_apply] using hord.2.2
  · intro idx₁ h₁ idx₂ h₂ heq
    have hlt₁ := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
    have hlt₂ := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
    have he₁ : E.getD idx₁ (0, 0) ∈ E := by
      rw [list_getD_eq_getElem _ _ _ hlt₁]; exact List.getElem_mem hlt₁
    have he₂ : E.getD idx₂ (0, 0) ∈ E := by
      rw [list_getD_eq_getElem _ _ _ hlt₂]; exact List.getElem_mem hlt₂
    have hord₁ := mem_canonicalEdges_iff.mp he₁
    have hord₂ := mem_canonicalEdges_iff.mp he₂
    rw [Sym2.eq_iff] at heq
    have hp : E.getD idx₁ (0, 0) = E.getD idx₂ (0, 0) := by
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h1 := congrArg Fin.val (G.vertexEquiv.injective ha)
        have h2 := congrArg Fin.val (G.vertexEquiv.injective hb)
        exact Prod.ext h1 h2
      · have h1 := congrArg Fin.val (G.vertexEquiv.injective ha)
        have h2 := congrArg Fin.val (G.vertexEquiv.injective hb)
        dsimp only at h1 h2
        omega
    rw [list_getD_eq_getElem _ _ _ hlt₁, list_getD_eq_getElem _ _ _ hlt₂] at hp
    exact (List.Nodup.getElem_inj_iff (nodup_canonicalEdges G)).mp hp
  · intro s hs
    rw [mem_happyEdges] at hs
    induction s using Sym2.ind with
    | _ u v =>
      rw [isHappyEdge_mk_iff] at hs
      let iu := G.vertexEquiv.symm u
      let iv := G.vertexEquiv.symm v
      have hu_eq : G.vertexEquiv iu = u := G.vertexEquiv.apply_symm_apply u
      have hv_eq : G.vertexEquiv iv = v := G.vertexEquiv.apply_symm_apply v
      have hadj : G.toSimpleGraph.Adj (V.getD iu.1 0) (V.getD iv.1 0) := by
        rw [← G.vertexEquiv_apply iu, ← G.vertexEquiv_apply iv, hu_eq, hv_eq]
        exact Graph.induced_adj.mp hs.1
      have hne : iu.1 ≠ iv.1 := fun h => hadj.ne (by rw [h])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : (iu.1, iv.1) ∈ E := mem_canonicalEdges_iff.mpr ⟨hlt, iv.2, hadj⟩
        obtain ⟨idx, hidx, hEeq⟩ := List.mem_iff_getElem.mp hmem
        have hget : E.getD idx (0, 0) = (iu.1, iv.1) := by
          rw [list_getD_eq_getElem _ _ _ hidx, hEeq]
        refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, ?_⟩, ?_⟩
        · refine ⟨hget ▸ iu.2, hget ▸ iv.2, ?_⟩
          have h1 : (⟨(E.getD idx (0, 0)).1, hget ▸ iu.2⟩ : Fin V.length) = iu :=
            Fin.ext (congrArg Prod.fst hget)
          have h2 : (⟨(E.getD idx (0, 0)).2, hget ▸ iv.2⟩ : Fin V.length) = iv :=
            Fin.ext (congrArg Prod.snd hget)
          rw [h1, h2, hu_eq, hv_eq]; exact hs.2
        · dsimp only
          rw [Sym2.eq_iff]; left
          refine ⟨?_, ?_⟩
          · exact (congrArg G.vertexEquiv (Fin.ext (congrArg Prod.fst hget))).trans hu_eq
          · exact (congrArg G.vertexEquiv (Fin.ext (congrArg Prod.snd hget))).trans hv_eq
      · have hmem : (iv.1, iu.1) ∈ E := mem_canonicalEdges_iff.mpr ⟨hgt, iu.2, hadj.symm⟩
        obtain ⟨idx, hidx, hEeq⟩ := List.mem_iff_getElem.mp hmem
        have hget : E.getD idx (0, 0) = (iv.1, iu.1) := by
          rw [list_getD_eq_getElem _ _ _ hidx, hEeq]
        refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, ?_⟩, ?_⟩
        · refine ⟨hget ▸ iv.2, hget ▸ iu.2, ?_⟩
          have h1 : (⟨(E.getD idx (0, 0)).1, hget ▸ iv.2⟩ : Fin V.length) = iv :=
            Fin.ext (congrArg Prod.fst hget)
          have h2 : (⟨(E.getD idx (0, 0)).2, hget ▸ iu.2⟩ : Fin V.length) = iu :=
            Fin.ext (congrArg Prod.snd hget)
          rw [h1, h2, hu_eq, hv_eq]; exact hs.2.symm
        · dsimp only
          rw [Sym2.eq_iff]; right
          refine ⟨?_, ?_⟩
          · exact (congrArg G.vertexEquiv (Fin.ext (congrArg Prod.fst hget))).trans hv_eq
          · exact (congrArg G.vertexEquiv (Fin.ext (congrArg Prod.snd hget))).trans hu_eq

private theorem mheToBipartite_mem_iff (x : HappyColoringInstance) :
    mheToBipartite x ∈ MaxHappyEdges ↔ x ∈ MaxHappyEdges := by
  classical
  let G := x.graph
  let V := G.distinctVertices
  let n := V.length
  let E := canonicalEdges G
  let m := E.length
  let y := mheToBipartite x
  have hpreA : ∀ i (hi : i < n), y.precolorAt i = x.precolorAt (V.getD i 0) := by
    intro i hi
    rw [precolorAt_range (N := n + m) rfl (by omega)]
    simp only [y, mheToBipartite, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp only [List.length_map]; exact hi), List.getElem?_map,
      List.getElem?_eq_getElem hi]
    rfl
  have hpreB : ∀ idx (hidx : idx < m), y.precolorAt (n + idx) = none := by
    intro idx hidx
    rw [precolorAt_range (N := n + m) rfl (by omega)]
    simp only [y, mheToBipartite, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp only [List.length_map]; exact Nat.le_add_right n idx),
      List.length_map]
    change (List.replicate m (none : Option ℕ))[n + idx - n]?.getD none = none
    rw [Nat.add_sub_cancel_left, List.getElem?_replicate]
    simp [hidx]
  constructor
  · rintro ⟨c, hext, hcnt⟩
    let cG : {v // v ∈ G.vertices} → Fin x.numColors := fun v =>
      let i := G.vertexEquiv.symm v
      c ⟨i.1, List.mem_range.mpr (lt_of_lt_of_le i.2 (Nat.le_add_right n m))⟩
    refine ⟨cG, ?_, ?_⟩
    · intro v col hpc
      let i := G.vertexEquiv.symm v
      have hVi : V.getD i.1 0 = v.1 := by
        rw [← G.vertexEquiv_apply i, G.vertexEquiv.apply_symm_apply v]
      have hpc' : y.precolorAt i.1 = some col := by rw [hpreA i.1 i.2, hVi, hpc]
      exact hext _ col hpc'
    · by_cases hpos : 0 < x.numColors
      · let f : ℕ → Fin x.numColors := fun v =>
          if hv : v < n + m then c ⟨v, List.mem_range.mpr hv⟩ else ⟨0, hpos⟩
        have hcount : happyEdgeCount y.graph.induced c =
            y.graph.edges.countP (fun e => decide (f e.1 = f e.2)) :=
          happyEdgeCount_eq_countP_edges (mheToBipartite_edges_ordered x)
            (mheToBipartite_edges_nodup x) c f (fun v hv => by
              have hv' : v < n + m := hv
              simp only [f, hv', ↓reduceDIte]; rfl)
        rw [hcount] at hcnt
        change m + x.target ≤
          ((List.range m).flatMap fun idx =>
            [( (E.getD idx (0, 0)).1, n + idx ), ( (E.getD idx (0, 0)).2, n + idx )]).countP
            (fun e => decide (f e.1 = f e.2)) at hcnt
        rw [countP_flatMap_range] at hcnt
        rw [happyEdgeCount_eq_sum_canonicalEdges cG]
        have hle : (∑ idx ∈ Finset.range m,
            ([( (E.getD idx (0, 0)).1, n + idx ), ( (E.getD idx (0, 0)).2, n + idx )]).countP
              (fun e => decide (f e.1 = f e.2))) ≤
            m + ∑ idx ∈ Finset.range m,
              let e := E.getD idx (0, 0)
              if h1 : e.1 < n then
                if h2 : e.2 < n then
                  if cG (G.vertexEquiv ⟨e.1, h1⟩) = cG (G.vertexEquiv ⟨e.2, h2⟩) then 1 else 0
                else 0
              else 0 := by
          have hm1 : (∑ _idx ∈ Finset.range m, 1) = m := by simp
          conv_rhs => arg 1; rw [← hm1]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun idx hidx => ?_
          have hidx' : idx < m := Finset.mem_range.mp hidx
          have he : E.getD idx (0, 0) ∈ E := by
            rw [list_getD_eq_getElem _ _ _ hidx']; exact List.getElem_mem hidx'
          have hord := mem_canonicalEdges_iff.mp he
          have h1 : (E.getD idx (0, 0)).1 < n := hord.1.trans hord.2.1
          have h2 : (E.getD idx (0, 0)).2 < n := hord.2.1
          have hcG1 : cG (G.vertexEquiv ⟨(E.getD idx (0, 0)).1, h1⟩) =
              f (E.getD idx (0, 0)).1 := by
            simp only [cG, Equiv.symm_apply_apply, f, lt_of_lt_of_le h1 (Nat.le_add_right n m),
              ↓reduceDIte]; rfl
          have hcG2 : cG (G.vertexEquiv ⟨(E.getD idx (0, 0)).2, h2⟩) =
              f (E.getD idx (0, 0)).2 := by
            simp only [cG, Equiv.symm_apply_apply, f, lt_of_lt_of_le h2 (Nat.le_add_right n m),
              ↓reduceDIte]; rfl
          simp only [List.countP_cons, List.countP_nil, h1, h2, ↓reduceDIte, hcG1, hcG2,
            decide_eq_true_eq]
          by_cases heq1 : f (E.getD idx (0, 0)).1 = f (n + idx) <;>
            by_cases heq2 : f (E.getD idx (0, 0)).2 = f (n + idx)
          · simp only [heq1, heq2, ↓reduceIte]; omega
          · simp only [heq1, heq2, ↓reduceIte]; omega
          · simp only [heq1, heq2, ↓reduceIte]; omega
          · simp only [heq1, heq2, ↓reduceIte]; split_ifs <;> omega
        have hle' := hcnt.trans hle
        exact Nat.le_of_add_le_add_left hle'
      · have h0 : x.numColors = 0 := Nat.eq_zero_of_not_pos hpos
        have hn0 : n = 0 := by
          by_contra hne
          have h0lt : 0 < n + m := by omega
          exact Fin.elim0 (h0 ▸ c ⟨0, List.mem_range.mpr h0lt⟩)
        have hm0 : m = 0 := by
          cases hEc : E with
          | nil => simp [m, hEc]
          | cons p _ =>
            have hp : p ∈ E := hEc ▸ List.mem_cons_self
            have hord := mem_canonicalEdges_iff.mp hp
            have hlt : p.2 < n := hord.2.1
            omega
        have hx0 : happyEdgeCount y.graph.induced c = 0 := by
          rw [← card_happyEdges]
          refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun s hs => ?_)
          induction s using Sym2.ind with
          | _ u v => exact Fin.elim0 (h0 ▸ c u)
        rw [hx0] at hcnt
        have ht0 : x.target = 0 := by change m + x.target ≤ 0 at hcnt; omega
        omega
  · rintro ⟨c, hext, hcnt⟩
    by_cases hpos : 0 < x.numColors
    · let f : ℕ → Fin x.numColors := fun v =>
        if hv : v < n then c (G.vertexEquiv ⟨v, hv⟩)
        else
          let idx := v - n
          if hidx : idx < m then
            let e := E.getD idx (0, 0)
            have he : e ∈ E := by
              dsimp only [e]; rw [list_getD_eq_getElem _ _ _ hidx]; exact List.getElem_mem hidx
            c (G.vertexEquiv ⟨e.1, (mem_canonicalEdges_iff.mp he).1.trans
              (mem_canonicalEdges_iff.mp he).2.1⟩)
          else ⟨0, hpos⟩
      let cY : {v // v ∈ y.graph.vertices} → Fin y.numColors := fun v => f v.1
      refine ⟨cY, ?_, ?_⟩
      · intro v col hpc
        have hv : v.1 < n + m := List.mem_range.mp v.2
        by_cases hlt : v.1 < n
        · rw [hpreA v.1 hlt] at hpc
          simp only [cY, f, hlt, ↓reduceDIte]
          have hVi : (G.vertexEquiv ⟨v.1, hlt⟩).1 = V.getD v.1 0 := G.vertexEquiv_apply _
          exact hext (G.vertexEquiv ⟨v.1, hlt⟩) col (hVi ▸ hpc)
        · have hidx : v.1 - n < m := by omega
          have hveq : v.1 = n + (v.1 - n) := by omega
          rw [hveq, hpreB (v.1 - n) hidx] at hpc
          cases hpc
      · have hcount : happyEdgeCount y.graph.induced cY =
            y.graph.edges.countP (fun e => decide (f e.1 = f e.2)) :=
          happyEdgeCount_eq_countP_edges (mheToBipartite_edges_ordered x)
            (mheToBipartite_edges_nodup x) cY f (fun _ _ => rfl)
        rw [hcount]
        change m + x.target ≤
          ((List.range m).flatMap fun idx =>
            [( (E.getD idx (0, 0)).1, n + idx ), ( (E.getD idx (0, 0)).2, n + idx )]).countP
            (fun e => decide (f e.1 = f e.2))
        rw [countP_flatMap_range]
        rw [happyEdgeCount_eq_sum_canonicalEdges c] at hcnt
        have heq : (∑ idx ∈ Finset.range m,
            ([( (E.getD idx (0, 0)).1, n + idx ), ( (E.getD idx (0, 0)).2, n + idx )]).countP
              (fun e => decide (f e.1 = f e.2))) =
            m + ∑ idx ∈ Finset.range m,
              let e := E.getD idx (0, 0)
              if h1 : e.1 < n then
                if h2 : e.2 < n then
                  if c (G.vertexEquiv ⟨e.1, h1⟩) = c (G.vertexEquiv ⟨e.2, h2⟩) then 1 else 0
                else 0
              else 0 := by
          have hm1 : (∑ _idx ∈ Finset.range m, 1) = m := by simp
          conv_rhs => arg 1; rw [← hm1]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun idx hidx => ?_
          have hidx' : idx < m := Finset.mem_range.mp hidx
          have he : E.getD idx (0, 0) ∈ E := by
            rw [list_getD_eq_getElem _ _ _ hidx']; exact List.getElem_mem hidx'
          have hord := mem_canonicalEdges_iff.mp he
          have h1 : (E.getD idx (0, 0)).1 < n := hord.1.trans hord.2.1
          have h2 : (E.getD idx (0, 0)).2 < n := hord.2.1
          have hf1 : f (E.getD idx (0, 0)).1 = c (G.vertexEquiv ⟨(E.getD idx (0, 0)).1, h1⟩) := by
            simp only [f, h1, ↓reduceDIte]
          have hf2 : f (E.getD idx (0, 0)).2 = c (G.vertexEquiv ⟨(E.getD idx (0, 0)).2, h2⟩) := by
            simp only [f, h2, ↓reduceDIte]
          have hfn : f (n + idx) = c (G.vertexEquiv ⟨(E.getD idx (0, 0)).1, h1⟩) := by
            have hnlt : ¬ n + idx < n := by omega
            simp only [f, hnlt, ↓reduceDIte, Nat.add_sub_cancel_left, hidx']
          simp only [List.countP_cons, List.countP_nil, hf1, hf2, hfn, h1, h2, ↓reduceDIte,
            decide_true, decide_eq_true_eq]
          by_cases hc12 : c (G.vertexEquiv ⟨(E.getD idx (0, 0)).1, h1⟩) =
              c (G.vertexEquiv ⟨(E.getD idx (0, 0)).2, h2⟩)
          · simp only [hc12, ↓reduceIte]
          · have hc21 : c (G.vertexEquiv ⟨(E.getD idx (0, 0)).2, h2⟩) ≠
                c (G.vertexEquiv ⟨(E.getD idx (0, 0)).1, h1⟩) := Ne.symm hc12
            simp only [hc12, hc21, ↓reduceIte]
        rw [heq]
        exact Nat.add_le_add_left hcnt m
    · have h0 : x.numColors = 0 := Nat.eq_zero_of_not_pos hpos
      have hn0 : n = 0 := by
        by_contra hne
        have h0lt : 0 < n := Nat.pos_of_ne_zero hne
        exact Fin.elim0 (h0 ▸ c (G.vertexEquiv ⟨0, h0lt⟩))
      have hm0 : m = 0 := by
        cases hEc : E with
        | nil => simp [m, hEc]
        | cons p _ =>
          have hp : p ∈ E := hEc ▸ List.mem_cons_self
          have hord := mem_canonicalEdges_iff.mp hp
          have hlt : p.2 < n := hord.2.1
          omega
      have hc0 : happyEdgeCount G.induced c = 0 := by
        rw [← card_happyEdges]
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun s hs => ?_)
        induction s using Sym2.ind with
        | _ u v => exact Fin.elim0 (h0 ▸ c u)
      rw [hc0] at hcnt
      have ht0 : x.target = 0 := Nat.eq_zero_of_le_zero hcnt
      let cY : {v // v ∈ y.graph.vertices} → Fin y.numColors := fun v =>
        absurd (List.mem_range.mp v.2) (by dsimp only [n, m, E, V, G] at hn0 hm0; omega)
      refine ⟨cY, fun v =>
        absurd (List.mem_range.mp v.2) (by dsimp only [n, m, E, V, G] at hn0 hm0; omega), ?_⟩
      change m + x.target ≤ _
      omega

private theorem computableInPolyTime_mheToBipartite :
    ComputableInPolyTime mheToBipartite encHappyColoringInstance encHappyColoringInstance := by
  unfold mheToBipartite
  let encH := encHappyColoringInstance
  have hG := computableInPolyTime_graph
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hnU := (ComputableInPolyTime.length_list encNat).comp hV
  have hnB := ComputableInPolyTime.unary_to_binary.comp hnU
  have hE := computableInPolyTime_canonicalEdges.comp hG
  have hmU := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hE
  have hmB := ComputableInPolyTime.unary_to_binary.comp hmU
  have hverts : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        List.range (x.graph.distinctVertices.length + (canonicalEdges x.graph).length))
      encH (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hnU hmU))).of_enc_eq
      fun _ => by simp
  have hrngM : ComputableInPolyTime
      (fun x : HappyColoringInstance => List.range (canonicalEdges x.graph).length)
      encH (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hmU)).of_enc_eq fun _ => by simp
  have hedges : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        (List.range (canonicalEdges x.graph).length).flatMap fun idx =>
          let e := (canonicalEdges x.graph).getD idx (0, 0)
          [(e.1, x.graph.distinctVertices.length + idx),
           (e.2, x.graph.distinctVertices.length + idx)])
      encH (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrngM ?_
    let encP := encPair encH encNat
    have he := ComputableInPolyTime.listGetD_binary (encA := encPair encNat encNat) (0, 0)
      (hE.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
    have hni := ComputableInPolyTime.binary_add'
      (hnB.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.cons' (((ComputableInPolyTime.fst _ _).comp he).prod hni)
      (ComputableInPolyTime.cons' (((ComputableInPolyTime.snd _ _).comp he).prod hni)
        (ComputableInPolyTime.const []))
  have hgraph := computableInPolyTime_mkGraph hverts hedges
  have hpre1 : ComputableInPolyTime
      (fun x : HappyColoringInstance => x.graph.distinctVertices.map x.precolorAt)
      encH (encList (encOption encNat)) :=
    ComputableInPolyTime.mapWithInput hV computableInPolyTime_precolorAt
  have hpre2 : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        List.replicate (canonicalEdges x.graph).length (none : Option ℕ))
      encH (encList (encOption encNat)) :=
    ComputableInPolyTime.replicate hmU (ComputableInPolyTime.const none)
  have htgt := ComputableInPolyTime.binary_add' hmB computableInPolyTime_target
  exact computableInPolyTime_mkHappy hgraph computableInPolyTime_numColors
    (ComputableInPolyTime.listAppend' hpre1 hpre2) htgt

/-- **Theorem 4 (`MHE` on bipartite graphs, Misra–Reddy `arXiv:1708.03853`)**:
`MaxHappyEdgesBipartite` is `NP`-complete. -/
theorem maxHappyEdgesBipartite_npComplete :
    NPComplete encHappyColoringInstance MaxHappyEdgesBipartite := by
  refine ⟨maxHappyEdgesBipartite_mem_NP, maxHappyEdges_npComplete.2.trans ?_⟩
  refine ⟨mheToBipartite, computableInPolyTime_mheToBipartite, fun x => ?_⟩
  simp only [mem_maxHappyEdgesBipartite_iff, mheToBipartite_isBipartite, true_and]
  exact (mheToBipartite_mem_iff x).symm

/-- Polynomial-time reduction from general `MHE` to `MHE` on split graphs (`main.tex:610-621`),
using `T = m² + 1` copies of the vertex side `A` and turning the edge-vertex side `B` into a
clique. -/
def mheToSplit (x : HappyColoringInstance) : HappyColoringInstance :=
  let G := x.graph
  let V := G.distinctVertices
  let n := V.length
  let E := canonicalEdges G
  let m := E.length
  let T := m * m + 1
  let edgesAB : List (ℕ × ℕ) :=
    (List.range T).flatMap fun t =>
      (List.range m).flatMap fun idx =>
        let e := E.getD idx (0, 0)
        [(t * n + e.1, T * n + idx), (t * n + e.2, T * n + idx)]
  let edgesBB : List (ℕ × ℕ) :=
    (List.range m).flatMap fun i =>
      ((List.range m).filter fun j => decide (i < j)).map fun j => (T * n + i, T * n + j)
  let precolor : List (Option ℕ) :=
    ((List.range T).flatMap fun _ => V.map x.precolorAt) ++ List.replicate m none
  ⟨⟨List.range (T * n + m), edgesAB ++ edgesBB⟩, x.numColors, precolor, T * (m + x.target)⟩

private theorem mheToSplit_isSplit (x : HappyColoringInstance) :
    (mheToSplit x).graph.induced.IsSplit := by
  let n := x.graph.distinctVertices.length
  let E := canonicalEdges x.graph
  let m := E.length
  let T := m * m + 1
  rw [SimpleGraph.isSplit_iff_exists_union_eq_univ]
  refine ⟨{v | T * n ≤ v.1}, {v | v.1 < T * n}, ?_, ?_, ?_⟩
  · ext v; simp [le_or_gt]
  · intro u hu v hv hne
    have hu' : u.1 < T * n + m := List.mem_range.mp u.2
    have hv' : v.1 < T * n + m := List.mem_range.mp v.2
    have hne' : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
    simp only [Set.mem_ofPred_eq] at hu hv
    refine Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr ⟨hne', ?_⟩)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · left
      simp only [mheToSplit, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      right
      refine ⟨u.1 - T * n, ?_, v.1 - T * n, ⟨?_, ?_⟩, ?_⟩
      · change u.1 - T * n < m; omega
      · change v.1 - T * n < m; omega
      · omega
      · change (T * n + (u.1 - T * n), T * n + (v.1 - T * n)) = (u.1, v.1)
        ext <;> dsimp only <;> omega
    · right
      simp only [mheToSplit, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      right
      refine ⟨v.1 - T * n, ?_, u.1 - T * n, ⟨?_, ?_⟩, ?_⟩
      · change v.1 - T * n < m; omega
      · change u.1 - T * n < m; omega
      · omega
      · change (T * n + (v.1 - T * n), T * n + (u.1 - T * n)) = (v.1, u.1)
        ext <;> dsimp only <;> omega
  · intro u hu v hv _ hadj
    simp only [Set.mem_ofPred_eq] at hu hv
    have hmem := (Graph.toSimpleGraph_adj.mp (Graph.induced_adj.mp hadj)).2
    have hedge : ∀ p ∈ (mheToSplit x).graph.edges, T * n ≤ p.2 := by
      intro p hp
      simp only [mheToSplit, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_filter] at hp
      rcases hp with ⟨_, _, idx, _, rfl | rfl⟩ | ⟨_, _, j, _, rfl⟩
      · exact Nat.le_add_right _ idx
      · exact Nat.le_add_right _ idx
      · exact Nat.le_add_right _ j
    rcases hmem with h1 | h2
    · exact not_lt_of_ge (hedge (u.1, v.1) h1) hv
    · exact not_lt_of_ge (hedge (v.1, u.1) h2) hu

private theorem mheToSplit_edges_ordered (x : HappyColoringInstance) :
    let n := x.graph.distinctVertices.length
    let m := (canonicalEdges x.graph).length
    let T := m * m + 1
    ∀ e ∈ (mheToSplit x).graph.edges, e.1 < e.2 ∧ e.2 < T * n + m := by
  intro n m T e he
  simp only [mheToSplit, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
  rcases he with ⟨t, ht, idx, hidx, he'⟩ | ⟨i, _, j, ⟨hj, hij⟩, rfl⟩
  · have hmem : (canonicalEdges x.graph).getD idx (0, 0) ∈ canonicalEdges x.graph := by
      rw [list_getD_eq_getElem _ _ _ hidx]; exact List.getElem_mem hidx
    have hord := mem_canonicalEdges_iff.mp hmem
    have hmul : (t + 1) * n ≤ T * n := Nat.mul_le_mul_right _ ht
    rw [Nat.succ_mul] at hmul
    rcases he' with rfl | rfl
    · have h1 : ((canonicalEdges x.graph).getD idx (0, 0)).1 < n := hord.1.trans hord.2.1
      have hidx' : idx < m := hidx
      change t * n + ((canonicalEdges x.graph).getD idx (0, 0)).1 < T * n + idx ∧
        T * n + idx < T * n + m
      omega
    · have h2 : ((canonicalEdges x.graph).getD idx (0, 0)).2 < n := hord.2.1
      have hidx' : idx < m := hidx
      change t * n + ((canonicalEdges x.graph).getD idx (0, 0)).2 < T * n + idx ∧
        T * n + idx < T * n + m
      omega
  · have hj' : j < m := hj
    change T * n + i < T * n + j ∧ T * n + j < T * n + m
    omega

private theorem mheToSplit_edges_nodup (x : HappyColoringInstance) :
    (mheToSplit x).graph.edges.Nodup := by
  let n := x.graph.distinctVertices.length
  let E := canonicalEdges x.graph
  let m := E.length
  let T := m * m + 1
  unfold mheToSplit
  dsimp only
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun t _ => ?_, ?_⟩
    · refine List.nodup_flatMap.mpr ⟨fun idx hidx => ?_, ?_⟩
      · have hidx' : idx < m := List.mem_range.mp hidx
        have he : E.getD idx (0, 0) ∈ E := by
          rw [list_getD_eq_getElem _ _ _ hidx']; exact List.getElem_mem hidx'
        have hord := mem_canonicalEdges_iff.mp he
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          List.nodup_nil, and_true]
        exact ⟨by intro h; dsimp only [E] at hord; omega, id⟩
      · refine List.nodup_range.imp_of_mem fun {idx₁ idx₂} _ _ hne => ?_
        change List.Disjoint _ _
        rw [List.disjoint_left]
        intro p hp1 hp2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
        rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;>
          have := (Prod.mk.inj h).2 <;> omega
    · refine List.nodup_range.imp_of_mem fun {t₁ t₂} _ _ hne => ?_
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro p hp1 hp2
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hp1 hp2
      obtain ⟨idx₁, hidx₁, hp1'⟩ := hp1
      obtain ⟨idx₂, hidx₂, hp2'⟩ := hp2
      have he₁ : E.getD idx₁ (0, 0) ∈ E := by
        rw [list_getD_eq_getElem _ _ _ hidx₁]; exact List.getElem_mem hidx₁
      have he₂ : E.getD idx₂ (0, 0) ∈ E := by
        rw [list_getD_eq_getElem _ _ _ hidx₂]; exact List.getElem_mem hidx₂
      have hord₁ := mem_canonicalEdges_iff.mp he₁
      have hord₂ := mem_canonicalEdges_iff.mp he₂
      have hfst : ∀ a₁ a₂, a₁ < n → a₂ < n → t₁ * n + a₁ = t₂ * n + a₂ → t₁ = t₂ := by
        intro a₁ a₂ ha₁ ha₂ heq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h := Nat.mul_le_mul_right n hlt; rw [Nat.succ_mul] at h; omega
        · have h := Nat.mul_le_mul_right n hgt; rw [Nat.succ_mul] at h; omega
      rcases hp1' with rfl | rfl <;> rcases hp2' with h | h
      · exact hne (hfst _ _ (hord₁.1.trans hord₁.2.1) (hord₂.1.trans hord₂.2.1)
          (Prod.mk.inj h).1)
      · exact hne (hfst _ _ (hord₁.1.trans hord₁.2.1) hord₂.2.1 (Prod.mk.inj h).1)
      · exact hne (hfst _ _ hord₁.2.1 (hord₂.1.trans hord₂.2.1) (Prod.mk.inj h).1)
      · exact hne (hfst _ _ hord₁.2.1 hord₂.2.1 (Prod.mk.inj h).1)
  · refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
    · exact (List.nodup_range.filter _).map fun j₁ j₂ h => by
        have := (Prod.mk.inj h).2; omega
    · refine List.nodup_range.imp_of_mem fun {i₁ i₂} _ _ hne => ?_
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro p hp1 hp2
      simp only [List.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h⟩ := hp2
      have := (Prod.mk.inj h).1; omega
  · intro p hp1 q hq2 heq
    subst heq
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_filter] at hp1 hq2
    obtain ⟨t, ht, idx, hidx, hp1'⟩ := hp1
    obtain ⟨i, _, j, _, hq2'⟩ := hq2
    have he : E.getD idx (0, 0) ∈ E := by
      rw [list_getD_eq_getElem _ _ _ hidx]; exact List.getElem_mem hidx
    have hord := mem_canonicalEdges_iff.mp he
    have hmul : (t + 1) * n ≤ T * n := Nat.mul_le_mul_right _ ht
    rw [Nat.succ_mul] at hmul
    rcases hp1' with rfl | rfl
    · have h1 : T * n + i = t * n + (E.getD idx (0, 0)).1 := (Prod.mk.inj hq2').1
      have hlt : (E.getD idx (0, 0)).1 < n := hord.1.trans hord.2.1
      omega
    · have h1 : T * n + i = t * n + (E.getD idx (0, 0)).2 := (Prod.mk.inj hq2').1
      have hlt : (E.getD idx (0, 0)).2 < n := hord.2.1
      omega

private theorem mheToSplit_mem_iff (x : HappyColoringInstance) :
    mheToSplit x ∈ MaxHappyEdges ↔ x ∈ MaxHappyEdges := by
  classical
  let G := x.graph
  let V := G.distinctVertices
  let n := V.length
  let E := canonicalEdges G
  let m := E.length
  let T := m * m + 1
  let y := mheToSplit x
  have hpreA : ∀ t (ht : t < T) i (hi : i < n),
      y.precolorAt (t * n + i) = x.precolorAt (V.getD i 0) := by
    intro t ht i hi
    have hmul : (t + 1) * n ≤ T * n := Nat.mul_le_mul_right _ ht
    rw [Nat.succ_mul] at hmul
    rw [precolorAt_range (N := T * n + m) rfl (by omega)]
    simp only [y, mheToSplit, List.getD_eq_getElem?_getD]
    let L := V.map x.precolorAt
    have hLlen : L.length = n := by simp [L, n]
    have hlen1 : ((List.range T).flatMap fun _ => L).length = T * n := by
      simp [List.length_flatMap, hLlen]
    rw [List.getElem?_append_left (by
      change t * n + i < ((List.range T).flatMap fun _ => L).length
      rw [hlen1]; omega)]
    have heq : t * n + i = t * L.length + i := by rw [hLlen]
    rw [heq, getElem?_flatMap_const L T t i ht (hLlen ▸ hi)]
    simp [L, List.getElem?_eq_getElem hi]
  have hpreB : ∀ idx (hidx : idx < m), y.precolorAt (T * n + idx) = none := by
    intro idx hidx
    rw [precolorAt_range (N := T * n + m) rfl (by omega)]
    simp only [y, mheToSplit, List.getD_eq_getElem?_getD]
    have hlen1 : ((List.range T).flatMap fun _ => V.map x.precolorAt).length = T * n := by
      simp [List.length_flatMap, n]
    rw [List.getElem?_append_right (by rw [hlen1]; exact Nat.le_add_right _ _), hlen1,
      Nat.add_sub_cancel_left]
    change (List.replicate m (none : Option ℕ))[idx]?.getD none = none
    rw [List.getElem?_replicate]
    simp [hidx]
  constructor
  · rintro ⟨c, hext, hcnt⟩
    by_cases hpos : 0 < x.numColors
    · let f : ℕ → Fin x.numColors := fun v =>
        if hv : v < T * n + m then c ⟨v, List.mem_range.mpr hv⟩ else ⟨0, hpos⟩
      have hcount : happyEdgeCount y.graph.induced c =
          y.graph.edges.countP (fun e => decide (f e.1 = f e.2)) :=
        happyEdgeCount_eq_countP_edges (mheToSplit_edges_ordered x)
          (mheToSplit_edges_nodup x) c f (fun v hv => by
            have hv' : v < T * n + m := hv
            simp only [f, hv', ↓reduceDIte]; rfl)
      rw [hcount] at hcnt
      change T * (m + x.target) ≤
        (((List.range T).flatMap fun t =>
            (List.range m).flatMap fun idx =>
              [(t * n + (E.getD idx (0, 0)).1, T * n + idx),
               (t * n + (E.getD idx (0, 0)).2, T * n + idx)]) ++
          ((List.range m).flatMap fun i =>
            ((List.range m).filter fun j => decide (i < j)).map fun j =>
              (T * n + i, T * n + j))).countP
          (fun e => decide (f e.1 = f e.2)) at hcnt
      rw [List.countP_append, countP_flatMap_range] at hcnt
      have hBB_lt : (((List.range m).flatMap fun i =>
          ((List.range m).filter fun j => decide (i < j)).map fun j =>
            (T * n + i, T * n + j)).countP (fun e => decide (f e.1 = f e.2))) < T := by
        calc _ ≤ ((List.range m).flatMap fun i =>
              ((List.range m).filter fun j => decide (i < j)).map fun j =>
                (T * n + i, T * n + j)).length := List.countP_le_length
          _ ≤ m * m := by
            rw [List.length_flatMap]
            have hle : ∀ i ∈ List.range m,
                (((List.range m).filter fun j => decide (i < j)).map fun j =>
                  (T * n + i, T * n + j)).length ≤ m := fun i _ => by
              rw [List.length_map]
              exact (List.length_filter_le _ _).trans (by simp)
            calc _ ≤ ((List.range m).map fun _ => m).sum := List.sum_le_sum fun i hi => hle i hi
              _ = m * m := by simp
          _ < T := by omega
      have hex_t : ∃ t ∈ Finset.range T,
          m + x.target ≤
            ((List.range m).flatMap fun idx =>
              [(t * n + (E.getD idx (0, 0)).1, T * n + idx),
               (t * n + (E.getD idx (0, 0)).2, T * n + idx)]).countP
              (fun e => decide (f e.1 = f e.2)) := by
        by_contra hnot
        push Not at hnot
        have hsum_le : (∑ t ∈ Finset.range T,
            ((List.range m).flatMap fun idx =>
              [(t * n + (E.getD idx (0, 0)).1, T * n + idx),
               (t * n + (E.getD idx (0, 0)).2, T * n + idx)]).countP
              (fun e => decide (f e.1 = f e.2))) + T ≤ T * (m + x.target) := by
          have hT : (∑ _t ∈ Finset.range T, 1) = T := by simp
          have hmul : (∑ _t ∈ Finset.range T, (m + x.target)) = T * (m + x.target) := by simp
          calc (∑ t ∈ Finset.range T,
                ((List.range m).flatMap fun idx =>
                  [(t * n + (E.getD idx (0, 0)).1, T * n + idx),
                   (t * n + (E.getD idx (0, 0)).2, T * n + idx)]).countP
                  (fun e => decide (f e.1 = f e.2))) + T
              = (∑ t ∈ Finset.range T,
                  ((List.range m).flatMap fun idx =>
                    [(t * n + (E.getD idx (0, 0)).1, T * n + idx),
                     (t * n + (E.getD idx (0, 0)).2, T * n + idx)]).countP
                    (fun e => decide (f e.1 = f e.2))) + ∑ _t ∈ Finset.range T, 1 := by
                rw [hT]
            _ = ∑ t ∈ Finset.range T,
                  (((List.range m).flatMap fun idx =>
                    [(t * n + (E.getD idx (0, 0)).1, T * n + idx),
                     (t * n + (E.getD idx (0, 0)).2, T * n + idx)]).countP
                    (fun e => decide (f e.1 = f e.2)) + 1) := by
                rw [← Finset.sum_add_distrib]
            _ ≤ ∑ _t ∈ Finset.range T, (m + x.target) :=
                Finset.sum_le_sum fun t ht => hnot t ht
            _ = T * (m + x.target) := hmul
        omega
      obtain ⟨t, ht_mem, ht_cnt⟩ := hex_t
      have ht : t < T := Finset.mem_range.mp ht_mem
      have hmul : (t + 1) * n ≤ T * n := Nat.mul_le_mul_right _ ht
      rw [Nat.succ_mul] at hmul
      let cG : {v // v ∈ G.vertices} → Fin x.numColors := fun v =>
        let i := G.vertexEquiv.symm v
        have hi_lt : i.1 < n := i.2
        have hlt : t * n + i.1 < T * n + m := by omega
        c ⟨t * n + i.1, List.mem_range.mpr hlt⟩
      refine ⟨cG, ?_, ?_⟩
      · intro v col hpc
        let i := G.vertexEquiv.symm v
        have hVi : V.getD i.1 0 = v.1 := by
          rw [← G.vertexEquiv_apply i, G.vertexEquiv.apply_symm_apply v]
        have hpc' : y.precolorAt (t * n + i.1) = some col := by rw [hpreA t ht i.1 i.2, hVi, hpc]
        exact hext _ col hpc'
      · rw [countP_flatMap_range] at ht_cnt
        rw [happyEdgeCount_eq_sum_canonicalEdges cG]
        have hle : (∑ idx ∈ Finset.range m,
            ([(t * n + (E.getD idx (0, 0)).1, T * n + idx),
              (t * n + (E.getD idx (0, 0)).2, T * n + idx)]).countP
              (fun e => decide (f e.1 = f e.2))) ≤
            m + ∑ idx ∈ Finset.range m,
              let e := E.getD idx (0, 0)
              if h1 : e.1 < n then
                if h2 : e.2 < n then
                  if cG (G.vertexEquiv ⟨e.1, h1⟩) = cG (G.vertexEquiv ⟨e.2, h2⟩) then 1 else 0
                else 0
              else 0 := by
          have hm1 : (∑ _idx ∈ Finset.range m, 1) = m := by simp
          conv_rhs => arg 1; rw [← hm1]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun idx hidx => ?_
          have hidx' : idx < m := Finset.mem_range.mp hidx
          have he : E.getD idx (0, 0) ∈ E := by
            rw [list_getD_eq_getElem _ _ _ hidx']; exact List.getElem_mem hidx'
          have hord := mem_canonicalEdges_iff.mp he
          have h1 : (E.getD idx (0, 0)).1 < n := hord.1.trans hord.2.1
          have h2 : (E.getD idx (0, 0)).2 < n := hord.2.1
          have hcG1 : cG (G.vertexEquiv ⟨(E.getD idx (0, 0)).1, h1⟩) =
              f (t * n + (E.getD idx (0, 0)).1) := by
            have hlt : t * n + (E.getD idx (0, 0)).1 < T * n + m := by omega
            simp only [cG, Equiv.symm_apply_apply, f, hlt, ↓reduceDIte]; rfl
          have hcG2 : cG (G.vertexEquiv ⟨(E.getD idx (0, 0)).2, h2⟩) =
              f (t * n + (E.getD idx (0, 0)).2) := by
            have hlt : t * n + (E.getD idx (0, 0)).2 < T * n + m := by omega
            simp only [cG, Equiv.symm_apply_apply, f, hlt, ↓reduceDIte]; rfl
          simp only [List.countP_cons, List.countP_nil, h1, h2, ↓reduceDIte, hcG1, hcG2,
            decide_eq_true_eq]
          by_cases heq1 : f (t * n + (E.getD idx (0, 0)).1) = f (T * n + idx) <;>
            by_cases heq2 : f (t * n + (E.getD idx (0, 0)).2) = f (T * n + idx)
          · simp only [heq1, heq2, ↓reduceIte]; omega
          · simp only [heq1, heq2, ↓reduceIte]; omega
          · simp only [heq1, heq2, ↓reduceIte]; omega
          · simp only [heq1, heq2, ↓reduceIte]; split_ifs <;> omega
        exact Nat.le_of_add_le_add_left (ht_cnt.trans hle)
    · have h0 : x.numColors = 0 := Nat.eq_zero_of_not_pos hpos
      have hn0 : n = 0 := by
        by_contra hne
        have hTpos : 0 < T := by omega
        have h0lt : 0 < T * n + m := by
          have : 1 ≤ T * n := Nat.mul_pos hTpos (Nat.pos_of_ne_zero hne)
          omega
        exact Fin.elim0 (h0 ▸ c ⟨0, List.mem_range.mpr h0lt⟩)
      have hm0 : m = 0 := by
        cases hEc : E with
        | nil => simp [m, hEc]
        | cons p _ =>
          have hp : p ∈ E := hEc ▸ List.mem_cons_self
          have hord := mem_canonicalEdges_iff.mp hp
          have hlt : p.2 < n := hord.2.1
          omega
      have hc0 : happyEdgeCount y.graph.induced c = 0 := by
        rw [← card_happyEdges]
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun s hs => ?_)
        induction s using Sym2.ind with
        | _ u v => exact Fin.elim0 (h0 ▸ c u)
      rw [hc0] at hcnt
      change T * (m + x.target) ≤ 0 at hcnt
      have hTpos : 0 < T := by omega
      have ht0 : x.target = 0 := by
        have : m + x.target = 0 := (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hcnt)).resolve_left
          (Nat.ne_of_gt hTpos)
        omega
      let cG : {v // v ∈ G.vertices} → Fin x.numColors := fun v =>
        absurd (G.vertexEquiv.symm v).2 (by change ¬ (G.vertexEquiv.symm v).1 < n; omega)
      exact ⟨cG, fun v =>
        absurd (G.vertexEquiv.symm v).2 (by change ¬ (G.vertexEquiv.symm v).1 < n; omega), by omega⟩
  · rintro ⟨c, hext, hcnt⟩
    by_cases hpos : 0 < x.numColors
    · let f : ℕ → Fin x.numColors := fun v =>
        if hv : v < T * n then
          if hn0 : 0 < n then
            c (G.vertexEquiv ⟨v % n, Nat.mod_lt v hn0⟩)
          else ⟨0, hpos⟩
        else
          let idx := v - T * n
          if hidx : idx < m then
            let e := E.getD idx (0, 0)
            have he : e ∈ E := by
              dsimp only [e]; rw [list_getD_eq_getElem _ _ _ hidx]; exact List.getElem_mem hidx
            c (G.vertexEquiv ⟨e.1, (mem_canonicalEdges_iff.mp he).1.trans
              (mem_canonicalEdges_iff.mp he).2.1⟩)
          else ⟨0, hpos⟩
      let cY : {v // v ∈ y.graph.vertices} → Fin y.numColors := fun v => f v.1
      refine ⟨cY, ?_, ?_⟩
      · intro v col hpc
        have hv : v.1 < T * n + m := List.mem_range.mp v.2
        by_cases hlt : v.1 < T * n
        · have hn0 : 0 < n := by
            by_contra h0; have : n = 0 := by omega
            rw [this, mul_zero] at hlt; omega
          set t := v.1 / n
          set i := v.1 % n
          have hi : i < n := Nat.mod_lt _ hn0
          have ht : t < T := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hveq : v.1 = t * n + i := by
            have := Nat.div_add_mod v.1 n
            rw [mul_comm] at this; exact this.symm
          rw [hveq, hpreA t ht i hi] at hpc
          simp only [cY, f, hlt, hn0, ↓reduceDIte]
          have hVi : (G.vertexEquiv ⟨i, hi⟩).1 = V.getD i 0 := G.vertexEquiv_apply _
          exact hext (G.vertexEquiv ⟨i, hi⟩) col (hVi ▸ hpc)
        · have hidx : v.1 - T * n < m := by omega
          have hveq : v.1 = T * n + (v.1 - T * n) := by omega
          rw [hveq, hpreB (v.1 - T * n) hidx] at hpc
          cases hpc
      · have hcount : happyEdgeCount y.graph.induced cY =
            y.graph.edges.countP (fun e => decide (f e.1 = f e.2)) :=
          happyEdgeCount_eq_countP_edges (mheToSplit_edges_ordered x)
            (mheToSplit_edges_nodup x) cY f (fun _ _ => rfl)
        rw [hcount]
        change T * (m + x.target) ≤
          (((List.range T).flatMap fun t =>
              (List.range m).flatMap fun idx =>
                [(t * n + (E.getD idx (0, 0)).1, T * n + idx),
                 (t * n + (E.getD idx (0, 0)).2, T * n + idx)]) ++ _).countP
            (fun e => decide (f e.1 = f e.2))
        rw [List.countP_append, countP_flatMap_range]
        rw [happyEdgeCount_eq_sum_canonicalEdges c] at hcnt
        have hAB : (∑ t ∈ Finset.range T,
            ((List.range m).flatMap fun idx =>
              [(t * n + (E.getD idx (0, 0)).1, T * n + idx),
               (t * n + (E.getD idx (0, 0)).2, T * n + idx)]).countP
              (fun e => decide (f e.1 = f e.2))) =
            T * (m + ∑ idx ∈ Finset.range m,
              let e := E.getD idx (0, 0)
              if h1 : e.1 < n then
                if h2 : e.2 < n then
                  if c (G.vertexEquiv ⟨e.1, h1⟩) = c (G.vertexEquiv ⟨e.2, h2⟩) then 1 else 0
                else 0
              else 0) := by
          have hterm : ∀ t ∈ Finset.range T,
              ((List.range m).flatMap fun idx =>
                [(t * n + (E.getD idx (0, 0)).1, T * n + idx),
                 (t * n + (E.getD idx (0, 0)).2, T * n + idx)]).countP
                (fun e => decide (f e.1 = f e.2)) =
              m + ∑ idx ∈ Finset.range m,
                let e := E.getD idx (0, 0)
                if h1 : e.1 < n then
                  if h2 : e.2 < n then
                    if c (G.vertexEquiv ⟨e.1, h1⟩) = c (G.vertexEquiv ⟨e.2, h2⟩) then 1 else 0
                  else 0
                else 0 := by
            intro t ht
            have ht' : t < T := Finset.mem_range.mp ht
            have hmul : (t + 1) * n ≤ T * n := Nat.mul_le_mul_right _ ht'
            rw [Nat.succ_mul] at hmul
            rw [countP_flatMap_range]
            have hm1 : (∑ _idx ∈ Finset.range m, 1) = m := by simp
            conv_rhs => arg 1; rw [← hm1]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun idx hidx => ?_
            have hidx' : idx < m := Finset.mem_range.mp hidx
            have he : E.getD idx (0, 0) ∈ E := by
              rw [list_getD_eq_getElem _ _ _ hidx']; exact List.getElem_mem hidx'
            have hord := mem_canonicalEdges_iff.mp he
            have h1 : (E.getD idx (0, 0)).1 < n := hord.1.trans hord.2.1
            have h2 : (E.getD idx (0, 0)).2 < n := hord.2.1
            have hn0 : 0 < n := by omega
            have hlt1 : t * n + (E.getD idx (0, 0)).1 < T * n := by omega
            have hlt2 : t * n + (E.getD idx (0, 0)).2 < T * n := by omega
            have hmod1 : (t * n + (E.getD idx (0, 0)).1) % n = (E.getD idx (0, 0)).1 := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
            have hmod2 : (t * n + (E.getD idx (0, 0)).2) % n = (E.getD idx (0, 0)).2 := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
            have hf1 : f (t * n + (E.getD idx (0, 0)).1) =
                c (G.vertexEquiv ⟨(E.getD idx (0, 0)).1, h1⟩) := by
              simp only [f, hlt1, hn0, ↓reduceDIte]
              exact congrArg (fun a => c (G.vertexEquiv a)) (Fin.ext hmod1)
            have hf2 : f (t * n + (E.getD idx (0, 0)).2) =
                c (G.vertexEquiv ⟨(E.getD idx (0, 0)).2, h2⟩) := by
              simp only [f, hlt2, hn0, ↓reduceDIte]
              exact congrArg (fun a => c (G.vertexEquiv a)) (Fin.ext hmod2)
            have hfn : f (T * n + idx) = c (G.vertexEquiv ⟨(E.getD idx (0, 0)).1, h1⟩) := by
              have hnlt : ¬ T * n + idx < T * n := by omega
              simp only [f, hnlt, ↓reduceDIte, Nat.add_sub_cancel_left, hidx']
            simp only [List.countP_cons, List.countP_nil, hf1, hf2, hfn, h1, h2, ↓reduceDIte,
              decide_true, decide_eq_true_eq]
            by_cases hc12 : c (G.vertexEquiv ⟨(E.getD idx (0, 0)).1, h1⟩) =
                c (G.vertexEquiv ⟨(E.getD idx (0, 0)).2, h2⟩)
            · simp only [hc12, ↓reduceIte]
            · have hc21 : c (G.vertexEquiv ⟨(E.getD idx (0, 0)).2, h2⟩) ≠
                  c (G.vertexEquiv ⟨(E.getD idx (0, 0)).1, h1⟩) := Ne.symm hc12
              simp only [hc12, hc21, ↓reduceIte]; omega
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have hle : T * (m + x.target) ≤ T * (m + ∑ idx ∈ Finset.range m,
            let e := E.getD idx (0, 0)
            if h1 : e.1 < n then
              if h2 : e.2 < n then
                if c (G.vertexEquiv ⟨e.1, h1⟩) = c (G.vertexEquiv ⟨e.2, h2⟩) then 1 else 0
              else 0
            else 0) :=
          Nat.mul_le_mul_left T (Nat.add_le_add_left hcnt m)
        omega
    · have h0 : x.numColors = 0 := Nat.eq_zero_of_not_pos hpos
      have hn0 : n = 0 := by
        by_contra hne
        have h0lt : 0 < n := Nat.pos_of_ne_zero hne
        exact Fin.elim0 (h0 ▸ c (G.vertexEquiv ⟨0, h0lt⟩))
      have hm0 : m = 0 := by
        cases hEc : E with
        | nil => simp [m, hEc]
        | cons p _ =>
          have hp : p ∈ E := hEc ▸ List.mem_cons_self
          have hord := mem_canonicalEdges_iff.mp hp
          have hlt : p.2 < n := hord.2.1
          omega
      have hc0 : happyEdgeCount G.induced c = 0 := by
        rw [← card_happyEdges]
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun s hs => ?_)
        induction s using Sym2.ind with
        | _ u v => exact Fin.elim0 (h0 ▸ c u)
      rw [hc0] at hcnt
      have ht0 : x.target = 0 := Nat.eq_zero_of_le_zero hcnt
      let cY : {v // v ∈ y.graph.vertices} → Fin y.numColors := fun v =>
        absurd (List.mem_range.mp v.2) (by
          change ¬ v.1 < T * n + m; rw [hn0, hm0]; simp)
      refine ⟨cY, fun v => absurd (List.mem_range.mp v.2) (by
        change ¬ v.1 < T * n + m; rw [hn0, hm0]; simp), ?_⟩
      change T * (m + x.target) ≤ _
      rw [hm0, ht0]; simp

private theorem computableInPolyTime_mheToSplit :
    ComputableInPolyTime mheToSplit encHappyColoringInstance encHappyColoringInstance := by
  unfold mheToSplit
  let encH := encHappyColoringInstance
  have hG := computableInPolyTime_graph
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hnU := (ComputableInPolyTime.length_list encNat).comp hV
  have hnB := ComputableInPolyTime.unary_to_binary.comp hnU
  have hE := computableInPolyTime_canonicalEdges.comp hG
  have hmU := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hE
  have hmB := ComputableInPolyTime.unary_to_binary.comp hmU
  have hTU : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        (canonicalEdges x.graph).length * (canonicalEdges x.graph).length + 1) encH encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hmU hmU)
      (ComputableInPolyTime.const 1)
  have hTB : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        (canonicalEdges x.graph).length * (canonicalEdges x.graph).length + 1) encH encNat :=
    ComputableInPolyTime.unary_to_binary.comp hTU
  have hTnU : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        ((canonicalEdges x.graph).length * (canonicalEdges x.graph).length + 1) *
          x.graph.distinctVertices.length) encH encUnary :=
    ComputableInPolyTime.unary_mul' hTU hnU
  have hTnB : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        ((canonicalEdges x.graph).length * (canonicalEdges x.graph).length + 1) *
          x.graph.distinctVertices.length) encH encNat :=
    ComputableInPolyTime.unary_to_binary.comp hTnU
  have hverts : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        List.range (((canonicalEdges x.graph).length * (canonicalEdges x.graph).length + 1) *
          x.graph.distinctVertices.length + (canonicalEdges x.graph).length))
      encH (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hTnU hmU))).of_enc_eq
      fun _ => by simp
  have hrngT : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        List.range ((canonicalEdges x.graph).length * (canonicalEdges x.graph).length + 1))
      encH (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hTU)).of_enc_eq fun _ => by simp
  have hrngM : ComputableInPolyTime
      (fun x : HappyColoringInstance => List.range (canonicalEdges x.graph).length)
      encH (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hmU)).of_enc_eq fun _ => by simp
  have hedgesAB : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        (List.range ((canonicalEdges x.graph).length * (canonicalEdges x.graph).length + 1)).flatMap
          fun t =>
            (List.range (canonicalEdges x.graph).length).flatMap fun idx =>
              let e := (canonicalEdges x.graph).getD idx (0, 0)
              [(t * x.graph.distinctVertices.length + e.1,
                ((canonicalEdges x.graph).length * (canonicalEdges x.graph).length + 1) *
                  x.graph.distinctVertices.length + idx),
               (t * x.graph.distinctVertices.length + e.2,
                ((canonicalEdges x.graph).length * (canonicalEdges x.graph).length + 1) *
                  x.graph.distinctVertices.length + idx)])
      encH (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrngT ?_
    refine ComputableInPolyTime.flatMapWithInput (hrngM.comp (ComputableInPolyTime.fst _ _)) ?_
    let encQ := encPair (encPair encH encNat) encNat
    have hx' : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × ℕ => q.1.1) encQ encH :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have ht' : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × ℕ => q.1.2) encQ encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hidx' : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × ℕ => q.2) encQ encNat :=
      ComputableInPolyTime.snd _ _
    have he := ComputableInPolyTime.listGetD_binary (encA := encPair encNat encNat) (0, 0)
      (hE.comp hx') hidx'
    have htn := ComputableInPolyTime.binary_mul.comp (ht'.prod (hnB.comp hx'))
    have hTni := ComputableInPolyTime.binary_add' (hTnB.comp hx') hidx'
    have hp1 := (ComputableInPolyTime.binary_add' htn ((ComputableInPolyTime.fst _ _).comp he)).prod
      hTni
    have hp2 := (ComputableInPolyTime.binary_add' htn ((ComputableInPolyTime.snd _ _).comp he)).prod
      hTni
    exact ComputableInPolyTime.cons' hp1
      (ComputableInPolyTime.cons' hp2 (ComputableInPolyTime.const []))
  have hedgesBB : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        (List.range (canonicalEdges x.graph).length).flatMap fun i =>
          ((List.range (canonicalEdges x.graph).length).filter fun j =>
            decide (i < j)).map fun j =>
              (((canonicalEdges x.graph).length * (canonicalEdges x.graph).length + 1) *
                x.graph.distinctVertices.length + i,
               ((canonicalEdges x.graph).length * (canonicalEdges x.graph).length + 1) *
                x.graph.distinctVertices.length + j))
      encH (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrngM ?_
    have hfilt : ComputableInPolyTime
        (fun p : HappyColoringInstance × ℕ =>
          (List.range (canonicalEdges p.1.graph).length).filter fun j => decide (p.2 < j))
        (encPair encH encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (hrngM.comp (ComputableInPolyTime.fst _ _)) ?_
      exact ComputableInPolyTime.binary_lt.comp
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    let encQ := encPair (encPair encH encNat) encNat
    have hTn' : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × ℕ =>
          ((canonicalEdges q.1.1.graph).length * (canonicalEdges q.1.1.graph).length + 1) *
            q.1.1.graph.distinctVertices.length) encQ encNat :=
      hTnB.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hi' : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × ℕ => q.1.2) encQ encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hj' : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × ℕ => q.2) encQ encNat :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.binary_add' hTn' hi').prod
      (ComputableInPolyTime.binary_add' hTn' hj')
  have hgraph := computableInPolyTime_mkGraph hverts
    (ComputableInPolyTime.listAppend' hedgesAB hedgesBB)
  have hpreRow : ComputableInPolyTime
      (fun x : HappyColoringInstance => x.graph.distinctVertices.map x.precolorAt)
      encH (encList (encOption encNat)) :=
    ComputableInPolyTime.mapWithInput hV computableInPolyTime_precolorAt
  have hpre1 : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        (List.range ((canonicalEdges x.graph).length * (canonicalEdges x.graph).length + 1)).flatMap
          fun _ => x.graph.distinctVertices.map x.precolorAt)
      encH (encList (encOption encNat)) :=
    ComputableInPolyTime.flatMapWithInput hrngT (hpreRow.comp (ComputableInPolyTime.fst _ _))
  have hpre2 : ComputableInPolyTime
      (fun x : HappyColoringInstance =>
        List.replicate (canonicalEdges x.graph).length (none : Option ℕ))
      encH (encList (encOption encNat)) :=
    ComputableInPolyTime.replicate hmU (ComputableInPolyTime.const none)
  have htgt := ComputableInPolyTime.binary_mul.comp
    (hTB.prod (ComputableInPolyTime.binary_add' hmB computableInPolyTime_target))
  exact computableInPolyTime_mkHappy hgraph computableInPolyTime_numColors
    (ComputableInPolyTime.listAppend' hpre1 hpre2) htgt

/-- **Theorem 4 (`MHE` on split graphs, Misra–Reddy `arXiv:1708.03853`)**:
`MaxHappyEdgesSplit` is `NP`-complete. -/
theorem maxHappyEdgesSplit_npComplete :
    NPComplete encHappyColoringInstance MaxHappyEdgesSplit := by
  refine ⟨maxHappyEdgesSplit_mem_NP, maxHappyEdges_npComplete.2.trans ?_⟩
  refine ⟨mheToSplit, computableInPolyTime_mheToSplit, fun x => ?_⟩
  simp only [mem_maxHappyEdgesSplit_iff, mheToSplit_isSplit, true_and]
  exact (mheToSplit_mem_iff x).symm

end BipartiteSplitMHE

end

end Papers.arxiv_1708_03853
