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

import CslibFrontier.Computability.Complexity.Problems.IndependentSet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# NP-Completeness of `MHE` on General Graphs

This module proves that `MaxHappyEdges` is `NP`-complete (even with `ℓ = 3` colors) by direct
polynomial-time reduction from `IndependentSet` via a 22-vertex unweighted NAND edge gadget,
providing the general-graph hardness base for the `MHE` half of Theorem 4 of Misra–Reddy
(`arXiv:1708.03853`) in `NPCompletenessMHEBipSplit.lean`.

## Main results

* `Papers.arxiv_1708_03853.maxHappyEdges_npComplete`: `MHE` is `NP`-complete.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### List indexing and `countP` helpers -/

theorem getElem?_flatMap_const {α : Type*} (L : List α) :
    ∀ k q r : ℕ, q < k → r < L.length →
      ((List.range k).flatMap fun _ => L)[q * L.length + r]? = L[r]? := by
  intro k
  induction k with
  | zero => intro q _ hq; omega
  | succ k ih =>
    intro q r hq hr
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hlen : ((List.range k).flatMap fun _ => L).length = k * L.length := by
      simp [List.length_flatMap]
    by_cases hqk : q < k
    · have hlt : q * L.length + r < ((List.range k).flatMap fun _ => L).length := by
        rw [hlen]
        have hmul : (q + 1) * L.length ≤ k * L.length := Nat.mul_le_mul_right _ hqk
        rw [Nat.succ_mul] at hmul
        omega
      rw [List.getElem?_append_left hlt]
      exact ih q r hqk hr
    · have hqeq : q = k := by omega
      subst hqeq
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

theorem countP_flatMap_range {α : Type*} (n : ℕ) (f : ℕ → List α) (p : α → Bool) :
    ((List.range n).flatMap f).countP p = ∑ i ∈ Finset.range n, (f i).countP p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.countP_append, ih, Finset.sum_range_succ]

theorem countP_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (p : α → Bool) :
    ((List.range n).map f).countP p = ∑ i ∈ Finset.range n, if p (f i) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.countP_append, ih,
      Finset.sum_range_succ, List.countP_cons, List.countP_nil]
    cases p (f n) <;> simp

/-! ### Part 1: NP-completeness of `3-MHE` from `IndependentSet` -/

section GeneralMHEHardness

private def halfCount (cu cv ca cb : Fin 3) : ℕ :=
  (if ca = cv then 1 else 0) + (if cb = cu then 1 else 0) + (if ca = cb then 1 else 0) +
  (if ca = 1 then 2 else 0) + (if ca = 2 then 2 else 0) +
  (if cb = 0 then 2 else 0) + (if cb = 2 then 2 else 0)

private def halfMax (cu cv : Fin 3) : ℕ :=
  if cu = 2 ∧ cv = 2 then 7
  else if cu = 2 ∨ cv = 2 ∨ (cu = 0 ∧ cv = 1) then 6
  else 5

private def halfOptA (cu cv : Fin 3) : Fin 3 :=
  match cu.1, cv.1 with
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 2
  | 1, 1 => 1
  | 0, 2 => 2
  | 1, 2 => 2
  | 2, 0 => 2
  | 2, 1 => 1
  | _, _ => 2

private def halfOptB (cu cv : Fin 3) : Fin 3 :=
  match cu.1, cv.1 with
  | 0, 0 => 0
  | 0, 1 => 0
  | 1, 0 => 2
  | 1, 1 => 0
  | 0, 2 => 0
  | 1, 2 => 2
  | 2, 0 => 2
  | 2, 1 => 2
  | _, _ => 2

private theorem halfCount_le_halfMax :
    ∀ cu cv ca cb : Fin 3, halfCount cu cv ca cb ≤ halfMax cu cv := by
  decide

private theorem halfCount_opt :
    ∀ cu cv : Fin 3, halfCount cu cv (halfOptA cu cv) (halfOptB cu cv) = halfMax cu cv := by
  decide

private def nandMax (ci cj : Fin 3) : ℕ :=
  halfMax ci cj + halfMax cj ci + (if ci = 0 then 1 else 0) + (if cj = 0 then 1 else 0)

private theorem nandMax_upper :
    ∀ ci cj : Fin 3,
      nandMax ci cj + 2 * (if ci = 1 ∧ cj = 1 then 1 else 0) ≤
        12 + (if ci = 2 then 1 else 0) + (if cj = 2 then 1 else 0) := by
  decide

private theorem nandMax_indep :
    ∀ ci cj : Fin 3, ci ≠ 2 → cj ≠ 2 → ¬(ci = 1 ∧ cj = 1) → nandMax ci cj = 12 := by
  decide

private def gadgetPrecolors : List (Option ℕ) :=
  [none, none, some 1, some 1, some 2, some 2, some 0, some 0, some 2, some 2,
   none, none, some 1, some 1, some 2, some 2, some 0, some 0, some 2, some 2,
   some 0, some 0]

private def gadgetEdgeList (i j B : ℕ) : List (ℕ × ℕ) :=
  [(j, B), (i, B + 1), (B, B + 1),
   (B, B + 2), (B, B + 3), (B, B + 4), (B, B + 5),
   (B + 1, B + 6), (B + 1, B + 7), (B + 1, B + 8), (B + 1, B + 9),
   (i, B + 10), (j, B + 11), (B + 10, B + 11),
   (B + 10, B + 12), (B + 10, B + 13), (B + 10, B + 14), (B + 10, B + 15),
   (B + 11, B + 16), (B + 11, B + 17), (B + 11, B + 18), (B + 11, B + 19),
   (i, B + 20), (j, B + 21)]

/-- Polynomial-time reduction from `IndependentSet` to `3-MHE` on general graphs. -/
def indepToMHE (inst : IndependentSetInstance) : HappyColoringInstance :=
  let G := inst.graph
  let n := G.distinctVertices.length
  let E := canonicalEdges G
  let m := E.length
  let M := 2 * m + 2
  let blockV := 2 * M + 1
  let offE := n + n * blockV
  let N := offE + 22 * m
  let biasEdges : List (ℕ × ℕ) :=
    (List.range n).flatMap fun i =>
      (List.range blockV).map fun r => (i, n + i * blockV + r)
  let gadgetEdges : List (ℕ × ℕ) :=
    (List.range m).flatMap fun idx =>
      let e := E.getD idx (0, 0)
      gadgetEdgeList e.1 e.2 (offE + 22 * idx)
  let precolor : List (Option ℕ) :=
    List.replicate n none ++
    ((List.range n).flatMap fun _ =>
      List.replicate M (some 0) ++ List.replicate (M + 1) (some 1)) ++
    ((List.range m).flatMap fun _ => gadgetPrecolors)
  ⟨⟨List.range N, biasEdges ++ gadgetEdges⟩, 3, precolor, n * M + 12 * m + inst.m⟩

private theorem indepToMHE_edges_ordered (inst : IndependentSetInstance) :
    let G := inst.graph
    let n := G.distinctVertices.length
    let m := (canonicalEdges G).length
    let M := 2 * m + 2
    let N := n + n * (2 * M + 1) + 22 * m
    ∀ e ∈ (indepToMHE inst).graph.edges, e.1 < e.2 ∧ e.2 < N := by
  intro G n m M N e he
  dsimp only [G, n, m, M, N] at *
  simp only [indepToMHE, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at he
  rcases he with ⟨i, hi, r, hr, rfl⟩ | ⟨idx, hidx, hmem⟩
  · have hmul : (i + 1) * (2 * (2 * (canonicalEdges inst.graph).length + 2) + 1) ≤
        inst.graph.distinctVertices.length *
          (2 * (2 * (canonicalEdges inst.graph).length + 2) + 1) :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at hmul
    exact ⟨by omega, by omega⟩
  · have he' : (canonicalEdges inst.graph).getD idx (0, 0) ∈ canonicalEdges inst.graph := by
      rw [list_getD_eq_getElem _ _ _ hidx]; exact List.getElem_mem hidx
    have hord := mem_canonicalEdges_iff.mp he'
    have hi : ((canonicalEdges inst.graph).getD idx (0, 0)).1 <
        inst.graph.distinctVertices.length := hord.1.trans hord.2.1
    have hj : ((canonicalEdges inst.graph).getD idx (0, 0)).2 <
        inst.graph.distinctVertices.length := hord.2.1
    have h22 : 22 * idx + 22 ≤ 22 * (canonicalEdges inst.graph).length := by omega
    unfold gadgetEdgeList at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by omega, by omega⟩

private theorem nodup_gadgetEdgeList {i j B : ℕ} (hi : i < B) (hj : j < B) :
    (gadgetEdgeList i j B).Nodup := by
  unfold gadgetEdgeList
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    List.nodup_nil, and_true, not_or, not_and]
  repeat' constructor
  all_goals intro; omega

private theorem gadgetEdgeList_snd_bounds {i j B : ℕ} {p : ℕ × ℕ} (hp : p ∈ gadgetEdgeList i j B) :
    B ≤ p.2 ∧ p.2 < B + 22 := by
  unfold gadgetEdgeList at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem indepToMHE_edges_nodup (inst : IndependentSetInstance) :
    (indepToMHE inst).graph.edges.Nodup := by
  set G := inst.graph
  set n := G.distinctVertices.length
  set E := canonicalEdges G
  set m := E.length
  set M := 2 * m + 2
  set blockV := 2 * M + 1
  set offE := n + n * blockV
  unfold indepToMHE
  dsimp only
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
    · exact List.nodup_range.map fun r₁ r₂ h => by
        have := (Prod.mk.inj h).2; omega
    · refine List.nodup_range.imp_of_mem fun {i₁ i₂} _ _ hne => ?_
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro p hp1 hp2
      simp only [List.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h⟩ := hp2
      exact hne (Prod.mk.inj h).1.symm
  · refine List.nodup_flatMap.mpr ⟨fun idx hidx => ?_, ?_⟩
    · have hidx' : idx < m := List.mem_range.mp hidx
      have he : E.getD idx (0, 0) ∈ E := by
        rw [list_getD_eq_getElem _ _ _ hidx']; exact List.getElem_mem hidx'
      have hord := mem_canonicalEdges_iff.mp he
      have h1 : (E.getD idx (0, 0)).1 < offE + 22 * idx := by
        have := hord.1.trans hord.2.1; omega
      have h2 : (E.getD idx (0, 0)).2 < offE + 22 * idx := by
        have := hord.2.1; omega
      exact nodup_gadgetEdgeList h1 h2
    · refine List.nodup_range.imp_of_mem fun {idx₁ idx₂} _ _ hne => ?_
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro p hp1 hp2
      have h1 := gadgetEdgeList_snd_bounds hp1
      have h2 := gadgetEdgeList_snd_bounds hp2
      omega
  · intro p hp1 q hq2 heq
    subst heq
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hp1 hq2
    obtain ⟨i, hi, r, hr, rfl⟩ := hp1
    obtain ⟨idx, _, hmem⟩ := hq2
    have hb := gadgetEdgeList_snd_bounds hmem
    have hmul : (i + 1) * blockV ≤ n * blockV := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at hmul
    dsimp only [blockV, M, m, n, E, G] at hb hmul hi hr
    omega

private theorem indepToMHE_precolor_main {inst : IndependentSetInstance} {i : ℕ}
    (hi : i < inst.graph.distinctVertices.length) :
    (indepToMHE inst).precolorAt i = none := by
  let n := inst.graph.distinctVertices.length
  let m := (canonicalEdges inst.graph).length
  let M := 2 * m + 2
  let N := n + n * (2 * M + 1) + 22 * m
  rw [precolorAt_range (N := N) rfl (by omega)]
  simp only [indepToMHE, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simp [hi]), List.getElem?_replicate]
  simp only [hi, ↓reduceIte]
  rfl

private theorem indepToMHE_precolor_bias {inst : IndependentSetInstance} {i r : ℕ}
    (hi : i < inst.graph.distinctVertices.length)
    (hr : r < 2 * (2 * (canonicalEdges inst.graph).length + 2) + 1) :
    (indepToMHE inst).precolorAt
      (inst.graph.distinctVertices.length +
        i * (2 * (2 * (canonicalEdges inst.graph).length + 2) + 1) + r) =
      if r < 2 * (canonicalEdges inst.graph).length + 2 then some 0 else some 1 := by
  set n := inst.graph.distinctVertices.length
  set m := (canonicalEdges inst.graph).length
  set M := 2 * m + 2
  set blockV := 2 * M + 1
  set offE := n + n * blockV
  set N := offE + 22 * m
  have hmul : (i + 1) * blockV ≤ n * blockV := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hmul
  rw [precolorAt_range (N := N) rfl (by omega)]
  simp only [indepToMHE, List.getD_eq_getElem?_getD]
  let L := List.replicate M (some 0) ++ List.replicate (M + 1) (some 1)
  have hLlen : L.length = blockV := by simp [L, blockV]; omega
  have hlen1 : (List.replicate n (none : Option ℕ) ++
      (List.range n).flatMap fun _ => L).length = offE := by
    simp [List.length_flatMap, hLlen, offE]
  rw [List.getElem?_append_left
    (by change _ < (List.replicate n none ++ _).length; rw [hlen1]; omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_replicate]
  have hsub : n + i * blockV + r - n = i * L.length + r := by rw [hLlen]; omega
  rw [hsub, getElem?_flatMap_const L n i r hi (hLlen ▸ hr)]
  by_cases hrM : r < M
  · simp only [hrM, ↓reduceIte, L]
    rw [List.getElem?_append_left (by simp [hrM]), List.getElem?_replicate]
    simp [hrM]
  · simp only [hrM, ↓reduceIte, L]
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
      List.getElem?_replicate]
    have : r - M < M + 1 := by omega
    simp [this]

private theorem indepToMHE_precolor_gadget {inst : IndependentSetInstance} {idx r : ℕ}
    (hidx : idx < (canonicalEdges inst.graph).length) (hr : r < 22) :
    let n := inst.graph.distinctVertices.length
    let m := (canonicalEdges inst.graph).length
    let M := 2 * m + 2
    let offE := n + n * (2 * M + 1)
    (indepToMHE inst).precolorAt (offE + 22 * idx + r) = gadgetPrecolors.getD r none := by
  intro n m M offE
  set N := offE + 22 * m
  have h22 : 22 * idx + r < 22 * m := by omega
  rw [precolorAt_range (N := N) rfl (by omega)]
  simp only [indepToMHE, List.getD_eq_getElem?_getD]
  have hlen1 : (List.replicate n (none : Option ℕ) ++
      (List.range n).flatMap fun _ =>
        List.replicate M (some 0) ++ List.replicate (M + 1) (some 1)).length = offE := by
    have hM2 : M + (M + 1) = 2 * M + 1 := by omega
    simp [List.length_flatMap, offE, hM2]
  rw [List.getElem?_append_right (by rw [hlen1]; omega), hlen1]
  have hglen : gadgetPrecolors.length = 22 := rfl
  have hsub : offE + 22 * idx + r - offE = idx * gadgetPrecolors.length + r := by
    rw [hglen]; omega
  rw [hsub, getElem?_flatMap_const gadgetPrecolors m idx r hidx hr]

private theorem countP_gadgetEdgeList (i j B : ℕ) (f : ℕ → Fin 3)
    (h2 : f (B + 2) = 1) (h3 : f (B + 3) = 1) (h4 : f (B + 4) = 2) (h5 : f (B + 5) = 2)
    (h6 : f (B + 6) = 0) (h7 : f (B + 7) = 0) (h8 : f (B + 8) = 2) (h9 : f (B + 9) = 2)
    (h12 : f (B + 12) = 1) (h13 : f (B + 13) = 1) (h14 : f (B + 14) = 2) (h15 : f (B + 15) = 2)
    (h16 : f (B + 16) = 0) (h17 : f (B + 17) = 0) (h18 : f (B + 18) = 2) (h19 : f (B + 19) = 2)
    (h20 : f (B + 20) = 0) (h21 : f (B + 21) = 0) :
    (gadgetEdgeList i j B).countP (fun e => decide (f e.1 = f e.2)) =
      halfCount (f i) (f j) (f B) (f (B + 1)) +
      halfCount (f j) (f i) (f (B + 10)) (f (B + 11)) +
      (if f i = 0 then 1 else 0) + (if f j = 0 then 1 else 0) := by
  unfold gadgetEdgeList halfCount
  simp only [List.countP_cons, List.countP_nil, h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, decide_eq_true_eq]
  have hsym : ∀ a b : Fin 3, (if a = b then 1 else 0) = (if b = a then 1 else 0) := by
    intro a b; by_cases h : a = b <;> simp [h, eq_comm]
  generalize f i = ci, f j = cj, f B = ca1, f (B + 1) = cb1,
    f (B + 10) = ca2, f (B + 11) = cb2
  fin_cases ci <;> fin_cases cj <;> fin_cases ca1 <;> fin_cases cb1 <;>
    fin_cases ca2 <;> fin_cases cb2 <;> rfl

private theorem indepToMHE_mem_iff (inst : IndependentSetInstance) :
    indepToMHE inst ∈ MaxHappyEdges ↔ inst ∈ IndependentSet := by
  classical
  set G := inst.graph
  set V := G.distinctVertices
  set n := V.length
  set E := canonicalEdges G
  set m := E.length
  set M := 2 * m + 2
  set blockV := 2 * M + 1
  set offE := n + n * blockV
  set N := offE + 22 * m
  set x := indepToMHE inst
  constructor
  · rintro ⟨c, hext, hcnt⟩
    let f : ℕ → Fin 3 := fun v =>
      if hv : v < N then c ⟨v, List.mem_range.mpr hv⟩ else 0
    have hf : ∀ v (hv : v < N), f v = c ⟨v, List.mem_range.mpr hv⟩ := fun v hv => by
      dsimp only [f]
      simp only [hv, ↓reduceDIte]
      rfl
    have hcount : happyEdgeCount x.graph.induced c =
        x.graph.edges.countP (fun e => decide (f e.1 = f e.2)) :=
      happyEdgeCount_eq_countP_edges (indepToMHE_edges_ordered inst)
        (indepToMHE_edges_nodup inst) c f hf
    have hcnt' : n * M + 12 * m + inst.m ≤
        x.graph.edges.countP (fun e => decide (f e.1 = f e.2)) := by
      rw [← hcount]; exact hcnt
    have hsplit : x.graph.edges.countP (fun e => decide (f e.1 = f e.2)) =
        (∑ i ∈ Finset.range n,
          ((List.range blockV).map fun r => (i, n + i * blockV + r)).countP
            (fun e => decide (f e.1 = f e.2))) +
        (∑ idx ∈ Finset.range m,
          (gadgetEdgeList (E.getD idx (0, 0)).1 (E.getD idx (0, 0)).2 (offE + 22 * idx)).countP
            (fun e => decide (f e.1 = f e.2))) := by
      change ((((List.range n).flatMap fun i =>
          (List.range blockV).map fun r => (i, n + i * blockV + r)) ++
        ((List.range m).flatMap fun idx =>
          gadgetEdgeList (E.getD idx (0, 0)).1 (E.getD idx (0, 0)).2 (offE + 22 * idx))).countP
          (fun e => decide (f e.1 = f e.2))) = _
      rw [List.countP_append, countP_flatMap_range, countP_flatMap_range]
    have hbias_eq : ∀ i ∈ Finset.range n,
        ((List.range blockV).map fun r => (i, n + i * blockV + r)).countP
          (fun e => decide (f e.1 = f e.2)) + (if f i = 2 then M else 0) =
          M + (if f i = 1 then 1 else 0) := by
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      rw [countP_map_range]
      have hmul : (i + 1) * blockV ≤ n * blockV := Nat.mul_le_mul_right _ hi'
      rw [Nat.succ_mul] at hmul
      have hval : ∀ r ∈ Finset.range blockV,
          f (n + i * blockV + r) = if r < M then (0 : Fin 3) else 1 := by
        intro r hr
        have hr' : r < blockV := Finset.mem_range.mp hr
        have hlt : n + i * blockV + r < N := by omega
        rw [hf _ hlt]
        have hpc : x.precolorAt (n + i * blockV + r) = if r < M then some 0 else some 1 :=
          indepToMHE_precolor_bias (inst := inst) hi' hr'
        by_cases hrM : r < M
        · simp only [hrM, ↓reduceIte] at hpc ⊢
          exact Fin.ext (hext ⟨n + i * blockV + r, List.mem_range.mpr hlt⟩ 0 hpc)
        · simp only [hrM, ↓reduceIte] at hpc ⊢
          exact Fin.ext (hext ⟨n + i * blockV + r, List.mem_range.mpr hlt⟩ 1 hpc)
      have hsum : (∑ r ∈ Finset.range blockV,
          if decide (f i = f (n + i * blockV + r)) then 1 else 0) =
          (if f i = 0 then M else 0) + (if f i = 1 then M + 1 else 0) := by
        have hrew : (∑ r ∈ Finset.range blockV,
            if decide (f i = f (n + i * blockV + r)) then 1 else 0) =
            ∑ r ∈ Finset.range (M + (M + 1)),
              if f i = (if r < M then (0 : Fin 3) else 1) then 1 else 0 := by
          have hb : blockV = M + (M + 1) := by omega
          calc (∑ r ∈ Finset.range blockV,
                if decide (f i = f (n + i * blockV + r)) then 1 else 0)
              = ∑ r ∈ Finset.range blockV,
                  if f i = (if r < M then (0 : Fin 3) else 1) then 1 else 0 :=
                Finset.sum_congr rfl fun r hr => by rw [hval r hr]; simp
            _ = ∑ r ∈ Finset.range (M + (M + 1)),
                  if f i = (if r < M then (0 : Fin 3) else 1) then 1 else 0 := by rw [hb]
        rw [hrew, Finset.sum_range_add]
        have h1 : (∑ r ∈ Finset.range M,
            if f i = (if r < M then (0 : Fin 3) else 1) then 1 else 0) =
            if f i = 0 then M else 0 := by
          have : ∀ r ∈ Finset.range M,
              (if f i = (if r < M then (0 : Fin 3) else 1) then 1 else 0) =
                if f i = 0 then 1 else 0 := fun r hr => by
            simp [Finset.mem_range.mp hr]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
          by_cases h0 : f i = 0 <;> simp [h0]
        have h2 : (∑ r ∈ Finset.range (M + 1),
            if f i = (if M + r < M then (0 : Fin 3) else 1) then 1 else 0) =
            if f i = 1 then M + 1 else 0 := by
          have : ∀ r ∈ Finset.range (M + 1),
              (if f i = (if M + r < M then (0 : Fin 3) else 1) then 1 else 0) =
                if f i = 1 then 1 else 0 := fun r _ => by
            have : ¬ M + r < M := by omega
            simp [this]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
          by_cases h1' : f i = 1 <;> simp [h1']
        rw [h1, h2]
      rw [hsum]
      generalize f i = ci
      fin_cases ci <;> simp
    have hgad_le : ∀ idx ∈ Finset.range m,
        (gadgetEdgeList (E.getD idx (0, 0)).1 (E.getD idx (0, 0)).2 (offE + 22 * idx)).countP
          (fun e => decide (f e.1 = f e.2)) +
          2 * (if f (E.getD idx (0, 0)).1 = 1 ∧ f (E.getD idx (0, 0)).2 = 1 then 1 else 0) ≤
          12 + (if f (E.getD idx (0, 0)).1 = 2 then 1 else 0) +
            (if f (E.getD idx (0, 0)).2 = 2 then 1 else 0) := by
      intro idx hidx
      have hidx' : idx < m := Finset.mem_range.mp hidx
      set B := offE + 22 * idx
      have hpre : ∀ r (hr : r < 22) (col : Fin 3),
          gadgetPrecolors.getD r none = some col.1 → f (B + r) = col := by
        intro r hr col hcol
        have hlt : B + r < N := by omega
        rw [hf _ hlt]
        have hpc := indepToMHE_precolor_gadget (inst := inst) hidx' hr
        exact Fin.ext (hext _ col.1 (hpc.trans hcol))
      have hceq := countP_gadgetEdgeList (E.getD idx (0, 0)).1 (E.getD idx (0, 0)).2 B f
        (hpre 2 (by omega) 1 rfl) (hpre 3 (by omega) 1 rfl)
        (hpre 4 (by omega) 2 rfl) (hpre 5 (by omega) 2 rfl)
        (hpre 6 (by omega) 0 rfl) (hpre 7 (by omega) 0 rfl)
        (hpre 8 (by omega) 2 rfl) (hpre 9 (by omega) 2 rfl)
        (hpre 12 (by omega) 1 rfl) (hpre 13 (by omega) 1 rfl)
        (hpre 14 (by omega) 2 rfl) (hpre 15 (by omega) 2 rfl)
        (hpre 16 (by omega) 0 rfl) (hpre 17 (by omega) 0 rfl)
        (hpre 18 (by omega) 2 rfl) (hpre 19 (by omega) 2 rfl)
        (hpre 20 (by omega) 0 rfl) (hpre 21 (by omega) 0 rfl)
      rw [hceq]
      have h1 := halfCount_le_halfMax (f (E.getD idx (0, 0)).1) (f (E.getD idx (0, 0)).2)
        (f B) (f (B + 1))
      have h2 := halfCount_le_halfMax (f (E.getD idx (0, 0)).2) (f (E.getD idx (0, 0)).1)
        (f (B + 10)) (f (B + 11))
      have h3 := nandMax_upper (f (E.getD idx (0, 0)).1) (f (E.getD idx (0, 0)).2)
      unfold nandMax at h3
      omega
    let S₁ : Finset ℕ := (Finset.range n).filter fun i => f i = 1
    let S₂ : Finset ℕ := (Finset.range n).filter fun i => f i = 2
    let E₁₁ : Finset ℕ := (Finset.range m).filter fun idx =>
      f (E.getD idx (0, 0)).1 = 1 ∧ f (E.getD idx (0, 0)).2 = 1
    have hsumBias : (∑ i ∈ Finset.range n,
        ((List.range blockV).map fun r => (i, n + i * blockV + r)).countP
          (fun e => decide (f e.1 = f e.2))) + M * S₂.card = n * M + S₁.card := by
      have h := Finset.sum_congr rfl hbias_eq
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
      have hS₂ : (∑ i ∈ Finset.range n, if f i = 2 then M else 0) = M * S₂.card := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          mul_comm]
      have hS₁ : (∑ i ∈ Finset.range n, if f i = 1 then 1 else 0) = S₁.card := by
        simp [S₁]
      have hM : (∑ _i ∈ Finset.range n, M) = n * M := by simp
      rw [hS₂, hS₁, hM] at h
      exact h
    have hsumGad : (∑ idx ∈ Finset.range m,
        (gadgetEdgeList (E.getD idx (0, 0)).1 (E.getD idx (0, 0)).2 (offE + 22 * idx)).countP
          (fun e => decide (f e.1 = f e.2))) + 2 * E₁₁.card ≤ 12 * m + 2 * m * S₂.card := by
      have h := Finset.sum_le_sum hgad_le
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
      have hE₁₁ : (∑ idx ∈ Finset.range m,
          2 * (if f (E.getD idx (0, 0)).1 = 1 ∧ f (E.getD idx (0, 0)).2 = 1 then 1 else 0)) =
          2 * E₁₁.card := by
        rw [← Finset.mul_sum]; simp [E₁₁]
      have h12 : (∑ _idx ∈ Finset.range m, 12) = 12 * m := by simp [mul_comm]
      have h2sum : (∑ idx ∈ Finset.range m, if f (E.getD idx (0, 0)).1 = 2 then 1 else 0) +
          (∑ idx ∈ Finset.range m, if f (E.getD idx (0, 0)).2 = 2 then 1 else 0) ≤
          2 * m * S₂.card := by
        by_cases hS₂_empty : S₂.card = 0
        · have hno2 : ∀ i < n, f i ≠ 2 := by
            intro i hi heq
            have hmem : i ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, heq⟩
            have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
            omega
          have hz1 : (∑ idx ∈ Finset.range m,
              if f (E.getD idx (0, 0)).1 = 2 then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun idx hidx => ?_
            have hidx' : idx < m := Finset.mem_range.mp hidx
            have he : E.getD idx (0, 0) ∈ E := by
              rw [list_getD_eq_getElem _ _ _ hidx']; exact List.getElem_mem hidx'
            have hord := mem_canonicalEdges_iff.mp he
            have hne := hno2 _ (hord.1.trans hord.2.1)
            simp only [hne, ↓reduceIte]
          have hz2 : (∑ idx ∈ Finset.range m,
              if f (E.getD idx (0, 0)).2 = 2 then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun idx hidx => ?_
            have hidx' : idx < m := Finset.mem_range.mp hidx
            have he : E.getD idx (0, 0) ∈ E := by
              rw [list_getD_eq_getElem _ _ _ hidx']; exact List.getElem_mem hidx'
            have hord := mem_canonicalEdges_iff.mp he
            have hne := hno2 _ hord.2.1
            simp only [hne, ↓reduceIte]
          omega
        · have hpos : 1 ≤ S₂.card := Nat.pos_of_ne_zero hS₂_empty
          have hb1 : (∑ idx ∈ Finset.range m,
              if f (E.getD idx (0, 0)).1 = 2 then 1 else 0) ≤ m := by
            calc _ ≤ ∑ _idx ∈ Finset.range m, 1 :=
                  Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
              _ = m := by simp
          have hb2 : (∑ idx ∈ Finset.range m,
              if f (E.getD idx (0, 0)).2 = 2 then 1 else 0) ≤ m := by
            calc _ ≤ ∑ _idx ∈ Finset.range m, 1 :=
                  Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
              _ = m := by simp
          have hmul : 2 * m * 1 ≤ 2 * m * S₂.card := Nat.mul_le_mul_left (2 * m) hpos
          omega
      rw [hE₁₁, h12] at h
      omega
    have hMge : 2 * m * S₂.card ≤ M * S₂.card := Nat.mul_le_mul_right _ (by omega)
    let bad : Finset ℕ := E₁₁.image fun idx => (E.getD idx (0, 0)).1
    let S_idx : Finset ℕ := S₁ \ bad
    have hbad_le : bad.card ≤ E₁₁.card := Finset.card_image_le
    have hSidx_card : S₁.card ≤ S_idx.card + bad.card := by
      have hsub : S₁ ⊆ S_idx ∪ bad := fun a ha => by
        by_cases hb : a ∈ bad
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, hb⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hkle : inst.m ≤ S_idx.card := by omega
    let S : Finset ℕ := S_idx.image fun i => V.getD i 0
    have hSV : ∀ w ∈ S, w ∈ G.vertices := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      have hi_lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
      rw [list_getD_eq_getElem _ _ _ hi_lt]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hi_lt)
    have hScard : S.card = S_idx.card := by
      refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
      have hi_lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
      have hj_lt : j < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1
      rw [list_getD_eq_getElem _ _ _ hi_lt, list_getD_eq_getElem _ _ _ hj_lt] at heq
      exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp heq
    have hSindep : G.toSimpleGraph.IsIndepSet (S : Set ℕ) := by
      intro w₁ hw₁ w₂ hw₂ hne hadjG
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw₂
      have hi1 := Finset.mem_sdiff.mp hi
      have hj1 := Finset.mem_sdiff.mp hj
      have hi_lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi1.1).1
      have hj_lt : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj1.1).1
      have hfi : f i = 1 := (Finset.mem_filter.mp hi1.1).2
      have hfj : f j = 1 := (Finset.mem_filter.mp hj1.1).2
      have hij_ne : i ≠ j := fun h => hne (by rw [h])
      have hpair : (min i j, max i j) ∈ E := by
        rw [mem_canonicalEdges_iff]
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          exact ⟨hlt, hj_lt, hadjG⟩
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          exact ⟨hgt, hi_lt, hadjG.symm⟩
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hpair
      have hget : E.getD idx (0, 0) = (min i j, max i j) := by
        rw [list_getD_eq_getElem _ _ _ hidx, heq]
      have hidxE : idx ∈ E₁₁ := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨hidx, ?_⟩
        rw [hget]
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact ⟨hfi, hfj⟩
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact ⟨hfj, hfi⟩
      have hmin_bad : min i j ∈ bad := by
        refine Finset.mem_image.mpr ⟨idx, hidxE, ?_⟩
        rw [hget]
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · rw [min_eq_left hlt.le] at hmin_bad; exact hi1.2 hmin_bad
      · rw [min_eq_right hgt.le] at hmin_bad; exact hj1.2 hmin_bad
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq (hScard.symm ▸ hkle)
    rw [mem_IndependentSet_iff]
    exact ⟨S', fun w hw => hSV w (hS'sub hw), hSindep.mono (Finset.coe_subset.mpr hS'sub), hS'card⟩
  · intro hIS
    rw [mem_IndependentSet_iff] at hIS
    obtain ⟨S, hSV, hSindep, hScard⟩ := hIS
    let mainCol : ℕ → Fin 3 := fun i => if V.getD i 0 ∈ S then 1 else 0
    let f : ℕ → Fin 3 := fun v =>
      if v < n then mainCol v
      else if v < offE then
        let r := (v - n) % blockV
        if r < M then 0 else 1
      else
        let idx := (v - offE) / 22
        let r := (v - offE) % 22
        let e := E.getD idx (0, 0)
        if r = 0 then halfOptA (mainCol e.1) (mainCol e.2)
        else if r = 1 then halfOptB (mainCol e.1) (mainCol e.2)
        else if r = 10 then halfOptA (mainCol e.2) (mainCol e.1)
        else if r = 11 then halfOptB (mainCol e.2) (mainCol e.1)
        else
          match gadgetPrecolors.getD r none with
          | some 0 => 0
          | some 1 => 1
          | some 2 => 2
          | _ => 0
    let c : {v // v ∈ x.graph.vertices} → Fin 3 := fun v => f v.1
    refine ⟨c, ?_, ?_⟩
    · intro v col hpc
      have hv : v.1 < N := List.mem_range.mp v.2
      by_cases h1 : v.1 < n
      · rw [indepToMHE_precolor_main h1] at hpc; cases hpc
      · by_cases h2 : v.1 < offE
        · set i := (v.1 - n) / blockV
          set r := (v.1 - n) % blockV
          have hblock_pos : 0 < blockV := by omega
          have hr : r < blockV := Nat.mod_lt _ hblock_pos
          have hi : i < n := by
            have hlt : v.1 - n < n * blockV := by omega
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hveq : v.1 = n + i * blockV + r := by
            have := Nat.div_add_mod (v.1 - n) blockV
            have : i * blockV + r = v.1 - n := by rw [mul_comm]; exact this
            omega
          have hpc' : x.precolorAt (n + i * blockV + r) = if r < M then some 0 else some 1 :=
            indepToMHE_precolor_bias (inst := inst) hi hr
          rw [← hveq] at hpc'
          rw [hpc'] at hpc
          have hmod_r : (v.1 - n) % blockV = r := rfl
          change (f v.1).1 = col
          simp only [f, h1, h2, ↓reduceIte, hmod_r]
          by_cases hrM : r < M
          · simp only [hrM, ↓reduceIte] at hpc ⊢
            exact Option.some.inj hpc
          · simp only [hrM, ↓reduceIte] at hpc ⊢
            exact Option.some.inj hpc
        · set idx := (v.1 - offE) / 22
          set r := (v.1 - offE) % 22
          have hr : r < 22 := Nat.mod_lt _ (by omega)
          have hidx : idx < m := by
            have hlt : v.1 - offE < 22 * m := by omega
            exact Nat.div_lt_of_lt_mul hlt
          have hveq : v.1 = offE + 22 * idx + r := by
            have := Nat.div_add_mod (v.1 - offE) 22
            omega
          have hpc' : x.precolorAt (offE + 22 * idx + r) = gadgetPrecolors.getD r none :=
            indepToMHE_precolor_gadget (inst := inst) hidx hr
          rw [← hveq] at hpc'
          rw [hpc'] at hpc
          have hmod_r : (v.1 - offE) % 22 = r := rfl
          change (f v.1).1 = col
          simp only [f, h1, h2, ↓reduceIte, hmod_r]
          interval_cases r <;> simp [gadgetPrecolors] at hpc ⊢ <;> omega
    · have hcount : happyEdgeCount x.graph.induced c =
          x.graph.edges.countP (fun e => decide (f e.1 = f e.2)) :=
        happyEdgeCount_eq_countP_edges (indepToMHE_edges_ordered inst)
          (indepToMHE_edges_nodup inst) c f (fun _ _ => rfl)
      change n * M + 12 * m + inst.m ≤ happyEdgeCount x.graph.induced c
      rw [hcount]
      change n * M + 12 * m + inst.m ≤
        (((List.range n).flatMap fun i =>
            (List.range blockV).map fun r => (i, n + i * blockV + r)) ++
          ((List.range m).flatMap fun idx =>
            gadgetEdgeList (E.getD idx (0, 0)).1 (E.getD idx (0, 0)).2 (offE + 22 * idx))).countP
            (fun e => decide (f e.1 = f e.2))
      rw [List.countP_append, countP_flatMap_range, countP_flatMap_range]
      have hS_cnt : (∑ i ∈ Finset.range n, if V.getD i 0 ∈ S then 1 else 0) = S.card := by
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun i _ => V.getD i 0) ?_ ?_ ?_
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 : i₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
          have h2 : i₂ < n := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
          rw [list_getD_eq_getElem _ _ _ h1, list_getD_eq_getElem _ _ _ h2] at heq
          exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp heq
        · intro w hw
          have hwV : w ∈ V := Graph.mem_distinctVertices.mpr (hSV w hw)
          obtain ⟨i, hi, hVi⟩ := List.mem_iff_getElem.mp hwV
          have hget : V.getD i 0 = w := by rw [list_getD_eq_getElem _ _ _ hi, hVi]
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hget ▸ hw⟩, hget⟩
      have hbias : (∑ i ∈ Finset.range n,
          ((List.range blockV).map fun r => (i, n + i * blockV + r)).countP
            (fun e => decide (f e.1 = f e.2))) = n * M + S.card := by
        have hterm : ∀ i ∈ Finset.range n,
            ((List.range blockV).map fun r => (i, n + i * blockV + r)).countP
              (fun e => decide (f e.1 = f e.2)) = M + (if V.getD i 0 ∈ S then 1 else 0) := by
          intro i hi
          have hi' : i < n := Finset.mem_range.mp hi
          have hmul : (i + 1) * blockV ≤ n * blockV := Nat.mul_le_mul_right _ hi'
          rw [Nat.succ_mul] at hmul
          rw [countP_map_range]
          have hfi : f i = mainCol i := by simp only [f, hi', ↓reduceIte]
          have hfr : ∀ r ∈ Finset.range blockV,
              f (n + i * blockV + r) = if r < M then (0 : Fin 3) else 1 := by
            intro r hr
            have hr' : r < blockV := Finset.mem_range.mp hr
            have hnlt : ¬ n + i * blockV + r < n := by omega
            have hoff : n + i * blockV + r < offE := by omega
            have hmod : (n + i * blockV + r - n) % blockV = r := by
              have hsub : n + i * blockV + r - n = r + blockV * i := by rw [mul_comm]; omega
              rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr']
            simp only [f, hnlt, hoff, ↓reduceIte, hmod]
          have hrew : (∑ r ∈ Finset.range blockV,
              if decide (f i = f (n + i * blockV + r)) then 1 else 0) =
              ∑ r ∈ Finset.range (M + (M + 1)),
                if mainCol i = (if r < M then (0 : Fin 3) else 1) then 1 else 0 := by
            have hb : blockV = M + (M + 1) := by omega
            calc (∑ r ∈ Finset.range blockV,
                  if decide (f i = f (n + i * blockV + r)) then 1 else 0)
                = ∑ r ∈ Finset.range blockV,
                    if mainCol i = (if r < M then (0 : Fin 3) else 1) then 1 else 0 :=
                  Finset.sum_congr rfl fun r hr => by rw [hfi, hfr r hr]; simp
              _ = ∑ r ∈ Finset.range (M + (M + 1)),
                    if mainCol i = (if r < M then (0 : Fin 3) else 1) then 1 else 0 := by rw [hb]
          rw [hrew, Finset.sum_range_add]
          by_cases hS : V.getD i 0 ∈ S
          · have hm : mainCol i = 1 := by simp only [mainCol, hS, ↓reduceIte]
            simp only [hm, hS, ↓reduceIte]
            have h1 : (∑ r ∈ Finset.range M,
                if (1 : Fin 3) = (if r < M then 0 else 1) then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun r hr => by simp [Finset.mem_range.mp hr]
            have h2 : (∑ r ∈ Finset.range (M + 1),
                if (1 : Fin 3) = (if M + r < M then 0 else 1) then 1 else 0) = M + 1 := by
              have : ∀ r ∈ Finset.range (M + 1),
                  (if (1 : Fin 3) = (if M + r < M then 0 else 1) then 1 else 0) = 1 := fun r _ => by
                have hnot : ¬ M + r < M := by omega
                simp [hnot]
              rw [Finset.sum_congr rfl this]; simp
            omega
          · have hm : mainCol i = 0 := by simp only [mainCol, hS, ↓reduceIte]
            simp only [hm, hS, ↓reduceIte]
            have h1 : (∑ r ∈ Finset.range M,
                if (0 : Fin 3) = (if r < M then 0 else 1) then 1 else 0) = M := by
              have : ∀ r ∈ Finset.range M,
                  (if (0 : Fin 3) = (if r < M then 0 else 1) then 1 else 0) = 1 :=
                fun r hr => by simp [Finset.mem_range.mp hr]
              rw [Finset.sum_congr rfl this]; simp
            have h2 : (∑ r ∈ Finset.range (M + 1),
                if (0 : Fin 3) = (if M + r < M then 0 else 1) then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun r _ => by
                have hnot : ¬ M + r < M := by omega
                simp [hnot]
            omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, smul_eq_mul, hS_cnt]
      have hgad : (∑ idx ∈ Finset.range m,
          (gadgetEdgeList (E.getD idx (0, 0)).1 (E.getD idx (0, 0)).2 (offE + 22 * idx)).countP
            (fun e => decide (f e.1 = f e.2))) = 12 * m := by
        have hterm : ∀ idx ∈ Finset.range m,
            (gadgetEdgeList (E.getD idx (0, 0)).1 (E.getD idx (0, 0)).2 (offE + 22 * idx)).countP
              (fun e => decide (f e.1 = f e.2)) = 12 := by
          intro idx hidx
          have hidx' : idx < m := Finset.mem_range.mp hidx
          set e := E.getD idx (0, 0)
          set B := offE + 22 * idx
          have he : e ∈ E := by
            dsimp only [e]; rw [list_getD_eq_getElem _ _ _ hidx']; exact List.getElem_mem hidx'
          have hord := mem_canonicalEdges_iff.mp he
          have he1_lt : e.1 < n := hord.1.trans hord.2.1
          have he2_lt : e.2 < n := hord.2.1
          have hfe1 : f e.1 = mainCol e.1 := by simp only [f, he1_lt, ↓reduceIte]
          have hfe2 : f e.2 = mainCol e.2 := by simp only [f, he2_lt, ↓reduceIte]
          have hfb : ∀ r < 22,
              f (B + r) =
                if r = 0 then halfOptA (mainCol e.1) (mainCol e.2)
                else if r = 1 then halfOptB (mainCol e.1) (mainCol e.2)
                else if r = 10 then halfOptA (mainCol e.2) (mainCol e.1)
                else if r = 11 then halfOptB (mainCol e.2) (mainCol e.1)
                else
                  match gadgetPrecolors.getD r none with
                  | some 0 => 0 | some 1 => 1 | some 2 => 2 | _ => 0 := by
            intro r hr
            have h1 : ¬ B + r < n := by omega
            have h2 : ¬ B + r < offE := by omega
            have hdiv : (B + r - offE) / 22 = idx := by
              have : B + r - offE = r + 22 * idx := by omega
              rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
            have hmod : (B + r - offE) % 22 = r := by
              have : B + r - offE = r + 22 * idx := by omega
              rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
            dsimp only [e]
            simp only [f, h1, h2, ↓reduceIte, hdiv, hmod]
          have hceq := countP_gadgetEdgeList e.1 e.2 B f
            (by rw [hfb 2 (by omega)]; rfl) (by rw [hfb 3 (by omega)]; rfl)
            (by rw [hfb 4 (by omega)]; rfl) (by rw [hfb 5 (by omega)]; rfl)
            (by rw [hfb 6 (by omega)]; rfl) (by rw [hfb 7 (by omega)]; rfl)
            (by rw [hfb 8 (by omega)]; rfl) (by rw [hfb 9 (by omega)]; rfl)
            (by rw [hfb 12 (by omega)]; rfl) (by rw [hfb 13 (by omega)]; rfl)
            (by rw [hfb 14 (by omega)]; rfl) (by rw [hfb 15 (by omega)]; rfl)
            (by rw [hfb 16 (by omega)]; rfl) (by rw [hfb 17 (by omega)]; rfl)
            (by rw [hfb 18 (by omega)]; rfl) (by rw [hfb 19 (by omega)]; rfl)
            (by rw [hfb 20 (by omega)]; rfl) (by rw [hfb 21 (by omega)]; rfl)
          rw [hceq, hfe1, hfe2]
          have hB0 : f B = halfOptA (mainCol e.1) (mainCol e.2) := by
            simpa using hfb 0 (by omega)
          have hB1 : f (B + 1) = halfOptB (mainCol e.1) (mainCol e.2) := by
            simpa using hfb 1 (by omega)
          have hB10 : f (B + 10) = halfOptA (mainCol e.2) (mainCol e.1) := by
            simpa using hfb 10 (by omega)
          have hB11 : f (B + 11) = halfOptB (mainCol e.2) (mainCol e.1) := by
            simpa using hfb 11 (by omega)
          rw [hB0, hB1, hB10, hB11, halfCount_opt, halfCount_opt]
          change nandMax (mainCol e.1) (mainCol e.2) = 12
          refine nandMax_indep (mainCol e.1) (mainCol e.2) ?_ ?_ ?_
          · unfold mainCol; split_ifs <;> decide
          · unfold mainCol; split_ifs <;> decide
          · rintro ⟨h1, h2⟩
            have hs1 : V.getD e.1 0 ∈ S := by
              by_contra hnot
              simp only [mainCol, hnot, ↓reduceIte] at h1
              exact absurd h1 (by decide)
            have hs2 : V.getD e.2 0 ∈ S := by
              by_contra hnot
              simp only [mainCol, hnot, ↓reduceIte] at h2
              exact absurd h2 (by decide)
            exact hSindep hs1 hs2 hord.2.2.ne hord.2.2
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_comm]
      rw [hbias, hgad, hScard]
      omega

private theorem computableInPolyTime_gadgetEdgeList :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => gadgetEdgeList p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat) (encList (encPair encNat encNat)) := by
  unfold gadgetEdgeList
  let encP := encPair (encPair encNat encNat) encNat
  have hi : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encP encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encP encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encP encNat :=
    ComputableInPolyTime.snd _ _
  have hBp (k : ℕ) : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2 + k) encP encNat :=
    ComputableInPolyTime.binary_add' hB (ComputableInPolyTime.const k)
  exact ComputableInPolyTime.cons' (hj.prod hB) <|
    ComputableInPolyTime.cons' (hi.prod (hBp 1)) <|
    ComputableInPolyTime.cons' (hB.prod (hBp 1)) <|
    ComputableInPolyTime.cons' (hB.prod (hBp 2)) <|
    ComputableInPolyTime.cons' (hB.prod (hBp 3)) <|
    ComputableInPolyTime.cons' (hB.prod (hBp 4)) <|
    ComputableInPolyTime.cons' (hB.prod (hBp 5)) <|
    ComputableInPolyTime.cons' ((hBp 1).prod (hBp 6)) <|
    ComputableInPolyTime.cons' ((hBp 1).prod (hBp 7)) <|
    ComputableInPolyTime.cons' ((hBp 1).prod (hBp 8)) <|
    ComputableInPolyTime.cons' ((hBp 1).prod (hBp 9)) <|
    ComputableInPolyTime.cons' (hi.prod (hBp 10)) <|
    ComputableInPolyTime.cons' (hj.prod (hBp 11)) <|
    ComputableInPolyTime.cons' ((hBp 10).prod (hBp 11)) <|
    ComputableInPolyTime.cons' ((hBp 10).prod (hBp 12)) <|
    ComputableInPolyTime.cons' ((hBp 10).prod (hBp 13)) <|
    ComputableInPolyTime.cons' ((hBp 10).prod (hBp 14)) <|
    ComputableInPolyTime.cons' ((hBp 10).prod (hBp 15)) <|
    ComputableInPolyTime.cons' ((hBp 11).prod (hBp 16)) <|
    ComputableInPolyTime.cons' ((hBp 11).prod (hBp 17)) <|
    ComputableInPolyTime.cons' ((hBp 11).prod (hBp 18)) <|
    ComputableInPolyTime.cons' ((hBp 11).prod (hBp 19)) <|
    ComputableInPolyTime.cons' (hi.prod (hBp 20)) <|
    ComputableInPolyTime.cons' (hj.prod (hBp 21)) (ComputableInPolyTime.const [])

private theorem computableInPolyTime_indepToMHE :
    ComputableInPolyTime indepToMHE encIndependentSetInstance encHappyColoringInstance := by
  unfold indepToMHE
  let encI := encIndependentSetInstance
  have hG : ComputableInPolyTime IndependentSetInstance.graph encI encGraph :=
    encIndependentSetInstance_graph_polyTime ComputableInPolyTime.id'
  have hk : ComputableInPolyTime IndependentSetInstance.m encI encNat :=
    encIndependentSetInstance_m_polyTime ComputableInPolyTime.id'
  have hnU : ComputableInPolyTime
      (fun inst : IndependentSetInstance => inst.graph.distinctVertices.length) encI encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hnB : ComputableInPolyTime
      (fun inst : IndependentSetInstance => inst.graph.distinctVertices.length) encI encNat :=
    ComputableInPolyTime.unary_to_binary.comp hnU
  have hE : ComputableInPolyTime
      (fun inst : IndependentSetInstance => canonicalEdges inst.graph)
      encI (encList (encPair encNat encNat)) :=
    computableInPolyTime_canonicalEdges.comp hG
  have hmU : ComputableInPolyTime
      (fun inst : IndependentSetInstance => (canonicalEdges inst.graph).length) encI encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hE
  have hmB : ComputableInPolyTime
      (fun inst : IndependentSetInstance => (canonicalEdges inst.graph).length) encI encNat :=
    ComputableInPolyTime.unary_to_binary.comp hmU
  have hMU : ComputableInPolyTime
      (fun inst : IndependentSetInstance => 2 * (canonicalEdges inst.graph).length + 2)
      encI encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hmU)
      (ComputableInPolyTime.const 2)
  have hMB : ComputableInPolyTime
      (fun inst : IndependentSetInstance => 2 * (canonicalEdges inst.graph).length + 2)
      encI encNat :=
    ComputableInPolyTime.unary_to_binary.comp hMU
  have hblkU : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        2 * (2 * (canonicalEdges inst.graph).length + 2) + 1) encI encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hMU)
      (ComputableInPolyTime.const 1)
  have hblkB : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        2 * (2 * (canonicalEdges inst.graph).length + 2) + 1) encI encNat :=
    ComputableInPolyTime.unary_to_binary.comp hblkU
  have hoffEU : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        inst.graph.distinctVertices.length +
          inst.graph.distinctVertices.length *
            (2 * (2 * (canonicalEdges inst.graph).length + 2) + 1)) encI encUnary :=
    ComputableInPolyTime.unary_add' hnU (ComputableInPolyTime.unary_mul' hnU hblkU)
  have hoffEB : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        inst.graph.distinctVertices.length +
          inst.graph.distinctVertices.length *
            (2 * (2 * (canonicalEdges inst.graph).length + 2) + 1)) encI encNat :=
    ComputableInPolyTime.unary_to_binary.comp hoffEU
  have hNU : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        inst.graph.distinctVertices.length +
          inst.graph.distinctVertices.length *
            (2 * (2 * (canonicalEdges inst.graph).length + 2) + 1) +
          22 * (canonicalEdges inst.graph).length) encI encUnary :=
    ComputableInPolyTime.unary_add' hoffEU
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 22) hmU)
  have hverts : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        List.range (inst.graph.distinctVertices.length +
          inst.graph.distinctVertices.length *
            (2 * (2 * (canonicalEdges inst.graph).length + 2) + 1) +
          22 * (canonicalEdges inst.graph).length)) encI (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hNU)).of_enc_eq fun _ => by simp
  have hrngN : ComputableInPolyTime
      (fun inst : IndependentSetInstance => List.range inst.graph.distinctVertices.length)
      encI (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hnU)).of_enc_eq fun _ => by simp
  have hrngBlk : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        List.range (2 * (2 * (canonicalEdges inst.graph).length + 2) + 1))
      encI (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hblkU)).of_enc_eq fun _ => by simp
  have hrngM : ComputableInPolyTime
      (fun inst : IndependentSetInstance => List.range (canonicalEdges inst.graph).length)
      encI (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hmU)).of_enc_eq fun _ => by simp
  have hbiasEdges : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        (List.range inst.graph.distinctVertices.length).flatMap fun i =>
          (List.range (2 * (2 * (canonicalEdges inst.graph).length + 2) + 1)).map fun r =>
            (i, inst.graph.distinctVertices.length +
              i * (2 * (2 * (canonicalEdges inst.graph).length + 2) + 1) + r))
      encI (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrngN ?_
    refine ComputableInPolyTime.mapWithInput (hrngBlk.comp (ComputableInPolyTime.fst _ _)) ?_
    let encQ := encPair (encPair encI encNat) encNat
    have hn' : ComputableInPolyTime
        (fun q : (IndependentSetInstance × ℕ) × ℕ => q.1.1.graph.distinctVertices.length)
        encQ encNat :=
      hnB.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hblk' : ComputableInPolyTime
        (fun q : (IndependentSetInstance × ℕ) × ℕ =>
          2 * (2 * (canonicalEdges q.1.1.graph).length + 2) + 1) encQ encNat :=
      hblkB.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hi' : ComputableInPolyTime
        (fun q : (IndependentSetInstance × ℕ) × ℕ => q.1.2) encQ encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hr' : ComputableInPolyTime
        (fun q : (IndependentSetInstance × ℕ) × ℕ => q.2) encQ encNat :=
      ComputableInPolyTime.snd _ _
    have hprod := ComputableInPolyTime.binary_mul.comp (hi'.prod hblk')
    exact hi'.prod (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hn' hprod) hr')
  have hgadEdges : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        (List.range (canonicalEdges inst.graph).length).flatMap fun idx =>
          let e := (canonicalEdges inst.graph).getD idx (0, 0)
          gadgetEdgeList e.1 e.2
            (inst.graph.distinctVertices.length +
              inst.graph.distinctVertices.length *
                (2 * (2 * (canonicalEdges inst.graph).length + 2) + 1) + 22 * idx))
      encI (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrngM ?_
    let encP := encPair encI encNat
    have he : ComputableInPolyTime
        (fun p : IndependentSetInstance × ℕ => (canonicalEdges p.1.graph).getD p.2 (0, 0))
        encP (encPair encNat encNat) :=
      ComputableInPolyTime.listGetD_binary (0, 0)
        (hE.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
    have hB : ComputableInPolyTime
        (fun p : IndependentSetInstance × ℕ =>
          p.1.graph.distinctVertices.length +
            p.1.graph.distinctVertices.length *
              (2 * (2 * (canonicalEdges p.1.graph).length + 2) + 1) + 22 * p.2)
        encP encNat :=
      ComputableInPolyTime.binary_add' (hoffEB.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.binary_mul.comp
          ((ComputableInPolyTime.const 22).prod (ComputableInPolyTime.snd _ _)))
    exact (computableInPolyTime_gadgetEdgeList.comp (he.prod hB)).of_enc_eq fun _ => rfl
  have hgraph := computableInPolyTime_mkGraph hverts
    (ComputableInPolyTime.listAppend' hbiasEdges hgadEdges)
  have hpre1 : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        List.replicate inst.graph.distinctVertices.length (none : Option ℕ))
      encI (encList (encOption encNat)) :=
    ComputableInPolyTime.replicate hnU (ComputableInPolyTime.const none)
  have hpre2 : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        (List.range inst.graph.distinctVertices.length).flatMap fun _ =>
          List.replicate (2 * (canonicalEdges inst.graph).length + 2) (some 0) ++
          List.replicate (2 * (canonicalEdges inst.graph).length + 2 + 1) (some 1))
      encI (encList (encOption encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrngN ?_
    have hM' : ComputableInPolyTime
        (fun p : IndependentSetInstance × ℕ => 2 * (canonicalEdges p.1.graph).length + 2)
        (encPair encI encNat) encUnary :=
      hMU.comp (ComputableInPolyTime.fst _ _)
    have hr0 : ComputableInPolyTime
        (fun p : IndependentSetInstance × ℕ =>
          List.replicate (2 * (canonicalEdges p.1.graph).length + 2) (some 0))
        (encPair encI encNat) (encList (encOption encNat)) :=
      ComputableInPolyTime.replicate hM' (ComputableInPolyTime.const (some 0))
    have hr1 : ComputableInPolyTime
        (fun p : IndependentSetInstance × ℕ =>
          List.replicate (2 * (canonicalEdges p.1.graph).length + 2 + 1) (some 1))
        (encPair encI encNat) (encList (encOption encNat)) :=
      ComputableInPolyTime.replicate (ComputableInPolyTime.unary_succ.comp hM')
        (ComputableInPolyTime.const (some 1))
    exact ComputableInPolyTime.listAppend' hr0 hr1
  have hpre3 : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        (List.range (canonicalEdges inst.graph).length).flatMap fun _ => gadgetPrecolors)
      encI (encList (encOption encNat)) :=
    ComputableInPolyTime.flatMapWithInput hrngM (ComputableInPolyTime.const gadgetPrecolors)
  have hpre := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hpre1 hpre2) hpre3
  have htgt : ComputableInPolyTime
      (fun inst : IndependentSetInstance =>
        inst.graph.distinctVertices.length * (2 * (canonicalEdges inst.graph).length + 2) +
          12 * (canonicalEdges inst.graph).length + inst.m) encI encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul.comp (hnB.prod hMB))
        (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 12).prod hmB)))
      hk
  exact computableInPolyTime_mkHappy hgraph (ComputableInPolyTime.const 3) hpre htgt

/-- **`MaxHappyEdges` is `NP`-complete** (already for `ℓ = 3` colors). -/
theorem maxHappyEdges_npComplete :
    NPComplete encHappyColoringInstance MaxHappyEdges := by
  refine ⟨maxHappyEdges_mem_NP, IndependentSet_npComplete.2.trans ?_⟩
  exact ⟨indepToMHE, computableInPolyTime_indepToMHE, fun inst => (indepToMHE_mem_iff inst).symm⟩

end GeneralMHEHardness

end

end Papers.arxiv_1708_03853
