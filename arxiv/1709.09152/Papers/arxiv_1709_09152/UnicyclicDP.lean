module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Dreier, Philipp Kuinke, Ba Le Xuan,
   Peter Rossmanith, "Local Structure Theorems for Erdos Renyi Graphs and their Algorithmic
   Applications", arXiv:1709.09152v1, https://arxiv.org/abs/1709.09152v1. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_09152.TreeDecomp

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Tree & Unicyclic Subgraph Isomorphism Decider (`arXiv:1709.09152`, Section 4)

Implements a 100% computable, tick-accounted deterministic algorithm `decideSmallExcessSubgraphM`
in `Cslib.Algorithms.Lean.TimeM ℕ` that decides `H ⊑ N` (existence of an injective graph
homomorphism `H →g N`) for any connected pattern graph `H : SimpleGraph (Fin h)` and any
connected host graph `N : SimpleGraph (Fin k)` with at most `k` edges (`|E(N)| ≤ k`, i.e., trees
and unicyclic graphs), in time `O((h + 1)^5 * 2^h * (k + 1)^4)`.

## Main definitions

- `decideSmallExcessSubgraphM`: exact deterministic decider for `H ⊑ N` when `H` and `N` are
  connected and `|E(N)| ≤ |V(N)|`.

## Main results

- `decideSmallExcessSubgraphM_correct`: exact soundness and completeness
  `(decideSmallExcessSubgraphM H N).ret = true ↔ H ⊑ N`.
- `decideSmallExcessSubgraphM_time_le`: explicit polynomial-in-`k`, single-exponential-in-`h`
  runtime bound `512 * (h + 1)^5 * 2^h * (k + 1)^4` in `Cslib.Algorithms.Lean.TimeM ℕ`.
-/

public section

open Cslib.Algorithms.Lean SimpleGraph

namespace Papers.arxiv_1709_09152

section UnicyclicSubgraphDP

/-! ### 1. Tree-in-Unicyclic and Unicyclic-in-Unicyclic Subroutines -/

/-- Decides `H ⊑ N` when `H` is a tree and `N = T_N ∪ {s(a, b)}` is unicyclic. -/
private def decideTreeInUnicyclicM {h k : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (rH : Fin h) (T_N : SimpleGraph (Fin k)) [DecidableRel T_N.Adj] (a b : Fin k) :
    TimeM ℕ Bool := do
  let inTree ← anyListM (fun x : Fin k ↦ rootedTreeEmbedM H rH T_N x) (List.finRange k)
  if inTree then
    pure true
  else
    let pathN ← treePathM T_N a b
    let hEdges ← filterPairsM (fun u₁ u₂ : Fin h ↦ decide (H.Adj u₁ u₂))
    let pArr := pathN.toArray
    anyListM (fun e : Fin h × Fin h ↦
      let H' := deleteEdge H e.1 e.2
      anyListM (fun j : Fin (pathN.length - 1) ↦ do
        let y₁ := pArr.getD j.val a
        let y₂ := pArr.getD (j.val + 1) b
        let T' := deleteEdge T_N y₁ y₂
        let b1 ← rootedTreeEmbedM H' e.1 T' a
        if b1 then rootedTreeEmbedM H' e.2 T' b else pure false)
        (List.finRange (pathN.length - 1))) hEdges

/-- Decides `H ⊑ N` when both `H = T_H ∪ {s(u₁, u₂)}` and `N = T_N ∪ {s(a, b)}` are unicyclic. -/
private def decideUnicyclicInUnicyclicM {h k : ℕ}
    (H T_H : SimpleGraph (Fin h)) [DecidableRel H.Adj] [DecidableRel T_H.Adj] (u₁ u₂ : Fin h)
    (N T_N : SimpleGraph (Fin k)) [DecidableRel N.Adj] [DecidableRel T_N.Adj] (a b : Fin k) :
    TimeM ℕ Bool := do
  let cycH ← treePathM T_H u₁ u₂
  let cycN ← treePathM T_N a b
  TimeM.tick 1
  if _hL : cycH.length = cycN.length ∧ 3 ≤ cycH.length then
    let L := cycH.length
    let posH ← buildPosM cycH
    let posN ← buildPosM cycN
    let H_hang := deleteCycleOfPos H L posH
    let N_hang := deleteCycleOfPos N L posN
    let cHArr := cycH.toArray
    let cNArr := cycN.toArray
    anyListM (fun shift : Fin L ↦
      anyListM (fun rev : Bool ↦
        allListM (fun j : Fin L ↦
          let x := cHArr.getD j.val u₁
          let y := cNArr.getD (rotIdx L shift.val rev j.val) a
          rootedTreeEmbedM H_hang x N_hang y) (List.finRange L)) [false, true])
      (List.finRange L)
  else
    pure false

/-- Computable deterministic decider for `H ⊑ N` on connected pattern `H` and connected host `N`
with `|E(N)| ≤ |V(N)|` (trees and unicyclic graphs). -/
def decideSmallExcessSubgraphM {h k : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (N : SimpleGraph (Fin k)) [DecidableRel N.Adj] : TimeM ℕ Bool :=
  if hh : h = 0 then
    TimeM.tick 1 *> pure true
  else if hk : k = 0 then
    TimeM.tick 1 *> pure false
  else do
    let rH : Fin h := ⟨0, by omega⟩
    let rN : Fin k := ⟨0, by omega⟩
    let decompH ← bfsTreeDecompM H rH
    let decompN ← bfsTreeDecompM N rN
    let T_H := treeOfPar H decompH.1
    let T_N := treeOfPar N decompN.1
    match decompH.2, decompN.2 with
    | [], [] =>
      anyListM (fun x : Fin k ↦ rootedTreeEmbedM H rH T_N x) (List.finRange k)
    | [], [(a, b)] =>
      decideTreeInUnicyclicM H rH T_N a b
    | [(u₁, u₂)], [(a, b)] =>
      decideUnicyclicInUnicyclicM H T_H u₁ u₂ N T_N a b
    | _, _ =>
      TimeM.tick 1 *> pure false

/-! ### 2. Correctness Proofs -/

private lemma rootedTreeEmbedM_connected_iff {h k : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (rH : Fin h)
    (T : SimpleGraph (Fin k)) [DecidableRel T.Adj]
    (hH : H.IsTree) (hT : T.IsTree) :
    (∃ x : Fin k, (rootedTreeEmbedM H rH T x).ret = true) ↔ H ⊑ T := by
  rw [SimpleGraph.isContained_iff_exists_le_comap]
  constructor
  · rintro ⟨x, hx⟩
    rw [rootedTreeEmbedM_correct H rH T x
      (fun _ _ c hc ↦ hH.2 c hc) (fun _ _ c hc ↦ hT.2 c hc)] at hx
    obtain ⟨φ, _, hφ_adj⟩ := hx
    refine ⟨⟨fun u ↦ (φ ⟨u, hH.1 rH u⟩).1, fun a b heq ↦ ?_⟩, fun u v huv ↦
      hφ_adj ⟨u, hH.1 rH u⟩ ⟨v, hH.1 rH v⟩ huv⟩
    have h1 : (⟨a, hH.1 rH a⟩ : {u // H.Reachable rH u}) = ⟨b, hH.1 rH b⟩ :=
      φ.injective (Subtype.ext heq)
    exact congrArg Subtype.val h1
  · rintro ⟨φ, hφ⟩
    refine ⟨φ rH, ?_⟩
    rw [rootedTreeEmbedM_correct H rH T (φ rH)
      (fun _ _ c hc ↦ hH.2 c hc) (fun _ _ c hc ↦ hT.2 c hc)]
    refine ⟨⟨fun u ↦ ⟨φ u.1, hT.1 (φ rH) (φ u.1)⟩, fun a b heq ↦ ?_⟩,
      Subtype.ext rfl, fun a b hab ↦ hφ hab⟩
    exact Subtype.ext (φ.injective (congrArg Subtype.val heq))

private lemma isAcyclic_of_le {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    (hH : H.IsAcyclic) : G.IsAcyclic :=
  fun _ w hw ↦ hH (w.map (SimpleGraph.Hom.ofLE hle)) (hw.map Function.injective_id)

private lemma decideTreeInUnicyclicM_correct {h k : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (rH : Fin h)
    (N T_N : SimpleGraph (Fin k)) [DecidableRel T_N.Adj]
    (hH : H.IsTree) (hTN : T_N.IsTree)
    {a b : Fin k} (hab_N : N.Adj a b)
    (hN_eq : ∀ x y : Fin k, N.Adj x y ↔ T_N.Adj x y ∨ s(x, y) = s(a, b)) :
    (decideTreeInUnicyclicM H rH T_N a b).ret = true ↔ H ⊑ N := by
  have hTN_le : T_N ≤ N := fun x y h ↦ (hN_eq x y).mpr (Or.inl h)
  obtain ⟨pN, hpN_path, hpN_supp, _⟩ := treePathM_spec T_N hTN.1 a b
  let pathN := (treePathM T_N a b).ret
  have hpath_len_pos : 1 ≤ pathN.length := by
    dsimp only [pathN]; rw [← hpN_supp, Walk.length_support]; omega
  have hpN_get : ∀ i : ℕ, (hi : i < pathN.length) →
      pathN.toArray.getD i a = pN.getVert i ∧ pathN.toArray.getD i b = pN.getVert i := by
    intro i hi
    have hi' : i < pathN.toArray.size := by simpa using hi
    have hi_le : i ≤ pN.length := by
      dsimp only [pathN] at hi; rw [← hpN_supp, Walk.length_support] at hi; omega
    constructor <;>
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi']
      simp only [Option.getD_some, List.getElem_toArray]
      have h1 : pathN[i]'hi = pN.support[i]'(by rw [hpN_supp]; exact hi) := by
        simp [pathN, hpN_supp]
      rw [h1, ← Walk.getVert_eq_support_getElem pN hi_le]
  simp only [decideTreeInUnicyclicM, TimeM.ret_bind]
  by_cases hinT :
      (anyListM (fun x : Fin k ↦ rootedTreeEmbedM H rH T_N x) (List.finRange k)).ret = true
  · simp only [hinT, ↓reduceIte, TimeM.ret_pure, true_iff]
    rw [anyListM_ret] at hinT
    obtain ⟨x, _, hx⟩ := hinT
    have hsubT : H ⊑ T_N := (rootedTreeEmbedM_connected_iff H rH T_N hH hTN).mp ⟨x, hx⟩
    exact hsubT.trans (SimpleGraph.isContained_iff_exists_le_comap.mpr
      ⟨Function.Embedding.refl _, hTN_le⟩)
  · have hfalse : (anyListM (fun x : Fin k ↦ rootedTreeEmbedM H rH T_N x)
        (List.finRange k)).ret = false := Bool.eq_false_iff.mpr hinT
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, anyListM_ret, filterPairsM_mem,
      decide_eq_true_eq, List.mem_finRange, true_and, TimeM.ret_bind]
    have hnot_in_T : ¬ (H ⊑ T_N) := by
      intro hsub
      obtain ⟨x, hx⟩ := (rootedTreeEmbedM_connected_iff H rH T_N hH hTN).mpr hsub
      exact hinT ((anyListM_ret _ _).mpr ⟨x, List.mem_finRange x, hx⟩)
    constructor
    · rintro ⟨⟨u₁, u₂⟩, hu, j, hj⟩
      let y₁ := pathN.toArray.getD j.val a
      let y₂ := pathN.toArray.getD (j.val + 1) b
      let H' := deleteEdge H u₁ u₂
      let T' := deleteEdge T_N y₁ y₂
      have hj' : (if (rootedTreeEmbedM H' u₁ T' a).ret = true then
          rootedTreeEmbedM H' u₂ T' b else pure false).ret = true := by
        simpa [H', T', y₁, y₂, pathN, Array.getD_eq_getD_getElem?] using hj
      have hb1 : (rootedTreeEmbedM H' u₁ T' a).ret = true := by
        cases h1 : (rootedTreeEmbedM H' u₁ T' a).ret
        · simp [h1] at hj'
        · rfl
      have hb2 : (rootedTreeEmbedM H' u₂ T' b).ret = true := by
        simpa [hb1] using hj'
      have hH'_acyc : H'.IsAcyclic := isAcyclic_of_le (deleteEdge_le H u₁ u₂) hH.2
      have hT'_acyc : T'.IsAcyclic := isAcyclic_of_le (deleteEdge_le T_N y₁ y₂) hTN.2
      rw [rootedTreeEmbedM_correct H' u₁ T' a (fun _ _ c hc ↦ hH'_acyc c hc)
        (fun _ _ c hc ↦ hT'_acyc c hc)] at hb1
      rw [rootedTreeEmbedM_correct H' u₂ T' b (fun _ _ c hc ↦ hH'_acyc c hc)
        (fun _ _ c hc ↦ hT'_acyc c hc)] at hb2
      obtain ⟨φ₁, hφ₁_r, hφ₁_adj⟩ := hb1
      obtain ⟨φ₂, hφ₂_r, hφ₂_adj⟩ := hb2
      obtain ⟨hH'_disj, hH'_cover⟩ := tree_deleteEdge_partition hH hu
      have hj_lt : j.val + 1 < pathN.length := by dsimp only [pathN]; omega
      have hy₁_eq : y₁ = pN.getVert j.val := (hpN_get j.val (by omega)).1
      have hy₂_eq : y₂ = pN.getVert (j.val + 1) := (hpN_get (j.val + 1) hj_lt).2
      have hlen_pN : pathN.length = pN.length + 1 := by
        dsimp only [pathN]; rw [← hpN_supp, Walk.length_support]
      have hj_len : j.val < pN.length := by omega
      have hT'_ab : ¬ T'.Reachable a b := by
        rintro ⟨w⟩
        let q := w.toPath
        let qT : T_N.Walk a b := q.1.map (SimpleGraph.Hom.ofLE (deleteEdge_le T_N y₁ y₂))
        have hqT_path : qT.IsPath := q.2.map (f := SimpleGraph.Hom.ofLE (deleteEdge_le T_N y₁ y₂))
          Function.injective_id
        have hsub : Subsingleton (T_N.Path a b) := hTN.2.subsingleton_path a b
        have hweq : qT = pN := congrArg Subtype.val
          (Subsingleton.elim (⟨qT, hqT_path⟩ : T_N.Path a b) ⟨pN, hpN_path⟩)
        have he_in : s(y₁, y₂) ∈ qT.edges := by
          rw [hweq, hy₁_eq, hy₂_eq]
          have hidx : j.val < pN.edges.length := by rw [Walk.length_edges]; exact hj_len
          rw [← Walk.getElem_edges hidx]
          exact List.getElem_mem hidx
        rw [Walk.edges_map, List.mem_map] at he_in
        obtain ⟨e, he_q, heq⟩ := he_in
        have he_eq : e = s(y₁, y₂) := by simpa using heq
        exact ((deleteEdge_adj_iff T_N y₁ y₂ y₁ y₂).mp
          (q.1.adj_of_mem_edges (he_eq ▸ he_q))).2 rfl
      classical
      let φFun (x : Fin h) : Fin k :=
        if hx : H'.Reachable u₁ x then (φ₁ ⟨x, hx⟩).1
        else (φ₂ ⟨x, (hH'_cover x).resolve_left hx⟩).1
      have hφ_inj : Function.Injective φFun := by
        intro x₁ x₂ heq
        by_cases h1 : H'.Reachable u₁ x₁ <;> by_cases h2 : H'.Reachable u₁ x₂
        · simp only [φFun, h1, h2, ↓reduceDIte] at heq
          have hsub := φ₁.injective (Subtype.ext heq)
          exact congrArg (fun z : {u // H'.Reachable u₁ u} ↦ z.1) hsub
        · exfalso
          simp only [φFun, h1, h2, ↓reduceDIte] at heq
          have hr1 := (φ₁ ⟨x₁, h1⟩).2
          have hr2 := (φ₂ ⟨x₂, (hH'_cover x₂).resolve_left h2⟩).2
          rw [← heq] at hr2
          exact hT'_ab (hr1.trans hr2.symm)
        · exfalso
          simp only [φFun, h1, h2, ↓reduceDIte] at heq
          have hr1 := (φ₁ ⟨x₂, h2⟩).2
          have hr2 := (φ₂ ⟨x₁, (hH'_cover x₁).resolve_left h1⟩).2
          rw [heq] at hr2
          exact hT'_ab (hr1.trans hr2.symm)
        · simp only [φFun, h1, h2, ↓reduceDIte] at heq
          have hsub := φ₂.injective (Subtype.ext heq)
          exact congrArg (fun z : {u // H'.Reachable u₂ u} ↦ z.1) hsub
      rw [SimpleGraph.isContained_iff_exists_le_comap]
      refine ⟨⟨φFun, hφ_inj⟩, fun x₁ x₂ hx ↦ ?_⟩
      change N.Adj (φFun x₁) (φFun x₂)
      by_cases he : s(x₁, x₂) = s(u₁, u₂)
      · have h1 : φFun u₁ = a := by
          simp only [φFun, Reachable.refl u₁, ↓reduceDIte]; exact congrArg Subtype.val hφ₁_r
        have h2 : φFun u₂ = b := by
          have hdisj : ¬ H'.Reachable u₁ u₂ := hH'_disj
          simp only [φFun, hdisj, ↓reduceDIte]; exact congrArg Subtype.val hφ₂_r
        rcases Sym2.eq_iff.mp he with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · rw [hx1, hx2, h1, h2]; exact hab_N
        · rw [hx1, hx2, h1, h2]; exact hab_N.symm
      · have hx' : H'.Adj x₁ x₂ := (deleteEdge_adj_iff H u₁ u₂ x₁ x₂).mpr ⟨hx, he⟩
        by_cases h1 : H'.Reachable u₁ x₁
        · have h2 : H'.Reachable u₁ x₂ := h1.trans (Adj.reachable hx')
          simp only [φFun, h1, h2, ↓reduceDIte]
          exact hTN_le (deleteEdge_le T_N y₁ y₂ (hφ₁_adj ⟨x₁, h1⟩ ⟨x₂, h2⟩ hx'))
        · have h2 : ¬ H'.Reachable u₁ x₂ := fun h ↦ h1 (h.trans (Adj.reachable hx'.symm))
          simp only [φFun, h1, h2, ↓reduceDIte]
          exact hTN_le (deleteEdge_le T_N y₁ y₂
            (hφ₂_adj ⟨x₁, (hH'_cover x₁).resolve_left h1⟩ ⟨x₂, (hH'_cover x₂).resolve_left h2⟩ hx'))
    · intro hsub
      rw [SimpleGraph.isContained_iff_exists_le_comap] at hsub
      obtain ⟨φ, hφ⟩ := hsub
      have huses : ∃ u₁ u₂ : Fin h, H.Adj u₁ u₂ ∧ φ u₁ = a ∧ φ u₂ = b := by
        by_contra hno
        push Not at hno
        apply hnot_in_T
        rw [SimpleGraph.isContained_iff_exists_le_comap]
        refine ⟨φ, fun x y hxy ↦ ?_⟩
        refine ((hN_eq (φ x) (φ y)).mp (hφ hxy)).resolve_right fun heq ↦ ?_
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hno x y hxy h1 h2
        · exact hno y x hxy.symm h2 h1
      obtain ⟨u₁, u₂, hu, hφu₁, hφu₂⟩ := huses
      let H' := deleteEdge H u₁ u₂
      obtain ⟨hH'_disj, _⟩ := tree_deleteEdge_partition hH hu
      have hφ_in_TN : ∀ x y : Fin h, H'.Adj x y → T_N.Adj (φ x) (φ y) := by
        intro x y hxy'
        obtain ⟨hxy, hne⟩ := (deleteEdge_adj_iff H u₁ u₂ x y).mp hxy'
        refine ((hN_eq (φ x) (φ y)).mp (hφ hxy)).resolve_right fun heq ↦ hne ?_
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [φ.injective (h1.trans hφu₁.symm), φ.injective (h2.trans hφu₂.symm)]
        · rw [φ.injective (h1.trans hφu₂.symm), φ.injective (h2.trans hφu₁.symm), Sym2.eq_swap]
      let S₁ : Set (Fin k) := {y | ∃ x : Fin h, H'.Reachable u₁ x ∧ φ x = y}
      have ha_S1 : a ∈ S₁ := ⟨u₁, Reachable.refl u₁, hφu₁⟩
      have hb_not_S1 : b ∉ S₁ := by
        rintro ⟨x, hx, hφx⟩
        have hxu₂ : x = u₂ := φ.injective (hφx.trans hφu₂.symm)
        exact hH'_disj (Eq.subst (motive := fun z ↦ H'.Reachable u₁ z) hxu₂ hx)
      have hpN_len_pos : 0 < pN.length := by
        cases hpd : pN with
        | nil => exact absurd rfl hab_N.ne
        | cons _ _ => simp
      have hex_j : ∃ j : ℕ, j < pN.length ∧ pN.getVert j ∈ S₁ ∧ pN.getVert (j + 1) ∉ S₁ := by
        classical
        let hit : Finset ℕ := (Finset.range (pN.length + 1)).filter fun i ↦ pN.getVert i ∈ S₁
        have h0_mem : 0 ∈ hit := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by simpa using ha_S1⟩
        let j := hit.max' ⟨0, h0_mem⟩
        have hj_mem : j ∈ hit := Finset.max'_mem hit ⟨0, h0_mem⟩
        have hj_lt_succ : j < pN.length + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
        have hj_S1 : pN.getVert j ∈ S₁ := (Finset.mem_filter.mp hj_mem).2
        have hj_ne : j ≠ pN.length := fun h ↦
          hb_not_S1 (by simpa [h, Walk.getVert_length] using hj_S1)
        refine ⟨j, by omega, hj_S1, fun hj1_S1 ↦ ?_⟩
        have hj1_mem : j + 1 ∈ hit := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hj1_S1⟩
        have hle := Finset.le_max' hit (j + 1) hj1_mem
        omega
      obtain ⟨j, hj_len, hj_S1, hj1_not_S1⟩ := hex_j
      have hj_fin : j < pathN.length - 1 := by
        dsimp only [pathN]; rw [← hpN_supp, Walk.length_support]; omega
      refine ⟨(u₁, u₂), hu, ⟨j, hj_fin⟩, ?_⟩
      let y₁ := pathN.toArray.getD j a
      let y₂ := pathN.toArray.getD (j + 1) b
      have hy₁ : y₁ = pN.getVert j := (hpN_get j (by omega)).1
      have hy₂ : y₂ = pN.getVert (j + 1) := (hpN_get (j + 1) (by omega)).2
      let T' := deleteEdge T_N y₁ y₂
      have hH'_acyc : H'.IsAcyclic := isAcyclic_of_le (deleteEdge_le H u₁ u₂) hH.2
      have hT'_acyc : T'.IsAcyclic := isAcyclic_of_le (deleteEdge_le T_N y₁ y₂) hTN.2
      have h1_reach : ∀ x : Fin h, H'.Reachable u₁ x → T'.Reachable a (φ x) := by
        intro x ⟨w⟩
        let hhom : H' →g T_N := ⟨φ, fun hadj ↦ hφ_in_TN _ _ hadj⟩
        let wT : T_N.Walk a (φ x) := (w.map hhom).copy hφu₁ rfl
        have htran : ∀ e ∈ wT.edges, e ∈ T'.edgeSet := by
          intro e he
          induction e using Sym2.ind with
          | _ p q =>
            rw [SimpleGraph.mem_edgeSet, deleteEdge_adj_iff]
            refine ⟨wT.adj_of_mem_edges he, fun heq ↦ ?_⟩
            have hy₂_on : y₂ ∈ wT.support := by
              rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact Walk.snd_mem_support_of_mem_edges wT he
              · exact Walk.fst_mem_support_of_mem_edges wT he
            rw [Walk.support_copy, Walk.support_map, List.mem_map] at hy₂_on
            obtain ⟨z, hz_w, hφz⟩ := hy₂_on
            exact hj1_not_S1 (hy₂ ▸ ⟨z, ⟨w.takeUntil z hz_w⟩, hφz⟩)
        exact ⟨wT.transfer T' htran⟩
      have h2_reach : ∀ x : Fin h, H'.Reachable u₂ x → T'.Reachable b (φ x) := by
        intro x ⟨w⟩
        let hhom : H' →g T_N := ⟨φ, fun hadj ↦ hφ_in_TN _ _ hadj⟩
        let wT : T_N.Walk b (φ x) := (w.map hhom).copy hφu₂ rfl
        have htran : ∀ e ∈ wT.edges, e ∈ T'.edgeSet := by
          intro e he
          induction e using Sym2.ind with
          | _ p q =>
            rw [SimpleGraph.mem_edgeSet, deleteEdge_adj_iff]
            refine ⟨wT.adj_of_mem_edges he, fun heq ↦ ?_⟩
            have hy₁_on : y₁ ∈ wT.support := by
              rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact Walk.fst_mem_support_of_mem_edges wT he
              · exact Walk.snd_mem_support_of_mem_edges wT he
            rw [Walk.support_copy, Walk.support_map, List.mem_map] at hy₁_on
            obtain ⟨z, hz_w, hφz⟩ := hy₁_on
            obtain ⟨z', hz', hφz'⟩ := hy₁ ▸ hj_S1
            have hzz' : z = z' := φ.injective (hφz.trans hφz'.symm)
            exact hH'_disj (hz'.trans (hzz' ▸ ⟨(w.takeUntil z hz_w).reverse⟩))
        exact ⟨wT.transfer T' htran⟩
      have hb1 : (rootedTreeEmbedM H' u₁ T' a).ret = true := by
        rw [rootedTreeEmbedM_correct H' u₁ T' a (fun _ _ c hc ↦ hH'_acyc c hc)
          (fun _ _ c hc ↦ hT'_acyc c hc)]
        refine ⟨⟨fun x ↦ ⟨φ x.1, h1_reach x.1 x.2⟩,
          fun x₁ x₂ h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h))⟩,
          Subtype.ext hφu₁, fun x₁ x₂ hx ↦
            (deleteEdge_adj_iff T_N y₁ y₂ _ _).mpr ⟨hφ_in_TN _ _ hx, fun heq ↦ ?_⟩⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h2, _⟩
        · exact hj1_not_S1 (hy₂ ▸ ⟨x₂.1, x₂.2, h2⟩)
        · exact hj1_not_S1 (hy₂ ▸ ⟨x₁.1, x₁.2, h2⟩)
      have hb2 : (rootedTreeEmbedM H' u₂ T' b).ret = true := by
        rw [rootedTreeEmbedM_correct H' u₂ T' b (fun _ _ c hc ↦ hH'_acyc c hc)
          (fun _ _ c hc ↦ hT'_acyc c hc)]
        refine ⟨⟨fun x ↦ ⟨φ x.1, h2_reach x.1 x.2⟩,
          fun x₁ x₂ h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h))⟩,
          Subtype.ext hφu₂, fun x₁ x₂ hx ↦
            (deleteEdge_adj_iff T_N y₁ y₂ _ _).mpr ⟨hφ_in_TN _ _ hx, fun heq ↦ ?_⟩⟩
        obtain ⟨z', hz', hφz'⟩ := hy₁ ▸ hj_S1
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h1⟩
        · have hxz : x₁.1 = z' := φ.injective (h1.trans hφz'.symm)
          exact hH'_disj (hz'.trans (Eq.subst (motive := fun z ↦ H'.Reachable z u₂) hxz x₁.2.symm))
        · have hxz : x₂.1 = z' := φ.injective (h1.trans hφz'.symm)
          exact hH'_disj (hz'.trans (Eq.subst (motive := fun z ↦ H'.Reachable z u₂) hxz x₂.2.symm))
      have hb1' : (rootedTreeEmbedM (deleteEdge H u₁ u₂) u₁
          (deleteEdge T_N ((treePathM T_N a b).ret[j]?.getD a)
            ((treePathM T_N a b).ret[j + 1]?.getD b)) a).ret = true := by
        simpa [y₁, y₂, H', T', pathN, Array.getD_eq_getD_getElem?] using hb1
      have hb2' : (rootedTreeEmbedM (deleteEdge H u₁ u₂) u₂
          (deleteEdge T_N ((treePathM T_N a b).ret[j]?.getD a)
            ((treePathM T_N a b).ret[j + 1]?.getD b)) b).ret = true := by
        simpa [y₁, y₂, H', T', pathN, Array.getD_eq_getD_getElem?] using hb2
      simpa [Array.getD_eq_getD_getElem?, hb1'] using hb2'

private lemma decideUnicyclicInUnicyclicM_correct {h k : ℕ}
    (H T_H : SimpleGraph (Fin h)) [DecidableRel H.Adj] [DecidableRel T_H.Adj]
    (hTH : T_H.IsTree) {u₁ u₂ : Fin h} (hu_H : H.Adj u₁ u₂) (hu_nTH : ¬ T_H.Adj u₁ u₂)
    (hH_eq : ∀ x y : Fin h, H.Adj x y ↔ T_H.Adj x y ∨ s(x, y) = s(u₁, u₂))
    (N T_N : SimpleGraph (Fin k)) [DecidableRel N.Adj] [DecidableRel T_N.Adj]
    (hTN : T_N.IsTree) {a b : Fin k} (hab_N : N.Adj a b) (hab_nTN : ¬ T_N.Adj a b)
    (hN_eq : ∀ x y : Fin k, N.Adj x y ↔ T_N.Adj x y ∨ s(x, y) = s(a, b)) :
    (decideUnicyclicInUnicyclicM H T_H u₁ u₂ N T_N a b).ret = true ↔ H ⊑ N := by
  have hTH_le : T_H ≤ H := fun x y h ↦ (hH_eq x y).mpr (Or.inl h)
  have hTN_le : T_N ≤ N := fun x y h ↦ (hN_eq x y).mpr (Or.inl h)
  obtain ⟨pH, hpH_path, hpH_supp, _⟩ := treePathM_spec T_H hTH.1 u₁ u₂
  obtain ⟨pN, hpN_path, hpN_supp, _⟩ := treePathM_spec T_N hTN.1 a b
  let cycH := (treePathM T_H u₁ u₂).ret
  let cycN := (treePathM T_N a b).ret
  have hndH : cycH.Nodup := by simpa [cycH, ← hpH_supp] using hpH_path.support_nodup
  have hndN : cycN.Nodup := by simpa [cycN, ← hpN_supp] using hpN_path.support_nodup
  let posH := (buildPosM cycH).ret
  let posN := (buildPosM cycN).ret
  have hposH : ∀ u i, posH u = some i ↔ ∃ hi : i < pH.support.length, pH.support[i] = u := by
    intro u i; simpa [posH, cycH, hpH_supp] using buildPosM_ret_iff hndH u i
  have hposN : ∀ v i, posN v = some i ↔ ∃ hi : i < pN.support.length, pN.support[i] = v := by
    intro v i; simpa [posN, cycN, hpN_supp] using buildPosM_ret_iff hndN v i
  obtain ⟨hLH3, hHhang_le, hHhang_disj, hHhang_cover⟩ :=
    unicyclic_hang_partition hTH hu_H hu_nTH hH_eq hpH_path hposH
  obtain ⟨hLN3, hNhang_le, hNhang_disj, _⟩ :=
    unicyclic_hang_partition hTN hab_N hab_nTN hN_eq hpN_path hposN
  have hLH_eq : cycH.length = pH.support.length := by simp [cycH, hpH_supp]
  have hLN_eq : cycN.length = pN.support.length := by simp [cycN, hpN_supp]
  obtain ⟨cH, hcH, hcH_edges⟩ := unicyclic_exists_cycle hTH_le hu_H hu_nTH hpH_path
  obtain ⟨cN, hcN, hcN_edges⟩ := unicyclic_exists_cycle hTN_le hab_N hab_nTN hpN_path
  have hcH_edge_iff := cycle_edge_iff_isCycleEdgePos hu_H hu_nTH hpH_path hcH_edges hposH
  have hcN_edge_iff := cycle_edge_iff_isCycleEdgePos hab_N hab_nTN hpN_path hcN_edges hposN
  simp only [decideUnicyclicInUnicyclicM, TimeM.ret_bind]
  split_ifs with hcond'
  · have hcond : cycH.length = cycN.length ∧ 3 ≤ cycH.length := hcond'
    simp only [TimeM.ret_bind, anyListM_ret, allListM_ret, List.mem_finRange,
      List.mem_cons, List.not_mem_nil, or_false, true_and]
    have hL_eq : pH.support.length = pN.support.length := by omega
    let H_hang := deleteCycleOfPos H cycH.length posH
    let N_hang := deleteCycleOfPos N cycH.length posN
    have hHhang_acyc : H_hang.IsAcyclic :=
      isAcyclic_of_le (by simpa [H_hang, hLH_eq] using hHhang_le) hTH.2
    have hNhang_acyc : N_hang.IsAcyclic :=
      isAcyclic_of_le (by simpa [N_hang, hcond.1, hLN_eq] using hNhang_le) hTN.2
    have hcH_get : ∀ j : Fin cycH.length,
        cycH.toArray.getD j.val u₁ = pH.support[j.val]'(by omega) := by
      intro j
      have hj : j.val < cycH.toArray.size := by simp [j.isLt]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]
      simp [cycH, hpH_supp]
    have hcN_get : ∀ r : ℕ, (hr : r < cycH.length) →
        cycN.toArray.getD r a = pN.support[r]'(by omega) := by
      intro r hr
      have hr' : r < cycN.toArray.size := by simp; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr']
      simp [cycN, hpN_supp]
    constructor
    · rintro ⟨shift, rev, _, hall⟩
      have hEmbed : ∀ j : Fin pH.support.length,
          ∃ φj : {u : Fin h // H_hang.Reachable pH.support[j] u} ↪
                 {v : Fin k // N_hang.Reachable
                   (pN.support[rotIdx pH.support.length shift.val rev j.val]'(by
                     have := rotIdx_lt (by omega : 0 < pH.support.length) shift.val rev j.val
                     omega)) v},
            φj ⟨pH.support[j], Reachable.refl _⟩ = ⟨_, Reachable.refl _⟩ ∧
            ∀ x y, H_hang.Adj x.1 y.1 → N_hang.Adj (φj x).1 (φj y).1 := by
        intro j
        have hj_cyc : j.val < (treePathM T_H u₁ u₂).ret.length := by
          dsimp only [cycH] at hLH_eq; omega
        have hj := hall ⟨j.val, hj_cyc⟩
        have hj' : (rootedTreeEmbedM H_hang (cycH.toArray.getD j.val u₁) N_hang
            (cycN.toArray.getD (rotIdx cycH.length shift.val rev j.val) a)).ret = true := by
          simpa [H_hang, N_hang, cycH, cycN, posH, posN, Array.getD_eq_getD_getElem?] using hj
        rw [hcH_get ⟨j.val, by omega⟩,
          hcN_get _ (rotIdx_lt (by omega) shift.val rev j.val)] at hj'
        rw [rootedTreeEmbedM_correct H_hang _ N_hang _
          (fun _ _ c hc ↦ hHhang_acyc c hc) (fun _ _ c hc ↦ hNhang_acyc c hc)] at hj'
        have hcast : ∀ (L₁ L₂ : ℕ) (_ : L₁ = L₂)
            (h1 : rotIdx L₁ shift.val rev j.val < pN.support.length)
            (h2 : rotIdx L₂ shift.val rev j.val < pN.support.length),
            (∃ φ : {u : Fin h // H_hang.Reachable pH.support[j] u} ↪
                {v : Fin k // N_hang.Reachable (pN.support[rotIdx L₁ shift.val rev j.val]'h1) v},
              φ ⟨pH.support[j], Reachable.refl _⟩ = ⟨_, Reachable.refl _⟩ ∧
              ∀ x y, H_hang.Adj x.1 y.1 → N_hang.Adj (φ x).1 (φ y).1) →
            (∃ φ : {u : Fin h // H_hang.Reachable pH.support[j] u} ↪
                {v : Fin k // N_hang.Reachable (pN.support[rotIdx L₂ shift.val rev j.val]'h2) v},
              φ ⟨pH.support[j], Reachable.refl _⟩ = ⟨_, Reachable.refl _⟩ ∧
              ∀ x y, H_hang.Adj x.1 y.1 → N_hang.Adj (φ x).1 (φ y).1) := by
          rintro L₁ _ rfl _ _ h; exact h
        exact hcast cycH.length pH.support.length hLH_eq _ _ hj'
      choose φj hφj_r hφj_adj using hEmbed
      classical
      have hcov : ∀ x : Fin h, ∃ j : Fin pH.support.length, H_hang.Reachable pH.support[j] x := by
        simpa [H_hang, hLH_eq] using hHhang_cover
      let idxH (x : Fin h) : Fin pH.support.length := (hcov x).choose
      have hidxH_reach : ∀ x : Fin h, H_hang.Reachable pH.support[idxH x] x :=
        fun x ↦ (hcov x).choose_spec
      have hidxH_eq : ∀ (x : Fin h) (j : Fin pH.support.length),
          H_hang.Reachable pH.support[j] x → idxH x = j := by
        intro x j hj
        by_contra hne
        have hdisj : ¬ H_hang.Reachable pH.support[idxH x] pH.support[j] := by
          simpa [H_hang, hLH_eq] using hHhang_disj (idxH x) j hne
        exact hdisj ((hidxH_reach x).trans hj.symm)
      have hφj_cast : ∀ (x : Fin h) (j₁ j₂ : Fin pH.support.length) (_ : j₁ = j₂)
          (hr₁ : H_hang.Reachable pH.support[j₁] x) (hr₂ : H_hang.Reachable pH.support[j₂] x),
          (φj j₁ ⟨x, hr₁⟩).1 = (φj j₂ ⟨x, hr₂⟩).1 := by
        rintro x j₁ _ rfl _ _; rfl
      let φFun (x : Fin h) : Fin k := (φj (idxH x) ⟨x, hidxH_reach x⟩).1
      have hφ_inj : Function.Injective φFun := by
        intro x₁ x₂ heq
        by_cases hjeq : idxH x₁ = idxH x₂
        · have hsub_eq : (φj (idxH x₁) ⟨x₁, hidxH_reach x₁⟩).1 =
              (φj (idxH x₁) ⟨x₂, hjeq ▸ hidxH_reach x₂⟩).1 :=
            heq.trans (hφj_cast x₂ (idxH x₂) (idxH x₁) hjeq.symm _ _)
          have hpair := (φj (idxH x₁)).injective (Subtype.ext hsub_eq)
          exact congrArg (fun z : {u // H_hang.Reachable pH.support[idxH x₁] u} ↦ z.1) hpair
        · exfalso
          let r₁ : Fin pN.support.length :=
            ⟨rotIdx pH.support.length shift.val rev (idxH x₁).val, by
              have := rotIdx_lt (by omega : 0 < pH.support.length) shift.val rev (idxH x₁).val
              omega⟩
          let r₂ : Fin pN.support.length :=
            ⟨rotIdx pH.support.length shift.val rev (idxH x₂).val, by
              have := rotIdx_lt (by omega : 0 < pH.support.length) shift.val rev (idxH x₂).val
              omega⟩
          have hr_ne : r₁ ≠ r₂ := fun h ↦ hjeq (Fin.ext (rotIdx_inj (by omega) shift.val rev
            (idxH x₁).isLt (idxH x₂).isLt (congrArg Fin.val h)))
          have h1 := (φj (idxH x₁) ⟨x₁, hidxH_reach x₁⟩).2
          have h2 := (φj (idxH x₂) ⟨x₂, hidxH_reach x₂⟩).2
          dsimp only [φFun] at heq
          rw [← heq] at h2
          have hdisj : ¬ N_hang.Reachable pN.support[r₁] pN.support[r₂] := by
            simpa [N_hang, hcond.1, hLN_eq] using hNhang_disj r₁ r₂ hr_ne
          exact hdisj (h1.trans h2.symm)
      rw [SimpleGraph.isContained_iff_exists_le_comap]
      refine ⟨⟨φFun, hφ_inj⟩, fun x₁ x₂ hx ↦ ?_⟩
      change N.Adj (φFun x₁) (φFun x₂)
      by_cases hce : isCycleEdgePos pH.support.length posH x₁ x₂ = true
      · obtain ⟨i₁, i₂, hpx1, hpx2, hce'⟩ := (isCycleEdgePos_eq_true_iff _ _ _ _).mp hce
        obtain ⟨hi₁, rfl⟩ := (hposH x₁ i₁).mp hpx1
        obtain ⟨hi₂, rfl⟩ := (hposH x₂ i₂).mp hpx2
        have hj1 : idxH pH.support[i₁] = ⟨i₁, hi₁⟩ :=
          hidxH_eq _ ⟨i₁, hi₁⟩ (Reachable.refl _)
        have hj2 : idxH pH.support[i₂] = ⟨i₂, hi₂⟩ :=
          hidxH_eq _ ⟨i₂, hi₂⟩ (Reachable.refl _)
        have hval1 : φFun pH.support[i₁] =
            pN.support[rotIdx pH.support.length shift.val rev i₁]'(by
              have := rotIdx_lt (by omega : 0 < pH.support.length) shift.val rev i₁; omega) := by
          dsimp only [φFun]
          have htmp : ∀ j (hj : j = ⟨i₁, hi₁⟩)
              (hr : H_hang.Reachable pH.support[j] pH.support[i₁]),
              (φj j ⟨pH.support[i₁], hr⟩).1 =
                pN.support[rotIdx pH.support.length shift.val rev i₁]'(by
                  have := rotIdx_lt (by omega : 0 < pH.support.length) shift.val rev i₁
                  omega) := by
            rintro _ rfl _; exact congrArg Subtype.val (hφj_r ⟨i₁, hi₁⟩)
          exact htmp (idxH pH.support[i₁]) hj1 (hidxH_reach _)
        have hval2 : φFun pH.support[i₂] =
            pN.support[rotIdx pH.support.length shift.val rev i₂]'(by
              have := rotIdx_lt (by omega : 0 < pH.support.length) shift.val rev i₂; omega) := by
          dsimp only [φFun]
          have htmp : ∀ j (hj : j = ⟨i₂, hi₂⟩)
              (hr : H_hang.Reachable pH.support[j] pH.support[i₂]),
              (φj j ⟨pH.support[i₂], hr⟩).1 =
                pN.support[rotIdx pH.support.length shift.val rev i₂]'(by
                  have := rotIdx_lt (by omega : 0 < pH.support.length) shift.val rev i₂
                  omega) := by
            rintro _ rfl _; exact congrArg Subtype.val (hφj_r ⟨i₂, hi₂⟩)
          exact htmp (idxH pH.support[i₂]) hj2 (hidxH_reach _)
        rw [hval1, hval2]
        have hadj_rot : isCycleEdgePos pN.support.length posN
            (pN.support[rotIdx pH.support.length shift.val rev i₁]'(by
              have := rotIdx_lt (by omega : 0 < pH.support.length) shift.val rev i₁; omega))
            (pN.support[rotIdx pH.support.length shift.val rev i₂]'(by
              have := rotIdx_lt (by omega : 0 < pH.support.length) shift.val rev i₂; omega)) =
            true := by
          rw [isCycleEdgePos_eq_true_iff]
          have hr1_lt := rotIdx_lt (by omega : 0 < pH.support.length) shift.val rev i₁
          have hr2_lt := rotIdx_lt (by omega : 0 < pH.support.length) shift.val rev i₂
          refine ⟨rotIdx pH.support.length shift.val rev i₁,
            rotIdx pH.support.length shift.val rev i₂,
            (hposN _ _).mpr ⟨by omega, rfl⟩, (hposN _ _).mpr ⟨by omega, rfl⟩, ?_⟩
          rw [← hL_eq]
          rcases hce' with h12 | h21
          · rw [← h12]; exact rotIdx_adj hLH3 shift.val rev hi₁
          · rw [← h21]; exact (rotIdx_adj hLH3 shift.val rev hi₂).symm
        exact cN.adj_of_mem_edges ((hcN_edge_iff _ _).mpr hadj_rot)
      · have hx_hang : H_hang.Adj x₁ x₂ := (deleteCycleOfPos_adj_iff H _ posH x₁ x₂).mpr ⟨hx, by
          have : isCycleEdgePos pH.support.length posH x₁ x₂ = false := Bool.eq_false_iff.mpr hce
          simpa [hLH_eq] using this⟩
        have hjeq : idxH x₁ = idxH x₂ :=
          (hidxH_eq x₂ (idxH x₁) ((hidxH_reach x₁).trans (Adj.reachable hx_hang))).symm
        have h2eq : (φj (idxH x₂) ⟨x₂, hidxH_reach x₂⟩).1 =
            (φj (idxH x₁) ⟨x₂, hjeq ▸ hidxH_reach x₂⟩).1 :=
          hφj_cast x₂ (idxH x₂) (idxH x₁) hjeq.symm _ _
        dsimp only [φFun]
        rw [h2eq]
        exact ((deleteCycleOfPos_adj_iff N _ posN _ _).mp
          (hφj_adj (idxH x₁) ⟨x₁, hidxH_reach x₁⟩ ⟨x₂, hjeq ▸ hidxH_reach x₂⟩ hx_hang)).1
    · intro hsub
      rw [SimpleGraph.isContained_iff_exists_le_comap] at hsub
      obtain ⟨φ, hφ⟩ := hsub
      let homφ : H →g N := ⟨φ, fun hadj ↦ hφ hadj⟩
      have hφcH_cyc : (cH.map homφ).IsCycle := hcH.map φ.injective
      have hφcH_edges : ∀ e, e ∈ (cH.map homφ).edges ↔ e ∈ cN.edges := fun e ↦ by
        rw [unicyclic_cycle_edges_eq hTN hab_N hN_eq hpN_path hφcH_cyc e, hcN_edges e]
      have hmap_cyc_iff : ∀ x y : Fin h,
          isCycleEdgePos pH.support.length posH x y = true →
          isCycleEdgePos pN.support.length posN (φ x) (φ y) = true := by
        intro x y hxy
        rw [← hcN_edge_iff, ← hφcH_edges, Walk.edges_map]
        exact List.mem_map.mpr ⟨s(x, y), (hcH_edge_iff x y).mpr hxy, rfl⟩
      have hmap_noncyc : ∀ x y : Fin h, H.Adj x y →
          isCycleEdgePos pH.support.length posH x y = false →
          isCycleEdgePos pN.support.length posN (φ x) (φ y) = false := by
        intro x y _ hfalse
        rw [Bool.eq_false_iff, ne_eq, ← hcN_edge_iff, ← hφcH_edges, Walk.edges_map, List.mem_map]
        rintro ⟨e, he_cH, he_map⟩
        have he_eq : e = s(x, y) := Sym2.map.injective φ.injective he_map
        rw [he_eq, hcH_edge_iff, hfalse] at he_cH
        exact Bool.noConfusion he_cH
      have hmap_in_cycN : ∀ j : Fin pH.support.length, ∃ r : Fin pN.support.length,
          φ pH.support[j] = pN.support[r] := by
        intro j
        have hstep : isCycleEdgePos pH.support.length posH pH.support[j]
            (pH.support[(j.val + 1) % pH.support.length]'(Nat.mod_lt _ (by omega))) = true := by
          rw [isCycleEdgePos_eq_true_iff]
          exact ⟨j.val, (j.val + 1) % pH.support.length,
            (hposH _ j.val).mpr ⟨j.isLt, rfl⟩,
            (hposH _ _).mpr ⟨Nat.mod_lt _ (by omega), rfl⟩, Or.inl rfl⟩
        have hN := hmap_cyc_iff _ _ hstep
        obtain ⟨r, _, hpx, _, _⟩ := (isCycleEdgePos_eq_true_iff _ _ _ _).mp hN
        obtain ⟨hr, heq⟩ := (hposN _ r).mp hpx
        exact ⟨⟨r, hr⟩, heq.symm⟩
      choose π hπ using hmap_in_cycN
      have hπ_inj : Function.Injective π := by
        intro j₁ j₂ heq
        have h1 : φ pH.support[j₁] = φ pH.support[j₂] := by rw [hπ j₁, hπ j₂, heq]
        exact Fin.ext ((List.Nodup.getElem_inj_iff hpH_path.support_nodup).mp (φ.injective h1))
      have hπ_adj : ∀ j : Fin pH.support.length,
          ((π j).val + 1) % pH.support.length =
            (π ⟨(j.val + 1) % pH.support.length, Nat.mod_lt _ (by omega)⟩).val ∨
          ((π ⟨(j.val + 1) % pH.support.length, Nat.mod_lt _ (by omega)⟩).val + 1) %
            pH.support.length = (π j).val := by
        intro j
        have hstep : isCycleEdgePos pH.support.length posH pH.support[j]
            (pH.support[(j.val + 1) % pH.support.length]'(Nat.mod_lt _ (by omega))) = true := by
          rw [isCycleEdgePos_eq_true_iff]
          exact ⟨j.val, (j.val + 1) % pH.support.length,
            (hposH _ j.val).mpr ⟨j.isLt, rfl⟩,
            (hposH _ _).mpr ⟨Nat.mod_lt _ (by omega), rfl⟩, Or.inl rfl⟩
        have hN := hmap_cyc_iff _ _ hstep
        have hπ_next : φ (pH.support[(j.val + 1) % pH.support.length]'(Nat.mod_lt _ (by omega))) =
            pN.support[π ⟨(j.val + 1) % pH.support.length, Nat.mod_lt _ (by omega)⟩] :=
          hπ ⟨(j.val + 1) % pH.support.length, Nat.mod_lt _ (by omega)⟩
        rw [hπ j, hπ_next] at hN
        obtain ⟨i₁, i₂, hi₁, hi₂, hadj⟩ := (isCycleEdgePos_eq_true_iff _ _ _ _).mp hN
        have heq1 : i₁ = (π j).val := by
          have := ((hposN _ (π j).val).mpr ⟨(π j).isLt, rfl⟩).symm.trans hi₁
          exact (Option.some.inj this).symm
        have heq2 : i₂ = (π ⟨(j.val + 1) % pH.support.length, Nat.mod_lt _ (by omega)⟩).val := by
          have := ((hposN _ _).mpr ⟨(π _).isLt, rfl⟩).symm.trans hi₂
          exact (Option.some.inj this).symm
        have hmod_eq : ∀ x : ℕ, x % pN.support.length = x % pH.support.length := fun x ↦ by
          rw [hL_eq]
        rw [heq1, heq2, hmod_eq, hmod_eq] at hadj
        exact hadj
      let shift := (π ⟨0, by omega⟩).val
      have hshift_lt : shift < cycH.length := by have := (π ⟨0, by omega⟩).isLt; omega
      have hstep0 := hπ_adj ⟨0, by omega⟩
      have h1_mod : (0 + 1) % pH.support.length = 1 := Nat.mod_eq_of_lt (by omega)
      have hfin1 : (⟨(0 + 1) % pH.support.length, Nat.mod_lt _ (by omega)⟩ :
          Fin pH.support.length) = ⟨1, by omega⟩ := Fin.ext h1_mod
      have hstep0' : (shift + 1) % pH.support.length = (π ⟨1, by omega⟩).val ∨
          ((π ⟨1, by omega⟩).val + 1) % pH.support.length = shift := by
        rw [hfin1] at hstep0
        exact hstep0
      have hmod_pred : ∀ {L x y : ℕ}, 1 ≤ L → x < L → y < L → (x + 1) % L = y →
          x = (y + L - 1) % L := by
        intro L x y hL hx hy hxy
        by_cases hxl : x + 1 < L
        · rw [Nat.mod_eq_of_lt hxl] at hxy
          have : y + L - 1 = x + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        · have hx1 : x + 1 = L := by omega
          rw [hx1, Nat.mod_self] at hxy
          rw [← hxy, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
          omega
      have hmod_succ_inj : ∀ {L x₁ x₂ : ℕ}, x₁ < L → x₂ < L →
          (x₁ + 1) % L = (x₂ + 1) % L → x₁ = x₂ := by
        intro L x₁ x₂ h1 h2 heq
        by_cases ha : x₁ + 1 < L <;> by_cases hb : x₂ + 1 < L
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq; omega
        · have hxb : x₂ + 1 = L := by omega
          rw [Nat.mod_eq_of_lt ha, hxb, Nat.mod_self] at heq; omega
        · have hxa : x₁ + 1 = L := by omega
          rw [hxa, Nat.mod_self, Nat.mod_eq_of_lt hb] at heq; omega
        · omega
      have hstep0_dir : (π ⟨1, by omega⟩).val = rotIdx pH.support.length shift false 1 ∨
          (π ⟨1, by omega⟩).val = rotIdx pH.support.length shift true 1 := by
        rcases hstep0' with h1 | h2
        · left; rw [rotIdx_false, h1]
        · right
          have h1lt : 1 < pH.support.length := by omega
          have hπ1_lt : (π ⟨1, by omega⟩).val < pH.support.length := by
            have := (π ⟨1, by omega⟩).isLt; omega
          have hsh_lt : shift < pH.support.length := by omega
          rw [rotIdx_true, Nat.mod_eq_of_lt h1lt]
          exact hmod_pred (by omega) hπ1_lt hsh_lt h2
      have hπ_rot : ∃ rev : Bool, ∀ j : Fin pH.support.length,
          (π j).val = rotIdx pH.support.length shift rev j.val := by
        have hstrong : ∀ (rev : Bool),
            (π ⟨1, by omega⟩).val = rotIdx pH.support.length shift rev 1 →
            ∀ (n : ℕ) (hn : n < pH.support.length),
              (π ⟨n, hn⟩).val = rotIdx pH.support.length shift rev n := by
          intro rev h1 n
          induction n using Nat.strong_induction_on with
          | ind n ih =>
            intro hn
            match n with
            | 0 =>
              have hsh_lt : shift < pH.support.length := by omega
              cases rev
              · rw [rotIdx_false, Nat.add_zero, Nat.mod_eq_of_lt hsh_lt]
              · rw [rotIdx_true, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right,
                  Nat.mod_eq_of_lt hsh_lt]
            | 1 => exact h1
            | m + 2 =>
              have hm_lt : m < pH.support.length := by omega
              have hm1_lt : m + 1 < pH.support.length := by omega
              have h_m := ih m (by omega) hm_lt
              have h_m1 := ih (m + 1) (by omega) hm1_lt
              have hadj := hπ_adj ⟨m + 1, hm1_lt⟩
              have hmod_m2 : (m + 1 + 1) % pH.support.length = m + 2 := Nat.mod_eq_of_lt hn
              have hfin_m2 : (⟨(m + 1 + 1) % pH.support.length, Nat.mod_lt _ (by omega)⟩ :
                  Fin pH.support.length) = ⟨m + 2, hn⟩ := Fin.ext hmod_m2
              have hne : (π ⟨m + 2, hn⟩).val ≠ (π ⟨m, hm_lt⟩).val := fun heq ↦ by
                have hfin_eq : (⟨m + 2, hn⟩ : Fin pH.support.length) = ⟨m, hm_lt⟩ :=
                  hπ_inj (Fin.ext heq)
                have hval : m + 2 = m := congrArg Fin.val hfin_eq
                omega
              have hcur_lt : (π ⟨m + 2, hn⟩).val < pH.support.length := by
                have := (π ⟨m + 2, hn⟩).isLt; omega
              have hsh_lt : shift < pH.support.length := by omega
              have hadj' : ((π ⟨m + 1, hm1_lt⟩).val + 1) % pH.support.length =
                    (π ⟨m + 2, hn⟩).val ∨
                  ((π ⟨m + 2, hn⟩).val + 1) % pH.support.length = (π ⟨m + 1, hm1_lt⟩).val := by
                rw [hfin_m2] at hadj
                exact hadj
              rw [h_m1] at hadj'
              rw [h_m] at hne
              cases rev
              · simp only [rotIdx_false] at hadj' hne ⊢
                have hstep_prev : ((shift + m) % pH.support.length + 1) % pH.support.length =
                    (shift + (m + 1)) % pH.support.length := by
                  rw [Nat.mod_add_mod, Nat.add_assoc]
                have hstep_next : ((shift + (m + 1)) % pH.support.length + 1) % pH.support.length =
                    (shift + (m + 2)) % pH.support.length := by
                  rw [Nat.mod_add_mod, Nat.add_assoc]
                rcases hadj' with hfwd | hbwd
                · rw [← hfwd, hstep_next]
                · exfalso
                  exact hne (hmod_succ_inj hcur_lt (Nat.mod_lt _ (by omega))
                    (hbwd.trans hstep_prev.symm))
              · simp only [rotIdx_true, Nat.mod_eq_of_lt hm_lt,
                  Nat.mod_eq_of_lt hm1_lt, Nat.mod_eq_of_lt hn] at hadj' hne ⊢
                have hstep_prev : ((shift + pH.support.length - (m + 1)) % pH.support.length + 1) %
                    pH.support.length = (shift + pH.support.length - m) % pH.support.length := by
                  rw [Nat.mod_add_mod]; congr 1; omega
                have hstep_next : ((shift + pH.support.length - (m + 2)) % pH.support.length + 1) %
                    pH.support.length =
                    (shift + pH.support.length - (m + 1)) % pH.support.length := by
                  rw [Nat.mod_add_mod]; congr 1; omega
                rcases hadj' with hfwd | hbwd
                · exfalso
                  exact hne (hfwd.symm.trans hstep_prev)
                · exact hmod_succ_inj hcur_lt (Nat.mod_lt _ (by omega))
                    (hbwd.trans hstep_next.symm)
        rcases hstep0_dir with h0 | h0
        · exact ⟨false, fun j ↦ hstrong false h0 j.val j.isLt⟩
        · exact ⟨true, fun j ↦ hstrong true h0 j.val j.isLt⟩
      obtain ⟨rev, hrev⟩ := hπ_rot
      refine ⟨⟨shift, hshift_lt⟩, rev, by cases rev <;> simp, fun j ↦ ?_⟩
      have hj_pH : j.val < pH.support.length := by dsimp only [cycH] at hLH_eq; omega
      have hgoal : (rootedTreeEmbedM H_hang (cycH.toArray.getD j.val u₁) N_hang
          (cycN.toArray.getD (rotIdx cycH.length shift rev j.val) a)).ret = true := by
        rw [hcH_get j, hcN_get _ (rotIdx_lt (by omega) shift rev j.val)]
        rw [rootedTreeEmbedM_correct H_hang _ N_hang _
          (fun _ _ c hc ↦ hHhang_acyc c hc) (fun _ _ c hc ↦ hNhang_acyc c hc)]
        have hroot_eq : φ (pH.support[j.val]'hj_pH) =
            pN.support[rotIdx cycH.length shift rev j.val]'(by
              have := rotIdx_lt (by omega : 0 < cycH.length) shift rev j.val; omega) := by
          have h1 : φ (pH.support[j.val]'hj_pH) =
              pN.support[(π ⟨j.val, hj_pH⟩).val]'(π ⟨j.val, hj_pH⟩).isLt := hπ ⟨j.val, hj_pH⟩
          have h2 := hrev ⟨j.val, hj_pH⟩
          rw [h1]
          congr 1
          simpa [hLH_eq] using h2
        have hhom_hang : ∀ x y : Fin h, H_hang.Adj x y → N_hang.Adj (φ x) (φ y) := by
          intro x y hxy'
          obtain ⟨hxy, hnc⟩ := (deleteCycleOfPos_adj_iff H _ posH x y).mp hxy'
          refine (deleteCycleOfPos_adj_iff N _ posN _ _).mpr ⟨hφ hxy, ?_⟩
          have hnc' : isCycleEdgePos pH.support.length posH x y = false := by
            simpa [H_hang, hLH_eq] using hnc
          have hNnc := hmap_noncyc x y hxy hnc'
          simpa [N_hang, hcond.1, hLN_eq] using hNnc
        have hreach_hang : ∀ x : Fin h, H_hang.Reachable (pH.support[j.val]'hj_pH) x →
            N_hang.Reachable (pN.support[rotIdx cycH.length shift rev j.val]'(by
              have := rotIdx_lt (by omega : 0 < cycH.length) shift rev j.val; omega)) (φ x) := by
          intro x ⟨w⟩
          exact ⟨(w.map ⟨φ, fun hadj ↦ hhom_hang _ _ hadj⟩).copy hroot_eq rfl⟩
        refine ⟨⟨fun x ↦ ⟨φ x.1, hreach_hang x.1 x.2⟩,
          fun x₁ x₂ h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h))⟩,
          Subtype.ext hroot_eq, fun x₁ x₂ hx ↦ hhom_hang x₁.1 x₂.1 hx⟩
      simpa [H_hang, N_hang, cycH, cycN, posH, posN, Array.getD_eq_getD_getElem?] using hgoal
  · have hcond : ¬ (cycH.length = cycN.length ∧ 3 ≤ cycH.length) := hcond'
    simp only [TimeM.ret_pure, Bool.false_eq_true, false_iff]
    intro hsub
    rw [SimpleGraph.isContained_iff_exists_le_comap] at hsub
    obtain ⟨φ, hφ⟩ := hsub
    let homφ : H →g N := ⟨φ, fun hadj ↦ hφ hadj⟩
    have hφcH_cyc : (cH.map homφ).IsCycle := hcH.map φ.injective
    have hφcH_edges : ∀ e, e ∈ (cH.map homφ).edges ↔ e ∈ cN.edges := fun e ↦ by
      rw [unicyclic_cycle_edges_eq hTN hab_N hN_eq hpN_path hφcH_cyc e, hcN_edges e]
    have hlen_eq : cH.edges.length = cN.edges.length := by
      have hnd1 : (cH.map homφ).edges.Nodup := hφcH_cyc.edges_nodup
      have hnd2 : cN.edges.Nodup := hcN.edges_nodup
      have hfin : (cH.map homφ).edges.toFinset = cN.edges.toFinset := by
        ext e; simp only [List.mem_toFinset, hφcH_edges]
      have hc := congrArg Finset.card hfin
      rw [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2,
        Walk.edges_map, List.length_map] at hc
      exact hc
    have hLH_cH : cycH.length = cH.edges.length := by
      rw [hLH_eq, Walk.length_support]
      have hnd_cH : cH.edges.Nodup := hcH.edges_nodup
      have hnd_pH : pH.edges.Nodup := hpH_path.edges_nodup
      have hnot_in : s(u₁, u₂) ∉ pH.edges := fun hm ↦ hu_nTH (pH.adj_of_mem_edges hm)
      have hset : cH.edges.toFinset = insert s(u₁, u₂) pH.edges.toFinset := by
        ext e; simp [hcH_edges]
      have hcard := congrArg Finset.card hset
      rw [List.toFinset_card_of_nodup hnd_cH, Finset.card_insert_of_notMem (by simpa using hnot_in),
        List.toFinset_card_of_nodup hnd_pH, show pH.edges.length = pH.length from
          Walk.length_edges pH] at hcard
      exact hcard.symm
    have hLN_cN : cycN.length = cN.edges.length := by
      rw [hLN_eq, Walk.length_support]
      have hnd_cN : cN.edges.Nodup := hcN.edges_nodup
      have hnd_pN : pN.edges.Nodup := hpN_path.edges_nodup
      have hnot_in : s(a, b) ∉ pN.edges := fun hm ↦ hab_nTN (pN.adj_of_mem_edges hm)
      have hset : cN.edges.toFinset = insert s(a, b) pN.edges.toFinset := by
        ext e; simp [hcN_edges]
      have hcard := congrArg Finset.card hset
      rw [List.toFinset_card_of_nodup hnd_cN, Finset.card_insert_of_notMem (by simpa using hnot_in),
        List.toFinset_card_of_nodup hnd_pN, show pN.edges.length = pN.length from
          Walk.length_edges pN] at hcard
      exact hcard.symm
    exact hcond ⟨by omega, by omega⟩

/-- Exact soundness and completeness of `decideSmallExcessSubgraphM`: for every connected pattern
`H : SimpleGraph (Fin h)` and connected host `N : SimpleGraph (Fin k)` with `|E(N)| ≤ k`,
`(decideSmallExcessSubgraphM H N).ret = true ↔ H ⊑ N`. -/
theorem decideSmallExcessSubgraphM_correct {h k : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (N : SimpleGraph (Fin k)) [DecidableRel N.Adj]
    (hH : H.Connected) (hN : N.Connected) (hexcess : N.edgeSet.ncard ≤ k) :
    (decideSmallExcessSubgraphM H N).ret = true ↔ H ⊑ N := by
  have hh_pos : 0 < h := Fin.pos (Classical.choice hH.nonempty)
  have hk_pos : 0 < k := Fin.pos (Classical.choice hN.nonempty)
  have hh0 : h ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  let rH : Fin h := ⟨0, hh_pos⟩
  let rN : Fin k := ⟨0, hk_pos⟩
  let T_H := treeOfPar H (bfsTreeDecompM H rH).ret.1
  let T_N := treeOfPar N (bfsTreeDecompM N rN).ret.1
  have hTH : T_H.IsTree := bfsTreeDecompM_isTree H rH hH
  have hTN : T_N.IsTree := bfsTreeDecompM_isTree N rN hN
  have hexN_card := bfsTreeDecompM_extra_card N rN hN
  have hexN_le1 : (bfsTreeDecompM N rN).ret.2.length ≤ 1 := by omega
  have hTreeEq : ∀ {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (r : Fin m),
      (bfsTreeDecompM G r).ret.2 = [] →
      ∀ x y, G.Adj x y ↔ (treeOfPar G (bfsTreeDecompM G r).ret.1).Adj x y := by
    intro m G _ r hempty x y
    constructor
    · intro hGxy
      by_contra hnt
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hGxy.ne) with hlt | hgt
      · have hm := (bfsTreeDecompM_extra_mem G r x y).mpr ⟨hlt, hGxy, hnt⟩
        rw [hempty] at hm; simp at hm
      · have hm := (bfsTreeDecompM_extra_mem G r y x).mpr ⟨hgt, hGxy.symm, fun h ↦ hnt h.symm⟩
        rw [hempty] at hm; simp at hm
    · exact fun h ↦ treeOfPar_le G _ h
  have hUniEq : ∀ {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (r : Fin m) (a b : Fin m),
      (bfsTreeDecompM G r).ret.2 = [(a, b)] →
      G.Adj a b ∧ ¬ (treeOfPar G (bfsTreeDecompM G r).ret.1).Adj a b ∧
      ∀ x y, G.Adj x y ↔ (treeOfPar G (bfsTreeDecompM G r).ret.1).Adj x y ∨ s(x, y) = s(a, b) := by
    intro m G _ r a b hsing
    have hab := (bfsTreeDecompM_extra_mem G r a b).mp (by rw [hsing]; simp)
    refine ⟨hab.2.1, hab.2.2, fun x y ↦ ⟨fun hGxy ↦ ?_, ?_⟩⟩
    · by_cases ht : (treeOfPar G (bfsTreeDecompM G r).ret.1).Adj x y
      · exact Or.inl ht
      · right
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hGxy.ne) with hlt | hgt
        · have hm := (bfsTreeDecompM_extra_mem G r x y).mpr ⟨hlt, hGxy, ht⟩
          rw [hsing, List.mem_singleton] at hm
          rcases Prod.mk.inj hm with ⟨rfl, rfl⟩; rfl
        · have hm := (bfsTreeDecompM_extra_mem G r y x).mpr ⟨hgt, hGxy.symm, fun h ↦ ht h.symm⟩
          rw [hsing, List.mem_singleton] at hm
          rcases Prod.mk.inj hm with ⟨rfl, rfl⟩; exact Sym2.eq_swap
    · rintro (ht | heq)
      · exact treeOfPar_le G _ ht
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab.2.1
        · exact hab.2.1.symm
  have hN_uni : (∀ x y, N.Adj x y ↔ T_N.Adj x y) ∨
      ∃ a b : Fin k, N.Adj a b ∧ ¬ T_N.Adj a b ∧
        ∀ x y, N.Adj x y ↔ T_N.Adj x y ∨ s(x, y) = s(a, b) := by
    cases hNcase : (bfsTreeDecompM N rN).ret.2 with
    | nil => left; exact hTreeEq N rN hNcase
    | cons p ps =>
      cases ps with
      | nil => right; exact ⟨p.1, p.2, hUniEq N rN p.1 p.2 hNcase⟩
      | cons _ _ => simp [hNcase] at hexN_le1
  simp only [decideSmallExcessSubgraphM, hh0, hk0, ↓reduceDIte, TimeM.ret_bind]
  change (match (bfsTreeDecompM H rH).ret.2, (bfsTreeDecompM N rN).ret.2 with
    | [], [] => anyListM (fun x : Fin k ↦ rootedTreeEmbedM H rH T_N x) (List.finRange k)
    | [], [(a, b)] => decideTreeInUnicyclicM H rH T_N a b
    | [(u₁, u₂)], [(a, b)] => decideUnicyclicInUnicyclicM H T_H u₁ u₂ N T_N a b
    | _, _ => TimeM.tick 1 *> pure false).ret = true ↔ H ⊑ N
  cases hHex : (bfsTreeDecompM H rH).ret.2 with
  | nil =>
    have hH_eq_TH : H = T_H := by ext x y; exact hTreeEq H rH hHex x y
    have hH_tree : H.IsTree := hH_eq_TH ▸ hTH
    cases hNex : (bfsTreeDecompM N rN).ret.2 with
    | nil =>
      have hN_eq_TN : N = T_N := by ext x y; exact hTreeEq N rN hNex x y
      simp only [anyListM_ret, List.mem_finRange, true_and]
      have hiff : H ⊑ N ↔ H ⊑ T_N := by rw [hN_eq_TN]
      rw [hiff]
      exact rootedTreeEmbedM_connected_iff H rH T_N hH_tree hTN
    | cons ab restN =>
      cases restN with
      | nil =>
        obtain ⟨hab_N, _, hNeq⟩ := hUniEq N rN ab.1 ab.2 hNex
        exact decideTreeInUnicyclicM_correct H rH N T_N hH_tree hTN hab_N hNeq
      | cons _ _ => simp [hNex] at hexN_le1
  | cons uv restH =>
    cases restH with
    | nil =>
      obtain ⟨huv_H, huv_nTH, hHeq⟩ := hUniEq H rH uv.1 uv.2 hHex
      cases hNex : (bfsTreeDecompM N rN).ret.2 with
      | nil =>
        have hN_eq_TN : N = T_N := by ext x y; exact hTreeEq N rN hNex x y
        simp only [TimeM.ret_seqRight, TimeM.ret_pure, Bool.false_eq_true, false_iff]
        intro hsub
        rw [hN_eq_TN, SimpleGraph.isContained_iff_exists_le_comap] at hsub
        obtain ⟨φ, hφ⟩ := hsub
        obtain ⟨pH⟩ := hTH.1 uv.1 uv.2
        obtain ⟨cH, hcH, _⟩ := unicyclic_exists_cycle (treeOfPar_le H _) huv_H huv_nTH pH.toPath.2
        have hcN : (cH.map ⟨φ, fun hadj ↦ hφ hadj⟩).IsCycle := hcH.map φ.injective
        exact hTN.2 _ hcN
      | cons ab restN =>
        cases restN with
        | nil =>
          obtain ⟨hab_N, hab_nTN, hNeq⟩ := hUniEq N rN ab.1 ab.2 hNex
          exact decideUnicyclicInUnicyclicM_correct H T_H hTH huv_H huv_nTH hHeq
            N T_N hTN hab_N hab_nTN hNeq
        | cons _ _ => simp [hNex] at hexN_le1
    | cons uv₂ restH₂ =>
      have h1 := (bfsTreeDecompM_extra_mem H rH uv.1 uv.2).mp (by rw [hHex]; simp)
      have h2 := (bfsTreeDecompM_extra_mem H rH uv₂.1 uv₂.2).mp (by rw [hHex]; simp)
      have hne_pair : uv ≠ uv₂ := by
        have hnd := bfsTreeDecompM_extra_nodup H rH
        rw [hHex, List.nodup_cons] at hnd
        intro heq; exact hnd.1 (heq ▸ List.mem_cons_self)
      have hne_edge : s(uv.1, uv.2) ≠ s(uv₂.1, uv₂.2) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hne_pair (Prod.ext ha hb)
        · have := h1.1; have := h2.1; omega
      have hnot := not_isContained_of_two_extra (treeOfPar_le H _) hTH.1 hTN
        h1.2.1 h1.2.2 h2.2.1 h2.2.2 hne_edge hN_uni
      cases hNex : (bfsTreeDecompM N rN).ret.2 with
      | nil =>
        simp only [TimeM.ret_seqRight, TimeM.ret_pure, Bool.false_eq_true, false_iff]
        exact hnot
      | cons ab restN =>
        cases restN with
        | nil =>
          simp only [TimeM.ret_seqRight, TimeM.ret_pure, Bool.false_eq_true, false_iff]
          exact hnot
        | cons _ _ => simp [hNex] at hexN_le1

/-! ### 3. Runtime Bounds -/

private lemma rootedTreeEmbedM_time_le_simple {h k : ℕ}
    (F : SimpleGraph (Fin h)) [DecidableRel F.Adj] (rF : Fin h)
    (T : SimpleGraph (Fin k)) [DecidableRel T.Adj] (rT : Fin k) :
    (rootedTreeEmbedM F rF T rT).time ≤ 40 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3 := by
  have hrt := rootedTreeEmbedM_time_le F rF T rT
  have hk1 : 1 ≤ k + 1 := by omega
  have h1 : (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 2 ≤ (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk1 (by omega))
  have h2 : (k + 1) ^ 3 ≤ (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3 := by
    calc (k + 1) ^ 3 = 1 * 1 * (k + 1) ^ 3 := by ring
      _ ≤ (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3 := by
        gcongr
        · exact Nat.one_le_pow 3 (h + 1) (by omega)
        · exact Nat.one_le_two_pow
  have h3 : 32 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 2 = 32 * ((h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 2) := by
    ring
  have h4 : 40 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3 = 40 * ((h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3) := by
    ring
  linarith

private lemma unicyclic_U_bounds (h k : ℕ) :
    1 ≤ (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 ∧
      (h + 1) ^ 3 ≤ (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 ∧
      (k + 1) ^ 3 ≤ (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 := by
  have hh1 : 1 ≤ h + 1 := by omega
  have hk1 : 1 ≤ k + 1 := by omega
  have h2pos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Nat.one_le_pow 5 (h + 1) hh1
    have h2 := Nat.one_le_pow 4 (k + 1) hk1
    calc 1 = 1 * 1 * 1 := by ring
      _ ≤ (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 := by gcongr
  · calc (h + 1) ^ 3 = (h + 1) ^ 3 * 1 * 1 := by ring
      _ ≤ (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 := by
        gcongr
        · omega
        · exact Nat.one_le_pow 4 (k + 1) hk1
  · calc (k + 1) ^ 3 = 1 * 1 * (k + 1) ^ 3 := by ring
      _ ≤ (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 := by
        gcongr
        · exact Nat.one_le_pow 5 (h + 1) hh1
        · omega

private lemma decideTreeInUnicyclicM_time_le {h k : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (rH : Fin h)
    (T_N : SimpleGraph (Fin k)) [DecidableRel T_N.Adj] (a b : Fin k) :
    (decideTreeInUnicyclicM H rH T_N a b).time ≤ 300 * (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 := by
  let U := (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4
  have hU_eq : U = (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 := rfl
  have hh1 : 1 ≤ h + 1 := by omega
  have hk1 : 1 ≤ k + 1 := by omega
  have h2pos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  obtain ⟨hU1, hH3_U, hK3_U⟩ := unicyclic_U_bounds h k
  have h300 : 300 * (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 = 300 * U := by rw [hU_eq]; ring
  simp only [decideTreeInUnicyclicM, TimeM.time_bind]
  let B_rt := 40 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3
  have htree := anyListM_time_le (B := B_rt)
    (fun x : Fin k ↦ rootedTreeEmbedM H rH T_N x) (List.finRange k)
    (fun x _ ↦ rootedTreeEmbedM_time_le_simple H rH T_N x)
  rw [List.length_finRange] at htree
  have htree_U : k * (B_rt + 1) + 1 ≤ 42 * U := by
    have h3 : k * B_rt ≤ 40 * U := by
      calc k * B_rt ≤ (k + 1) * (40 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 40 * ((h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 4) := by ring
        _ ≤ 40 * U := by rw [hU_eq]; gcongr; omega
    have hk_le_k3 : k ≤ (k + 1) ^ 3 := by
      calc k ≤ k + 1 := by omega
        _ = (k + 1) ^ 1 := (pow_one _).symm
        _ ≤ (k + 1) ^ 3 := Nat.pow_le_pow_right hk1 (by omega)
    have h5 : k ≤ U := le_trans hk_le_k3 hK3_U
    have hexp : k * (B_rt + 1) = k * B_rt + k := by ring
    omega
  split_ifs
  · simp only [TimeM.time_pure]; linarith
  · simp only [TimeM.time_bind]
    have hpath := treePathM_time_le T_N a b
    have hpath_len : (treePathM T_N a b).ret.length - 1 ≤ k := by
      have := treePathM_length_le T_N a b; omega
    have hfilt := filterPairsM_time_le (fun u₁ u₂ : Fin h ↦ decide (H.Adj u₁ u₂))
    have hfilt_len : (filterPairsM (fun u₁ u₂ : Fin h ↦ decide (H.Adj u₁ u₂))).ret.length ≤ h * h :=
      filterPairsM_length_le _
    let pathN := (treePathM T_N a b).ret
    have hinner := anyListM_time_le (B := k * (2 * B_rt + 1) + 1)
      (fun e : Fin h × Fin h ↦
        let H' := deleteEdge H e.1 e.2
        anyListM (fun j : Fin (pathN.length - 1) ↦ do
          let y₁ := pathN.toArray.getD j.val a
          let y₂ := pathN.toArray.getD (j.val + 1) b
          let T' := deleteEdge T_N y₁ y₂
          let b1 ← rootedTreeEmbedM H' e.1 T' a
          if b1 then rootedTreeEmbedM H' e.2 T' b else pure false)
          (List.finRange (pathN.length - 1)))
      (filterPairsM (fun u₁ u₂ : Fin h ↦ decide (H.Adj u₁ u₂))).ret
      (fun e _ ↦ by
        have h1 := anyListM_time_le (B := 2 * B_rt)
          (fun j : Fin (pathN.length - 1) ↦ do
            let y₁ := pathN.toArray.getD j.val a
            let y₂ := pathN.toArray.getD (j.val + 1) b
            let T' := deleteEdge T_N y₁ y₂
            let b1 ← rootedTreeEmbedM (deleteEdge H e.1 e.2) e.1 T' a
            if b1 then rootedTreeEmbedM (deleteEdge H e.1 e.2) e.2 T' b else pure false)
          (List.finRange (pathN.length - 1)) (fun j _ ↦ by
            simp only [TimeM.time_bind]
            have ha := rootedTreeEmbedM_time_le_simple (deleteEdge H e.1 e.2) e.1
              (deleteEdge T_N (pathN.toArray.getD j.val a) (pathN.toArray.getD (j.val + 1) b)) a
            split_ifs
            · have hb := rootedTreeEmbedM_time_le_simple (deleteEdge H e.1 e.2) e.2
                (deleteEdge T_N (pathN.toArray.getD j.val a) (pathN.toArray.getD (j.val + 1) b)) b
              omega
            · simp only [TimeM.time_pure]; omega)
        rw [List.length_finRange] at h1
        have hmul := Nat.mul_le_mul_right (2 * B_rt + 1) hpath_len
        dsimp only [pathN] at h1
        exact le_trans h1 (by omega))
    have hinner_U : (filterPairsM (fun u₁ u₂ : Fin h ↦ decide (H.Adj u₁ u₂))).ret.length *
        (k * (2 * B_rt + 1) + 1 + 1) + 1 ≤ 200 * U := by
      have hhh : h * h ≤ (h + 1) ^ 2 := by nlinarith
      have hprod1 : (h + 1) ^ 2 * (k * (2 * B_rt)) ≤ 80 * U := by
        calc (h + 1) ^ 2 * (k * (2 * B_rt))
            ≤ (h + 1) ^ 2 * ((k + 1) * (2 * (40 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3))) := by
              gcongr; omega
          _ = 80 * ((h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4) := by ring
      have hprod2 : (h + 1) ^ 2 * (k + 2) ≤ 4 * U := by
        have h1 : (h + 1) ^ 2 ≤ (h + 1) ^ 5 := Nat.pow_le_pow_right hh1 (by omega)
        have h2 : k + 2 ≤ 4 * (k + 1) ^ 4 := by
          have : 1 ≤ (k + 1) ^ 3 := Nat.one_le_pow 3 (k + 1) hk1
          nlinarith
        calc (h + 1) ^ 2 * (k + 2)
            ≤ (h + 1) ^ 5 * (4 * (k + 1) ^ 4) := by gcongr
          _ = 4 * ((h + 1) ^ 5 * 1 * (k + 1) ^ 4) := by ring
          _ ≤ 4 * ((h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4) := by gcongr
      have hstep1 : (filterPairsM (fun u₁ u₂ : Fin h ↦ decide (H.Adj u₁ u₂))).ret.length *
          (k * (2 * B_rt + 1) + 1 + 1) ≤ (h + 1) ^ 2 * (k * (2 * B_rt) + (k + 2)) := by
        calc _ ≤ (h * h) * (k * (2 * B_rt + 1) + 1 + 1) := Nat.mul_le_mul_right _ hfilt_len
          _ ≤ (h + 1) ^ 2 * (k * (2 * B_rt + 1) + 1 + 1) := Nat.mul_le_mul_right _ hhh
          _ = (h + 1) ^ 2 * (k * (2 * B_rt) + (k + 2)) := by ring
      rw [Nat.mul_add] at hstep1
      linarith
    have hfilt_U : h * (2 * h + 2) + 1 ≤ 4 * (h + 1) ^ 3 := by nlinarith
    dsimp only [pathN] at hinner
    linarith

private lemma decideUnicyclicInUnicyclicM_time_le {h k : ℕ}
    (H T_H : SimpleGraph (Fin h)) [DecidableRel H.Adj] [DecidableRel T_H.Adj] (u₁ u₂ : Fin h)
    (N T_N : SimpleGraph (Fin k)) [DecidableRel N.Adj] [DecidableRel T_N.Adj] (a b : Fin k) :
    (decideUnicyclicInUnicyclicM H T_H u₁ u₂ N T_N a b).time ≤
      300 * (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 := by
  let U := (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4
  have hU_eq : U = (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 := rfl
  obtain ⟨hU1, hH3_U, hK3_U⟩ := unicyclic_U_bounds h k
  simp only [decideUnicyclicInUnicyclicM, TimeM.time_bind, TimeM.time_tick]
  have hpH := treePathM_time_le T_H u₁ u₂
  have hpN := treePathM_time_le T_N a b
  split_ifs
  · simp only [TimeM.time_bind]
    let cycH := (treePathM T_H u₁ u₂).ret
    let cycN := (treePathM T_N a b).ret
    have hL_le_h : cycH.length ≤ h + 1 := treePathM_length_le T_H u₁ u₂
    have hL_le_k : cycN.length ≤ k + 1 := treePathM_length_le T_N a b
    have hposH_t := buildPosM_time_le cycH
    have hposN_t := buildPosM_time_le cycN
    let B_rt := 40 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3
    let H_hang := deleteCycleOfPos H cycH.length (buildPosM cycH).ret
    let N_hang := deleteCycleOfPos N cycH.length (buildPosM cycN).ret
    have houter := anyListM_time_le (B := 2 * (cycH.length * (B_rt + 1) + 2) + 1)
      (fun shift : Fin cycH.length ↦
        anyListM (fun rev : Bool ↦
          allListM (fun j : Fin cycH.length ↦
            rootedTreeEmbedM H_hang (cycH.toArray.getD j.val u₁) N_hang
              (cycN.toArray.getD (rotIdx cycH.length shift.val rev j.val) a))
            (List.finRange cycH.length)) [false, true])
      (List.finRange cycH.length) (fun shift _ ↦ by
        have hrev := anyListM_time_le (B := cycH.length * (B_rt + 1) + 1)
          (fun rev : Bool ↦
            allListM (fun j : Fin cycH.length ↦
              rootedTreeEmbedM H_hang (cycH.toArray.getD j.val u₁) N_hang
                (cycN.toArray.getD (rotIdx cycH.length shift.val rev j.val) a))
              (List.finRange cycH.length)) [false, true]
          (fun rev _ ↦ by
            have hall := allListM_time_le (B := B_rt)
              (fun j : Fin cycH.length ↦
                rootedTreeEmbedM H_hang (cycH.toArray.getD j.val u₁) N_hang
                  (cycN.toArray.getD (rotIdx cycH.length shift.val rev j.val) a))
              (List.finRange cycH.length) (fun j _ ↦ rootedTreeEmbedM_time_le_simple _ _ _ _)
            rw [List.length_finRange] at hall
            exact hall)
        simpa using hrev)
    rw [List.length_finRange] at houter
    have houter_U : cycH.length * (2 * (cycH.length * (B_rt + 1) + 2) + 1 + 1) + 1 ≤ 200 * U := by
      have h1 : cycH.length * (2 * (cycH.length * B_rt)) ≤ 80 * U := by
        calc cycH.length * (2 * (cycH.length * B_rt))
            ≤ (h + 1) * (2 * ((h + 1) * (40 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3))) := by gcongr
          _ = 80 * ((h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 3) := by ring
          _ ≤ 80 * ((h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4) := by gcongr; omega
      have h2 : cycH.length * (2 * cycH.length + 6) ≤ 8 * (h + 1) ^ 3 := by
        have : cycH.length * (2 * cycH.length + 6) ≤ (h + 1) * (2 * (h + 1) + 6) := by gcongr
        nlinarith
      have hexp : cycH.length * (2 * (cycH.length * (B_rt + 1) + 2) + 1 + 1) =
          cycH.length * (2 * (cycH.length * B_rt)) + cycH.length * (2 * cycH.length + 6) := by ring
      omega
    have hposH_U : h * (cycH.length + 2) + 2 ≤ 4 * (h + 1) ^ 3 := by
      have : h * (cycH.length + 2) ≤ (h + 1) * (h + 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hposN_U : k * (cycN.length + 2) + 2 ≤ 4 * (k + 1) ^ 3 := by
      have : k * (cycN.length + 2) ≤ (k + 1) * (k + 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    dsimp only [cycH, cycN, H_hang, N_hang] at hposH_t hposN_t houter
    have h300 : 300 * (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 = 300 * U := by rw [hU_eq]; ring
    linarith
  · simp only [TimeM.time_pure]
    have h300 : 300 * (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 = 300 * U := by rw [hU_eq]; ring
    linarith

/-- Explicit runtime bound for `decideSmallExcessSubgraphM`:
`O((h + 1)^5 * 2^h * (k + 1)^4)`. -/
theorem decideSmallExcessSubgraphM_time_le {h k : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (N : SimpleGraph (Fin k)) [DecidableRel N.Adj] :
    (decideSmallExcessSubgraphM H N).time ≤
      512 * (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 := by
  let U := (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4
  have hU_eq : U = (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 := rfl
  have hk1 : 1 ≤ k + 1 := by omega
  obtain ⟨hU1, hH3_U, hK3_U⟩ := unicyclic_U_bounds h k
  have h512 : 512 * (h + 1) ^ 5 * 2 ^ h * (k + 1) ^ 4 = 512 * U := by rw [hU_eq]; ring
  unfold decideSmallExcessSubgraphM
  split_ifs with hh hk
  · simp; omega
  · simp; omega
  · simp only [TimeM.time_bind]
    have hdecH := bfsTreeDecompM_time_le H ⟨0, by omega⟩
    have hdecN := bfsTreeDecompM_time_le N ⟨0, by omega⟩
    have hbranch : (match (bfsTreeDecompM H ⟨0, by omega⟩).ret.2,
        (bfsTreeDecompM N ⟨0, by omega⟩).ret.2 with
      | [], [] =>
        anyListM (fun x : Fin k ↦ rootedTreeEmbedM H ⟨0, by omega⟩
          (treeOfPar N (bfsTreeDecompM N ⟨0, by omega⟩).ret.1) x) (List.finRange k)
      | [], [(a, b)] =>
        decideTreeInUnicyclicM H ⟨0, by omega⟩
          (treeOfPar N (bfsTreeDecompM N ⟨0, by omega⟩).ret.1) a b
      | [(u₁, u₂)], [(a, b)] =>
        decideUnicyclicInUnicyclicM H (treeOfPar H (bfsTreeDecompM H ⟨0, by omega⟩).ret.1) u₁ u₂
          N (treeOfPar N (bfsTreeDecompM N ⟨0, by omega⟩).ret.1) a b
      | _, _ => TimeM.tick 1 *> pure false).time ≤ 300 * U := by
      cases (bfsTreeDecompM H ⟨0, by omega⟩).ret.2 with
      | nil =>
        cases (bfsTreeDecompM N ⟨0, by omega⟩).ret.2 with
        | nil =>
          have h1 := anyListM_time_le (B := 40 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3)
            (fun x : Fin k ↦ rootedTreeEmbedM H ⟨0, by omega⟩
              (treeOfPar N (bfsTreeDecompM N ⟨0, by omega⟩).ret.1) x) (List.finRange k)
            (fun x _ ↦ rootedTreeEmbedM_time_le_simple _ _ _ _)
          rw [List.length_finRange] at h1
          have h2 : k * (40 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3 + 1) + 1 ≤ 300 * U := by
            have h3 : k * (40 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3) ≤ 40 * U := by
              calc k * (40 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3)
                  ≤ (k + 1) * (40 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3) :=
                    Nat.mul_le_mul_right _ (by omega)
                _ = 40 * ((h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 4) := by ring
                _ ≤ 40 * U := by rw [hU_eq]; gcongr; omega
            have hk_le_k3 : k ≤ (k + 1) ^ 3 := by
              calc k ≤ k + 1 := by omega
                _ = (k + 1) ^ 1 := (pow_one _).symm
                _ ≤ (k + 1) ^ 3 := Nat.pow_le_pow_right hk1 (by omega)
            have h5 : k ≤ U := le_trans hk_le_k3 hK3_U
            have hexp : k * (40 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3 + 1) =
                k * (40 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 3) + k := by ring
            omega
          exact h1.trans h2
        | cons ab restN =>
          cases restN with
          | nil =>
            simpa [hU_eq, mul_assoc] using decideTreeInUnicyclicM_time_le H ⟨0, by omega⟩
              (treeOfPar N (bfsTreeDecompM N ⟨0, by omega⟩).ret.1) ab.1 ab.2
          | cons _ _ => simp; omega
      | cons uv restH =>
        cases restH with
        | nil =>
          cases (bfsTreeDecompM N ⟨0, by omega⟩).ret.2 with
          | nil => simp; omega
          | cons ab restN =>
            cases restN with
            | nil =>
              simpa [hU_eq, mul_assoc] using decideUnicyclicInUnicyclicM_time_le H
                (treeOfPar H (bfsTreeDecompM H ⟨0, by omega⟩).ret.1) uv.1 uv.2 N
                (treeOfPar N (bfsTreeDecompM N ⟨0, by omega⟩).ret.1) ab.1 ab.2
            | cons _ _ => simp; omega
        | cons _ _ => simp; omega
    linarith

end UnicyclicSubgraphDP

end Papers.arxiv_1709_09152
