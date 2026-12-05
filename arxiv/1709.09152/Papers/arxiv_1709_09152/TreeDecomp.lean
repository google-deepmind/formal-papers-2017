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

public import Papers.arxiv_1709_09152.TreeEmbedDP
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable BFS Spanning Trees, Tree Paths, and Unicyclic Structure (`arXiv:1709.09152`, §4)

Provides computable `Cslib.Algorithms.Lean.TimeM ℕ` primitives for BFS spanning-tree
decomposition (`bfsTreeDecompM`), shortest-path extraction in trees (`treePathM`), cycle-edge
deletion (`deleteCycleOfPos`, `buildPosM`), and structural lemmas characterizing trees and
unicyclic graphs (`|E| ≤ |V|`).

## Main definitions

- `findListM`, `findIdxListM`, `filterPairsM`: tick-accounted list/pair search helpers.
- `treeOfPar`, `bfsTreeDecompM`: computable BFS spanning-tree and non-tree edge decomposition.
- `treePathM`: computable unique simple path extraction in a tree.
- `deleteEdge`, `isCycleEdgePos`, `deleteCycleOfPos`, `buildPosM`, `rotIdx`: edge/cycle deletion
  and dihedral cycle indexing helpers.

## Main results

- `bfsTreeDecompM_isTree`, `bfsTreeDecompM_extra_card`, `bfsTreeDecompM_time_le`.
- `treePathM_spec`, `treePathM_length_le`, `treePathM_time_le`.
- `unicyclic_cycle_edges_eq`, `unicyclic_exists_cycle`, `not_isContained_of_two_extra`,
  `tree_deleteEdge_partition`, `unicyclic_hang_partition`, `cycle_edge_iff_isCycleEdgePos`.
-/

public section

open Cslib.Algorithms.Lean SimpleGraph

namespace Papers.arxiv_1709_09152

section TreeDecompPrimitives

/-! ### 1. Tick-Accounted Search and Pair-Filtering Helpers -/

/-- Find the first element satisfying `p` in `TimeM ℕ`, ticking `1` per element inspected. -/
def findListM {α : Type*} (p : α → Bool) : List α → TimeM ℕ (Option α)
  | [] => TimeM.tick 1 *> pure none
  | a :: l => do
    TimeM.tick 1
    if p a then pure (some a) else findListM p l

theorem findListM_ret {α : Type*} (p : α → Bool) (l : List α) :
    (findListM p l).ret = l.find? p := by
  induction l with
  | nil => simp [findListM]
  | cons a l ih =>
    simp only [findListM, TimeM.ret_bind, List.find?_cons]
    cases hp : p a <;> simp [ih]

theorem findListM_time_le {α : Type*} (p : α → Bool) (l : List α) :
    (findListM p l).time ≤ l.length + 1 := by
  induction l with
  | nil => simp [findListM]
  | cons a l ih =>
    simp only [findListM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp only [TimeM.time_pure]; omega
    · omega

/-- Find the index (offset by `idx`) of the first element satisfying `p` in `TimeM ℕ`. -/
def findIdxListM {α : Type*} (p : α → Bool) : ℕ → List α → TimeM ℕ (Option ℕ)
  | _, [] => TimeM.tick 1 *> pure none
  | idx, a :: l => do
    TimeM.tick 1
    if p a then pure (some idx) else findIdxListM p (idx + 1) l

theorem findIdxListM_ret {α : Type*} (p : α → Bool) (l : List α) :
    ∀ idx r : ℕ,
      ((findIdxListM p idx l).ret = some r ↔
        ∃ j : Fin l.length, r = idx + j.val ∧ p l[j] = true ∧
          ∀ j' : Fin l.length, j'.val < j.val → p l[j'] = false) := by
  induction l with
  | nil => intro idx r; simp [findIdxListM]
  | cons a l ih =>
    intro idx r
    simp only [findIdxListM, TimeM.ret_bind]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, ih (idx + 1) r]
      constructor
      · rintro ⟨j, hr, hp, hmin⟩
        refine ⟨j.succ, by simp [hr]; omega, by simpa using hp, fun j' hj' ↦ ?_⟩
        cases j' using Fin.cases with
        | zero => simpa using hpa
        | succ k => simpa using hmin k (by simpa using hj')
      · rintro ⟨j, hr, hp, hmin⟩
        cases j using Fin.cases with
        | zero => simp [hpa] at hp
        | succ k =>
          refine ⟨k, by simp [hr]; omega, by simpa using hp, fun k' hk' ↦ ?_⟩
          simpa using hmin k'.succ (by simpa using hk')
    · simp only [↓reduceIte, TimeM.ret_pure, Option.some.injEq]
      constructor
      · intro h; subst h
        exact ⟨⟨0, by simp⟩, by simp, by simpa using hpa, fun j' hj' ↦ by simp at hj'⟩
      · rintro ⟨j, hr, _, hmin⟩
        cases j using Fin.cases with
        | zero => simpa using hr.symm
        | succ k =>
          have := hmin ⟨0, by simp⟩ (by simp)
          simp [hpa] at this

theorem findIdxListM_time_le {α : Type*} (p : α → Bool) (l : List α) :
    ∀ idx : ℕ, (findIdxListM p idx l).time ≤ l.length + 1 := by
  induction l with
  | nil => intro _; simp [findIdxListM]
  | cons a l ih =>
    intro idx
    simp only [findIdxListM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp only [TimeM.time_pure]; omega
    · have := ih (idx + 1); omega

private def filterPairsAuxM {m : ℕ} (p : Fin m → Fin m → Bool) (a : Fin m) :
    List (Fin m) → TimeM ℕ (List (Fin m × Fin m))
  | [] => TimeM.tick 1 *> pure []
  | b :: bs => do
    TimeM.tick 1
    let rest ← filterPairsAuxM p a bs
    pure (if p a b then (a, b) :: rest else rest)

private lemma filterPairsAuxM_ret {m : ℕ} (p : Fin m → Fin m → Bool) (a : Fin m)
    (bs : List (Fin m)) :
    (filterPairsAuxM p a bs).ret = (bs.filter (p a)).map (fun b ↦ (a, b)) := by
  induction bs with
  | nil => simp [filterPairsAuxM]
  | cons b bs ih =>
    simp only [filterPairsAuxM, TimeM.ret_bind, TimeM.ret_pure, ih, List.filter_cons]
    cases p a b <;> simp

private lemma filterPairsAuxM_time_le {m : ℕ} (p : Fin m → Fin m → Bool) (a : Fin m)
    (bs : List (Fin m)) :
    (filterPairsAuxM p a bs).time ≤ bs.length + 1 := by
  induction bs with
  | nil => simp [filterPairsAuxM]
  | cons b bs ih =>
    simp only [filterPairsAuxM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      List.length_cons]
    omega

private def filterPairsLoopM {m : ℕ} (p : Fin m → Fin m → Bool) :
    List (Fin m) → TimeM ℕ (List (Fin m × Fin m))
  | [] => TimeM.tick 1 *> pure []
  | a :: as => do
    let row ← filterPairsAuxM p a (List.finRange m)
    let rest ← filterPairsLoopM p as
    TimeM.tick (row.length + 1)
    pure (row ++ rest)

/-- Filter all pairs `(a, b) : Fin m × Fin m` satisfying `p a b` in `O(m^2)` ticks. -/
def filterPairsM {m : ℕ} (p : Fin m → Fin m → Bool) : TimeM ℕ (List (Fin m × Fin m)) :=
  filterPairsLoopM p (List.finRange m)

private lemma filterPairsLoopM_mem {m : ℕ} (p : Fin m → Fin m → Bool) (as : List (Fin m))
    (x : Fin m × Fin m) :
    x ∈ (filterPairsLoopM p as).ret ↔ x.1 ∈ as ∧ p x.1 x.2 = true := by
  induction as with
  | nil => simp [filterPairsLoopM]
  | cons a as ih =>
    simp only [filterPairsLoopM, TimeM.ret_bind, TimeM.ret_pure, filterPairsAuxM_ret,
      List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange, true_and, ih,
      List.mem_cons]
    constructor
    · rintro (⟨b, hpb, rfl⟩ | ⟨ha, hp⟩)
      · exact ⟨Or.inl rfl, hpb⟩
      · exact ⟨Or.inr ha, hp⟩
    · rintro ⟨rfl | ha, hp⟩
      · left; exact ⟨x.2, hp, Prod.eta x⟩
      · right; exact ⟨ha, hp⟩

private lemma filterPairsLoopM_nodup {m : ℕ} (p : Fin m → Fin m → Bool) {as : List (Fin m)}
    (hnd : as.Nodup) : (filterPairsLoopM p as).ret.Nodup := by
  induction as with
  | nil => simp [filterPairsLoopM]
  | cons a as ih =>
    obtain ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hnd
    simp only [filterPairsLoopM, TimeM.ret_bind, TimeM.ret_pure, filterPairsAuxM_ret]
    rw [List.nodup_append]
    refine ⟨?_, ih hnd_as, ?_⟩
    · exact ((List.nodup_finRange m).filter _).map (fun _ _ h ↦ (Prod.mk.inj h).2)
    · intro x hx y hy heq
      subst heq
      rw [List.mem_map] at hx
      obtain ⟨b, _, rfl⟩ := hx
      exact ha_not ((filterPairsLoopM_mem p as (a, b)).mp hy).1

theorem filterPairsM_mem {m : ℕ} (p : Fin m → Fin m → Bool) (x : Fin m × Fin m) :
    x ∈ (filterPairsM p).ret ↔ p x.1 x.2 = true := by
  simp [filterPairsM, filterPairsLoopM_mem]

theorem filterPairsM_nodup {m : ℕ} (p : Fin m → Fin m → Bool) :
    (filterPairsM p).ret.Nodup :=
  filterPairsLoopM_nodup p (List.nodup_finRange m)

theorem filterPairsM_length_le {m : ℕ} (p : Fin m → Fin m → Bool) :
    (filterPairsM p).ret.length ≤ m * m := by
  have hle := (filterPairsM_nodup p).length_le_card
  simpa [Fintype.card_prod, Fintype.card_fin] using hle

theorem filterPairsM_time_le {m : ℕ} (p : Fin m → Fin m → Bool) :
    (filterPairsM p).time ≤ m * (2 * m + 2) + 1 := by
  have hloop : ∀ as : List (Fin m),
      (filterPairsLoopM p as).time ≤ as.length * (2 * m + 2) + 1 := by
    intro as
    induction as with
    | nil => simp [filterPairsLoopM]
    | cons a as ih =>
      simp only [filterPairsLoopM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
        List.length_cons, add_zero]
      have haux := filterPairsAuxM_time_le p a (List.finRange m)
      rw [List.length_finRange] at haux
      have hlen : (filterPairsAuxM p a (List.finRange m)).ret.length ≤ m := by
        rw [filterPairsAuxM_ret, List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
      nlinarith
  simpa [filterPairsM] using hloop (List.finRange m)

/-! ### 2. Computable BFS Spanning Tree and Extra-Edge Decomposition -/

/-- Spanning subgraph induced by a parent table `par : Fin m → Option (Fin m)`. -/
def treeOfPar {m : ℕ} (G : SimpleGraph (Fin m)) (par : Fin m → Option (Fin m)) :
    SimpleGraph (Fin m) where
  Adj u v := G.Adj u v ∧ (par v = some u ∨ par u = some v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

instance instDecidableRelTreeOfPar {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (par : Fin m → Option (Fin m)) :
    DecidableRel (treeOfPar G par).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u v ∧ (par v = some u ∨ par u = some v)))

theorem treeOfPar_le {m : ℕ} (G : SimpleGraph (Fin m)) (par : Fin m → Option (Fin m)) :
    treeOfPar G par ≤ G := fun _ _ h ↦ h.1

/-- Computable BFS spanning-tree parent table and list of non-tree edges `(a, b)` with `a < b`. -/
def bfsTreeDecompM {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (r : Fin m) :
    TimeM ℕ ((Fin m → Option (Fin m)) × List (Fin m × Fin m)) := do
  let dist ← bfsDistM G r
  let parList ← mapListM (fun u : Fin m ↦
    if u = r then TimeM.tick 1 *> pure none
    else findListM (fun p : Fin m ↦ decide (G.Adj p u ∧ dist p + 1 = dist u)) (List.finRange m))
    (List.finRange m)
  let parArr := parList.toArray
  let par : Fin m → Option (Fin m) := fun u ↦ parArr.getD u.val none
  let extra ← filterPairsM (fun a b : Fin m ↦
    decide (a.val < b.val ∧ G.Adj a b ∧ ¬ (treeOfPar G par).Adj a b))
  TimeM.tick 1
  pure (par, extra)

private lemma bfsTreeDecompM_par_spec {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (r : Fin m) (hG : G.Connected) :
    let par := (bfsTreeDecompM G r).ret.1
    par r = none ∧
      ∀ u : Fin m, u ≠ r →
        ∃ p : Fin m, par u = some p ∧ G.Adj p u ∧ G.dist r p + 1 = G.dist r u := by
  intro par
  have hpar_eq : ∀ u : Fin m, par u =
      if u = r then none
      else (List.finRange m).find?
        (fun p : Fin m ↦ decide (G.Adj p u ∧ (bfsDistM G r).ret p + 1 = (bfsDistM G r).ret u)) := by
    intro u
    dsimp only [par, bfsTreeDecompM]
    simp only [TimeM.ret_bind, TimeM.ret_pure, mapListM_ret]
    let g : Fin m → Option (Fin m) := fun u' ↦
      (if u' = r then (TimeM.tick 1 *> pure none : TimeM ℕ (Option (Fin m)))
       else findListM (fun p : Fin m ↦
         decide (G.Adj p u' ∧ (bfsDistM G r).ret p + 1 = (bfsDistM G r).ret u'))
         (List.finRange m)).ret
    have hu : u.val < ((List.finRange m).map g).toArray.size := by simp [u.isLt]
    change ((List.finRange m).map g).toArray.getD u.val none = _
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu]
    simp only [Option.getD_some, List.getElem_toArray, List.getElem_map, List.getElem_finRange,
      Fin.cast_mk, Fin.eta, g]
    by_cases hur : u = r
    · simp [hur]
    · simp only [hur, ↓reduceIte, findListM_ret]
  refine ⟨by rw [hpar_eq r]; simp, fun u hur ↦ ?_⟩
  rw [hpar_eq u]
  simp only [hur, ↓reduceIte]
  have hreach : G.Reachable r u := hG r u
  have hpos : 0 < G.dist r u := hreach.pos_dist_of_ne hur.symm
  obtain ⟨q, hqlen⟩ := hreach.exists_walk_length_eq_dist
  have hnotnil : ¬ q.Nil := by
    intro hnil; rw [Walk.length_eq_zero_iff.mpr hnil] at hqlen; omega
  let p₀ := q.penultimate
  have hp₀_adj : G.Adj p₀ u := q.adj_penultimate hnotnil
  have hp₀_dist : G.dist r p₀ + 1 = G.dist r u := by
    have hmem : p₀ ∈ q.support := Walk.getVert_mem_support q (q.length - 1)
    have hle : G.dist r p₀ ≤ G.dist r u - 1 := by
      have h1 := SimpleGraph.dist_le (q.takeUntil p₀ hmem)
      have hlt := Walk.length_takeUntil_lt_length hmem hp₀_adj.ne
      omega
    have hge : G.dist r u ≤ G.dist r p₀ + 1 := by
      have h1 := (hG r p₀).dist_triangle_left u
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hp₀_adj] at h1; exact h1
    omega
  have hex : ∃ p ∈ List.finRange m,
      decide (G.Adj p u ∧ (bfsDistM G r).ret p + 1 = (bfsDistM G r).ret u) = true := by
    refine ⟨p₀, List.mem_finRange p₀, ?_⟩
    rw [decide_eq_true_eq, bfsDistM_eq_dist G (hG r p₀), bfsDistM_eq_dist G hreach]
    exact ⟨hp₀_adj, hp₀_dist⟩
  obtain ⟨p, hp_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hpred := List.find?_some hp_eq
  rw [decide_eq_true_eq, bfsDistM_eq_dist G (hG r p), bfsDistM_eq_dist G hreach] at hpred
  exact ⟨p, hp_eq, hpred.1, hpred.2⟩

/-- The BFS parent subgraph `treeOfPar G par` is a spanning tree of any connected `G`. -/
theorem bfsTreeDecompM_isTree {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (r : Fin m) (hG : G.Connected) :
    (treeOfPar G (bfsTreeDecompM G r).ret.1).IsTree := by
  have : Nonempty (Fin m) := ⟨r⟩
  let par := (bfsTreeDecompM G r).ret.1
  let T := treeOfPar G par
  obtain ⟨hpar_r, hpar_spec⟩ := bfsTreeDecompM_par_spec G r hG
  have hreach_r : ∀ d : ℕ, ∀ u : Fin m, G.dist r u = d → T.Reachable r u := by
    intro d
    induction d with
    | zero =>
      intro u hd
      have hur : r = u := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd).resolve_right
        (not_not.mpr (hG r u))
      subst hur; exact Reachable.refl r
    | succ d ih =>
      intro u hd
      have hur : u ≠ r := fun h ↦ by subst h; simp at hd
      obtain ⟨p, hpar_u, hadj, hdp⟩ := hpar_spec u hur
      have hp_reach : T.Reachable r p := ih p (by omega)
      exact hp_reach.trans (Adj.reachable ⟨hadj, Or.inl hpar_u⟩)
  have hconn : T.Connected := ⟨fun u v ↦ (hreach_r _ u rfl).symm.trans (hreach_r _ v rfl)⟩
  have hacyc : T.IsAcyclic := by
    intro u c hc
    let S : Finset (Fin m) := c.support.toFinset
    have hSne : S.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨w, hwS, hwmax⟩ := S.exists_max_image (fun x ↦ G.dist r x) hSne
    have hw : w ∈ c.support := List.mem_toFinset.mp hwS
    let c' := c.rotate w hw
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hw).mpr hc
    have hlen3 : 3 ≤ c'.length := hc'.three_le_length
    let a := c'.getVert 1
    let b := c'.getVert (c'.length - 1)
    have hwa : T.Adj w a := by
      have h := c'.adj_getVert_succ (i := 0) (by omega)
      simpa [a] using h
    have hwb : T.Adj w b := by
      have h := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
      have hlast : c'.getVert (c'.length - 1 + 1) = w := by
        rw [show c'.length - 1 + 1 = c'.length by omega, Walk.getVert_length]
      rw [hlast] at h
      exact h.symm
    have hmem_rot : ∀ x ∈ c'.support, x ∈ c.support := by
      intro x hx
      have hcons : c'.support = w :: c'.support.tail := by cases c' <;> rfl
      rw [hcons, List.mem_cons] at hx
      rcases hx with rfl | htail
      · exact hw
      · exact List.mem_of_mem_tail ((Walk.support_rotate c w hw).mem_iff.mp htail)
    have ha_le : G.dist r a ≤ G.dist r w :=
      hwmax a (List.mem_toFinset.mpr (hmem_rot a (Walk.getVert_mem_support c' 1)))
    have hb_le : G.dist r b ≤ G.dist r w :=
      hwmax b (List.mem_toFinset.mpr (hmem_rot b (Walk.getVert_mem_support c' (c'.length - 1))))
    have hpar_wa : par w = some a := by
      rcases hwa.2 with hpa | hpw
      · exfalso
        have har : a ≠ r := fun h ↦ by
          dsimp only [par] at hpa; rw [h, hpar_r] at hpa; exact absurd hpa (by simp)
        obtain ⟨p, hp_eq, _, hdp⟩ := hpar_spec a har
        have : p = w := Option.some.inj (hp_eq.symm.trans hpa)
        subst this; omega
      · exact hpw
    have hpar_wb : par w = some b := by
      rcases hwb.2 with hpb | hpw
      · exfalso
        have hbr : b ≠ r := fun h ↦ by
          dsimp only [par] at hpb; rw [h, hpar_r] at hpb; exact absurd hpb (by simp)
        obtain ⟨p, hp_eq, _, hdp⟩ := hpar_spec b hbr
        have : p = w := Option.some.inj (hp_eq.symm.trans hpb)
        subst this; omega
      · exact hpw
    have hab : a = b := Option.some.inj (hpar_wa.symm.trans hpar_wb)
    have hnd : c'.support.tail.Nodup := hc'.support_nodup
    have hsup_len : c'.support.tail.length = c'.length := by
      rw [List.length_tail, Walk.length_support]; omega
    have ha_eq : c'.support.tail[0]'(by omega) = a := by
      rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c' (by omega)]
    have hb_eq : c'.support.tail[c'.length - 2]'(by omega) = b := by
      rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c' (by omega)]
      congr 1; omega
    have hinj := (List.Nodup.getElem_inj_iff hnd).mp (ha_eq.trans (hab.trans hb_eq.symm))
    omega
  exact ⟨hconn, hacyc⟩

theorem bfsTreeDecompM_extra_mem {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (r : Fin m) (a b : Fin m) :
    (a, b) ∈ (bfsTreeDecompM G r).ret.2 ↔
      a.val < b.val ∧ G.Adj a b ∧ ¬ (treeOfPar G (bfsTreeDecompM G r).ret.1).Adj a b := by
  dsimp only [bfsTreeDecompM]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  rw [filterPairsM_mem, decide_eq_true_eq]

theorem bfsTreeDecompM_extra_nodup {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (r : Fin m) : (bfsTreeDecompM G r).ret.2.Nodup := by
  dsimp only [bfsTreeDecompM]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  exact filterPairsM_nodup _

theorem bfsTreeDecompM_extra_card {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (r : Fin m) (hG : G.Connected) :
    (bfsTreeDecompM G r).ret.2.length + (m - 1) = G.edgeSet.ncard := by
  classical
  let par := (bfsTreeDecompM G r).ret.1
  let T := treeOfPar G par
  let extra := (bfsTreeDecompM G r).ret.2
  have hTree : T.IsTree := bfsTreeDecompM_isTree G r hG
  have hT_card : T.edgeFinset.card = m - 1 := by
    have h := hTree.card_edgeFinset
    rw [Fintype.card_fin] at h
    have hm : 0 < m := Fin.pos r
    omega
  have hT_sub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono (treeOfPar_le G par) he
  let toEdge : Fin m × Fin m → Sym2 (Fin m) := fun p ↦ s(p.1, p.2)
  have hinj : Set.InjOn toEdge (extra.toFinset : Set (Fin m × Fin m)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (bfsTreeDecompM_extra_mem G r p₁.1 p₁.2).mp (List.mem_toFinset.mp hp₁)
    have h2 := (bfsTreeDecompM_extra_mem G r p₂.1 p₂.2).mp (List.mem_toFinset.mp hp₂)
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · omega
  have himg : extra.toFinset.image toEdge = G.edgeFinset \ T.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, toEdge]
      constructor
      · rintro ⟨⟨a, b⟩, hab, heq⟩
        have h := (bfsTreeDecompM_extra_mem G r a b).mp hab
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h.2.1, h.2.2⟩
        · exact ⟨h.2.1.symm, fun ht ↦ h.2.2 ht.symm⟩
      · rintro ⟨hg, hnt⟩
        have hne : x ≠ y := hg.ne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨(x, y), (bfsTreeDecompM_extra_mem G r x y).mpr ⟨hlt, hg, hnt⟩, rfl⟩
        · exact ⟨(y, x), (bfsTreeDecompM_extra_mem G r y x).mpr
            ⟨hgt, hg.symm, fun ht ↦ hnt ht.symm⟩, Sym2.eq_swap⟩
  have hcard_ex : extra.length = (G.edgeFinset \ T.edgeFinset).card := by
    rw [← himg, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup
      (bfsTreeDecompM_extra_nodup G r)]
  have hncard_G : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [hcard_ex, ← hT_card, Finset.card_sdiff_add_card_eq_card hT_sub, hncard_G]

theorem bfsTreeDecompM_time_le {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (r : Fin m) : (bfsTreeDecompM G r).time ≤ 6 * (m + 1) ^ 3 := by
  simp only [bfsTreeDecompM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  have hbfs := bfsDistM_time_le G r
  have hpar := mapListM_time_le (B := m + 1)
    (fun u : Fin m ↦
      if u = r then TimeM.tick 1 *> pure none
      else findListM (fun p : Fin m ↦
        decide (G.Adj p u ∧ (bfsDistM G r).ret p + 1 = (bfsDistM G r).ret u)) (List.finRange m))
    (List.finRange m) (fun u _ ↦ by
      split_ifs
      · simp
      · simpa using findListM_time_le _ (List.finRange m))
  rw [List.length_finRange] at hpar
  let parFun : Fin m → Option (Fin m) := fun u ↦
    ((mapListM (fun u : Fin m ↦
      if u = r then TimeM.tick 1 *> pure none
      else findListM (fun p : Fin m ↦
        decide (G.Adj p u ∧ (bfsDistM G r).ret p + 1 = (bfsDistM G r).ret u)) (List.finRange m))
      (List.finRange m)).ret.toArray).getD u.val none
  have hex := filterPairsM_time_le
    (fun a b : Fin m ↦ decide (a.val < b.val ∧ G.Adj a b ∧ ¬ (treeOfPar G parFun).Adj a b))
  dsimp only [parFun] at hex
  nlinarith

/-! ### 3. Computable Path Extraction in a Tree -/

private def treePathStepM {m : ℕ} (T : SimpleGraph (Fin m)) [DecidableRel T.Adj]
    (distB : Fin m → ℕ) : ℕ → Fin m → TimeM ℕ (List (Fin m))
  | 0, cur => TimeM.tick 1 *> pure [cur]
  | s + 1, cur => do
    let nxtOpt ← findListM (fun w : Fin m ↦ decide (T.Adj cur w ∧ distB w = s)) (List.finRange m)
    match nxtOpt with
    | some nxt =>
      let rest ← treePathStepM T distB s nxt
      TimeM.tick 1
      pure (cur :: rest)
    | none => TimeM.tick 1 *> pure [cur]

/-- Computable shortest-path vertex list from `a` to `b` in `T : SimpleGraph (Fin m)`. -/
def treePathM {m : ℕ} (T : SimpleGraph (Fin m)) [DecidableRel T.Adj] (a b : Fin m) :
    TimeM ℕ (List (Fin m)) := do
  let distB ← bfsDistM T b
  treePathStepM T distB (min (distB a) m) a

theorem treePathM_length_le {m : ℕ} (T : SimpleGraph (Fin m)) [DecidableRel T.Adj] (a b : Fin m) :
    (treePathM T a b).ret.length ≤ m + 1 := by
  have hstep : ∀ (d : Fin m → ℕ) (s : ℕ) (cur : Fin m),
      (treePathStepM T d s cur).ret.length ≤ s + 1 := by
    intro d s
    induction s with
    | zero => intro _; simp [treePathStepM]
    | succ s ih =>
      intro cur
      simp only [treePathStepM, TimeM.ret_bind]
      cases (findListM _ (List.finRange m)).ret with
      | none => simp
      | some nxt =>
        simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
        have := ih nxt; omega
  simp only [treePathM, TimeM.ret_bind]
  have hs := hstep (bfsDistM T b).ret (min ((bfsDistM T b).ret a) m) a
  have hm : min ((bfsDistM T b).ret a) m ≤ m := Nat.min_le_right _ _
  omega

theorem treePathM_spec {m : ℕ} (T : SimpleGraph (Fin m)) [DecidableRel T.Adj]
    (hT : T.Connected) (a b : Fin m) :
    ∃ p : T.Walk a b, p.IsPath ∧ p.support = (treePathM T a b).ret ∧
      p.length = T.dist a b := by
  have hstep : ∀ (s : ℕ) (cur : Fin m), T.dist b cur = s →
      ∃ p : T.Walk cur b, p.IsPath ∧ p.support = (treePathStepM T (bfsDistM T b).ret s cur).ret ∧
        p.length = s := by
    intro s
    induction s with
    | zero =>
      intro cur hcur
      have hcb : b = cur := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hcur).resolve_right
        (not_not.mpr (hT b cur))
      subst hcb
      exact ⟨Walk.nil, Walk.IsPath.nil, by simp [treePathStepM], rfl⟩
    | succ s ih =>
      intro cur hcur
      have hne : cur ≠ b := fun h ↦ by subst h; simp at hcur
      obtain ⟨q, hqlen⟩ := (hT b cur).exists_walk_length_eq_dist
      have hnotnil : ¬ q.Nil := by
        intro hnil; rw [Walk.length_eq_zero_iff.mpr hnil] at hqlen; omega
      let w₀ := q.penultimate
      have hw₀_adj : T.Adj w₀ cur := q.adj_penultimate hnotnil
      have hw₀_dist : T.dist b w₀ = s := by
        have hmem : w₀ ∈ q.support := Walk.getVert_mem_support q (q.length - 1)
        have hle : T.dist b w₀ ≤ s := by
          have h1 := SimpleGraph.dist_le (q.takeUntil w₀ hmem)
          have hlt := Walk.length_takeUntil_lt_length hmem hw₀_adj.ne
          omega
        have hge : s + 1 ≤ T.dist b w₀ + 1 := by
          have h1 := (hT b w₀).dist_triangle_left cur
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hw₀_adj, hcur] at h1; exact h1
        omega
      have hex : ∃ w ∈ List.finRange m,
          decide (T.Adj cur w ∧ (bfsDistM T b).ret w = s) = true := by
        refine ⟨w₀, List.mem_finRange w₀, ?_⟩
        rw [decide_eq_true_eq, bfsDistM_eq_dist T (hT b w₀)]
        exact ⟨hw₀_adj.symm, hw₀_dist⟩
      obtain ⟨nxt, hnxt_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hpred := List.find?_some hnxt_eq
      rw [decide_eq_true_eq, bfsDistM_eq_dist T (hT b nxt)] at hpred
      obtain ⟨p_rest, hp_path, hp_supp, hp_len⟩ := ih nxt hpred.2
      have hcur_not : cur ∉ p_rest.support := by
        intro hmem
        have hle : T.dist b cur ≤ p_rest.length := by
          have h1 := SimpleGraph.dist_le (p_rest.dropUntil cur hmem)
          have h2 := Walk.length_dropUntil_le_length p_rest hmem
          rw [SimpleGraph.dist_comm]; omega
        omega
      refine ⟨Walk.cons hpred.1 p_rest, Walk.IsPath.cons hp_path hcur_not, ?_, by simp [hp_len]⟩
      simp only [treePathStepM, TimeM.ret_bind, findListM_ret, hnxt_eq, TimeM.ret_pure,
        Walk.support_cons, hp_supp]
  have hda_lt : (bfsDistM T b).ret a < m := (bfsDistM_lt_iff_reachable T b a).mpr (hT b a)
  have hmin : min ((bfsDistM T b).ret a) m = T.dist b a := by
    rw [Nat.min_eq_left hda_lt.le, bfsDistM_eq_dist T (hT b a)]
  obtain ⟨p, hp_path, hp_supp, hp_len⟩ := hstep (T.dist b a) a rfl
  refine ⟨p, hp_path, ?_, by rw [hp_len, SimpleGraph.dist_comm]⟩
  simp only [treePathM, TimeM.ret_bind, hmin, hp_supp]

theorem treePathM_time_le {m : ℕ} (T : SimpleGraph (Fin m)) [DecidableRel T.Adj]
    (a b : Fin m) : (treePathM T a b).time ≤ 6 * (m + 1) ^ 3 := by
  have hstep : ∀ (s : ℕ) (cur : Fin m), (treePathStepM T (bfsDistM T b).ret s cur).time ≤
      s * (m + 2) + 1 := by
    intro s
    induction s with
    | zero => intro _; simp [treePathStepM]
    | succ s ih =>
      intro cur
      simp only [treePathStepM, TimeM.time_bind]
      have hf := findListM_time_le
        (fun w : Fin m ↦ decide (T.Adj cur w ∧ (bfsDistM T b).ret w = s)) (List.finRange m)
      rw [List.length_finRange] at hf
      cases (findListM (fun w : Fin m ↦ decide (T.Adj cur w ∧ (bfsDistM T b).ret w = s))
          (List.finRange m)).ret with
      | none => simp only [TimeM.time_seqRight, TimeM.time_tick, TimeM.time_pure]; nlinarith
      | some nxt =>
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
        have := ih nxt
        nlinarith
  simp only [treePathM, TimeM.time_bind]
  have hbfs := bfsDistM_time_le T b
  have hs := hstep (min ((bfsDistM T b).ret a) m) a
  have hmin : min ((bfsDistM T b).ret a) m ≤ m := Nat.min_le_right _ _
  have hmul : min ((bfsDistM T b).ret a) m * (m + 2) ≤ m * (m + 2) :=
    Nat.mul_le_mul_right (m + 2) hmin
  nlinarith

/-! ### 4. Edge-Deleted Graphs, Cycle Indexing, and Unicyclic Structure -/

/-- Graph obtained by deleting a single undirected edge `s(a, b)`. -/
def deleteEdge {m : ℕ} (G : SimpleGraph (Fin m)) (a b : Fin m) : SimpleGraph (Fin m) where
  Adj x y := G.Adj x y ∧ s(x, y) ≠ s(a, b)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

instance instDecidableRelDeleteEdge {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (a b : Fin m) : DecidableRel (deleteEdge G a b).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x y ∧ s(x, y) ≠ s(a, b)))

theorem deleteEdge_le {m : ℕ} (G : SimpleGraph (Fin m)) (a b : Fin m) :
    deleteEdge G a b ≤ G := fun _ _ h ↦ h.1

theorem deleteEdge_adj_iff {m : ℕ} (G : SimpleGraph (Fin m)) (a b x y : Fin m) :
    (deleteEdge G a b).Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ s(a, b) := by rfl

/-- Cycle-edge test via vertex position lookup `pos : Fin m → Option ℕ` on an `L`-cycle. -/
def isCycleEdgePos {m : ℕ} (L : ℕ) (pos : Fin m → Option ℕ) (x y : Fin m) : Bool :=
  match pos x, pos y with
  | some i, some j => decide ((i + 1) % L = j ∨ (j + 1) % L = i)
  | _, _ => false

theorem isCycleEdgePos_eq_true_iff {m : ℕ} (L : ℕ) (pos : Fin m → Option ℕ) (x y : Fin m) :
    isCycleEdgePos L pos x y = true ↔
      ∃ i j : ℕ, pos x = some i ∧ pos y = some j ∧ ((i + 1) % L = j ∨ (j + 1) % L = i) := by
  unfold isCycleEdgePos
  cases hpx : pos x <;> cases hpy : pos y <;> simp

/-- Graph obtained by deleting all cycle edges encoded by `(L, pos)`. -/
def deleteCycleOfPos {m : ℕ} (G : SimpleGraph (Fin m)) (L : ℕ)
    (pos : Fin m → Option ℕ) : SimpleGraph (Fin m) where
  Adj x y := G.Adj x y ∧ isCycleEdgePos L pos x y = false
  symm := ⟨fun x y h ↦ by
    refine ⟨h.1.symm, ?_⟩
    have hsym : isCycleEdgePos L pos y x = isCycleEdgePos L pos x y := by
      unfold isCycleEdgePos
      cases pos x <;> cases pos y <;> simp [or_comm]
    rw [hsym, h.2]⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

theorem deleteCycleOfPos_adj_iff {m : ℕ} (G : SimpleGraph (Fin m)) (L : ℕ)
    (pos : Fin m → Option ℕ) (x y : Fin m) :
    (deleteCycleOfPos G L pos).Adj x y ↔ G.Adj x y ∧ isCycleEdgePos L pos x y = false := by rfl

instance instDecidableRelDeleteCycleOfPos {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (L : ℕ) (pos : Fin m → Option ℕ) :
    DecidableRel (deleteCycleOfPos G L pos).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x y ∧ isCycleEdgePos L pos x y = false))

/-- Build a position lookup table for a list `cyc : List (Fin m)` in `O(m^2)` ticks. -/
def buildPosM {m : ℕ} (cyc : List (Fin m)) : TimeM ℕ (Fin m → Option ℕ) := do
  let vals ← mapListM (fun u : Fin m ↦ findIdxListM (fun x ↦ decide (x = u)) 0 cyc)
    (List.finRange m)
  let arr := vals.toArray
  TimeM.tick 1
  pure (fun u ↦ arr.getD u.val none)

theorem buildPosM_ret_iff {m : ℕ} {cyc : List (Fin m)} (hnd : cyc.Nodup)
    (u : Fin m) (i : ℕ) :
    (buildPosM cyc).ret u = some i ↔ ∃ hi : i < cyc.length, cyc[i] = u := by
  simp only [buildPosM, TimeM.ret_bind, TimeM.ret_pure, mapListM_ret]
  let g : Fin m → Option ℕ := fun u' ↦ (findIdxListM (fun x ↦ decide (x = u')) 0 cyc).ret
  have hu : u.val < ((List.finRange m).map g).toArray.size := by simp [u.isLt]
  change ((List.finRange m).map g).toArray.getD u.val none = some i ↔ _
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu]
  simp only [Option.getD_some, List.getElem_toArray, List.getElem_map, List.getElem_finRange,
    Fin.cast_mk, Fin.eta, g]
  rw [findIdxListM_ret]
  simp only [zero_add, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨j, rfl, hj, _⟩; exact ⟨j.isLt, hj⟩
  · rintro ⟨hi, hj⟩
    refine ⟨⟨i, hi⟩, rfl, hj, fun j' hj' hEq ↦ ?_⟩
    have hval : j'.val = i := (List.Nodup.getElem_inj_iff hnd).mp (hEq.trans hj.symm)
    dsimp at hj'
    omega

theorem buildPosM_time_le {m : ℕ} (cyc : List (Fin m)) :
    (buildPosM cyc).time ≤ m * (cyc.length + 2) + 2 := by
  simp only [buildPosM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  have hm := mapListM_time_le (B := cyc.length + 1)
    (fun u : Fin m ↦ findIdxListM (fun x ↦ decide (x = u)) 0 cyc) (List.finRange m)
    (fun u _ ↦ findIdxListM_time_le _ cyc 0)
  rw [List.length_finRange] at hm
  nlinarith

/-- Cyclic rotation / reflection index on `Fin L`. -/
def rotIdx (L shift : ℕ) (rev : Bool) (j : ℕ) : ℕ :=
  if rev then (shift + L - j % L) % L else (shift + j) % L

theorem rotIdx_false (L shift j : ℕ) : rotIdx L shift false j = (shift + j) % L := by rfl

theorem rotIdx_true (L shift j : ℕ) : rotIdx L shift true j = (shift + L - j % L) % L := by rfl

theorem rotIdx_lt {L : ℕ} (hL : 0 < L) (shift : ℕ) (rev : Bool) (j : ℕ) :
    rotIdx L shift rev j < L := by
  unfold rotIdx; split_ifs <;> exact Nat.mod_lt _ hL

private lemma nat_mod_add_cancel {L a b c : ℕ} (hb : b < L) (hc : c < L)
    (h : (a + b) % L = (a + c) % L) : b = c := by
  have hm : a + b ≡ a + c [MOD L] := h
  have hbc : b ≡ c [MOD L] := Nat.ModEq.add_left_cancel' a hm
  rw [Nat.ModEq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] at hbc
  exact hbc

theorem rotIdx_inj {L : ℕ} (hL : 0 < L) (shift : ℕ) (rev : Bool) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < L) (hj₂ : j₂ < L) (h : rotIdx L shift rev j₁ = rotIdx L shift rev j₂) :
    j₁ = j₂ := by
  unfold rotIdx at h
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact nat_mod_add_cancel hj₁ hj₂ h
  · simp only [↓reduceIte, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at h
    have h1 : (shift + (L - j₁)) % L = (shift + (L - j₂)) % L := by
      have e1 : shift + L - j₁ = shift + (L - j₁) := by omega
      have e2 : shift + L - j₂ = shift + (L - j₂) := by omega
      rwa [e1, e2] at h
    by_cases h10 : j₁ = 0
    · by_cases h20 : j₂ = 0
      · exact h10.trans h20.symm
      · subst h10
        have h1' : (shift + 0) % L = (shift + (L - j₂)) % L := by
          rw [add_zero, ← Nat.add_mod_right shift L]; exact h1
        have := nat_mod_add_cancel hL (by omega : L - j₂ < L) h1'
        omega
    · by_cases h20 : j₂ = 0
      · subst h20
        have h1' : (shift + (L - j₁)) % L = (shift + 0) % L := by
          rw [add_zero, ← Nat.add_mod_right shift L]; exact h1
        have := nat_mod_add_cancel (by omega : L - j₁ < L) hL h1'
        omega
      · have := nat_mod_add_cancel (by omega : L - j₁ < L) (by omega : L - j₂ < L) h1
        omega

theorem rotIdx_adj {L : ℕ} (_hL : 3 ≤ L) (shift : ℕ) (rev : Bool) {j : ℕ} (hj : j < L) :
    (rotIdx L shift rev j + 1) % L = rotIdx L shift rev ((j + 1) % L) ∨
    (rotIdx L shift rev ((j + 1) % L) + 1) % L = rotIdx L shift rev j := by
  unfold rotIdx
  cases rev
  · left
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlast : j + 1 < L
    · rw [Nat.mod_eq_of_lt hlast, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    · have hjL : j + 1 = L := by omega
      rw [hjL, Nat.mod_self, add_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, hjL,
        Nat.add_mod_right]
  · right
    simp only [↓reduceIte, Nat.mod_eq_of_lt hj]
    by_cases hlast : j + 1 < L
    · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt hlast, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    · have hjL : j + 1 = L := by omega
      rw [hjL, Nat.mod_self, Nat.zero_mod, Nat.sub_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : shift + L - j = shift + 1 := by omega
      rw [this, show shift + L + 1 = (shift + 1) + L by omega, Nat.add_mod_right]

private lemma isCycle_cons_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hvu : G.Adj v u) (hnot : s(v, u) ∉ p.edges) :
    (Walk.cons hvu p).IsCycle :=
  ⟨⟨⟨by rw [Walk.edges_cons, List.nodup_cons]; exact ⟨hnot, hp.edges_nodup⟩⟩,
    fun h ↦ by cases h⟩, by simpa using hp.support_nodup⟩

private lemma walk_transfer_isCycle {V : Type*} {G H : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hH : ∀ e ∈ c.edges, e ∈ H.edgeSet) :
    (c.transfer H hH).IsCycle := by
  refine ⟨⟨⟨by rw [Walk.edges_transfer]; exact hc.edges_nodup⟩, ?_⟩, ?_⟩
  · intro hnil
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons _ _ => cases hnil
  · simpa [Walk.support_transfer] using hc.support_nodup

/-- Unique cycle-edge theorem: in a unicyclic graph `G = T ∪ {s(a, b)}` (where `T` is a tree and
`p : T.Walk a b` is the unique `T`-path), every cycle `c` in `G` has edge set
`{s(a, b)} ∪ p.edges`. -/
theorem unicyclic_cycle_edges_eq {m : ℕ} {G T : SimpleGraph (Fin m)} (hT : T.IsTree)
    {a b : Fin m} (hab_G : G.Adj a b)
    (hG_eq : ∀ x y : Fin m, G.Adj x y ↔ T.Adj x y ∨ s(x, y) = s(a, b))
    {p : T.Walk a b} (hp : p.IsPath)
    {u : Fin m} {c : G.Walk u u} (hc : c.IsCycle) :
    ∀ e : Sym2 (Fin m), e ∈ c.edges ↔ e = s(a, b) ∨ e ∈ p.edges := by
  have hab_in : s(a, b) ∈ c.edges := by
    by_contra hnot
    have hallT : ∀ e ∈ c.edges, e ∈ T.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        exact ((hG_eq x y).mp (c.adj_of_mem_edges he)).resolve_right (fun h ↦ hnot (h ▸ he))
    exact hT.2 (c.transfer T hallT) (walk_transfer_isCycle hc hallT)
  have ha_mem : a ∈ c.support := Walk.fst_mem_support_of_mem_edges c hab_in
  let c₁ := c.rotate a ha_mem
  have hc₁ : c₁.IsCycle := (Walk.isCycle_rotate ha_mem).mpr hc
  have hedges_rot : ∀ e, e ∈ c₁.edges ↔ e ∈ c.edges := by
    intro e
    change e ∈ ((c.dropUntil a ha_mem).append (c.takeUntil a ha_mem)).edges ↔ e ∈ c.edges
    rw [Walk.edges_append, List.mem_append]
    have hsplit := congrArg Walk.edges (Walk.take_spec c ha_mem)
    rw [Walk.edges_append] at hsplit
    rw [← hsplit, List.mem_append, or_comm]
  have hab_c₁ : s(a, b) ∈ c₁.edges := (hedges_rot _).mpr hab_in
  cases hc₁_def : c₁ with
  | nil => exact absurd Walk.Nil.nil (hc₁_def ▸ hc₁).not_nil
  | @cons _ v _ hav rest =>
    rw [hc₁_def] at hc₁ hab_c₁
    have hcase : v = b ∨ rest.penultimate = b := by
      by_cases hvb : v = b
      · exact Or.inl hvb
      · right
        have hab_rest : s(a, b) ∈ rest.edges := by
          rw [Walk.edges_cons, List.mem_cons] at hab_c₁
          refine hab_c₁.resolve_left fun h ↦ hvb ?_
          rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, _⟩
          · rfl
          · exact absurd h1 hav.ne
        have hnd_tail : (Walk.cons hav rest).support.tail.Nodup := hc₁.support_nodup
        simp only [Walk.support_cons, List.tail_cons] at hnd_tail
        have ha_only_last : ∀ i : ℕ, i < rest.length → rest.getVert i ≠ a := by
          intro i hi heq
          have hi1 : i < rest.support.length := by rw [Walk.length_support]; omega
          have hlast : rest.length < rest.support.length := by rw [Walk.length_support]; omega
          have h1 : rest.support[i] = a := by
            rw [← Walk.getVert_eq_support_getElem rest hi.le, heq]
          have h2 : rest.support[rest.length] = a := by
            rw [← Walk.getVert_eq_support_getElem rest le_rfl, Walk.getVert_length]
          have := (List.Nodup.getElem_inj_iff hnd_tail).mp (h1.trans h2.symm)
          omega
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hab_rest
        have hi_len : i < rest.length := by simpa [Walk.length_edges] using hi
        rw [Walk.getElem_edges hi] at hget
        rcases Sym2.eq_iff.mp hget with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact absurd h1 (ha_only_last i hi_len)
        · have hi_last : i + 1 = rest.length := by
            by_contra hne
            exact ha_only_last (i + 1) (by omega) h2
          have : i = rest.length - 1 := by omega
          simpa [Walk.penultimate, this] using h1
    have hrest_eq_p : ∀ (w : G.Walk b a), (Walk.cons hab_G w).IsCycle →
        ∀ e, e ∈ w.edges ↔ e ∈ p.edges := by
      intro w hw
      have hw_not_ab : s(a, b) ∉ w.edges := by
        have hnd := hw.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hw_in_T : ∀ e ∈ w.edges, e ∈ T.edgeSet := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          exact ((hG_eq x y).mp (w.adj_of_mem_edges he)).resolve_right (fun h ↦ hw_not_ab (h ▸ he))
      let wT : T.Walk b a := w.transfer T hw_in_T
      have hwT_path : wT.IsPath := by
        rw [Walk.isPath_def]
        have h1 := hw.support_nodup
        simp only [Walk.support_cons, List.tail_cons] at h1
        simpa [wT, Walk.support_transfer] using h1
      have hsub : Subsingleton (T.Path a b) := hT.2.subsingleton_path a b
      have hpeq : (⟨wT.reverse, hwT_path.reverse⟩ : T.Path a b) = ⟨p, hp⟩ := Subsingleton.elim _ _
      have hweq : wT.reverse = p := congrArg Subtype.val hpeq
      intro e
      have h1 : e ∈ w.edges ↔ e ∈ wT.edges := by simp [wT, Walk.edges_transfer]
      rw [h1, ← List.mem_reverse, ← Walk.edges_reverse, hweq]
    rcases hcase with rfl | hpen
    · intro e
      rw [← hedges_rot e, hc₁_def, Walk.edges_cons, List.mem_cons]
      exact or_congr_right (hrest_eq_p rest hc₁ e)
    · let c₂ := (Walk.cons hav rest).reverse
      have hc₂ : c₂.IsCycle := hc₁.reverse
      have hc₂_edges : ∀ e, e ∈ c₂.edges ↔ e ∈ c.edges := fun e ↦ by
        rw [← hedges_rot e, hc₁_def]
        simp [c₂, Walk.edges_reverse, Sym2.eq_swap, or_comm]
      have hrest_pos : 0 < rest.length := by
        have hlen3 := hc₁.three_le_length
        simp only [Walk.length_cons] at hlen3; omega
      have hc₂_first : c₂.getVert 1 = b := by
        have h1 : c₂.getVert 1 = (Walk.cons hav rest).getVert ((Walk.cons hav rest).length - 1) :=
          Walk.getVert_reverse (Walk.cons hav rest) 1
        rw [h1, Walk.length_cons, Nat.add_sub_cancel]
        have hstep : (Walk.cons hav rest).getVert rest.length = rest.getVert (rest.length - 1) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rest.length ≠ 0)
          rw [hk, Walk.getVert_cons_succ]; rfl
        rw [hstep]
        exact hpen
      cases hc₂_def : c₂ with
      | nil => exact absurd Walk.Nil.nil (hc₂_def ▸ hc₂).not_nil
      | @cons _ v₂ _ hav₂ rest₂ =>
        have hv₂ : v₂ = b := by simpa [hc₂_def] using hc₂_first
        subst hv₂
        rw [hc₂_def] at hc₂
        intro e
        rw [← hc₂_edges e, hc₂_def, Walk.edges_cons, List.mem_cons]
        exact or_congr_right (hrest_eq_p rest₂ hc₂ e)

/-- Any graph `H` containing spanning tree `T` plus an extra edge `s(u₁, u₂)` contains a cycle
with edge set `{s(u₁, u₂)} ∪ p.edges`. -/
theorem unicyclic_exists_cycle {m : ℕ} {H T : SimpleGraph (Fin m)} (hT_le : T ≤ H)
    {u₁ u₂ : Fin m} (hu : H.Adj u₁ u₂) (hu_nT : ¬ T.Adj u₁ u₂)
    {p : T.Walk u₁ u₂} (hp : p.IsPath) :
    ∃ c : H.Walk u₂ u₂, c.IsCycle ∧
      ∀ e : Sym2 (Fin m), e ∈ c.edges ↔ e = s(u₁, u₂) ∨ e ∈ p.edges := by
  let pH : H.Walk u₁ u₂ := p.map (SimpleGraph.Hom.ofLE hT_le)
  have hpH_path : pH.IsPath := hp.map (f := SimpleGraph.Hom.ofLE hT_le) Function.injective_id
  have hnot_mem : s(u₂, u₁) ∉ pH.edges := by
    intro hm
    rw [Walk.edges_map, List.mem_map] at hm
    obtain ⟨e, he, heq⟩ := hm
    have he_eq : e = s(u₂, u₁) := by simpa using heq
    exact hu_nT (p.adj_of_mem_edges (he_eq ▸ he)).symm
  refine ⟨Walk.cons hu.symm pH, isCycle_cons_of_isPath hpH_path hu.symm hnot_mem, fun e ↦ ?_⟩
  rw [Walk.edges_cons, List.mem_cons, Sym2.eq_swap, Walk.edges_map]
  simp

/-- A graph with two distinct non-tree edges cannot embed into a tree or unicyclic graph. -/
theorem not_isContained_of_two_extra {h k : ℕ}
    {H T_H : SimpleGraph (Fin h)} {N T_N : SimpleGraph (Fin k)}
    (hTH_le : T_H ≤ H) (hTH_conn : T_H.Connected) (hTN : T_N.IsTree)
    {u₁ v₁ u₂ v₂ : Fin h} (h1 : H.Adj u₁ v₁) (h1nT : ¬ T_H.Adj u₁ v₁)
    (h2 : H.Adj u₂ v₂) (h2nT : ¬ T_H.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hN_uni : (∀ x y, N.Adj x y ↔ T_N.Adj x y) ∨
      ∃ a b : Fin k, N.Adj a b ∧ ¬ T_N.Adj a b ∧
        ∀ x y, N.Adj x y ↔ T_N.Adj x y ∨ s(x, y) = s(a, b)) :
    ¬ (H ⊑ N) := by
  intro hsub
  rw [SimpleGraph.isContained_iff_exists_le_comap] at hsub
  obtain ⟨φ, hφ⟩ := hsub
  let homφ : H →g N := ⟨φ, fun hadj ↦ hφ hadj⟩
  obtain ⟨p₁⟩ := hTH_conn u₁ v₁
  obtain ⟨c₁, hc₁, hc₁_e⟩ := unicyclic_exists_cycle hTH_le h1 h1nT p₁.toPath.2
  have hc₁_N : (c₁.map homφ).IsCycle := hc₁.map φ.injective
  rcases hN_uni with hN_tree | ⟨a, b, hab_N, _, hN_eq⟩
  · have hNT : N = T_N := by ext x y; exact hN_tree x y
    subst hNT
    exact hTN.2 (c₁.map homφ) hc₁_N
  · obtain ⟨p₂⟩ := hTH_conn u₂ v₂
    obtain ⟨c₂, hc₂, hc₂_e⟩ := unicyclic_exists_cycle hTH_le h2 h2nT p₂.toPath.2
    have hc₂_N : (c₂.map homφ).IsCycle := hc₂.map φ.injective
    obtain ⟨pN⟩ := hTN.1 a b
    have heq1 := unicyclic_cycle_edges_eq hTN hab_N hN_eq pN.toPath.2 hc₁_N
    have heq2 := unicyclic_cycle_edges_eq hTN hab_N hN_eq pN.toPath.2 hc₂_N
    have hmem2 : Sym2.map φ s(u₂, v₂) ∈ (c₂.map homφ).edges := by
      rw [Walk.edges_map]
      exact List.mem_map_of_mem ((hc₂_e _).mpr (Or.inl rfl))
    have hmem1 : Sym2.map φ s(u₂, v₂) ∈ (c₁.map homφ).edges :=
      (heq1 _).mpr ((heq2 _).mp hmem2)
    rw [Walk.edges_map, List.mem_map] at hmem1
    obtain ⟨e, he_c1, he_map⟩ := hmem1
    have he_eq : e = s(u₂, v₂) := Sym2.map.injective φ.injective he_map
    rw [he_eq] at he_c1
    rcases (hc₁_e _).mp he_c1 with heq | hinp
    · exact hne heq.symm
    · exact h2nT (p₁.toPath.1.adj_of_mem_edges hinp)

/-- In a tree `T`, deleting edge `s(u₁, u₂)` partitions all vertices into two disjoint
components. -/
theorem tree_deleteEdge_partition {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    {u₁ u₂ : Fin m} (hu : T.Adj u₁ u₂) :
    let T' := deleteEdge T u₁ u₂
    ¬ T'.Reachable u₁ u₂ ∧ ∀ x : Fin m, T'.Reachable u₁ x ∨ T'.Reachable u₂ x := by
  intro T'
  constructor
  · rintro ⟨w⟩
    let p := w.toPath
    let pT : T.Walk u₁ u₂ := p.1.map (SimpleGraph.Hom.ofLE (deleteEdge_le T u₁ u₂))
    have hpT : pT.IsPath := p.2.map (f := SimpleGraph.Hom.ofLE (deleteEdge_le T u₁ u₂))
      Function.injective_id
    have hnot : s(u₂, u₁) ∉ pT.edges := by
      intro hm
      rw [Walk.edges_map, List.mem_map] at hm
      obtain ⟨e, he, heq⟩ := hm
      have he_eq : e = s(u₂, u₁) := by simpa using heq
      exact (p.1.adj_of_mem_edges (he_eq ▸ he)).2 Sym2.eq_swap
    exact hT.2 (Walk.cons hu.symm pT) (isCycle_cons_of_isPath hpT hu.symm hnot)
  · intro x
    obtain ⟨w⟩ := hT.1 u₁ x
    let p := w.toPath
    by_cases huse : s(u₁, u₂) ∈ p.1.edges
    · right
      have hfirst : p.1.getVert 1 = u₂ := by
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp huse
        have hi_len : i < p.1.length := by simpa [Walk.length_edges] using hi
        rw [Walk.getElem_edges hi] at hget
        have hu1_only_zero : ∀ j : ℕ, j ≤ p.1.length → p.1.getVert j = u₁ → j = 0 := by
          intro j hj hEq
          have h1 : p.1.support[j]'(by rw [Walk.length_support]; omega) = u₁ := by
            rw [← Walk.getVert_eq_support_getElem p.1 hj, hEq]
          have h2 : p.1.support[0]'(by rw [Walk.length_support]; omega) = u₁ := by
            rw [← Walk.getVert_eq_support_getElem p.1 (Nat.zero_le _), Walk.getVert_zero]
          exact (List.Nodup.getElem_inj_iff p.2.support_nodup).mp (h1.trans h2.symm)
        rcases Sym2.eq_iff.mp hget with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hi0 := hu1_only_zero i hi_len.le h1
          subst hi0; exact h2
        · have hi0 := hu1_only_zero (i + 1) hi_len h2
          omega
      cases hpdef : p.1 with
      | nil => simp [hpdef] at huse
      | @cons _ v _ huv rest =>
        have hv : v = u₂ := by simpa [hpdef] using hfirst
        subst v
        have hrest_no : s(u₁, u₂) ∉ rest.edges := by
          have hnd := p.2.edges_nodup
          rw [hpdef, Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1
        have htran : ∀ e ∈ rest.edges, e ∈ T'.edgeSet := by
          intro e he
          induction e using Sym2.ind with
          | _ a b => exact ⟨rest.adj_of_mem_edges he, fun h ↦ hrest_no (h ▸ he)⟩
        exact ⟨rest.transfer T' htran⟩
    · left
      have htran : ∀ e ∈ p.1.edges, e ∈ T'.edgeSet := by
        intro e he
        induction e using Sym2.ind with
        | _ a b => exact ⟨p.1.adj_of_mem_edges he, fun h ↦ huse (h ▸ he)⟩
      exact ⟨p.1.transfer T' htran⟩

/-- On any path `p`, if `i < j < p.support.length` then `p.support[j]` lies in
`(p.dropUntil p.support[i] _).support`. -/
private lemma walk_mem_dropUntil_support_of_lt {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    ∀ {i j : ℕ} (hi : i < p.support.length) (hj : j < p.support.length), i < j →
      p.support[j] ∈ (p.dropUntil p.support[i] (List.getElem_mem hi)).support := by
  induction p with
  | nil => intro i j hi hj hlt; simp at hj; omega
  | @cons u v w huv rest ih =>
    intro i j hi hj hlt
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    cases i with
    | zero =>
      have h0 : (Walk.cons huv rest).support[0]'hi = u := by simp
      have hdrop : (Walk.cons huv rest).dropUntil ((Walk.cons huv rest).support[0]'hi)
          (List.getElem_mem hi) = (Walk.cons huv rest).copy h0.symm rfl := by
        unfold Walk.dropUntil; simp
      rw [hdrop, Walk.support_copy]
      exact List.getElem_mem hj
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hi' : i' < rest.support.length := by simpa using hi
        have hj' : j' < rest.support.length := by simpa using hj
        have hget_i : (Walk.cons huv rest).support[i' + 1]'hi = rest.support[i']'hi' := by simp
        have hget_j : (Walk.cons huv rest).support[j' + 1]'hj = rest.support[j']'hj' := by simp
        have hne : u ≠ (Walk.cons huv rest).support[i' + 1]'hi := fun h ↦
          hnd.1 (h ▸ hget_i ▸ List.getElem_mem hi')
        have hmem_rest : (Walk.cons huv rest).support[i' + 1]'hi ∈ rest.support :=
          hget_i ▸ List.getElem_mem hi'
        have hdrop : (Walk.cons huv rest).dropUntil ((Walk.cons huv rest).support[i' + 1]'hi)
            (List.getElem_mem hi) =
            rest.dropUntil ((Walk.cons huv rest).support[i' + 1]'hi) hmem_rest := by
          conv_lhs => unfold Walk.dropUntil
          simp only [hne, ↓reduceDIte]
        rw [hdrop, hget_j]
        clear hdrop
        generalize (Walk.cons huv rest).support[i' + 1]'hi = x at hget_i hmem_rest ⊢
        subst hget_i
        exact ih hp.of_cons hi' hj' (by omega)

/-- Characterization of cycle edges via `isCycleEdgePos` for a unicyclic cycle `c`. -/
theorem cycle_edge_iff_isCycleEdgePos {m : ℕ} {G T : SimpleGraph (Fin m)}
    {a b : Fin m} (hab_G : G.Adj a b) (hab_nT : ¬ T.Adj a b)
    {p : T.Walk a b} (hp : p.IsPath)
    {c : G.Walk b b} (hc_edges : ∀ e : Sym2 (Fin m), e ∈ c.edges ↔ e = s(a, b) ∨ e ∈ p.edges)
    {pos : Fin m → Option ℕ}
    (hpos : ∀ u i, pos u = some i ↔ ∃ hi : i < p.support.length, p.support[i] = u)
    (x y : Fin m) :
    s(x, y) ∈ c.edges ↔ isCycleEdgePos p.support.length pos x y = true := by
  have hplen2 : 2 ≤ p.length := by
    by_contra hlt
    cases hpdef : p with
    | nil => exact hab_G.ne rfl
    | @cons _ v _ hav rest =>
      cases rest with
      | nil => exact hab_nT hav
      | cons _ _ => simp [hpdef] at hlt
  have hlen_s : p.support.length = p.length + 1 := Walk.length_support p
  have hL3 : 3 ≤ p.support.length := by omega
  have h0 : p.support[0]'(by omega) = a := by
    rw [← Walk.getVert_eq_support_getElem p (Nat.zero_le _), Walk.getVert_zero]
  have hlast : p.support[p.support.length - 1]'(by omega) = b := by
    rw [← List.getLast_eq_getElem (Walk.support_ne_nil p), Walk.getLast_support]
  rw [hc_edges]
  unfold isCycleEdgePos
  constructor
  · rintro (heq | hp_e)
    · rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy, (hpos a 0).mpr ⟨by omega, h0⟩,
          (hpos b (p.support.length - 1)).mpr ⟨by omega, hlast⟩, decide_eq_true_eq]
        right; rw [show p.support.length - 1 + 1 = p.support.length by omega, Nat.mod_self]
      · rw [hx, hy, (hpos b (p.support.length - 1)).mpr ⟨by omega, hlast⟩,
          (hpos a 0).mpr ⟨by omega, h0⟩, decide_eq_true_eq]
        left; rw [show p.support.length - 1 + 1 = p.support.length by omega, Nat.mod_self]
    · obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hp_e
      have hr_len : r < p.length := by simpa [Walk.length_edges] using hr
      rw [Walk.getElem_edges hr] at hget
      rcases Sym2.eq_iff.mp hget.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [(hpos _ r).mpr ⟨by omega, (Walk.getVert_eq_support_getElem p hr_len.le).symm⟩,
          (hpos _ (r + 1)).mpr ⟨by omega, (Walk.getVert_eq_support_getElem p hr_len).symm⟩,
          decide_eq_true_eq]
        left; exact Nat.mod_eq_of_lt (by omega)
      · rw [(hpos _ (r + 1)).mpr ⟨by omega, (Walk.getVert_eq_support_getElem p hr_len).symm⟩,
          (hpos _ r).mpr ⟨by omega, (Walk.getVert_eq_support_getElem p hr_len.le).symm⟩,
          decide_eq_true_eq]
        right; exact Nat.mod_eq_of_lt (by omega)
  · cases hpx : pos x with
    | none => simp
    | some ix =>
      cases hpy : pos y with
      | none => simp
      | some iy =>
        obtain ⟨hix, rfl⟩ := (hpos x ix).mp hpx
        obtain ⟨hiy, rfl⟩ := (hpos y iy).mp hpy
        simp only [decide_eq_true_eq]
        rintro (h | h)
        · by_cases hlast_i : ix + 1 = p.support.length
          · have hiy0 : iy = 0 := by rw [hlast_i, Nat.mod_self] at h; exact h.symm
            have hixl : ix = p.support.length - 1 := by omega
            left; simp only [hixl, hiy0, hlast, h0, Sym2.eq_swap]
          · have hiy' : iy = ix + 1 := by
              rw [Nat.mod_eq_of_lt (by omega)] at h; exact h.symm
            right
            have hidx : ix < p.edges.length := by rw [Walk.length_edges]; omega
            have hge := Walk.getElem_edges hidx
            have heq : s(p.support[ix], p.support[iy]) = p.edges[ix] := by
              rw [hge]; simp only [hiy',
                ← Walk.getVert_eq_support_getElem p (by omega : ix ≤ p.length),
                ← Walk.getVert_eq_support_getElem p (by omega : ix + 1 ≤ p.length)]
            rw [heq]; exact List.getElem_mem hidx
        · by_cases hlast_i : iy + 1 = p.support.length
          · have hix0 : ix = 0 := by rw [hlast_i, Nat.mod_self] at h; exact h.symm
            have hiyl : iy = p.support.length - 1 := by omega
            left; simp only [hiyl, hix0, hlast, h0]
          · have hix' : ix = iy + 1 := by
              rw [Nat.mod_eq_of_lt (by omega)] at h; exact h.symm
            right
            have hidx : iy < p.edges.length := by rw [Walk.length_edges]; omega
            have hge := Walk.getElem_edges hidx
            have heq : s(p.support[ix], p.support[iy]) = p.edges[iy] := by
              rw [hge, Sym2.eq_swap]
              simp only [hix',
                ← Walk.getVert_eq_support_getElem p (by omega : iy ≤ p.length),
                ← Walk.getVert_eq_support_getElem p (by omega : iy + 1 ≤ p.length)]
            rw [heq]; exact List.getElem_mem hidx

/-- In a unicyclic graph `G = T ∪ {s(a, b)}` with cycle vertex list `p.support`, deleting the cycle
edges yields a forest `G_hang ≤ T` whose components partition `Fin m` with one cycle vertex each. -/
theorem unicyclic_hang_partition {m : ℕ} {G T : SimpleGraph (Fin m)}
    (hT : T.IsTree) {a b : Fin m} (hab_G : G.Adj a b) (hab_nT : ¬ T.Adj a b)
    (hG_eq : ∀ x y : Fin m, G.Adj x y ↔ T.Adj x y ∨ s(x, y) = s(a, b))
    {p : T.Walk a b} (hp : p.IsPath) {pos : Fin m → Option ℕ}
    (hpos : ∀ u i, pos u = some i ↔ ∃ hi : i < p.support.length, p.support[i] = u) :
    let L := p.support.length
    let G_hang := deleteCycleOfPos G L pos
    3 ≤ L ∧ G_hang ≤ T ∧
      (∀ i j : Fin L, i ≠ j → ¬ G_hang.Reachable p.support[i] p.support[j]) ∧
      (∀ x : Fin m, ∃ j : Fin L, G_hang.Reachable p.support[j] x) := by
  intro L G_hang
  have hT_le : T ≤ G := fun x y h ↦ (hG_eq x y).mpr (Or.inl h)
  obtain ⟨c, _, hc_edges⟩ := unicyclic_exists_cycle hT_le hab_G hab_nT hp
  have hcycedge_iff := cycle_edge_iff_isCycleEdgePos hab_G hab_nT hp hc_edges hpos
  have hnd : p.support.Nodup := hp.support_nodup
  have hplen2 : 2 ≤ p.length := by
    by_contra hlt
    cases hpdef : p with
    | nil => exact hab_G.ne rfl
    | @cons _ v _ hav rest =>
      cases rest with
      | nil => exact hab_nT hav
      | cons _ _ => simp [hpdef] at hlt
  have hL3 : 3 ≤ L := by dsimp only [L]; rw [Walk.length_support]; omega
  have hle_T : G_hang ≤ T := by
    intro x y ⟨hGxy, hnotc⟩
    refine ((hG_eq x y).mp hGxy).resolve_right fun hab_eq ↦ ?_
    have htrue : isCycleEdgePos L pos x y = true :=
      (hcycedge_iff x y).mp ((hc_edges _).mpr (Or.inl hab_eq))
    rw [htrue] at hnotc; exact Bool.noConfusion hnotc
  have hdisj : ∀ i j : Fin L, i ≠ j → ¬ G_hang.Reachable p.support[i] p.support[j] := by
    intro i j hij ⟨w⟩
    wlog hlt : i.val < j.val generalizing i j w
    · exact this j i hij.symm w.reverse (by omega)
    let q := w.toPath
    let qT : T.Walk p.support[i] p.support[j] := q.1.map (SimpleGraph.Hom.ofLE hle_T)
    have hqT_path : qT.IsPath := q.2.map (f := SimpleGraph.Hom.ofLE hle_T) Function.injective_id
    have hi_mem : p.support[i] ∈ p.support := List.getElem_mem i.isLt
    let p_drop := p.dropUntil p.support[i] hi_mem
    have hj_mem_drop : p.support[j] ∈ p_drop.support :=
      walk_mem_dropUntil_support_of_lt p hp i.isLt j.isLt hlt
    let p_seg : T.Walk p.support[i] p.support[j] := p_drop.takeUntil p.support[j] hj_mem_drop
    have hp_seg_path : p_seg.IsPath := (hp.dropUntil hi_mem).takeUntil hj_mem_drop
    have hsub : Subsingleton (T.Path p.support[i] p.support[j]) := hT.2.subsingleton_path _ _
    have hweq : qT = p_seg := congrArg Subtype.val
      (Subsingleton.elim (⟨qT, hqT_path⟩ : T.Path _ _) ⟨p_seg, hp_seg_path⟩)
    have hne_ij : p.support[i] ≠ p.support[j] := fun h ↦
      hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
    have hpos : 0 < q.1.length := by
      by_contra h0
      have hlen0 : q.1.length = 0 := by omega
      have h1 : q.1.getVert 0 = p.support[i] := Walk.getVert_zero q.1
      have h2 : q.1.getVert q.1.length = p.support[j] := Walk.getVert_length q.1
      rw [hlen0] at h2
      exact hne_ij (h1.symm.trans h2)
    let z := q.1.getVert 1
    have hiz : G_hang.Adj p.support[i] z := by
      simpa [z] using q.1.adj_getVert_succ (i := 0) hpos
    have he_in_qT : s(p.support[i], z) ∈ qT.edges := by
      have hidx : 0 < q.1.edges.length := by rw [Walk.length_edges]; exact hpos
      have h0 : q.1.edges[0] = s(p.support[i], z) := by
        simpa [z] using Walk.getElem_edges hidx
      rw [Walk.edges_map]
      exact List.mem_map.mpr ⟨s(p.support[i], z), h0 ▸ List.getElem_mem hidx, rfl⟩
    rw [hweq] at he_in_qT
    have he_in_p : s(p.support[i], z) ∈ p.edges :=
      Walk.edges_dropUntil_subset_edges p hi_mem
        (Walk.edges_takeUntil_subset_edges p_drop hj_mem_drop he_in_qT)
    have hcy : isCycleEdgePos L pos p.support[i] z = true :=
      (hcycedge_iff _ _).mp ((hc_edges _).mpr (Or.inr he_in_p))
    have hfalse := hiz.2
    rw [hcy] at hfalse; exact Bool.noConfusion hfalse
  have hcover : ∀ x : Fin m, ∃ j : Fin L, G_hang.Reachable p.support[j] x := by
    intro x
    have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j, _, hjmin⟩ := (Finset.univ : Finset (Fin L)).exists_min_image
      (fun i : Fin L ↦ T.dist p.support[i] x) hne
    obtain ⟨q, _, hqlen⟩ := (hT.1 p.support[j] x).exists_path_of_dist
    have hq_no_cyc : ∀ e ∈ q.edges, e ∈ G_hang.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hTuv : T.Adj u v := q.adj_of_mem_edges he
        refine ⟨(hG_eq u v).mpr (Or.inl hTuv), ?_⟩
        rw [Bool.eq_false_iff, ne_eq]
        intro htrue
        unfold isCycleEdgePos at htrue
        cases hpu : pos u with
        | none => simp [hpu] at htrue
        | some iu =>
          cases hpv : pos v with
          | none => simp [hpu, hpv] at htrue
          | some iv =>
            obtain ⟨hiu, hu_eq⟩ := (hpos u iu).mp hpu
            obtain ⟨hiv, hv_eq⟩ := (hpos v iv).mp hpv
            have hmem_u : u ∈ q.support := Walk.fst_mem_support_of_mem_edges q he
            have hmem_v : v ∈ q.support := Walk.snd_mem_support_of_mem_edges q he
            have hshorter : ∀ (w : Fin m) (iw : Fin L), p.support[iw] = w → w ∈ q.support →
                w ≠ p.support[j] → False := by
              intro w iw hiw hw_mem hw_ne
              let hdrop := q.dropUntil w hw_mem
              let htake := q.takeUntil w hw_mem
              have hsum := congrArg Walk.length (Walk.take_spec q hw_mem)
              rw [Walk.length_append, hqlen] at hsum
              have htake_pos : 0 < htake.length := by
                cases htd : htake with
                | nil => exact absurd rfl hw_ne.symm
                | cons _ _ => simp
              have hle_w : T.dist p.support[iw] x ≤ hdrop.length := by
                rw [hiw]; exact SimpleGraph.dist_le hdrop
              have hmin_w := hjmin iw (Finset.mem_univ iw)
              dsimp only [htake, hdrop] at htake_pos hle_w
              omega
            by_cases huj : u = p.support[j]
            · exact hshorter v ⟨iv, hiv⟩ hv_eq hmem_v (fun hvj ↦ hTuv.ne (huj.trans hvj.symm))
            · exact hshorter u ⟨iu, hiu⟩ hu_eq hmem_u huj
    exact ⟨j, ⟨q.transfer G_hang hq_no_cyc⟩⟩
  exact ⟨hL3, hle_T, hdisj, hcover⟩

end TreeDecompPrimitives

end Papers.arxiv_1709_09152
