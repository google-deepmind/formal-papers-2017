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

public import Papers.arxiv_1709_09152.BitmaskMatch
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable BFS Distances and Rooted-Tree Embedding DP (`arXiv:1709.09152`, Section 4)

Provides computable `Cslib.Algorithms.Lean.TimeM ℕ` algorithms for exact BFS shortest-path
distances (`bfsDistM`) and bottom-up rooted-tree injective graph homomorphism detection
(`rootedTreeEmbedM`), using `BitmaskMatch.bitmaskMatchM` for child matching.

## Main definitions

- `bfsDistM`: computable BFS shortest-path distance table in `TimeM ℕ`.
- `rootedTreeEmbedM`: bottom-up rooted-tree injective homomorphism DP in `TimeM ℕ`.

## Main results

- `bfsDistM_lt_iff_reachable`, `bfsDistM_eq_dist`, `bfsDistM_time_le`: exactness and runtime
  bound `O(m^3)` for `bfsDistM`.
- `rootedTreeEmbedM_correct`, `rootedTreeEmbedM_time_le`: exact soundness/completeness on
  acyclic connected components and runtime bound `O((h+1)^3 * 2^h * (k+1)^2 + (k+1)^3)`.
-/

public section

open Cslib.Algorithms.Lean SimpleGraph

namespace Papers.arxiv_1709_09152

section RootedTreeDP

/-- One BFS relaxation pass updating `dist : Fin m → ℕ`. -/
private def bfsStepM {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (t : ℕ) (dist : Fin m → ℕ) : TimeM ℕ (Fin m → ℕ) := do
  let vals ← mapListM (fun u : Fin m ↦ do
    TimeM.tick 1
    if dist u ≤ t then
      pure (dist u)
    else
      let hasParent ← anyListM (fun p : Fin m ↦ do
        TimeM.tick 1
        pure (decide (dist p = t ∧ G.Adj p u))) (List.finRange m)
      pure (if hasParent then t + 1 else m + 1)) (List.finRange m)
  let arr := vals.toArray
  TimeM.tick 1
  pure (fun u ↦ arr.getD u.val (m + 1))

private lemma bfsStepM_ret {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (t : ℕ) (dist : Fin m → ℕ) (u : Fin m) :
    (bfsStepM G t dist).ret u =
      if dist u ≤ t then dist u
      else if (∃ p : Fin m, dist p = t ∧ G.Adj p u) then t + 1 else m + 1 := by
  simp only [bfsStepM, TimeM.ret_bind, TimeM.ret_pure, mapListM_ret]
  let f : Fin m → ℕ := fun u' ↦
    (do TimeM.tick 1
        if dist u' ≤ t then pure (dist u')
        else
          let hasParent ← anyListM (fun p : Fin m ↦ do
            TimeM.tick 1; pure (decide (dist p = t ∧ G.Adj p u'))) (List.finRange m)
          pure (if hasParent then t + 1 else m + 1) : TimeM ℕ ℕ).ret
  have hlt : u.val < ((List.finRange m).map f).toArray.size := by simp [u.isLt]
  change ((List.finRange m).map f).toArray.getD u.val (m + 1) = _
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
  simp only [Option.getD_some, List.getElem_toArray, List.getElem_map, List.getElem_finRange,
    Fin.cast_mk, Fin.eta, f, TimeM.ret_bind]
  by_cases hle : dist u ≤ t
  · simp [hle]
  · simp only [hle, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
    by_cases hex : ∃ p : Fin m, dist p = t ∧ G.Adj p u
    · have htrue : (anyListM (fun p : Fin m ↦
          (fun _ ↦ decide (dist p = t) && decide (G.Adj p u)) <$> TimeM.tick 1)
          (List.finRange m)).ret = true := by
        rw [anyListM_ret]
        obtain ⟨p, hp1, hp2⟩ := hex
        exact ⟨p, List.mem_finRange p, by simp [hp1, hp2]⟩
      simp [hex, htrue]
    · have hfalse : (anyListM (fun p : Fin m ↦
          (fun _ ↦ decide (dist p = t) && decide (G.Adj p u)) <$> TimeM.tick 1)
          (List.finRange m)).ret = false := by
        rw [Bool.eq_false_iff, ne_eq, anyListM_ret]
        rintro ⟨p, _, hp⟩
        simp only [TimeM.ret_map, Bool.and_eq_true, decide_eq_true_eq] at hp
        exact hex ⟨p, hp⟩
      simp [hex, hfalse]

private lemma bfsStepM_time_le {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (t : ℕ) (dist : Fin m → ℕ) :
    (bfsStepM G t dist).time ≤ m * (2 * m + 3) + 2 := by
  simp only [bfsStepM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  have h := mapListM_time_le (B := 2 * m + 2)
    (fun u : Fin m ↦ do
      TimeM.tick 1
      if dist u ≤ t then pure (dist u)
      else
        let hasParent ← anyListM (fun p : Fin m ↦ do
          TimeM.tick 1; pure (decide (dist p = t ∧ G.Adj p u))) (List.finRange m)
        pure (if hasParent then t + 1 else m + 1))
    (List.finRange m) (fun u _ ↦ by
      simp only [TimeM.time_bind, TimeM.time_tick]
      split_ifs
      · simp only [TimeM.time_pure]; omega
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
        have h1 := anyListM_time_le (B := 1)
          (fun p : Fin m ↦ do TimeM.tick 1; pure (decide (dist p = t ∧ G.Adj p u)))
          (List.finRange m) (fun _ _ ↦ by simp)
        rw [List.length_finRange] at h1
        omega)
  rw [List.length_finRange] at h
  nlinarith

private def bfsLoopM {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    ℕ → (Fin m → ℕ) → TimeM ℕ (Fin m → ℕ)
  | 0, dist => TimeM.tick 1 *> pure dist
  | t + 1, dist => do
    let prev ← bfsLoopM G t dist
    bfsStepM G t prev

/-- Computable BFS distance table from root `r` in `G : SimpleGraph (Fin m)`.
Returns `G.dist r u` if `G.Reachable r u`, and `m + 1` otherwise. -/
def bfsDistM {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (r : Fin m) :
    TimeM ℕ (Fin m → ℕ) :=
  bfsLoopM G m (fun u ↦ if u = r then 0 else m + 1)

private lemma bfsLoopM_spec {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (r : Fin m) :
    ∀ t : ℕ, t ≤ m → ∀ u : Fin m,
      ((bfsLoopM G t (fun u ↦ if u = r then 0 else m + 1)).ret u ≤ t ∧
        G.edist r u = ((bfsLoopM G t (fun u ↦ if u = r then 0 else m + 1)).ret u : ℕ∞)) ∨
      ((bfsLoopM G t (fun u ↦ if u = r then 0 else m + 1)).ret u = m + 1 ∧
        (t : ℕ∞) < G.edist r u) := by
  intro t
  induction t with
  | zero =>
    intro _ u
    simp only [bfsLoopM, TimeM.ret_seqRight, TimeM.ret_pure]
    by_cases hur : u = r
    · subst hur; left; simp
    · right; refine ⟨by simp [hur], ?_⟩
      exact SimpleGraph.edist_pos_of_ne (Ne.symm hur)
  | succ t ih =>
    intro htm u
    simp only [bfsLoopM, TimeM.ret_bind, bfsStepM_ret]
    have hprev := ih (by omega)
    rcases hprev u with ⟨hle, hed⟩ | ⟨heqm, hgt⟩
    · left
      simp only [hle, ↓reduceIte]
      exact ⟨by omega, hed⟩
    · have hnotle : ¬ (bfsLoopM G t (fun u ↦ if u = r then 0 else m + 1)).ret u ≤ t := by omega
      simp only [hnotle, ↓reduceIte]
      by_cases hex : ∃ p : Fin m,
          (bfsLoopM G t (fun u ↦ if u = r then 0 else m + 1)).ret p = t ∧ G.Adj p u
      · simp only [hex, ↓reduceIte]
        left
        refine ⟨le_rfl, ?_⟩
        obtain ⟨p, hpt, hpu⟩ := hex
        have hped : G.edist r p = t := by
          rcases hprev p with ⟨_, h⟩ | ⟨h, _⟩
          · rw [hpt] at h; exact h
          · omega
        have hle1 : G.edist r u ≤ (t + 1 : ℕ) := by
          calc G.edist r u ≤ G.edist r p + G.edist p u := SimpleGraph.edist_triangle
            _ = (t : ℕ∞) + 1 := by rw [hped, SimpleGraph.edist_eq_one_iff_adj.mpr hpu]
            _ = ((t + 1 : ℕ) : ℕ∞) := by push_cast; rfl
        have hge1 : ((t + 1 : ℕ) : ℕ∞) ≤ G.edist r u := by
          cases hed : G.edist r u with
          | top => exact le_top
          | coe k =>
            rw [hed] at hgt
            have : t < k := by exact_mod_cast hgt
            exact_mod_cast (show t + 1 ≤ k by omega)
        exact le_antisymm hle1 hge1
      · simp only [hex, ↓reduceIte]
        right
        refine ⟨trivial, ?_⟩
        by_contra hle
        push Not at hle
        cases hed : G.edist r u with
        | top => rw [hed] at hle; exact absurd (top_le_iff.mp hle) (ENat.natCast_ne_top _)
        | coe k =>
          rw [hed] at hle hgt
          have htk : k = t + 1 := by
            have h1 : t < k := by exact_mod_cast hgt
            have h2 : k ≤ t + 1 := by exact_mod_cast hle
            omega
          subst htk
          have hreach : G.Reachable r u := SimpleGraph.edist_ne_top_iff_reachable.mp (by simp [hed])
          obtain ⟨p, hp_len⟩ := hreach.exists_walk_length_eq_edist
          rw [hed] at hp_len
          have hlen_nat : p.length = t + 1 := Nat.cast_injective hp_len
          let prevV := p.penultimate
          have hnotnil : ¬ p.Nil := by
            intro hnil
            rw [Walk.length_eq_zero_iff.mpr hnil] at hlen_nat
            omega
          have hadj : G.Adj prevV u := p.adj_penultimate hnotnil
          have hdist_p : G.edist r prevV = t := by
            have hle_p : G.edist r prevV ≤ t := by
              have hmem_p : prevV ∈ p.support := Walk.getVert_mem_support p (p.length - 1)
              have htake := SimpleGraph.edist_le (p.takeUntil prevV hmem_p)
              have hplen : (p.takeUntil prevV hmem_p).length ≤ t := by
                have hlen_le := Walk.length_takeUntil_le_length p hmem_p
                by_contra hgt_t
                have hne_pu : prevV ≠ u := hadj.ne
                have hsub := Walk.length_takeUntil_lt_length (p := p) (u := prevV) hmem_p hne_pu
                omega
              exact htake.trans (by exact_mod_cast hplen)
            have hge_p : (t : ℕ∞) ≤ G.edist r prevV := by
              have htri := SimpleGraph.edist_triangle (G := G) (u := r) (v := prevV) (w := u)
              rw [hed, SimpleGraph.edist_eq_one_iff_adj.mpr hadj] at htri
              cases hpe : G.edist r prevV with
              | top => exact le_top
              | coe j =>
                rw [hpe] at htri
                have : t + 1 ≤ j + 1 := by exact_mod_cast htri
                exact_mod_cast (show t ≤ j by omega)
            exact le_antisymm hle_p hge_p
          have hprev_p : (bfsLoopM G t (fun u ↦ if u = r then 0 else m + 1)).ret prevV = t := by
            rcases hprev prevV with ⟨_, h⟩ | ⟨_, h⟩
            · rw [hdist_p] at h; exact Nat.cast_injective h.symm
            · rw [hdist_p] at h; exact absurd h (lt_irrefl _)
          exact hex ⟨prevV, hprev_p, hadj⟩

theorem bfsDistM_lt_iff_reachable {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (r u : Fin m) :
    (bfsDistM G r).ret u < m ↔ G.Reachable r u := by
  unfold bfsDistM
  have hspec := bfsLoopM_spec G r m le_rfl u
  constructor
  · intro hlt
    rcases hspec with ⟨_, hed⟩ | ⟨heqm, _⟩
    · exact SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [hed]; exact ENat.natCast_ne_top _)
    · omega
  · intro hreach
    obtain ⟨p⟩ := hreach
    let q := p.toPath
    have hq_len : q.1.length < m := by
      have hle : q.1.support.length ≤ m := by
        simpa [Fintype.card_fin] using q.2.support_nodup.length_le_card
      rw [Walk.length_support] at hle
      omega
    have hed_lt : G.edist r u < m :=
      lt_of_le_of_lt (SimpleGraph.edist_le q.1) (by exact_mod_cast hq_len)
    rcases hspec with ⟨_, hed⟩ | ⟨_, hgt⟩
    · rw [hed] at hed_lt; exact_mod_cast hed_lt
    · exact absurd (lt_trans hgt hed_lt) (lt_irrefl _)

theorem bfsDistM_eq_dist {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    {r u : Fin m} (hreach : G.Reachable r u) :
    (bfsDistM G r).ret u = G.dist r u := by
  have hlt := (bfsDistM_lt_iff_reachable G r u).mpr hreach
  unfold bfsDistM at hlt ⊢
  rcases bfsLoopM_spec G r m le_rfl u with ⟨_, hed⟩ | ⟨heqm, _⟩
  · have hcoe := hreach.coe_dist_eq_edist
    rw [← hcoe] at hed
    exact Nat.cast_injective hed.symm
  · omega

theorem bfsDistM_time_le {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (r : Fin m) :
    (bfsDistM G r).time ≤ m * (m * (2 * m + 3) + 2) + 1 := by
  have hloop : ∀ t : ℕ,
      (bfsLoopM G t (fun u ↦ if u = r then 0 else m + 1)).time ≤ t * (m * (2 * m + 3) + 2) + 1 := by
    intro t
    induction t with
    | zero => simp [bfsLoopM]
    | succ t ih =>
      simp only [bfsLoopM, TimeM.time_bind]
      have hstep := bfsStepM_time_le G t (bfsLoopM G t (fun u ↦ if u = r then 0 else m + 1)).ret
      nlinarith
  exact hloop m

/-- Helper: lifting a simple path into an induced subgraph preserves `IsPath`. -/
private lemma isPath_induce {V : Type*} {G : SimpleGraph V} {s : Set V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hs : ∀ z ∈ p.support, z ∈ s) :
    (p.induce s hs).IsPath := by
  rw [Walk.isPath_def] at hp ⊢
  refine List.Nodup.of_map Subtype.val ?_
  simpa [Walk.support_induce] using hp

/-- Helper: two paths between the same vertices inside an acyclic connected component are equal. -/
private lemma acyc_comp_path_eq {m : ℕ} {G : SimpleGraph (Fin m)} {r u v : Fin m}
    (hacyc : ∀ z : Fin m, G.Reachable r z → ∀ c : G.Walk z z, ¬ c.IsCycle)
    (hu : G.Reachable r u)
    {p₁ p₂ : G.Walk u v} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) : p₁ = p₂ := by
  let Ccomp : SimpleGraph {z : Fin m // G.Reachable r z} := G.induce {z | G.Reachable r z}
  let emb : Ccomp ↪g G := SimpleGraph.Embedding.induce (G := G) {z | G.Reachable r z}
  have hC_acyc : Ccomp.IsAcyclic := fun a cyc hcyc ↦
    hacyc a.1 a.2 (cyc.map emb.toHom) (hcyc.map emb.injective)
  have hs1 : ∀ z ∈ p₁.support, G.Reachable r z := fun z hz ↦ hu.trans ⟨p₁.takeUntil z hz⟩
  have hs2 : ∀ z ∈ p₂.support, G.Reachable r z := fun z hz ↦ hu.trans ⟨p₂.takeUntil z hz⟩
  have hv : G.Reachable r v := hu.trans ⟨p₁⟩
  let w₁ : Ccomp.Walk ⟨u, hu⟩ ⟨v, hv⟩ := p₁.induce _ hs1
  let w₂ : Ccomp.Walk ⟨u, hu⟩ ⟨v, hv⟩ := p₂.induce _ hs2
  have hsub : Subsingleton (Ccomp.Path ⟨u, hu⟩ ⟨v, hv⟩) :=
    SimpleGraph.IsAcyclic.subsingleton_path hC_acyc ⟨u, hu⟩ ⟨v, hv⟩
  have hpeq : (⟨w₁, isPath_induce hp₁ hs1⟩ : Ccomp.Path ⟨u, hu⟩ ⟨v, hv⟩) =
      ⟨w₂, isPath_induce hp₂ hs2⟩ := Subsingleton.elim _ _
  have hweq : w₁ = w₂ := congrArg Subtype.val hpeq
  have hmap : w₁.map (SimpleGraph.Embedding.induce _).toHom =
      w₂.map (SimpleGraph.Embedding.induce _).toHom := congrArg _ hweq
  simp only [w₁, w₂, Walk.map_induce] at hmap
  exact hmap

/-- Rooted subtree embedding predicate: `u` (reachable from `rF` in `F`) embeds as a rooted
subtree into `v` (reachable from `rT` in `T`). -/
private def IsSubtreeVertex {m : ℕ} (G : SimpleGraph (Fin m)) (r u x : Fin m) : Prop :=
  G.Reachable r x ∧ G.Reachable u x ∧ G.dist r u + G.dist u x = G.dist r x

private def HasRootedSubtreeEmbed {h k : ℕ} (F : SimpleGraph (Fin h)) (rF u : Fin h)
    (T : SimpleGraph (Fin k)) (rT v : Fin k) : Prop :=
  ∃ φ : {x : Fin h // IsSubtreeVertex F rF u x} ↪ {y : Fin k // IsSubtreeVertex T rT v y},
    (∀ hu : IsSubtreeVertex F rF u u, (φ ⟨u, hu⟩).1 = v) ∧
    ∀ a b, F.Adj a.1 b.1 → T.Adj (φ a).1 (φ b).1

private lemma isSubtreeVertex_self {m : ℕ} {G : SimpleGraph (Fin m)} {r u : Fin m}
    (hu : G.Reachable r u) : IsSubtreeVertex G r u u :=
  ⟨hu, Reachable.refl u, by simp⟩

/-- In an acyclic component, children of `u` at depth `d + 1` partition the non-`u` subtree
vertices into pairwise disjoint subtrees. -/
private lemma subtree_child_decomp {m : ℕ} {G : SimpleGraph (Fin m)} {r u x : Fin m}
    (hacyc : ∀ z : Fin m, G.Reachable r z → ∀ c : G.Walk z z, ¬ c.IsCycle)
    (hu : G.Reachable r u) (hx : IsSubtreeVertex G r u x) (hxu : x ≠ u) :
    ∃! c : Fin m, G.Adj u c ∧ G.dist r c = G.dist r u + 1 ∧ IsSubtreeVertex G r c x := by
  obtain ⟨hrx, hux, hadd⟩ := hx
  obtain ⟨p, hplen⟩ := hux.exists_walk_length_eq_dist
  cases hpdef : p with
  | nil => exact absurd rfl hxu
  | @cons _ c _ huc rest =>
    have hpos : 0 < G.dist u x := hux.pos_dist_of_ne hxu.symm
    have hrc : G.Reachable r c := hu.trans (Adj.reachable huc)
    have hcx : G.Reachable c x := ⟨rest⟩
    have hrest_len : rest.length = G.dist u x - 1 := by
      rw [hpdef, Walk.length_cons] at hplen; omega
    have hdcx : G.dist c x = G.dist u x - 1 := by
      have h1 : G.dist c x ≤ rest.length := SimpleGraph.dist_le rest
      have h2 : G.dist u x ≤ 1 + G.dist c x := by
        have := hcx.dist_triangle_right u
        have huc1 : G.dist u c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huc
        linarith
      omega
    have hdrc : G.dist r c = G.dist r u + 1 := by
      have h1 : G.dist r c ≤ G.dist r u + 1 := by
        have := hu.dist_triangle_left c
        have huc1 : G.dist u c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huc
        linarith
      have h2 : G.dist r x ≤ G.dist r c + G.dist c x := hrc.dist_triangle_left x
      omega
    refine ⟨c, ⟨huc, hdrc, hrx, hcx, by omega⟩, ?_⟩
    rintro c' ⟨huc', hdrc', _, hc'x, hadd'⟩
    by_contra hne
    obtain ⟨p₁, hp₁_path, hp₁_len⟩ := hcx.exists_path_of_dist
    obtain ⟨p₂, hp₂_path, hp₂_len⟩ := hc'x.exists_path_of_dist
    have hq₁_path : (Walk.cons huc p₁).IsPath := by
      refine Walk.IsPath.cons hp₁_path fun hu_mem ↦ ?_
      have hle : G.dist c u + G.dist u x ≤ p₁.length := by
        have h1 := SimpleGraph.dist_le (p₁.takeUntil u hu_mem)
        have h2 := SimpleGraph.dist_le (p₁.dropUntil u hu_mem)
        have hsum := congrArg Walk.length (Walk.take_spec p₁ hu_mem)
        rw [Walk.length_append] at hsum; omega
      have hcu1 : G.dist c u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huc.symm
      omega
    have hq₂_path : (Walk.cons huc' p₂).IsPath := by
      refine Walk.IsPath.cons hp₂_path fun hu_mem ↦ ?_
      have hle : G.dist c' u + G.dist u x ≤ p₂.length := by
        have h1 := SimpleGraph.dist_le (p₂.takeUntil u hu_mem)
        have h2 := SimpleGraph.dist_le (p₂.dropUntil u hu_mem)
        have hsum := congrArg Walk.length (Walk.take_spec p₂ hu_mem)
        rw [Walk.length_append] at hsum; omega
      have hc'u1 : G.dist c' u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huc'.symm
      omega
    have hwalk_eq : Walk.cons huc p₁ = Walk.cons huc' p₂ :=
      acyc_comp_path_eq hacyc hu hq₁_path hq₂_path
    have hc_eq : c = c' := by
      have := congrArg (fun q : G.Walk u x ↦ q.getVert 1) hwalk_eq
      simpa using this
    exact hne hc_eq.symm

/-- Recursive characterization of `HasRootedSubtreeEmbed` in terms of an injective child matching
between children of `u` and children of `v`. -/
private lemma hasRootedSubtreeEmbed_iff_children {h k : ℕ}
    {F : SimpleGraph (Fin h)} {rF u : Fin h}
    {T : SimpleGraph (Fin k)} {rT v : Fin k}
    (hF_acyc : ∀ x : Fin h, F.Reachable rF x → ∀ c : F.Walk x x, ¬ c.IsCycle)
    (hT_acyc : ∀ y : Fin k, T.Reachable rT y → ∀ c : T.Walk y y, ¬ c.IsCycle)
    (hu : F.Reachable rF u) (hv : T.Reachable rT v) :
    HasRootedSubtreeEmbed F rF u T rT v ↔
      ∃ f : {c : Fin h // F.Adj u c ∧ F.dist rF c = F.dist rF u + 1} ↪
            {w : Fin k // T.Adj v w ∧ T.dist rT w = T.dist rT v + 1},
        ∀ c, HasRootedSubtreeEmbed F rF c.1 T rT (f c).1 := by
  constructor
  · rintro ⟨φ, hφ_root, hφ_adj⟩
    have hchild_mem : ∀ c : {c : Fin h // F.Adj u c ∧ F.dist rF c = F.dist rF u + 1},
        IsSubtreeVertex F rF u c.1 := fun c ↦
      ⟨hu.trans (Adj.reachable c.2.1), Adj.reachable c.2.1, by
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr c.2.1, c.2.2]⟩
    have hchild_map : ∀ c : {c : Fin h // F.Adj u c ∧ F.dist rF c = F.dist rF u + 1},
        T.Adj v (φ ⟨c.1, hchild_mem c⟩).1 ∧
        T.dist rT (φ ⟨c.1, hchild_mem c⟩).1 = T.dist rT v + 1 := by
      intro c
      have hadj := hφ_adj ⟨u, isSubtreeVertex_self hu⟩ ⟨c.1, hchild_mem c⟩ c.2.1
      rw [hφ_root (isSubtreeVertex_self hu)] at hadj
      refine ⟨hadj, ?_⟩
      have hsub := (φ ⟨c.1, hchild_mem c⟩).2
      have h1 : T.dist v (φ ⟨c.1, hchild_mem c⟩).1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      linarith [hsub.2.2]
    let fFun : {c : Fin h // F.Adj u c ∧ F.dist rF c = F.dist rF u + 1} →
        {w : Fin k // T.Adj v w ∧ T.dist rT w = T.dist rT v + 1} :=
      fun c ↦ ⟨(φ ⟨c.1, hchild_mem c⟩).1, hchild_map c⟩
    have hf_inj : Function.Injective fFun := by
      intro c₁ c₂ heq
      have hval : (fFun c₁).1 = (fFun c₂).1 := congrArg Subtype.val heq
      have h1 : (⟨c₁.1, hchild_mem c₁⟩ : {x : Fin h // IsSubtreeVertex F rF u x}) =
          ⟨c₂.1, hchild_mem c₂⟩ := φ.injective (Subtype.ext hval)
      have hval' : (⟨c₁.1, hchild_mem c₁⟩ : {x : Fin h // IsSubtreeVertex F rF u x}).1 =
          (⟨c₂.1, hchild_mem c₂⟩ : {x : Fin h // IsSubtreeVertex F rF u x}).1 :=
        congrArg Subtype.val h1
      exact Subtype.ext hval'
    refine ⟨⟨fFun, hf_inj⟩, fun c ↦ ?_⟩
    have hsub_in : ∀ x : {x : Fin h // IsSubtreeVertex F rF c.1 x},
        IsSubtreeVertex F rF u x.1 := by
      intro x
      obtain ⟨hrx, hcx, hadd⟩ := x.2
      have hux : F.Reachable u x.1 := (Adj.reachable c.2.1).trans hcx
      have hle : F.dist u x.1 ≤ 1 + F.dist c.1 x.1 := by
        have := hcx.dist_triangle_right u
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr c.2.1] at this; exact this
      have hge : F.dist rF x.1 ≤ F.dist rF u + F.dist u x.1 := hu.dist_triangle_left x.1
      have hcd := c.2.2
      exact ⟨hrx, hux, by omega⟩
    have hmap_sub : ∀ x : {x : Fin h // IsSubtreeVertex F rF c.1 x},
        IsSubtreeVertex T rT (fFun c).1 (φ ⟨x.1, hsub_in x⟩).1 := by
      intro x
      let y := (φ ⟨x.1, hsub_in x⟩).1
      have hy_sub : IsSubtreeVertex T rT v y := (φ ⟨x.1, hsub_in x⟩).2
      have hy_ne_v : y ≠ v := by
        intro heq
        have h1 : φ ⟨x.1, hsub_in x⟩ = φ ⟨u, isSubtreeVertex_self hu⟩ :=
          Subtype.ext (heq.trans (hφ_root (isSubtreeVertex_self hu)).symm)
        have hxu : x.1 = u := congrArg Subtype.val (φ.injective h1)
        have hadd := x.2.2.2; rw [hxu] at hadd; have hcd := c.2.2; omega
      obtain ⟨w₀, ⟨hw₀_adj, hw₀_d, hw₀_sub⟩, _⟩ :=
        subtree_child_decomp hT_acyc hv hy_sub hy_ne_v
      have hcx : F.Reachable c.1 x.1 := x.2.2.1
      obtain ⟨p, _, hp_len⟩ := hcx.exists_path_of_dist
      have hp_sub : ∀ z ∈ p.support, IsSubtreeVertex F rF c.1 z := by
        intro z hz
        have hcz : F.Reachable c.1 z := ⟨p.takeUntil z hz⟩
        have hzx : F.Reachable z x.1 := ⟨p.dropUntil z hz⟩
        have h1 := SimpleGraph.dist_le (p.takeUntil z hz)
        have h2 := SimpleGraph.dist_le (p.dropUntil z hz)
        have hsum := congrArg Walk.length (Walk.take_spec p hz)
        rw [Walk.length_append, hp_len] at hsum
        have hrc : F.Reachable rF c.1 := hu.trans (Adj.reachable c.2.1)
        have hrz : F.Reachable rF z := hrc.trans hcz
        have htri1 : F.dist rF z ≤ F.dist rF c.1 + F.dist c.1 z := hrc.dist_triangle_left z
        have htri2 : F.dist rF x.1 ≤ F.dist rF z + F.dist z x.1 := hrz.dist_triangle_left x.1
        have hcx_add := x.2.2.2
        exact ⟨hrz, hcz, by omega⟩
      let homΦ : (F.induce {z | IsSubtreeVertex F rF c.1 z}) →g T :=
        ⟨fun a ↦ (φ ⟨a.1, hsub_in a⟩).1, fun hadj ↦ hφ_adj _ _ hadj⟩
      let liftP : T.Walk (fFun c).1 y :=
        ((p.induce _ hp_sub).map homΦ).copy rfl rfl
      have hlift_no_v : v ∉ liftP.support := by
        intro hv_mem
        rw [Walk.support_copy, Walk.support_map, List.mem_map] at hv_mem
        obtain ⟨a, _, ha_eq⟩ := hv_mem
        have h1 : φ ⟨a.1, hsub_in a⟩ = φ ⟨u, isSubtreeVertex_self hu⟩ :=
          Subtype.ext (ha_eq.trans (hφ_root (isSubtreeVertex_self hu)).symm)
        have hau : a.1 = u := congrArg Subtype.val (φ.injective h1)
        have hadd := a.2.2.2; rw [hau] at hadd; have hcd := c.2.2; omega
      have hfc_eq_w₀ : (fFun c).1 = w₀ := by
        let q₁ := liftP.toPath
        have hq₁_no_v : v ∉ q₁.1.support := fun hv_m ↦
          hlift_no_v (Walk.support_toPath_subset_support _ hv_m)
        have hpath1 : (Walk.cons (fFun c).2.1 q₁.1).IsPath := Walk.IsPath.cons q₁.2 hq₁_no_v
        obtain ⟨q₂, hq₂_path, hq₂_len⟩ := hw₀_sub.2.1.exists_path_of_dist
        have hq₂_no_v : v ∉ q₂.support := fun hv_m ↦ by
          have h1 := SimpleGraph.dist_le (q₂.takeUntil v hv_m)
          have h2 := SimpleGraph.dist_le (q₂.dropUntil v hv_m)
          have hsum := congrArg Walk.length (Walk.take_spec q₂ hv_m)
          rw [Walk.length_append, hq₂_len] at hsum
          have hwv1 : T.dist w₀ v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hw₀_adj.symm
          have hvy := hy_sub.2.2; have hwy := hw₀_sub.2.2; omega
        have hpath2 : (Walk.cons hw₀_adj q₂).IsPath := Walk.IsPath.cons hq₂_path hq₂_no_v
        have hweq := acyc_comp_path_eq hT_acyc hv hpath1 hpath2
        have := congrArg (fun q : T.Walk v y ↦ q.getVert 1) hweq
        simpa using this
      rwa [hfc_eq_w₀]
    refine ⟨⟨fun x ↦ ⟨(φ ⟨x.1, hsub_in x⟩).1, hmap_sub x⟩, fun a b heq ↦ ?_⟩, ?_, ?_⟩
    · have hval : (⟨(φ ⟨a.1, hsub_in a⟩).1, hmap_sub a⟩ :
          {y : Fin k // IsSubtreeVertex T rT (fFun c).1 y}).1 =
          (⟨(φ ⟨b.1, hsub_in b⟩).1, hmap_sub b⟩ :
          {y : Fin k // IsSubtreeVertex T rT (fFun c).1 y}).1 := congrArg Subtype.val heq
      have h1 : (⟨a.1, hsub_in a⟩ : {x : Fin h // IsSubtreeVertex F rF u x}) =
          ⟨b.1, hsub_in b⟩ := φ.injective (Subtype.ext hval)
      have hval' : (⟨a.1, hsub_in a⟩ : {x : Fin h // IsSubtreeVertex F rF u x}).1 =
          (⟨b.1, hsub_in b⟩ : {x : Fin h // IsSubtreeVertex F rF u x}).1 :=
        congrArg Subtype.val h1
      exact Subtype.ext hval'
    · intro _; rfl
    · intro a b hab; exact hφ_adj ⟨a.1, hsub_in a⟩ ⟨b.1, hsub_in b⟩ hab
  · rintro ⟨f, hf⟩
    choose φc hφc_root hφc_adj using hf
    have hphi_congr : ∀ c₁ c₂ (_ : c₁ = c₂) (z : Fin h)
        (hz1 : IsSubtreeVertex F rF c₁.1 z) (hz2 : IsSubtreeVertex F rF c₂.1 z),
        (φc c₁ ⟨z, hz1⟩).1 = (φc c₂ ⟨z, hz2⟩).1 := by
      rintro c _ rfl z _ _; rfl
    have hchild_mem : ∀ x : {x : Fin h // IsSubtreeVertex F rF u x}, x.1 ≠ u →
        ∃! c : Fin h, F.Adj u c ∧ F.dist rF c = F.dist rF u + 1 ∧ IsSubtreeVertex F rF c x.1 :=
      fun x hxne ↦ subtree_child_decomp hF_acyc hu x.2 hxne
    let pickChild (x : {x : Fin h // IsSubtreeVertex F rF u x}) (hxne : x.1 ≠ u) :
        {c : Fin h // F.Adj u c ∧ F.dist rF c = F.dist rF u + 1} :=
      ⟨(hchild_mem x hxne).choose, (hchild_mem x hxne).choose_spec.1.1,
        (hchild_mem x hxne).choose_spec.1.2.1⟩
    have hpick_sub : ∀ (x : {x : Fin h // IsSubtreeVertex F rF u x}) (hxne : x.1 ≠ u),
        IsSubtreeVertex F rF (pickChild x hxne).1 x.1 :=
      fun x hxne ↦ (hchild_mem x hxne).choose_spec.1.2.2
    have hsub_up : ∀ (c : {c : Fin h // F.Adj u c ∧ F.dist rF c = F.dist rF u + 1})
        (y : {y : Fin k // IsSubtreeVertex T rT (f c).1 y}),
        IsSubtreeVertex T rT v y.1 := by
      intro c y
      obtain ⟨hry, hwy, hadd⟩ := y.2
      have hvy : T.Reachable v y.1 := (Adj.reachable (f c).2.1).trans hwy
      have hle : T.dist v y.1 ≤ 1 + T.dist (f c).1 y.1 := by
        have := hwy.dist_triangle_right v
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr (f c).2.1] at this; exact this
      have hge : T.dist rT y.1 ≤ T.dist rT v + T.dist v y.1 := hv.dist_triangle_left y.1
      have hfc_d := (f c).2.2
      exact ⟨hry, hvy, by omega⟩
    let φFun (x : {x : Fin h // IsSubtreeVertex F rF u x}) :
        {y : Fin k // IsSubtreeVertex T rT v y} :=
      if hx : x.1 = u then ⟨v, isSubtreeVertex_self hv⟩
      else
        let c := pickChild x hx
        ⟨(φc c ⟨x.1, hpick_sub x hx⟩).1, hsub_up c (φc c ⟨x.1, hpick_sub x hx⟩)⟩
    have hφ_ne_v : ∀ (x : {x : Fin h // IsSubtreeVertex F rF u x}) (hx : x.1 ≠ u),
        (φFun x).1 ≠ v := by
      intro x hx heq
      simp only [φFun, hx, ↓reduceDIte] at heq
      have hsub := (φc (pickChild x hx) ⟨x.1, hpick_sub x hx⟩).2.2.2
      rw [heq] at hsub
      have hfcd := (f (pickChild x hx)).2.2
      omega
    have hφ_inj : Function.Injective φFun := by
      intro a b heq
      by_cases ha : a.1 = u <;> by_cases hb : b.1 = u
      · exact Subtype.ext (ha.trans hb.symm)
      · exfalso
        have h1 : (φFun a).1 = v := by simp [φFun, ha]
        exact hφ_ne_v b hb ((congrArg Subtype.val heq).symm.trans h1)
      · exfalso
        have h1 : (φFun b).1 = v := by simp [φFun, hb]
        exact hφ_ne_v a ha ((congrArg Subtype.val heq).trans h1)
      · have hca_eq : pickChild a ha = pickChild b hb := by
          have hy_sub : IsSubtreeVertex T rT v (φFun a).1 := (φFun a).2
          have hy_ne : (φFun a).1 ≠ v := hφ_ne_v a ha
          obtain ⟨w₀, _, hw₀_uniq⟩ := subtree_child_decomp hT_acyc hv hy_sub hy_ne
          have hwa : (f (pickChild a ha)).1 = w₀ := by
            refine hw₀_uniq _ ⟨(f (pickChild a ha)).2.1, (f (pickChild a ha)).2.2, ?_⟩
            simpa [φFun, ha] using (φc (pickChild a ha) ⟨a.1, hpick_sub a ha⟩).2
          have hwb : (f (pickChild b hb)).1 = w₀ := by
            refine hw₀_uniq _ ⟨(f (pickChild b hb)).2.1, (f (pickChild b hb)).2.2, ?_⟩
            have hval : (φFun a).1 = (φFun b).1 := congrArg Subtype.val heq
            rw [hval]
            simpa [φFun, hb] using (φc (pickChild b hb) ⟨b.1, hpick_sub b hb⟩).2
          exact f.injective (Subtype.ext (hwa.trans hwb.symm))
        have hval : (φc (pickChild a ha) ⟨a.1, hpick_sub a ha⟩).1 =
            (φc (pickChild b hb) ⟨b.1, hpick_sub b hb⟩).1 := by
          simpa [φFun, ha, hb] using congrArg Subtype.val heq
        have hval' : (φc (pickChild a ha) ⟨a.1, hpick_sub a ha⟩).1 =
            (φc (pickChild a ha) ⟨b.1, hca_eq ▸ hpick_sub b hb⟩).1 :=
          hval.trans (hphi_congr _ _ hca_eq.symm b.1 _ _)
        have hsub_eq : (⟨a.1, hpick_sub a ha⟩ :
              {x : Fin h // IsSubtreeVertex F rF (pickChild a ha).1 x}) =
            ⟨b.1, hca_eq ▸ hpick_sub b hb⟩ :=
          (φc (pickChild a ha)).injective (Subtype.ext hval')
        have hab_val : (⟨a.1, hpick_sub a ha⟩ :
              {x : Fin h // IsSubtreeVertex F rF (pickChild a ha).1 x}).1 =
            (⟨b.1, hca_eq ▸ hpick_sub b hb⟩ :
              {x : Fin h // IsSubtreeVertex F rF (pickChild a ha).1 x}).1 :=
          congrArg Subtype.val hsub_eq
        exact Subtype.ext hab_val
    refine ⟨⟨φFun, hφ_inj⟩, fun _ ↦ by simp [φFun], fun a b hab ↦ ?_⟩
    change T.Adj (φFun a).1 (φFun b).1
    by_cases ha : a.1 = u
    · have hb : b.1 ≠ u := fun h ↦ hab.ne (ha.trans h.symm)
      have hub : F.Adj u b.1 := Eq.subst (motive := fun z ↦ F.Adj z b.1) ha hab
      have hdb : F.dist rF b.1 = F.dist rF u + 1 := by
        have h1 : F.dist rF b.1 ≤ F.dist rF u + 1 := by
          have := hu.dist_triangle_left b.1
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hub] at this; exact this
        have h2 : F.dist u b.1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hub
        linarith [b.2.2.2]
      have hcb : (pickChild b hb).1 = b.1 :=
        ((hchild_mem b hb).choose_spec.2 b.1
          ⟨hub, hdb, isSubtreeVertex_self (hu.trans (Adj.reachable hub))⟩).symm
      have hroot_b : (φc (pickChild b hb) ⟨b.1, hpick_sub b hb⟩).1 = (f (pickChild b hb)).1 := by
        have : (⟨b.1, hpick_sub b hb⟩ : {x // IsSubtreeVertex F rF (pickChild b hb).1 x}) =
            ⟨(pickChild b hb).1,
              isSubtreeVertex_self (hu.trans (Adj.reachable (pickChild b hb).2.1))⟩ :=
          Subtype.ext hcb.symm
        rw [this]
        exact hφc_root (pickChild b hb) _
      simp only [φFun, ha, hb, ↓reduceDIte, hroot_b]
      exact (f (pickChild b hb)).2.1
    · by_cases hb : b.1 = u
      · have hua : F.Adj u a.1 := Eq.subst (motive := fun z ↦ F.Adj z a.1) hb hab.symm
        have hda : F.dist rF a.1 = F.dist rF u + 1 := by
          have h1 : F.dist rF a.1 ≤ F.dist rF u + 1 := by
            have := hu.dist_triangle_left a.1
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr hua] at this; exact this
          have h2 : F.dist u a.1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hua
          linarith [a.2.2.2]
        have hca : (pickChild a ha).1 = a.1 :=
          ((hchild_mem a ha).choose_spec.2 a.1
            ⟨hua, hda, isSubtreeVertex_self (hu.trans (Adj.reachable hua))⟩).symm
        have hroot_a : (φc (pickChild a ha) ⟨a.1, hpick_sub a ha⟩).1 = (f (pickChild a ha)).1 := by
          have : (⟨a.1, hpick_sub a ha⟩ : {x // IsSubtreeVertex F rF (pickChild a ha).1 x}) =
              ⟨(pickChild a ha).1,
                isSubtreeVertex_self (hu.trans (Adj.reachable (pickChild a ha).2.1))⟩ :=
            Subtype.ext hca.symm
          rw [this]
          exact hφc_root (pickChild a ha) _
        simp only [φFun, ha, hb, ↓reduceDIte, hroot_a]
        exact (f (pickChild a ha)).2.1.symm
      · have hsame_c : pickChild a ha = pickChild b hb := by
          have hca_sub := hpick_sub a ha
          have hcb_sub := hpick_sub b hb
          have hda_ne : F.dist rF a.1 ≠ F.dist rF b.1 := by
            intro heq
            obtain ⟨qa, hqa_path, hqa_len⟩ := a.2.1.exists_path_of_dist
            obtain ⟨qb, hqb_path, hqb_len⟩ := b.2.1.exists_path_of_dist
            by_cases hb_on : b.1 ∈ qa.support
            · have hdist_le := SimpleGraph.dist_le (qa.takeUntil b.1 hb_on)
              have hlt := Walk.length_takeUntil_lt_length hb_on hab.ne.symm
              omega
            · have hcons_path : (Walk.cons hab.symm qa.reverse).IsPath :=
                Walk.IsPath.cons hqa_path.reverse (by simpa [Walk.support_reverse] using hb_on)
              have hweq := acyc_comp_path_eq hF_acyc b.2.1 hqb_path.reverse hcons_path
              have hlen_eq := congrArg Walk.length hweq
              simp only [Walk.length_reverse, Walk.length_cons] at hlen_eq
              omega
          rcases lt_or_gt_of_ne hda_ne with hlt | hgt
          · have hdb : F.dist rF b.1 = F.dist rF a.1 + 1 := by
              have h1 := a.2.1.dist_triangle_left b.1
              rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab] at h1; omega
            have hb_in_ca : IsSubtreeVertex F rF (pickChild a ha).1 b.1 := by
              refine ⟨b.2.1, hca_sub.2.1.trans (Adj.reachable hab), ?_⟩
              have h1 := hca_sub.2.1.dist_triangle_left b.1
              rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab] at h1
              have h2 := (hu.trans (Adj.reachable (pickChild a ha).2.1)).dist_triangle_left b.1
              have := hca_sub.2.2; omega
            exact Subtype.ext ((hchild_mem b hb).choose_spec.2 (pickChild a ha).1
              ⟨(pickChild a ha).2.1, (pickChild a ha).2.2, hb_in_ca⟩)
          · have hda : F.dist rF a.1 = F.dist rF b.1 + 1 := by
              have h1 := b.2.1.dist_triangle_left a.1
              rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab.symm] at h1; omega
            have ha_in_cb : IsSubtreeVertex F rF (pickChild b hb).1 a.1 := by
              refine ⟨a.2.1, hcb_sub.2.1.trans (Adj.reachable hab.symm), ?_⟩
              have h1 := hcb_sub.2.1.dist_triangle_left a.1
              rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab.symm] at h1
              have h2 := (hu.trans (Adj.reachable (pickChild b hb).2.1)).dist_triangle_left a.1
              have := hcb_sub.2.2; omega
            exact Subtype.ext ((hchild_mem a ha).choose_spec.2 (pickChild b hb).1
              ⟨(pickChild b hb).2.1, (pickChild b hb).2.2, ha_in_cb⟩).symm
        simp only [φFun, ha, hb, ↓reduceDIte]
        rw [hphi_congr _ _ hsame_c.symm b.1 (hpick_sub b hb) (hsame_c ▸ hpick_sub b hb)]
        exact hφc_adj (pickChild a ha) ⟨a.1, hpick_sub a ha⟩
          ⟨b.1, hsame_c ▸ hpick_sub b hb⟩ hab

/-- One depth-level update of the bottom-up rooted-tree DP table. -/
private def treeDPLevelM {h k : ℕ}
    (distF : Fin h → ℕ) (distT : Fin k → ℕ)
    (childrenF : Fin h → List (Fin h)) (childrenT : Fin k → List (Fin k))
    (d : ℕ) (dp : Fin h → Fin k → Bool) : TimeM ℕ (Fin h → Fin k → Bool) := do
  let rows ← mapListM (fun u : Fin h ↦ do
    TimeM.tick 1
    if distF u = d then
      let cs := childrenF u
      let row ← mapListM (fun v : Fin k ↦ do
        TimeM.tick 1
        if distT v < k then
          bitmaskMatchM cs.length (fun i w ↦ dp (cs[i.val]'i.isLt) w) (childrenT v)
        else pure false) (List.finRange k)
      pure row.toArray
    else
      let row ← mapListM (fun v : Fin k ↦ TimeM.tick 1 *> pure (dp u v)) (List.finRange k)
      pure row.toArray) (List.finRange h)
  let arr := rows.toArray
  TimeM.tick 1
  pure (fun u v ↦ (arr.getD u.val #[]).getD v.val false)

private def treeDPLoopM {h k : ℕ}
    (distF : Fin h → ℕ) (distT : Fin k → ℕ)
    (childrenF : Fin h → List (Fin h)) (childrenT : Fin k → List (Fin k)) :
    ℕ → (Fin h → Fin k → Bool) → TimeM ℕ (Fin h → Fin k → Bool)
  | 0, dp => TimeM.tick 1 *> pure dp
  | s + 1, dp => do
    let prev ← treeDPLoopM distF distT childrenF childrenT s dp
    treeDPLevelM distF distT childrenF childrenT (h - 1 - s) prev

/-- Computable bottom-up rooted-tree injective homomorphism decider in `TimeM ℕ`. -/
def rootedTreeEmbedM {h k : ℕ} (F : SimpleGraph (Fin h)) [DecidableRel F.Adj] (rF : Fin h)
    (T : SimpleGraph (Fin k)) [DecidableRel T.Adj] (rT : Fin k) : TimeM ℕ Bool := do
  let distF ← bfsDistM F rF
  let distT ← bfsDistM T rT
  let childrenFList ← mapListM (fun u : Fin h ↦
    filterListM (fun c ↦ decide (F.Adj u c ∧ distF c = distF u + 1)) (List.finRange h))
    (List.finRange h)
  let childrenTList ← mapListM (fun v : Fin k ↦
    filterListM (fun w ↦ decide (T.Adj v w ∧ distT w = distT v + 1)) (List.finRange k))
    (List.finRange k)
  let cFArr := childrenFList.toArray
  let cTArr := childrenTList.toArray
  let childrenF : Fin h → List (Fin h) := fun u ↦ cFArr.getD u.val []
  let childrenT : Fin k → List (Fin k) := fun v ↦ cTArr.getD v.val []
  let dp ← treeDPLoopM distF distT childrenF childrenT h (fun _ _ ↦ false)
  TimeM.tick 1
  pure (dp rF rT)

private lemma treeDPLevelM_ret {h k : ℕ}
    (distF : Fin h → ℕ) (distT : Fin k → ℕ)
    (childrenF : Fin h → List (Fin h)) (childrenT : Fin k → List (Fin k))
    (d : ℕ) (dp : Fin h → Fin k → Bool) (u : Fin h) (v : Fin k) :
    (treeDPLevelM distF distT childrenF childrenT d dp).ret u v =
      if distF u = d then
        if distT v < k then
          (bitmaskMatchM (childrenF u).length
            (fun i w ↦ dp ((childrenF u)[i.val]'i.isLt) w) (childrenT v)).ret
        else false
      else dp u v := by
  simp only [treeDPLevelM, TimeM.ret_bind, TimeM.ret_pure, mapListM_ret]
  let mkRow : Fin h → Array Bool := fun u' ↦
    (do TimeM.tick 1
        if distF u' = d then
          let cs := childrenF u'
          let row ← mapListM (fun v' : Fin k ↦ do
            TimeM.tick 1
            if distT v' < k then
              bitmaskMatchM cs.length (fun i w ↦ dp (cs[i.val]'i.isLt) w) (childrenT v')
            else pure false) (List.finRange k)
          pure row.toArray
        else
          let row ← mapListM (fun v' : Fin k ↦ TimeM.tick 1 *> pure (dp u' v')) (List.finRange k)
          pure row.toArray : TimeM ℕ (Array Bool)).ret
  have hrow_u : ((List.finRange h).map mkRow).toArray.getD u.val #[] = mkRow u := by
    have hu : u.val < ((List.finRange h).map mkRow).toArray.size := by simp [u.isLt]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu]
    simp
  change (((List.finRange h).map mkRow).toArray.getD u.val #[]).getD v.val false = _
  rw [hrow_u]
  dsimp only [mkRow]
  simp only [TimeM.ret_bind]
  by_cases hdu : distF u = d
  · simp only [hdu, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, mapListM_ret]
    let mkCell : Fin k → Bool := fun v' ↦
      (do TimeM.tick 1
          if distT v' < k then
            bitmaskMatchM (childrenF u).length (fun i w ↦ dp ((childrenF u)[i.val]'i.isLt) w)
              (childrenT v')
          else pure false : TimeM ℕ Bool).ret
    have hv : v.val < ((List.finRange k).map mkCell).toArray.size := by simp [v.isLt]
    change ((List.finRange k).map mkCell).toArray.getD v.val false = _
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hv]
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_finRange, mkCell,
      TimeM.ret_bind]
    by_cases hdv : distT v < k <;> simp [hdv]
  · simp only [hdu, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, mapListM_ret, TimeM.ret_seqRight]
    have hv : v.val < ((List.finRange k).map (fun v' ↦ dp u v')).toArray.size := by simp [v.isLt]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hv]
    simp

/-- Exact correctness of `rootedTreeEmbedM` on acyclic connected components. -/
theorem rootedTreeEmbedM_correct {h k : ℕ} (F : SimpleGraph (Fin h)) [DecidableRel F.Adj]
    (rF : Fin h) (T : SimpleGraph (Fin k)) [DecidableRel T.Adj] (rT : Fin k)
    (hF_acyc : ∀ x : Fin h, F.Reachable rF x → ∀ c : F.Walk x x, ¬ c.IsCycle)
    (hT_acyc : ∀ y : Fin k, T.Reachable rT y → ∀ c : T.Walk y y, ¬ c.IsCycle) :
    (rootedTreeEmbedM F rF T rT).ret = true ↔
      ∃ φ : {u : Fin h // F.Reachable rF u} ↪ {v : Fin k // T.Reachable rT v},
        φ ⟨rF, Reachable.refl _⟩ = ⟨rT, Reachable.refl _⟩ ∧
        ∀ a b, F.Adj a.1 b.1 → T.Adj (φ a).1 (φ b).1 := by
  let distF := (bfsDistM F rF).ret
  let distT := (bfsDistM T rT).ret
  let childrenF : Fin h → List (Fin h) := fun u ↦
    (List.finRange h).filter fun c ↦ decide (F.Adj u c ∧ distF c = distF u + 1)
  let childrenT : Fin k → List (Fin k) := fun v ↦
    (List.finRange k).filter fun w ↦ decide (T.Adj v w ∧ distT w = distT v + 1)
  have hret_eq : (rootedTreeEmbedM F rF T rT).ret =
      (treeDPLoopM distF distT childrenF childrenT h (fun _ _ ↦ false)).ret rF rT := by
    simp only [rootedTreeEmbedM, TimeM.ret_bind, TimeM.ret_pure, mapListM_ret, filterListM_ret]
    have hF_eq : (fun u : Fin h ↦
        ((List.finRange h).map childrenF).toArray.getD u.val []) = childrenF := by
      funext u
      have hu : u.val < ((List.finRange h).map childrenF).toArray.size := by simp [u.isLt]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu]
      simp
    have hT_eq : (fun v : Fin k ↦
        ((List.finRange k).map childrenT).toArray.getD v.val []) = childrenT := by
      funext v
      have hv : v.val < ((List.finRange k).map childrenT).toArray.size := by simp [v.isLt]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hv]
      simp
    change (treeDPLoopM distF distT
      (fun u ↦ ((List.finRange h).map childrenF).toArray.getD u.val [])
      (fun v ↦ ((List.finRange k).map childrenT).toArray.getD v.val [])
      h (fun _ _ ↦ false)).ret rF rT = _
    rw [hF_eq, hT_eq]
  rw [hret_eq]
  have hmem_cF : ∀ u c, F.Reachable rF u →
      (c ∈ childrenF u ↔ F.Adj u c ∧ F.dist rF c = F.dist rF u + 1) := by
    intro u c hu
    simp only [childrenF, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨hadj, hd⟩
      have hc := hu.trans (Adj.reachable hadj)
      dsimp only [distF] at hd
      rw [bfsDistM_eq_dist F hu, bfsDistM_eq_dist F hc] at hd
      exact ⟨hadj, hd⟩
    · rintro ⟨hadj, hd⟩
      have hc := hu.trans (Adj.reachable hadj)
      dsimp only [distF]
      rw [bfsDistM_eq_dist F hu, bfsDistM_eq_dist F hc]
      exact ⟨hadj, hd⟩
  have hmem_cT : ∀ v w, T.Reachable rT v →
      (w ∈ childrenT v ↔ T.Adj v w ∧ T.dist rT w = T.dist rT v + 1) := by
    intro v w hv
    simp only [childrenT, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨hadj, hd⟩
      have hw := hv.trans (Adj.reachable hadj)
      dsimp only [distT] at hd
      rw [bfsDistM_eq_dist T hv, bfsDistM_eq_dist T hw] at hd
      exact ⟨hadj, hd⟩
    · rintro ⟨hadj, hd⟩
      have hw := hv.trans (Adj.reachable hadj)
      dsimp only [distT]
      rw [bfsDistM_eq_dist T hv, bfsDistM_eq_dist T hw]
      exact ⟨hadj, hd⟩
  have hnodup_cF : ∀ u, (childrenF u).Nodup := fun u ↦ (List.nodup_finRange h).filter _
  have hnodup_cT : ∀ v, (childrenT v).Nodup := fun v ↦ (List.nodup_finRange k).filter _
  have hdp_inv : ∀ s : ℕ, s ≤ h →
      ∀ u : Fin h, F.Reachable rF u → h - s ≤ F.dist rF u →
      ∀ v : Fin k, T.Reachable rT v →
        ((treeDPLoopM distF distT childrenF childrenT s (fun _ _ ↦ false)).ret u v = true ↔
          HasRootedSubtreeEmbed F rF u T rT v) := by
    intro s
    induction s with
    | zero =>
      intro _ u hu hge
      have hlt := (bfsDistM_lt_iff_reachable F rF u).mpr hu
      rw [bfsDistM_eq_dist F hu] at hlt
      omega
    | succ s ih =>
      intro hsh u hu hge v hv
      simp only [treeDPLoopM, TimeM.ret_bind, treeDPLevelM_ret]
      have hdu : distF u = F.dist rF u := bfsDistM_eq_dist F hu
      have hdv_lt : distT v < k := (bfsDistM_lt_iff_reachable T rT v).mpr hv
      by_cases heqd : distF u = h - 1 - s
      · simp only [heqd, hdv_lt, ↓reduceIte, bitmaskMatchM_ret]
        rw [hasRootedSubtreeEmbed_iff_children hF_acyc hT_acyc hu hv]
        let eF : Fin (childrenF u).length ≃
            {c : Fin h // F.Adj u c ∧ F.dist rF c = F.dist rF u + 1} :=
          Equiv.ofBijective (fun i ↦ ⟨(childrenF u)[i.val]'i.isLt,
              (hmem_cF u _ hu).mp (List.getElem_mem i.isLt)⟩)
            ⟨fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff (hnodup_cF u)).mp
              (congrArg Subtype.val hij)),
             fun ⟨c, hc⟩ ↦ by
              obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ((hmem_cF u c hu).mpr hc)
              exact ⟨⟨i, hi⟩, Subtype.ext heq⟩⟩
        let eT : Fin (childrenT v).length ≃
            {w : Fin k // T.Adj v w ∧ T.dist rT w = T.dist rT v + 1} :=
          Equiv.ofBijective (fun j ↦ ⟨(childrenT v)[j.val]'j.isLt,
              (hmem_cT v _ hv).mp (List.getElem_mem j.isLt)⟩)
            ⟨fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff (hnodup_cT v)).mp
              (congrArg Subtype.val hij)),
             fun ⟨w, hw⟩ ↦ by
              obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp ((hmem_cT v w hv).mpr hw)
              exact ⟨⟨j, hj⟩, Subtype.ext heq⟩⟩
        have hih_child : ∀ (i : Fin (childrenF u).length) (j : Fin (childrenT v).length),
            ((treeDPLoopM distF distT childrenF childrenT s (fun _ _ ↦ false)).ret
              (childrenF u)[i] (childrenT v)[j] = true ↔
              HasRootedSubtreeEmbed F rF (eF i).1 T rT (eT j).1) := by
          intro i j
          have hc := (hmem_cF u _ hu).mp (List.getElem_mem i.isLt)
          have hw := (hmem_cT v _ hv).mp (List.getElem_mem j.isLt)
          exact ih (by omega) _ (hu.trans (Adj.reachable hc.1)) (by omega)
            _ (hv.trans (Adj.reachable hw.1))
        constructor
        · rintro ⟨f, hf⟩
          refine ⟨eF.symm.toEmbedding.trans (f.trans eT.toEmbedding), fun c ↦ ?_⟩
          have h1 := (hih_child (eF.symm c) (f (eF.symm c))).mp (hf (eF.symm c))
          simpa using h1
        · rintro ⟨f, hf⟩
          refine ⟨eF.toEmbedding.trans (f.trans eT.symm.toEmbedding), fun i ↦ ?_⟩
          refine (hih_child i (eT.symm (f (eF i)))).mpr ?_
          simpa using hf (eF i)
      · simp only [heqd, ↓reduceIte]
        exact ih (by omega) u hu (by omega) v hv
  have hmain := hdp_inv h le_rfl rF (Reachable.refl rF) (by simp) rT (Reachable.refl rT)
  rw [hmain]
  have hsubF : ∀ x : Fin h, IsSubtreeVertex F rF rF x ↔ F.Reachable rF x := fun x ↦
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, h, by simp⟩⟩
  have hsubT : ∀ y : Fin k, IsSubtreeVertex T rT rT y ↔ T.Reachable rT y := fun y ↦
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, h, by simp⟩⟩
  let eqF : {x : Fin h // IsSubtreeVertex F rF rF x} ≃ {x : Fin h // F.Reachable rF x} :=
    Equiv.subtypeEquivRight hsubF
  let eqT : {y : Fin k // IsSubtreeVertex T rT rT y} ≃ {y : Fin k // T.Reachable rT y} :=
    Equiv.subtypeEquivRight hsubT
  constructor
  · rintro ⟨φ, hroot, hadj⟩
    refine ⟨eqF.symm.toEmbedding.trans (φ.trans eqT.toEmbedding), ?_, ?_⟩
    · exact Subtype.ext (hroot (isSubtreeVertex_self (Reachable.refl rF)))
    · intro a b hab; exact hadj (eqF.symm a) (eqF.symm b) hab
  · rintro ⟨φ, hroot, hadj⟩
    refine ⟨eqF.toEmbedding.trans (φ.trans eqT.symm.toEmbedding), ?_, ?_⟩
    · intro _; exact congrArg Subtype.val hroot
    · intro a b hab; exact hadj (eqF a) (eqF b) hab

/-- Explicit runtime bound for `rootedTreeEmbedM`:
`O((h + 1)^3 * 2^h * (k + 1)^2 + (k + 1)^3)`. -/
theorem rootedTreeEmbedM_time_le {h k : ℕ} (F : SimpleGraph (Fin h)) [DecidableRel F.Adj]
    (rF : Fin h) (T : SimpleGraph (Fin k)) [DecidableRel T.Adj] (rT : Fin k) :
    (rootedTreeEmbedM F rF T rT).time ≤
      32 * (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 2 + 8 * (k + 1) ^ 3 := by
  have hlevel : ∀ (distF : Fin h → ℕ) (distT : Fin k → ℕ)
      (cF : Fin h → List (Fin h)) (cT : Fin k → List (Fin k)),
      (∀ u, (cF u).length ≤ h) → (∀ v, (cT v).length ≤ k) →
      ∀ (d : ℕ) (dp : Fin h → Fin k → Bool),
        (treeDPLevelM distF distT cF cT d dp).time ≤
          h * (k * (6 * (k + 1) * 2 ^ h * (h + 1) + 6) + 3) + 2 := by
    intro distF distT cF cT hcF hcT d dp
    simp only [treeDPLevelM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    have hrows := mapListM_time_le (B := k * (6 * (k + 1) * 2 ^ h * (h + 1) + 6) + 2)
      (fun u : Fin h ↦ do
        TimeM.tick 1
        if distF u = d then
          let cs := cF u
          let row ← mapListM (fun v : Fin k ↦ do
            TimeM.tick 1
            if distT v < k then
              bitmaskMatchM cs.length (fun i w ↦ dp (cs[i.val]'i.isLt) w) (cT v)
            else pure false) (List.finRange k)
          pure row.toArray
        else
          let row ← mapListM (fun v : Fin k ↦ TimeM.tick 1 *> pure (dp u v)) (List.finRange k)
          pure row.toArray)
      (List.finRange h) (fun u _ ↦ by
        simp only [TimeM.time_bind, TimeM.time_tick]
        split_ifs
        · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
          have hrow := mapListM_time_le (B := 6 * (k + 1) * 2 ^ h * (h + 1) + 5)
            (fun v : Fin k ↦ do
              TimeM.tick 1
              if distT v < k then
                bitmaskMatchM (cF u).length (fun i w ↦ dp ((cF u)[i.val]'i.isLt) w) (cT v)
              else pure false)
            (List.finRange k) (fun v _ ↦ by
              simp only [TimeM.time_bind, TimeM.time_tick]
              split_ifs
              · have hbm := bitmaskMatchM_time_le (cF u).length
                  (fun i w ↦ dp ((cF u)[i.val]'i.isLt) w) (cT v)
                have h1 : (cF u).length ≤ h := hcF u
                have h2 : (cT v).length ≤ k := hcT v
                have hpow : 2 ^ (cF u).length ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) h1
                have hmul : 6 * ((cT v).length + 1) * 2 ^ (cF u).length * ((cF u).length + 1) ≤
                    6 * (k + 1) * 2 ^ h * (h + 1) := by gcongr
                omega
              · simp only [TimeM.time_pure]; omega)
          rw [List.length_finRange] at hrow
          nlinarith
        · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
          have hrow := mapListM_time_le (B := 1)
            (fun v : Fin k ↦ TimeM.tick 1 *> pure (dp u v)) (List.finRange k)
            (fun _ _ ↦ by simp)
          rw [List.length_finRange] at hrow
          have hle_coef : 2 ≤ 6 * (k + 1) * 2 ^ h * (h + 1) + 6 := by omega
          have hmul : k * 2 ≤ k * (6 * (k + 1) * 2 ^ h * (h + 1) + 6) :=
            Nat.mul_le_mul_left k hle_coef
          omega)
    rw [List.length_finRange] at hrows
    nlinarith
  simp only [rootedTreeEmbedM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  have hbfsF := bfsDistM_time_le F rF
  have hbfsT := bfsDistM_time_le T rT
  have hcF_t := mapListM_time_le (B := h + 1)
    (fun u : Fin h ↦
      filterListM (fun c ↦ decide (F.Adj u c ∧ (bfsDistM F rF).ret c = (bfsDistM F rF).ret u + 1))
        (List.finRange h))
    (List.finRange h) (fun u _ ↦ by simpa using filterListM_time_le _ (List.finRange h))
  rw [List.length_finRange] at hcF_t
  have hcT_t := mapListM_time_le (B := k + 1)
    (fun v : Fin k ↦
      filterListM (fun w ↦ decide (T.Adj v w ∧ (bfsDistM T rT).ret w = (bfsDistM T rT).ret v + 1))
        (List.finRange k))
    (List.finRange k) (fun v _ ↦ by simpa using filterListM_time_le _ (List.finRange k))
  rw [List.length_finRange] at hcT_t
  have hcF_len : ∀ u : Fin h,
      (((mapListM (fun u : Fin h ↦
        filterListM (fun c ↦
          decide (F.Adj u c ∧ (bfsDistM F rF).ret c = (bfsDistM F rF).ret u + 1))
          (List.finRange h))
        (List.finRange h)).ret.toArray).getD u.val []).length ≤ h := by
    intro u
    rw [mapListM_ret]
    let g : Fin h → List (Fin h) := fun u' ↦
      (List.finRange h).filter fun c ↦
        decide (F.Adj u' c ∧ (bfsDistM F rF).ret c = (bfsDistM F rF).ret u' + 1)
    have hmap_eq : (List.finRange h).map (fun u' ↦ (filterListM (fun c ↦
        decide (F.Adj u' c ∧ (bfsDistM F rF).ret c = (bfsDistM F rF).ret u' + 1))
        (List.finRange h)).ret) = (List.finRange h).map g :=
      List.map_congr_left fun u' _ ↦ filterListM_ret _ _
    rw [hmap_eq]
    have hu : u.val < ((List.finRange h).map g).toArray.size := by simp [u.isLt]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu]
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_finRange, g]
    exact (List.length_filter_le _ _).trans (by simp)
  have hcT_len : ∀ v : Fin k,
      (((mapListM (fun v : Fin k ↦
        filterListM (fun w ↦
          decide (T.Adj v w ∧ (bfsDistM T rT).ret w = (bfsDistM T rT).ret v + 1))
          (List.finRange k))
        (List.finRange k)).ret.toArray).getD v.val []).length ≤ k := by
    intro v
    rw [mapListM_ret]
    let g : Fin k → List (Fin k) := fun v' ↦
      (List.finRange k).filter fun w ↦
        decide (T.Adj v' w ∧ (bfsDistM T rT).ret w = (bfsDistM T rT).ret v' + 1)
    have hmap_eq : (List.finRange k).map (fun v' ↦ (filterListM (fun w ↦
        decide (T.Adj v' w ∧ (bfsDistM T rT).ret w = (bfsDistM T rT).ret v' + 1))
        (List.finRange k)).ret) = (List.finRange k).map g :=
      List.map_congr_left fun v' _ ↦ filterListM_ret _ _
    rw [hmap_eq]
    have hv : v.val < ((List.finRange k).map g).toArray.size := by simp [v.isLt]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hv]
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_finRange, g]
    exact (List.length_filter_le _ _).trans (by simp)
  let cFFun : Fin h → List (Fin h) := fun u ↦
    ((mapListM (fun u : Fin h ↦
      filterListM (fun c ↦
        decide (F.Adj u c ∧ (bfsDistM F rF).ret c = (bfsDistM F rF).ret u + 1))
        (List.finRange h)) (List.finRange h)).ret.toArray).getD u.val []
  let cTFun : Fin k → List (Fin k) := fun v ↦
    ((mapListM (fun v : Fin k ↦
      filterListM (fun w ↦
        decide (T.Adj v w ∧ (bfsDistM T rT).ret w = (bfsDistM T rT).ret v + 1))
        (List.finRange k)) (List.finRange k)).ret.toArray).getD v.val []
  have hloop : ∀ s : ℕ,
      (treeDPLoopM (bfsDistM F rF).ret (bfsDistM T rT).ret cFFun cTFun
        s (fun _ _ ↦ false)).time ≤
        s * (h * (k * (6 * (k + 1) * 2 ^ h * (h + 1) + 6) + 3) + 2) + 1 := by
    intro s
    induction s with
    | zero => simp [treeDPLoopM]
    | succ s ih =>
      simp only [treeDPLoopM, TimeM.time_bind]
      have hlv := hlevel (bfsDistM F rF).ret (bfsDistM T rT).ret cFFun cTFun
        hcF_len hcT_len (h - 1 - s)
        (treeDPLoopM (bfsDistM F rF).ret (bfsDistM T rT).ret cFFun cTFun
          s (fun _ _ ↦ false)).ret
      nlinarith
  have hdp := hloop h
  let A := (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 2
  have hA_eq : A = (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 2 := rfl
  have h2pos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hA1 : 1 ≤ A := by
    have h1 : 1 ≤ (h + 1) ^ 3 := Nat.one_le_pow 3 (h + 1) (by omega)
    have h2 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
    calc 1 = 1 * 1 * 1 := by ring
      _ ≤ (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 2 := by gcongr
  have hAh3 : (h + 1) ^ 3 ≤ A := by
    calc (h + 1) ^ 3 = (h + 1) ^ 3 * 1 * 1 := by ring
      _ ≤ (h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 2 := by
        gcongr; exact Nat.one_le_pow 2 (k + 1) (by omega)
  have hbfsF_le : h * (h * (2 * h + 3) + 2) + 1 ≤ 4 * (h + 1) ^ 3 := by nlinarith
  have hbfsT_le : k * (k * (2 * k + 3) + 2) + 1 ≤ 4 * (k + 1) ^ 3 := by nlinarith
  have hcF_le : h * (h + 1 + 1) + 1 ≤ 3 * (h + 1) ^ 3 := by nlinarith
  have hcT_le : k * (k + 1 + 1) + 1 ≤ 3 * (k + 1) ^ 3 := by nlinarith
  have hdp_le : h * (h * (k * (6 * (k + 1) * 2 ^ h * (h + 1) + 6) + 3) + 2) + 1 ≤ 20 * A := by
    have ht1 : h * h * k * (6 * (k + 1) * 2 ^ h * (h + 1)) ≤ 6 * A := by
      have hsub : h * h * (h + 1) ≤ (h + 1) ^ 3 := by nlinarith
      have ksub : k * (k + 1) ≤ (k + 1) ^ 2 := by nlinarith
      calc h * h * k * (6 * (k + 1) * 2 ^ h * (h + 1))
          = 6 * ((h * h * (h + 1)) * 2 ^ h * (k * (k + 1))) := by ring
        _ ≤ 6 * ((h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 2) := by gcongr
    have ht2 : h * h * k * 6 ≤ 6 * A := by
      have hsub : h * h ≤ (h + 1) ^ 3 := by nlinarith
      have ksub : k ≤ (k + 1) ^ 2 := by nlinarith
      calc h * h * k * 6 = 6 * ((h * h) * 1 * k) := by ring
        _ ≤ 6 * ((h + 1) ^ 3 * 2 ^ h * (k + 1) ^ 2) := by gcongr
    have ht3 : h * h * 3 + h * 2 + 1 ≤ 6 * (h + 1) ^ 3 := by nlinarith
    have hexp : h * (h * (k * (6 * (k + 1) * 2 ^ h * (h + 1) + 6) + 3) + 2) + 1 =
        h * h * k * (6 * (k + 1) * 2 ^ h * (h + 1)) + h * h * k * 6 +
          (h * h * 3 + h * 2 + 1) := by
      ring
    linarith
  dsimp only [cFFun, cTFun] at hdp
  linarith [hA_eq]

end RootedTreeDP

end Papers.arxiv_1709_09152
