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

public import Papers.arxiv_1709_09152.UnicyclicDP
public import Papers.arxiv_1709_09152.LocalStructure
public import Mathlib.Combinatorics.SimpleGraph.Diam

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Subgraph Isomorphism Algorithm (`arXiv:1709.09152`, Section 4)

Implements the complete, deterministic, tick-accounted subgraph isomorphism algorithm
`findSubgraphAlg` in `Cslib.Algorithms.Lean.TimeM ℕ` for Theorem 3 (`\label{lem:findH}`,
`main.tex:593-635`):

Given a connected pattern graph `H : SimpleGraph (Fin h)` with `H.radius ≤ r`, a degree
threshold `Δ`, and an adjacency-list representation `adj : Fin n → List (Fin n)` of a host
graph `G : SimpleGraph (Fin n)`:

1. If `h ≤ 1`, decide `h ≤ n` in `1` tick (handling radius-`0` patterns `K_1` in `O(1)` time).
2. Otherwise (`h ≥ 2`, hence `r ≥ 1`), check in `O(n (Δ + 1))` ticks whether every vertex has
   degree at most `Δ` (`checkMaxDegM`).
3. If some vertex exceeds degree `Δ`, build `G` and decide `H ⊑ G` by exact backtracking
   (`bruteForceSubgraphM`) in `O((h + 1) (n + 1)^{h + 3})` ticks (**Regime 3**).
4. Otherwise, iterate over every vertex `v : Fin n`, extract its closed `r`-neighborhood
   `B_r(v)` via bounded list-based BFS (`bfsBallM`) without any per-vertex `O(n)` scan,
   build the induced subgraph `N = G[B_r(v)]` (`buildAdjMatM`), and count its edges
   (`countEdgesMatM`):
   - If `|E(N)| ≤ |V(N)|` (tree or unicyclic), decide `H ⊑ N` via
     `decideSmallExcessSubgraphM` (**Regime 1**, `O((h + 1)^5 2^h (Δ + 2)^{4r + 1} (n + 1))`).
   - Otherwise, decide `H ⊑ N` via `bruteForceSubgraphM` (**Regime 2**,
     `O((h + 1)^5 4^h (Δ + 2)^{(h + 4)r + 1} (n + 1))`).

## Main definitions

- `IsValidAdjList`: predicate that `adj : Fin n → List (Fin n)` is a duplicate-free adjacency
  list for `G : SimpleGraph (Fin n)`.
- `canonicalAdjList`: canonical computable adjacency list of a decidable graph on `Fin n`.
- `findSubgraphAlg`: deterministic tick-accounted subgraph containment decider.

## Main results

- `canonicalAdjList_valid`: `canonicalAdjList G` satisfies `IsValidAdjList G`.
- `findSubgraphAlg_correct`: unconditional exactness `(findSubgraphAlg H r Δ adj).ret = true ↔
  H ⊑ G` for every connected `H` with `H.radius ≤ r` and every valid adjacency list `adj`.
- `findSubgraphAlg_time_le_one`: `O(1)` tick bound when `h ≤ 1`.
- `findSubgraphAlg_time_regime1`: linear-in-`n` bound when max degree `≤ Δ` and every
  `r`-neighborhood has at most as many edges as vertices.
- `findSubgraphAlg_time_regime2`: bounded-degree fallback bound when some `r`-neighborhood
  has strictly more edges than vertices.
- `findSubgraphAlg_time_regime3`: worst-case brute-force bound when some vertex has degree
  strictly exceeding `Δ`.
-/

public section

open Cslib.Algorithms.Lean SimpleGraph

namespace Papers.arxiv_1709_09152

section SubgraphAlgorithm

/-! ### 1. Adjacency-List Representation and Basic List Primitives -/

/-- `adj : Fin n → List (Fin n)` is a valid duplicate-free adjacency list for `G`. -/
def IsValidAdjList {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → List (Fin n)) : Prop :=
  ∀ v : Fin n, (adj v).Nodup ∧ ∀ u : Fin n, u ∈ adj v ↔ G.Adj v u

/-- Canonical computable adjacency list of `G : SimpleGraph (Fin n)`. -/
def canonicalAdjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fin n → List (Fin n) :=
  fun v ↦ (List.finRange n).filter (fun u ↦ decide (G.Adj v u))

theorem canonicalAdjList_valid {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsValidAdjList G (canonicalAdjList G) := by
  intro v
  refine ⟨(List.nodup_finRange n).filter _, fun u ↦ ?_⟩
  simp [canonicalAdjList]

private lemma validAdjList_length_eq_degree {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {adj : Fin n → List (Fin n)} (hv : IsValidAdjList G adj) (v : Fin n) :
    (adj v).length = G.degree v := by
  have hfin : (adj v).toFinset = G.neighborFinset v := by
    ext u
    simp [(hv v).2 u]
  rw [← List.toFinset_card_of_nodup (hv v).1, hfin, G.card_neighborFinset_eq_degree]

private lemma validAdjList_length_le_n {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → List (Fin n)} (hv : IsValidAdjList G adj) (v : Fin n) :
    (adj v).length ≤ n := by
  classical
  have hdeg : (adj v).length = G.degree v := validAdjList_length_eq_degree hv v
  have hlt := G.degree_lt_card_verts v
  simp only [Fintype.card_fin] at hlt
  omega

/-- Bounded-time list-length check `xs.length ≤ k` in at most `k + 1` ticks. -/
private def lengthLeM {α : Type*} : ℕ → List α → TimeM ℕ Bool
  | _, [] => TimeM.tick 1 *> pure true
  | 0, _ :: _ => TimeM.tick 1 *> pure false
  | k + 1, _ :: xs => TimeM.tick 1 *> lengthLeM k xs

private lemma lengthLeM_ret {α : Type*} (k : ℕ) (xs : List α) :
    (lengthLeM k xs).ret = decide (xs.length ≤ k) := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [lengthLeM]
  | succ k ih =>
    cases xs with
    | nil => simp [lengthLeM]
    | cons _ xs =>
      simp only [lengthLeM, TimeM.ret_seqRight, ih xs, List.length_cons, Nat.add_le_add_iff_right]

private lemma lengthLeM_time_le {α : Type*} (k : ℕ) (xs : List α) :
    (lengthLeM k xs).time ≤ k + 1 := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [lengthLeM]
  | succ k ih =>
    cases xs with
    | nil => simp [lengthLeM]
    | cons _ xs =>
      simp only [lengthLeM, TimeM.time_seqRight, TimeM.time_tick]
      have := ih xs
      omega

/-- Check whether all adjacency lists have length at most `Δ` in `O(n (Δ + 1))` ticks. -/
private def checkMaxDegM (n Δ : ℕ) (adj : Fin n → List (Fin n)) : TimeM ℕ Bool :=
  allListM (fun v : Fin n ↦ lengthLeM Δ (adj v)) (List.finRange n)

private lemma checkMaxDegM_ret {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (hv : IsValidAdjList G adj) (Δ : ℕ) :
    (checkMaxDegM n Δ adj).ret = true ↔ ∀ v : Fin n, G.degree v ≤ Δ := by
  simp only [checkMaxDegM, allListM_ret, List.mem_finRange, true_imp_iff, lengthLeM_ret,
    decide_eq_true_eq, validAdjList_length_eq_degree hv]

private lemma checkMaxDegM_time_le (n Δ : ℕ) (adj : Fin n → List (Fin n)) :
    (checkMaxDegM n Δ adj).time ≤ n * (Δ + 2) + 1 := by
  have h := allListM_time_le (B := Δ + 1) (fun v : Fin n ↦ lengthLeM Δ (adj v))
    (List.finRange n) (fun v _ ↦ lengthLeM_time_le Δ (adj v))
  simpa [checkMaxDegM] using h

/-- Linear list membership test in at most `xs.length + 1` ticks. -/
private def memListM {α : Type*} [DecidableEq α] (x : α) : List α → TimeM ℕ Bool
  | [] => TimeM.tick 1 *> pure false
  | y :: ys => TimeM.tick 1 *> if x = y then pure true else memListM x ys

private lemma memListM_ret {α : Type*} [DecidableEq α] (x : α) (xs : List α) :
    (memListM x xs).ret = decide (x ∈ xs) := by
  induction xs with
  | nil => simp [memListM]
  | cons y ys ih =>
    simp only [memListM, TimeM.ret_seqRight, List.mem_cons]
    split_ifs with h
    · simp [h]
    · simp [ih, h]

private lemma memListM_time_le {α : Type*} [DecidableEq α] (x : α) (xs : List α) :
    (memListM x xs).time ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [memListM]
  | cons y ys ih =>
    simp only [memListM, TimeM.time_seqRight, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp
    · omega

/-! ### 2. Bounded Local BFS Without Per-Vertex `O(n)` Scan -/

/-- Insert unseen neighbors from `adjList` into `(vis, nextFront)`. -/
private def addNeighborsM {n : ℕ} (adjList : List (Fin n))
    (vis nextFront : List (Fin n)) : TimeM ℕ (List (Fin n) × List (Fin n)) :=
  match adjList with
  | [] => TimeM.tick 1 *> pure (vis, nextFront)
  | w :: ws => do
    let seen ← memListM w vis
    if seen then
      addNeighborsM ws vis nextFront
    else
      addNeighborsM ws (w :: vis) (w :: nextFront)

private lemma addNeighborsM_spec {n : ℕ} (ws vis nextFront : List (Fin n))
    (hvis_nd : vis.Nodup) (hnf_nd : nextFront.Nodup)
    (hnf_sub : ∀ x ∈ nextFront, x ∈ vis) :
    let res := (addNeighborsM ws vis nextFront).ret
    res.1.Nodup ∧ res.2.Nodup ∧ (∀ x ∈ res.2, x ∈ res.1) ∧
    (∀ x, x ∈ res.1 ↔ x ∈ vis ∨ x ∈ ws) ∧
    (∀ x, x ∈ res.2 ↔ x ∈ nextFront ∨ (x ∈ ws ∧ x ∉ vis)) ∧
    res.1.length + nextFront.length = vis.length + res.2.length := by
  induction ws generalizing vis nextFront with
  | nil =>
    simp only [addNeighborsM, TimeM.ret_seqRight, TimeM.ret_pure, List.not_mem_nil, or_false,
      false_and]
    exact ⟨hvis_nd, hnf_nd, hnf_sub, fun _ ↦ trivial, fun _ ↦ trivial, trivial⟩
  | cons w ws ih =>
    simp only [addNeighborsM, TimeM.ret_bind, memListM_ret]
    by_cases hw : w ∈ vis
    · simp only [hw, decide_true, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih vis nextFront hvis_nd hnf_nd hnf_sub
      refine ⟨h1, h2, h3, fun x ↦ ?_, fun x ↦ ?_, h6⟩
      · rw [h4 x, List.mem_cons]
        exact ⟨fun hx ↦ hx.elim Or.inl (fun h ↦ Or.inr (Or.inr h)),
          fun hx ↦ hx.elim Or.inl (fun h ↦ h.elim (fun heq ↦ Or.inl (heq ▸ hw)) Or.inr)⟩
      · rw [h5 x, List.mem_cons]
        exact ⟨fun hx ↦ hx.elim Or.inl (fun ⟨h, hn⟩ ↦ Or.inr ⟨Or.inr h, hn⟩),
          fun hx ↦ hx.elim Or.inl (fun ⟨h, hn⟩ ↦
            h.elim (fun heq ↦ absurd (heq ▸ hw) hn) (fun h' ↦ Or.inr ⟨h', hn⟩))⟩
    · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hw_nf : w ∉ nextFront := fun h ↦ hw (hnf_sub w h)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (w :: vis) (w :: nextFront)
        (List.nodup_cons.mpr ⟨hw, hvis_nd⟩) (List.nodup_cons.mpr ⟨hw_nf, hnf_nd⟩)
        (fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem w (hnf_sub x hx'))
      refine ⟨h1, h2, h3, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
      · rw [h4 x, List.mem_cons, List.mem_cons]; tauto
      · rw [h5 x, List.mem_cons, List.mem_cons, List.mem_cons]
        constructor
        · rintro ((rfl | hx) | ⟨hx, hnx⟩)
          · exact Or.inr ⟨Or.inl rfl, hw⟩
          · exact Or.inl hx
          · push Not at hnx; exact Or.inr ⟨Or.inr hx, hnx.2⟩
        · rintro (hx | ⟨rfl | hx, hnx⟩)
          · exact Or.inl (Or.inr hx)
          · exact Or.inl (Or.inl rfl)
          · by_cases hxw : x = w
            · subst hxw; exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hx, by simp [hxw, hnx]⟩
      · simp only [List.length_cons] at h6
        omega

private lemma addNeighborsM_time_le {n : ℕ} {S : Finset (Fin n)} {B : ℕ} (hSB : S.card ≤ B)
    (ws vis nextFront : List (Fin n)) (hvis_nd : vis.Nodup) (hvis_sub : ∀ x ∈ vis, x ∈ S)
    (hws_sub : ∀ x ∈ ws, x ∈ S) :
    (addNeighborsM ws vis nextFront).time ≤ ws.length * (B + 1) + 1 := by
  induction ws generalizing vis nextFront with
  | nil => simp [addNeighborsM]
  | cons w ws ih =>
    simp only [addNeighborsM, TimeM.time_bind, memListM_ret, List.length_cons]
    have hmem_t := memListM_time_le w vis
    have hvis_le : vis.length ≤ B := by
      rw [← List.toFinset_card_of_nodup hvis_nd]
      exact (Finset.card_le_card (fun x hx ↦ hvis_sub x (List.mem_toFinset.mp hx))).trans hSB
    have hws_tail : ∀ x ∈ ws, x ∈ S := fun x hx ↦ hws_sub x (List.mem_cons_of_mem w hx)
    split_ifs with hw
    · have hrec := ih vis nextFront hvis_nd hvis_sub hws_tail
      have : (ws.length + 1) * (B + 1) = ws.length * (B + 1) + (B + 1) := by ring
      omega
    · have hw_not : w ∉ vis := by simpa using hw
      have hrec := ih (w :: vis) (w :: nextFront) (List.nodup_cons.mpr ⟨hw_not, hvis_nd⟩)
        (fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hws_sub x List.mem_cons_self
          · exact hvis_sub x hx') hws_tail
      have : (ws.length + 1) * (B + 1) = ws.length * (B + 1) + (B + 1) := by ring
      omega

/-- Expand an entire BFS frontier `front`, accumulating new vertices into `(vis, nextFront)`. -/
private def expandFrontierM {n : ℕ} (adj : Fin n → List (Fin n)) :
    List (Fin n) → List (Fin n) → List (Fin n) → TimeM ℕ (List (Fin n) × List (Fin n))
  | [], vis, nextFront => TimeM.tick 1 *> pure (vis, nextFront)
  | u :: us, vis, nextFront => do
    let (vis', nextFront') ← addNeighborsM (adj u) vis nextFront
    expandFrontierM adj us vis' nextFront'

private lemma expandFrontierM_spec {n : ℕ} (adj : Fin n → List (Fin n))
    (front vis nextFront : List (Fin n))
    (hvis_nd : vis.Nodup) (hnf_nd : nextFront.Nodup)
    (hnf_sub : ∀ x ∈ nextFront, x ∈ vis) :
    let res := (expandFrontierM adj front vis nextFront).ret
    res.1.Nodup ∧ res.2.Nodup ∧ (∀ x ∈ res.2, x ∈ res.1) ∧
    (∀ x, x ∈ res.1 ↔ x ∈ vis ∨ ∃ u ∈ front, x ∈ adj u) ∧
    (∀ x, x ∈ res.2 ↔ x ∈ nextFront ∨ (x ∉ vis ∧ ∃ u ∈ front, x ∈ adj u)) ∧
    res.1.length + nextFront.length = vis.length + res.2.length := by
  induction front generalizing vis nextFront with
  | nil =>
    simp only [expandFrontierM, TimeM.ret_seqRight, TimeM.ret_pure, List.not_mem_nil, false_and,
      exists_false, or_false, and_false]
    exact ⟨hvis_nd, hnf_nd, hnf_sub, fun _ ↦ trivial, fun _ ↦ trivial, trivial⟩
  | cons u us ih =>
    simp only [expandFrontierM, TimeM.ret_bind]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      addNeighborsM_spec (adj u) vis nextFront hvis_nd hnf_nd hnf_sub
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ih _ _ h1 h2 h3
    refine ⟨g1, g2, g3, fun x ↦ ?_, fun x ↦ ?_, by omega⟩
    · rw [g4 x, h4 x]
      constructor
      · rintro ((hx | hx) | ⟨v, hv, hxv⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨u, List.mem_cons_self, hx⟩
        · exact Or.inr ⟨v, List.mem_cons_of_mem u hv, hxv⟩
      · rintro (hx | ⟨v, hv, hxv⟩)
        · exact Or.inl (Or.inl hx)
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact Or.inl (Or.inr hxv)
          · exact Or.inr ⟨v, hv', hxv⟩
    · rw [g5 x, h5 x, h4 x]
      constructor
      · rintro ((hx | ⟨hxu, hnx⟩) | ⟨hn, ⟨v, hv, hxv⟩⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨hnx, u, List.mem_cons_self, hxu⟩
        · push Not at hn
          exact Or.inr ⟨hn.1, v, List.mem_cons_of_mem u hv, hxv⟩
      · rintro (hx | ⟨hnx, v, hv, hxv⟩)
        · exact Or.inl (Or.inl hx)
        · by_cases hxu : x ∈ adj u
          · exact Or.inl (Or.inr ⟨hxu, hnx⟩)
          · rcases List.mem_cons.mp hv with rfl | hv'
            · exact absurd hxv hxu
            · exact Or.inr ⟨by simp [hnx, hxu], v, hv', hxv⟩

private lemma expandFrontierM_time_le {n : ℕ} {S : Finset (Fin n)} {B Δ : ℕ} (hSB : S.card ≤ B)
    (adj : Fin n → List (Fin n)) (front vis nextFront : List (Fin n))
    (hvis_nd : vis.Nodup) (hnf_nd : nextFront.Nodup) (hnf_sub : ∀ x ∈ nextFront, x ∈ vis)
    (hvis_sub : ∀ x ∈ vis, x ∈ S)
    (hfront_deg : ∀ u ∈ front, (adj u).length ≤ Δ)
    (hfront_nbr : ∀ u ∈ front, ∀ w ∈ adj u, w ∈ S) :
    (expandFrontierM adj front vis nextFront).time ≤ front.length * (Δ * (B + 1) + 1) + 1 := by
  induction front generalizing vis nextFront with
  | nil => simp [expandFrontierM]
  | cons u us ih =>
    simp only [expandFrontierM, TimeM.time_bind, List.length_cons]
    have hadd_t := addNeighborsM_time_le hSB (adj u) vis nextFront hvis_nd hvis_sub
      (hfront_nbr u List.mem_cons_self)
    have hdeg_u : (adj u).length ≤ Δ := hfront_deg u List.mem_cons_self
    have hmul_u : (adj u).length * (B + 1) ≤ Δ * (B + 1) := Nat.mul_le_mul_right _ hdeg_u
    obtain ⟨h1, h2, h3, h4, _, _⟩ :=
      addNeighborsM_spec (adj u) vis nextFront hvis_nd hnf_nd hnf_sub
    have hvis'_sub : ∀ x ∈ (addNeighborsM (adj u) vis nextFront).ret.1, x ∈ S := by
      intro x hx
      rcases (h4 x).mp hx with hx' | hx'
      · exact hvis_sub x hx'
      · exact hfront_nbr u List.mem_cons_self x hx'
    have hrec := ih _ _ h1 h2 h3 hvis'_sub
      (fun v hv ↦ hfront_deg v (List.mem_cons_of_mem u hv))
      (fun v hv ↦ hfront_nbr v (List.mem_cons_of_mem u hv))
    have hexp : (us.length + 1) * (Δ * (B + 1) + 1) =
        us.length * (Δ * (B + 1) + 1) + (Δ * (B + 1) + 1) := by ring
    omega

/-- Shared one-layer BFS distance invariant for `expandFrontierM`. -/
private lemma bfs_step_invariant {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → List (Fin n)} (hv : IsValidAdjList G adj) (v : Fin n) (t : ℕ)
    (front vis : List (Fin n)) (hvis_nd : vis.Nodup)
    (hvis_mem : ∀ x, x ∈ vis ↔ G.edist v x ≤ (t : ℕ∞))
    (hfront_mem : ∀ x, x ∈ front ↔ G.edist v x = (t : ℕ∞)) :
    let res := (expandFrontierM adj front vis []).ret
    res.1.Nodup ∧ res.2.Nodup ∧
    (∀ x, x ∈ res.1 ↔ G.edist v x ≤ ((t + 1 : ℕ) : ℕ∞)) ∧
    (∀ x, x ∈ res.2 ↔ G.edist v x = ((t + 1 : ℕ) : ℕ∞)) ∧
    res.1.length = vis.length + res.2.length := by
  obtain ⟨h1, h2, _, h4, h5, hlen⟩ := expandFrontierM_spec adj front vis []
    hvis_nd List.nodup_nil (by simp)
  simp only [List.length_nil, add_zero] at hlen
  have hlt_succ_eq : ∀ {a : ℕ∞}, ¬ a ≤ (t : ℕ∞) → a ≤ ((t + 1 : ℕ) : ℕ∞) →
      a = ((t + 1 : ℕ) : ℕ∞) := by
    intro a hnot hle
    have hlt : (t : ℕ∞) < a := lt_of_not_ge hnot
    have hne : a ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hm] at hlt hle ⊢
    have h1' : t < m := Nat.cast_lt.mp hlt
    have h2' : m ≤ t + 1 := Nat.cast_le.mp hle
    have : m = t + 1 := by omega
    rw [this]
  have hvis'_mem : ∀ x, x ∈ (expandFrontierM adj front vis []).ret.1 ↔
      G.edist v x ≤ ((t + 1 : ℕ) : ℕ∞) := by
    intro x
    rw [h4 x, hvis_mem x]
    constructor
    · rintro (hle | ⟨w, hw, hwx⟩)
      · exact hle.trans (by exact_mod_cast Nat.le_succ t)
      · have hvw : G.edist v w = t := (hfront_mem w).mp hw
        have hadj : G.Adj w x := ((hv w).2 x).mp hwx
        have hstep := hadj.symm.edist_le_edist_add_one v
        rw [SimpleGraph.edist_comm (u := x), SimpleGraph.edist_comm (u := w), hvw] at hstep
        simpa [Nat.cast_add, Nat.cast_one] using hstep
    · intro hle
      by_cases hlet : G.edist v x ≤ (t : ℕ∞)
      · exact Or.inl hlet
      · right
        have heq : G.edist v x = (t : ℕ∞) + 1 := by
          simpa [Nat.cast_add, Nat.cast_one] using hlt_succ_eq hlet hle
        obtain ⟨w, hwx, hvw⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one heq
        exact ⟨w, (hfront_mem w).mpr hvw, ((hv w).2 x).mpr hwx⟩
  have hnf_mem : ∀ x, x ∈ (expandFrontierM adj front vis []).ret.2 ↔
      G.edist v x = ((t + 1 : ℕ) : ℕ∞) := by
    intro x
    rw [h5 x]
    simp only [List.not_mem_nil, false_or, hvis_mem x]
    constructor
    · rintro ⟨hnot, w, hw, hwx⟩
      exact hlt_succ_eq hnot ((hvis'_mem x).mp ((h4 x).mpr (Or.inr ⟨w, hw, hwx⟩)))
    · intro heq
      have hnot : ¬ G.edist v x ≤ (t : ℕ∞) := by
        rw [heq]; intro h; exact absurd (Nat.cast_le.mp h) (by omega)
      have hadd : G.edist v x = (t : ℕ∞) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using heq
      obtain ⟨w, hwx, hvw⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hadd
      exact ⟨hnot, w, (hfront_mem w).mpr hvw, ((hv w).2 x).mpr hwx⟩
  exact ⟨h1, h2, hvis'_mem, hnf_mem, hlen⟩

/-- Multi-layer BFS loop stopping early when the frontier becomes empty. -/
private def bfsBallLoopM {n : ℕ} (adj : Fin n → List (Fin n)) :
    ℕ → List (Fin n) → List (Fin n) → TimeM ℕ (List (Fin n))
  | 0, _, vis => TimeM.tick 1 *> pure vis
  | _ + 1, [], vis => TimeM.tick 1 *> pure vis
  | d + 1, u :: us, vis => do
    let (vis', nextFront) ← expandFrontierM adj (u :: us) vis []
    bfsBallLoopM adj d nextFront vis'

/-- Compute the closed `r`-neighborhood `B_r(v)` via bounded adjacency-list BFS. -/
private def bfsBallM {n : ℕ} (r : ℕ) (adj : Fin n → List (Fin n)) (v : Fin n) :
    TimeM ℕ (List (Fin n)) :=
  bfsBallLoopM adj r [v] [v]

private lemma bfsBallLoopM_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → List (Fin n)} (hv : IsValidAdjList G adj) (v : Fin n)
    (d t : ℕ) (front vis : List (Fin n))
    (hvis_nd : vis.Nodup)
    (hvis_mem : ∀ x, x ∈ vis ↔ G.edist v x ≤ (t : ℕ∞))
    (hfront_mem : ∀ x, x ∈ front ↔ G.edist v x = (t : ℕ∞)) :
    let res := (bfsBallLoopM adj d front vis).ret
    res.Nodup ∧ ∀ x, x ∈ res ↔ G.edist v x ≤ ((t + d : ℕ) : ℕ∞) := by
  induction d generalizing t front vis with
  | zero =>
    simp only [bfsBallLoopM, TimeM.ret_seqRight, TimeM.ret_pure, add_zero]
    exact ⟨hvis_nd, hvis_mem⟩
  | succ d ih =>
    cases front with
    | nil =>
      simp only [bfsBallLoopM, TimeM.ret_seqRight, TimeM.ret_pure]
      refine ⟨hvis_nd, fun x ↦ ?_⟩
      rw [hvis_mem x]
      constructor
      · intro hle; exact hle.trans (by exact_mod_cast Nat.le_add_right t (d + 1))
      · intro hle
        by_contra hgt
        have hlt : (t : ℕ∞) < G.edist v x := lt_of_not_ge hgt
        have hne_top : G.edist v x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
        have hkt : t < k := by rw [← hk] at hlt; exact Nat.cast_lt.mp hlt
        obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hk.symm
        let w := p.getVert t
        have hvw_le : G.edist v w ≤ (t : ℕ∞) := by
          calc G.edist v w ≤ (p.take t).length := SimpleGraph.edist_le (p.take t)
            _ = (min t p.length : ℕ) := by rw [Walk.take_length]
            _ = (t : ℕ∞) := by rw [hp, Nat.min_eq_left hkt.le]
        have hvw_ge : (t : ℕ∞) ≤ G.edist v w := by
          have hwx : G.edist w x ≤ ((k - t : ℕ) : ℕ∞) := by
            calc G.edist w x ≤ (p.drop t).length := SimpleGraph.edist_le (p.drop t)
              _ = (p.length - t : ℕ) := by rw [Walk.drop_length]
              _ = ((k - t : ℕ) : ℕ∞) := by rw [hp]
          have hne_vw : G.edist v w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hvw_le
          obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_vw
          have hadd : (k : ℕ∞) ≤ (m : ℕ∞) + ((k - t : ℕ) : ℕ∞) := by
            calc (k : ℕ∞) = G.edist v x := hk
              _ ≤ G.edist v w + G.edist w x := G.edist_triangle
              _ ≤ (m : ℕ∞) + ((k - t : ℕ) : ℕ∞) := add_le_add (le_of_eq hm.symm) hwx
          rw [← Nat.cast_add, Nat.cast_le] at hadd
          rw [← hm]; exact Nat.cast_le.mpr (by omega)
        have hw_mem := (hfront_mem w).mpr (le_antisymm hvw_le hvw_ge)
        simp at hw_mem
    | cons u us =>
      simp only [bfsBallLoopM, TimeM.ret_bind]
      obtain ⟨h1, _, hvis'_mem, hnf_mem, _⟩ :=
        bfs_step_invariant hv v t (u :: us) vis hvis_nd hvis_mem hfront_mem
      have hres := ih (t + 1) _ _ h1 hvis'_mem hnf_mem
      have htd : t + 1 + d = t + (d + 1) := by omega
      simpa [htd] using hres

private lemma bfsBallM_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → List (Fin n)} (hv : IsValidAdjList G adj) (r : ℕ) (v : Fin n) :
    (bfsBallM r adj v).ret.Nodup ∧
      ∀ x : Fin n, x ∈ (bfsBallM r adj v).ret ↔ x ∈ G.closedBallFinset v r := by
  have h := bfsBallLoopM_spec hv v r 0 [v] [v] (List.nodup_singleton v)
    (fun x ↦ by rw [List.mem_singleton, Nat.cast_zero, nonpos_iff_eq_zero,
      SimpleGraph.edist_eq_zero_iff, eq_comm])
    (fun x ↦ by rw [List.mem_singleton, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff, eq_comm])
  refine ⟨h.1, fun x ↦ ?_⟩
  rw [SimpleGraph.mem_closedBallFinset]; simpa [bfsBallM] using h.2 x

private lemma bfsBallM_time_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (hv : IsValidAdjList G adj) {Δ : ℕ}
    (hΔ : ∀ u : Fin n, G.degree u ≤ Δ) (r : ℕ) (v : Fin n) :
    let B := (G.closedBallFinset v r).card
    (bfsBallM r adj v).time ≤ B * (Δ * (B + 1) + 2) + 1 := by
  intro B
  let S := G.closedBallFinset v r
  let C := Δ * (B + 1) + 2
  have hloop : ∀ (d t : ℕ) (front vis : List (Fin n)),
      t + d ≤ r → vis.Nodup → front.Nodup →
      (∀ x, x ∈ vis ↔ G.edist v x ≤ (t : ℕ∞)) →
      (∀ x, x ∈ front ↔ G.edist v x = (t : ℕ∞)) →
      (bfsBallLoopM adj d front vis).time ≤ (B - (vis.length - front.length)) * C + 1 := by
    intro d
    induction d with
    | zero => intro _ _ _ _ _ _ _ _; simp [bfsBallLoopM]
    | succ d ih =>
      intro t front vis htd hvis_nd hfront_nd hvis_mem hfront_mem
      cases front with
      | nil => simp [bfsBallLoopM]
      | cons u us =>
        simp only [bfsBallLoopM, TimeM.time_bind]
        have hvis_sub : ∀ x ∈ vis, x ∈ S := fun x hx ↦ by
          rw [SimpleGraph.mem_closedBallFinset]
          exact ((hvis_mem x).mp hx).trans (by exact_mod_cast (by omega : t ≤ r))
        have hfront_le_vis : (u :: us).length ≤ vis.length := by
          rw [← List.toFinset_card_of_nodup hfront_nd, ← List.toFinset_card_of_nodup hvis_nd]
          exact Finset.card_le_card fun x hx ↦
            List.mem_toFinset.mpr ((hvis_mem x).mpr (le_of_eq ((hfront_mem x).mp
              (List.mem_toFinset.mp hx))))
        have hvis_le_B : vis.length ≤ B := by
          rw [← List.toFinset_card_of_nodup hvis_nd]
          exact Finset.card_le_card fun x hx ↦ hvis_sub x (List.mem_toFinset.mp hx)
        have hfront_deg : ∀ x ∈ (u :: us), (adj x).length ≤ Δ := fun x _ ↦ by
          rw [validAdjList_length_eq_degree hv x]; exact hΔ x
        have hfront_nbr : ∀ x ∈ (u :: us), ∀ w ∈ adj x, w ∈ S := by
          intro x hx w hw
          rw [SimpleGraph.mem_closedBallFinset]
          have hstep := (((hv x).2 w).mp hw).symm.edist_le_edist_add_one v
          rw [SimpleGraph.edist_comm (u := w), SimpleGraph.edist_comm (u := x),
            (hfront_mem x).mp hx] at hstep
          calc G.edist v w ≤ (t : ℕ∞) + 1 := hstep
            _ = ((t + 1 : ℕ) : ℕ∞) := by push_cast; rfl
            _ ≤ (r : ℕ∞) := by exact_mod_cast (by omega : t + 1 ≤ r)
        have hexp_t := expandFrontierM_time_le (le_refl B) adj (u :: us) vis [] hvis_nd
          List.nodup_nil (by simp) hvis_sub hfront_deg hfront_nbr
        obtain ⟨h1, h2, hvis'_mem, hnf_mem, hlen⟩ :=
          bfs_step_invariant hv v t (u :: us) vis hvis_nd hvis_mem hfront_mem
        have hrec := ih (t + 1) _ _ (by omega) h1 h2 hvis'_mem hnf_mem
        have hsub_eq : (expandFrontierM adj (u :: us) vis []).ret.1.length -
            (expandFrontierM adj (u :: us) vis []).ret.2.length = vis.length := by omega
        rw [hsub_eq] at hrec
        have hexp_C : (u :: us).length * (Δ * (B + 1) + 1) + 1 ≤ (u :: us).length * C := by
          have hpos : 1 ≤ (u :: us).length := by simp
          have hmul : (u :: us).length * C =
              (u :: us).length * (Δ * (B + 1) + 1) + (u :: us).length := by dsimp only [C]; ring
          omega
        have htele : (u :: us).length * C + (B - vis.length) * C =
            (B - (vis.length - (u :: us).length)) * C := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
  have h0 := hloop r 0 [v] [v] (by omega) (List.nodup_singleton v) (List.nodup_singleton v)
    (fun x ↦ by rw [List.mem_singleton, Nat.cast_zero, nonpos_iff_eq_zero,
      SimpleGraph.edist_eq_zero_iff, eq_comm])
    (fun x ↦ by rw [List.mem_singleton, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff, eq_comm])
  simpa [bfsBallM, C] using h0

/-! ### 3. Induced Subgraph Extraction and Edge Counting -/

/-- Simple graph on `Fin k` specified by a Boolean matrix `mat : Fin k → Fin k → Bool`. -/
private def graphOfMat {k : ℕ} (mat : Fin k → Fin k → Bool) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ (mat i j = true ∨ mat j i = true)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelGraphOfMat {k : ℕ} (mat : Fin k → Fin k → Bool) :
    DecidableRel (graphOfMat mat).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (mat i j = true ∨ mat j i = true)))

/-- Extract the induced adjacency matrix on `verts : List (Fin n)` using adjacency lists `adj`. -/
private def buildAdjMatM {n : ℕ} (adj : Fin n → List (Fin n)) (verts : List (Fin n)) :
    TimeM ℕ (Fin verts.length → Fin verts.length → Bool) := do
  let vArr := verts.toArray
  let k := verts.length
  let rows ← mapListM (fun i : Fin k ↦
    mapListM (fun j : Fin k ↦
      memListM (vArr[j.val]'(by simp [vArr, k]))
        (adj (vArr[i.val]'(by simp [vArr, k]))))
      (List.finRange k)) (List.finRange k)
  let matArr : Array (Array Bool) := (rows.map List.toArray).toArray
  TimeM.tick 1
  pure (fun i j ↦ (matArr.getD i.val #[]).getD j.val false)

private lemma buildAdjMatM_ret {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → List (Fin n)} (hv : IsValidAdjList G adj) (verts : List (Fin n))
    (i j : Fin verts.length) :
    (buildAdjMatM adj verts).ret i j = true ↔ G.Adj verts[i.val] verts[j.val] := by
  simp only [buildAdjMatM, TimeM.ret_bind, TimeM.ret_pure, mapListM_ret]
  let rowFun : Fin verts.length → List Bool := fun i' ↦
    (List.finRange verts.length).map fun j' ↦
      (memListM (verts.toArray[j'.val]'(by simp))
        (adj (verts.toArray[i'.val]'(by simp)))).ret
  let matArr : Array (Array Bool) :=
    (((List.finRange verts.length).map rowFun).map List.toArray).toArray
  have hi_sz : i.val < matArr.size := by simp [matArr]
  have hrow_eq : matArr.getD i.val #[] = (rowFun i).toArray := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi_sz]
    simp [matArr]
  change (matArr.getD i.val #[]).getD j.val false = true ↔ _
  rw [hrow_eq]
  have hj_sz : j.val < (rowFun i).toArray.size := by simp [rowFun]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj_sz]
  simp only [Option.getD_some, List.getElem_toArray, rowFun, List.getElem_map,
    List.getElem_finRange, Fin.cast_mk, Fin.eta, memListM_ret, decide_eq_true_eq, (hv _).2]

private lemma buildAdjMatM_time_le {n : ℕ} (adj : Fin n → List (Fin n)) (verts : List (Fin n))
    {D : ℕ} (hD : ∀ u ∈ verts, (adj u).length ≤ D) :
    (buildAdjMatM adj verts).time ≤ verts.length * (verts.length * (D + 2) + 2) + 2 := by
  simp only [buildAdjMatM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  have hm := mapListM_time_le (B := verts.length * (D + 2) + 1)
    (fun i : Fin verts.length ↦
      mapListM (fun j : Fin verts.length ↦
        memListM (verts.toArray[j.val]'(by simp))
          (adj (verts.toArray[i.val]'(by simp))))
        (List.finRange verts.length))
    (List.finRange verts.length)
    (fun i _ ↦ by
      have hi_mem : verts.toArray[i.val]'(by simp) ∈ verts := by simp
      have hdeg := hD _ hi_mem
      have hinner := mapListM_time_le (B := D + 1)
        (fun j : Fin verts.length ↦
          memListM (verts.toArray[j.val]'(by simp))
            (adj (verts.toArray[i.val]'(by simp))))
        (List.finRange verts.length)
        (fun j _ ↦ le_trans (memListM_time_le _ _) (by omega))
      simpa using hinner)
  rw [List.length_finRange,
    show verts.length * (D + 2) + 1 + 1 = verts.length * (D + 2) + 2 by ring] at hm
  omega

private lemma graphOfMat_iso_induce {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → List (Fin n)} (hv : IsValidAdjList G adj)
    {verts : List (Fin n)} (hnd : verts.Nodup) {S : Finset (Fin n)}
    (hS : ∀ x, x ∈ verts ↔ x ∈ S) :
    Nonempty (graphOfMat (buildAdjMatM adj verts).ret ≃g G.induce (S : Set (Fin n))) := by
  let eFun : Fin verts.length → (S : Set (Fin n)) :=
    fun i ↦ ⟨verts[i.val], Finset.mem_coe.mpr ((hS _).mp (List.getElem_mem i.isLt))⟩
  have he_bij : Function.Bijective eFun := by
    constructor
    · intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Subtype.val hij))
    · rintro ⟨x, hx⟩
      obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp ((hS x).mpr (Finset.mem_coe.mp hx))
      exact ⟨⟨i, hi⟩, Subtype.ext hxi⟩
  refine ⟨⟨Equiv.ofBijective eFun he_bij, ?_⟩⟩
  intro i j
  simp only [Equiv.ofBijective_apply, eFun, SimpleGraph.induce_adj, graphOfMat,
    buildAdjMatM_ret hv verts]
  constructor
  · intro hadj
    exact ⟨fun h ↦ hadj.ne (by subst h; rfl), Or.inl hadj⟩
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm

private lemma closedBallFinset_induce_connected {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (r : ℕ) : (G.induce (G.closedBallFinset v r : Set (Fin n))).Connected := by
  have hv_mem : v ∈ (G.closedBallFinset v r : Set (Fin n)) := by simp
  have hne : Nonempty (G.closedBallFinset v r : Set (Fin n)) := ⟨⟨v, hv_mem⟩⟩
  have hreach_v : ∀ x : (G.closedBallFinset v r : Set (Fin n)),
      (G.induce (G.closedBallFinset v r : Set (Fin n))).Reachable ⟨v, hv_mem⟩ x := by
    rintro ⟨x, hx⟩
    have hle : G.edist v x ≤ r := SimpleGraph.mem_closedBallFinset.mp (Finset.mem_coe.mp hx)
    have hne_top : G.edist v x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
    have hp_len : p.length ≤ r := Nat.cast_le.mp (hp.symm ▸ hle)
    have hlift : ∀ {a b : Fin n} (q : G.Walk a b)
        (ha : a ∈ (G.closedBallFinset v r : Set (Fin n)))
        (hb : b ∈ (G.closedBallFinset v r : Set (Fin n))),
        (∀ w ∈ q.support, w ∈ (G.closedBallFinset v r : Set (Fin n))) →
        (G.induce (G.closedBallFinset v r : Set (Fin n))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha _ _; exact Reachable.refl (⟨_, ha⟩ : (G.closedBallFinset v r : Set (Fin n)))
      | @cons a c b hac rest ih =>
        intro ha hb hsupp
        have hc : c ∈ (G.closedBallFinset v r : Set (Fin n)) :=
          hsupp c (List.mem_cons_of_mem a rest.start_mem_support)
        exact (Adj.reachable (show (G.induce _).Adj ⟨a, ha⟩ ⟨c, hc⟩ from hac)).trans
          (ih hc hb fun w hw ↦ hsupp w (List.mem_cons_of_mem a hw))
    refine hlift p hv_mem hx fun w hw ↦ ?_
    rw [Finset.mem_coe, SimpleGraph.mem_closedBallFinset]
    calc G.edist v w ≤ ((p.takeUntil w hw).length : ℕ∞) := SimpleGraph.edist_le _
      _ ≤ (p.length : ℕ∞) := by exact_mod_cast Walk.length_takeUntil_le_length p hw
      _ ≤ (r : ℕ∞) := by exact_mod_cast hp_len
  exact ⟨fun x y ↦ (hreach_v x).symm.trans (hreach_v y)⟩

/-- Count upper-triangular `true` entries in row `i` of `mat`. -/
private def countRowUpperM {k : ℕ} (mat : Fin k → Fin k → Bool) (i : Fin k) :
    List (Fin k) → TimeM ℕ ℕ
  | [] => TimeM.tick 1 *> pure 0
  | j :: js => do
    TimeM.tick 1
    let rest ← countRowUpperM mat i js
    pure (if i.val < j.val ∧ (mat i j = true ∨ mat j i = true) then rest + 1 else rest)

private lemma countRowUpperM_ret {k : ℕ} (mat : Fin k → Fin k → Bool) (i : Fin k)
    (js : List (Fin k)) :
    (countRowUpperM mat i js).ret =
      (js.filter fun j ↦ decide (i.val < j.val ∧ (mat i j = true ∨ mat j i = true))).length := by
  induction js with
  | nil => simp [countRowUpperM]
  | cons j js ih =>
    simp only [countRowUpperM, TimeM.ret_bind, TimeM.ret_pure, ih, List.filter_cons]
    split_ifs with h1 h2 <;> simp_all

private lemma countRowUpperM_time_le {k : ℕ} (mat : Fin k → Fin k → Bool) (i : Fin k)
    (js : List (Fin k)) : (countRowUpperM mat i js).time ≤ js.length + 1 := by
  induction js with
  | nil => simp [countRowUpperM]
  | cons j js ih =>
    simp only [countRowUpperM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons]
    omega

/-- Count undirected edges of `graphOfMat mat` in `O(k^2)` ticks. -/
private def countEdgesAuxM {k : ℕ} (mat : Fin k → Fin k → Bool) :
    List (Fin k) → TimeM ℕ ℕ
  | [] => TimeM.tick 1 *> pure 0
  | i :: is => do
    let c ← countRowUpperM mat i (List.finRange k)
    let rest ← countEdgesAuxM mat is
    pure (c + rest)

private def countEdgesMatM {k : ℕ} (mat : Fin k → Fin k → Bool) : TimeM ℕ ℕ :=
  countEdgesAuxM mat (List.finRange k)

private lemma countEdgesMatM_time_le {k : ℕ} (mat : Fin k → Fin k → Bool) :
    (countEdgesMatM mat).time ≤ k * (k + 1) + 1 := by
  have haux : ∀ is : List (Fin k), (countEdgesAuxM mat is).time ≤ is.length * (k + 1) + 1 := by
    intro is
    induction is with
    | nil => simp [countEdgesAuxM]
    | cons i is ih =>
      simp only [countEdgesAuxM, TimeM.time_bind, TimeM.time_pure, List.length_cons]
      have hr := countRowUpperM_time_le mat i (List.finRange k)
      rw [List.length_finRange] at hr
      have : (is.length + 1) * (k + 1) = is.length * (k + 1) + (k + 1) := by ring
      omega
  simpa [countEdgesMatM] using haux (List.finRange k)

private lemma countEdgesMatM_ret {k : ℕ} (mat : Fin k → Fin k → Bool) :
    (countEdgesMatM mat).ret = (graphOfMat mat).edgeSet.ncard := by
  have haux : ∀ is : List (Fin k),
      (countEdgesAuxM mat is).ret =
        (is.map fun i ↦ ((List.finRange k).filter fun j ↦
          decide (i.val < j.val ∧ (mat i j = true ∨ mat j i = true))).length).sum := by
    intro is
    induction is with
    | nil => simp [countEdgesAuxM]
    | cons i is ih =>
      simp only [countEdgesAuxM, TimeM.ret_bind, TimeM.ret_pure, countRowUpperM_ret, ih,
        List.map_cons, List.sum_cons]
  rw [countEdgesMatM, haux, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  let P : Finset (Fin k × Fin k) :=
    Finset.univ.filter fun p ↦ p.1.val < p.2.val ∧ (mat p.1 p.2 = true ∨ mat p.2 p.1 = true)
  have hsum_eq : ((List.finRange k).map fun i ↦ ((List.finRange k).filter fun j ↦
      decide (i.val < j.val ∧ (mat i j = true ∨ mat j i = true))).length).sum = P.card := by
    have hrow : ∀ i : Fin k, ((List.finRange k).filter fun j ↦
        decide (i.val < j.val ∧ (mat i j = true ∨ mat j i = true))).length =
        (Finset.univ.filter fun j : Fin k ↦
          i.val < j.val ∧ (mat i j = true ∨ mat j i = true)).card := by
      intro i
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
      congr 1; ext j; simp
    simp_rw [hrow]
    have hlist : ((List.finRange k).map fun i : Fin k ↦
        (Finset.univ.filter fun j : Fin k ↦
          i.val < j.val ∧ (mat i j = true ∨ mat j i = true)).card).sum =
        ∑ i : Fin k, (Finset.univ.filter fun j : Fin k ↦
          i.val < j.val ∧ (mat i j = true ∨ mat j i = true)).card := by
      rw [← Fin.sum_univ_def]
    rw [hlist]
    let pairEmb : Fin k → Fin k ↪ Fin k × Fin k :=
      fun i ↦ ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hP : P = Finset.univ.biUnion fun i : Fin k ↦
        (Finset.univ.filter fun j : Fin k ↦
          i.val < j.val ∧ (mat i j = true ∨ mat j i = true)).map (pairEmb i) := by
      ext ⟨i, j⟩
      simp only [P, pairEmb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro h; exact ⟨i, j, h, rfl⟩
      · rintro ⟨a, b, h, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact h
    rw [hP, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_map]
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [pairEmb, Finset.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, hEq⟩ := hp2
      exact hne (Prod.mk.inj hEq).1.symm
  rw [hsum_eq]
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [SimpleGraph.mem_edgeFinset]
    exact ⟨Fin.ne_of_lt hp.1, hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · rw [h1, h2] at hp₁; omega
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hne, hor⟩ := he
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hor⟩, rfl⟩
      · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hor.symm⟩, Sym2.eq_swap⟩

/-! ### 4. Exact Backtracking Fallback (`bruteForceSubgraphM`) -/

private def bfCompat {h m : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (N : SimpleGraph (Fin m)) [DecidableRel N.Adj] {idx : ℕ} (hlt : idx < h)
    (f : Fin idx → Fin m) (v : Fin m) (j : Fin idx) : Bool :=
  decide (f j ≠ v ∧ (H.Adj ⟨j.val, by omega⟩ ⟨idx, hlt⟩ → N.Adj (f j) v))

private lemma bfCompat_eq_true {h m : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (N : SimpleGraph (Fin m)) [DecidableRel N.Adj] {idx : ℕ} (hlt : idx < h)
    (f : Fin idx → Fin m) (v : Fin m) (j : Fin idx) :
    bfCompat H N hlt f v j = true ↔
      f j ≠ v ∧ (H.Adj ⟨j.val, by omega⟩ ⟨idx, hlt⟩ → N.Adj (f j) v) := by
  unfold bfCompat; rw [decide_eq_true_eq]

private def bruteForceAuxM {h m : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (N : SimpleGraph (Fin m)) [DecidableRel N.Adj] :
    (idx : ℕ) → (idx ≤ h) → (Fin idx → Fin m) → TimeM ℕ Bool
  | idx, _hle, f =>
    if hlt : idx < h then
      anyListM (fun v : Fin m ↦ do
        let ok ← allListM (fun j : Fin idx ↦ TimeM.tick 1 *> pure (bfCompat H N hlt f v j))
          (List.finRange idx)
        if ok then
          bruteForceAuxM H N (idx + 1) hlt (fun j : Fin (idx + 1) ↦
            if hj : j.val < idx then f ⟨j.val, hj⟩ else v)
        else
          pure false) (List.finRange m)
    else
      TimeM.tick 1 *> pure true
termination_by idx => h - idx

/-- Exact deterministic backtracking decider for `H ⊑ N` in `O((h + 1) (m + 1)^{h + 1})` ticks. -/
private def bruteForceSubgraphM {h m : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (N : SimpleGraph (Fin m)) [DecidableRel N.Adj] : TimeM ℕ Bool :=
  bruteForceAuxM H N 0 (Nat.zero_le h) Fin.elim0

private lemma bruteForceAuxM_correct {h m : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (N : SimpleGraph (Fin m)) [DecidableRel N.Adj] :
    ∀ (rem idx : ℕ) (_ : h - idx = rem) (hle : idx ≤ h) (f : Fin idx → Fin m),
      Function.Injective f →
      (∀ a b : Fin idx, H.Adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ → N.Adj (f a) (f b)) →
      ((bruteForceAuxM H N idx hle f).ret = true ↔
        ∃ φ : Fin h ↪ Fin m, (∀ j : Fin idx, φ ⟨j.val, by omega⟩ = f j) ∧ H ≤ N.comap φ) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hrem hle f hf_inj hf_adj
    have hnot : ¬ idx < h := by omega
    rw [bruteForceAuxM]
    simp only [hnot, ↓reduceDIte, TimeM.ret_seqRight, TimeM.ret_pure, true_iff]
    let φFun : Fin h → Fin m := fun j ↦ f ⟨j.val, by omega⟩
    have hφ_inj : Function.Injective φFun := fun a b heq ↦ Fin.ext (Fin.mk.inj (hf_inj heq))
    refine ⟨⟨φFun, hφ_inj⟩, fun j ↦ rfl, fun a b hab ↦ ?_⟩
    exact hf_adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
  | succ rem ih =>
    intro idx hrem hle f hf_inj hf_adj
    have hlt : idx < h := by omega
    rw [bruteForceAuxM]
    simp only [hlt, ↓reduceDIte, anyListM_ret, List.mem_finRange, true_and, TimeM.ret_bind]
    constructor
    · rintro ⟨v, hv⟩
      have hok : (allListM (fun j : Fin idx ↦ TimeM.tick 1 *> pure (bfCompat H N hlt f v j))
          (List.finRange idx)).ret = true := by
        cases h1 : (allListM (fun j : Fin idx ↦ TimeM.tick 1 *> pure (bfCompat H N hlt f v j))
            (List.finRange idx)).ret
        · simp [h1] at hv
        · rfl
      have hrec : (bruteForceAuxM H N (idx + 1) hlt (fun j : Fin (idx + 1) ↦
          if hj : j.val < idx then f ⟨j.val, hj⟩ else v)).ret = true := by
        simpa [hok] using hv
      simp only [allListM_ret, List.mem_finRange, true_imp_iff, TimeM.ret_seqRight,
        TimeM.ret_pure, bfCompat_eq_true] at hok
      let f' : Fin (idx + 1) → Fin m := fun j ↦ if hj : j.val < idx then f ⟨j.val, hj⟩ else v
      have hf'_inj : Function.Injective f' := by
        intro a b heq
        by_cases ha : a.val < idx <;> by_cases hb : b.val < idx
        · simp only [f', ha, hb, ↓reduceDIte] at heq
          exact Fin.ext (Fin.mk.inj (hf_inj heq))
        · simp only [f', ha, hb, ↓reduceDIte] at heq; exact absurd heq (hok ⟨a.val, ha⟩).1
        · simp only [f', ha, hb, ↓reduceDIte] at heq; exact absurd heq.symm (hok ⟨b.val, hb⟩).1
        · exact Fin.ext (by omega)
      have hf'_adj : ∀ a b : Fin (idx + 1),
          H.Adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ → N.Adj (f' a) (f' b) := by
        intro a b hab
        by_cases ha : a.val < idx <;> by_cases hb : b.val < idx
        · simp only [f', ha, hb, ↓reduceDIte]; exact hf_adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
        · have hbe : b.val = idx := by omega
          simp only [f', ha, hb, ↓reduceDIte]; exact (hok ⟨a.val, ha⟩).2 (by simpa [hbe] using hab)
        · have hae : a.val = idx := by omega
          simp only [f', ha, hb, ↓reduceDIte]
          exact ((hok ⟨b.val, hb⟩).2 (by simpa [hae] using hab.symm)).symm
        · have hself : H.Adj ⟨idx, hlt⟩ ⟨idx, hlt⟩ := by
            have h1 : (⟨a.val, by omega⟩ : Fin h) = ⟨idx, hlt⟩ :=
              Fin.ext (show a.val = idx by omega)
            have h2 : (⟨b.val, by omega⟩ : Fin h) = ⟨idx, hlt⟩ :=
              Fin.ext (show b.val = idx by omega)
            rwa [h1, h2] at hab
          exact absurd hself (H.loopless.irrefl _)
      obtain ⟨φ, hφ_ext, hφ_le⟩ := (ih (idx + 1) (by omega) hlt f' hf'_inj hf'_adj).mp hrec
      refine ⟨φ, fun j ↦ ?_, hφ_le⟩
      have h1 := hφ_ext ⟨j.val, by omega⟩
      simpa [f', j.isLt] using h1
    · rintro ⟨φ, hφ_ext, hφ_le⟩
      refine ⟨φ ⟨idx, hlt⟩, ?_⟩
      have hok : (allListM (fun j : Fin idx ↦
          TimeM.tick 1 *> pure (bfCompat H N hlt f (φ ⟨idx, hlt⟩) j))
          (List.finRange idx)).ret = true := by
        simp only [allListM_ret, List.mem_finRange, true_imp_iff, TimeM.ret_seqRight,
          TimeM.ret_pure, bfCompat_eq_true]
        intro j
        rw [← hφ_ext j]
        refine ⟨fun heq ↦ ?_, fun hadj ↦ hφ_le hadj⟩
        have hval : j.val = idx := congrArg Fin.val (φ.injective heq)
        omega
      simp only [hok, ↓reduceIte]
      let f' : Fin (idx + 1) → Fin m :=
        fun j ↦ if hj : j.val < idx then f ⟨j.val, hj⟩ else φ ⟨idx, hlt⟩
      have hf'_eq : ∀ j : Fin (idx + 1), φ ⟨j.val, by omega⟩ = f' j := by
        intro j
        by_cases hj : j.val < idx
        · simp only [f', hj, ↓reduceDIte]; exact hφ_ext ⟨j.val, hj⟩
        · have hje : j.val = idx := by omega
          simp only [f', hj, ↓reduceDIte]
          congr 1; exact Fin.ext hje
      have hf'_inj : Function.Injective f' := fun a b heq ↦ by
        have h1 : φ ⟨a.val, by omega⟩ = φ ⟨b.val, by omega⟩ :=
          (hf'_eq a).trans (heq.trans (hf'_eq b).symm)
        exact Fin.ext (Fin.mk.inj (φ.injective h1))
      have hf'_adj : ∀ a b : Fin (idx + 1),
          H.Adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ → N.Adj (f' a) (f' b) := fun a b hab ↦ by
        rw [← hf'_eq a, ← hf'_eq b]; exact hφ_le hab
      exact (ih (idx + 1) (by omega) hlt f' hf'_inj hf'_adj).mpr ⟨φ, hf'_eq, hφ_le⟩

private lemma bruteForceSubgraphM_correct {h m : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (N : SimpleGraph (Fin m)) [DecidableRel N.Adj] :
    (bruteForceSubgraphM H N).ret = true ↔ H ⊑ N := by
  rw [bruteForceSubgraphM, bruteForceAuxM_correct H N h 0 (by omega) (Nat.zero_le h) Fin.elim0
    (fun a ↦ Fin.elim0 a) (fun a ↦ Fin.elim0 a), SimpleGraph.isContained_iff_exists_le_comap]
  constructor
  · rintro ⟨φ, _, hφ⟩; exact ⟨φ, hφ⟩
  · rintro ⟨φ, hφ⟩; exact ⟨φ, fun j ↦ Fin.elim0 j, hφ⟩

private lemma bruteForceSubgraphM_time_le {h m : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (N : SimpleGraph (Fin m)) [DecidableRel N.Adj] :
    (bruteForceSubgraphM H N).time ≤ (2 * h + 4) * (m + 1) ^ (h + 1) := by
  have haux : ∀ (rem idx : ℕ) (_ : h - idx = rem) (hle : idx ≤ h) (f : Fin idx → Fin m),
      (bruteForceAuxM H N idx hle f).time ≤ (2 * h + 4) * (m + 1) ^ (rem + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro idx hrem hle f
      have hnot : ¬ idx < h := by omega
      rw [bruteForceAuxM]
      simp only [hnot, ↓reduceDIte, TimeM.time_seqRight, TimeM.time_tick, TimeM.time_pure,
        zero_add, pow_one]
      nlinarith
    | succ rem ih =>
      intro idx hrem hle f
      have hlt : idx < h := by omega
      rw [bruteForceAuxM]
      simp only [hlt, ↓reduceDIte]
      have hany := anyListM_time_le
        (B := (2 * idx + 1) + (2 * h + 4) * (m + 1) ^ (rem + 1))
        (fun v : Fin m ↦ do
          let ok ← allListM (fun j : Fin idx ↦ TimeM.tick 1 *> pure (bfCompat H N hlt f v j))
            (List.finRange idx)
          if ok then
            bruteForceAuxM H N (idx + 1) hlt (fun j : Fin (idx + 1) ↦
              if hj : j.val < idx then f ⟨j.val, hj⟩ else v)
          else
            pure false)
        (List.finRange m)
        (fun v _ ↦ by
          simp only [TimeM.time_bind]
          have hall := allListM_time_le (B := 1)
            (fun j : Fin idx ↦ TimeM.tick 1 *> pure (bfCompat H N hlt f v j))
            (List.finRange idx) (fun _ _ ↦ by simp)
          rw [List.length_finRange] at hall
          split_ifs
          · have hrec := ih (idx + 1) (by omega) hlt
              (fun j : Fin (idx + 1) ↦ if hj : j.val < idx then f ⟨j.val, hj⟩ else v)
            omega
          · simp only [TimeM.time_pure]; omega)
      rw [List.length_finRange] at hany
      have hpow1 : 1 ≤ (m + 1) ^ rem := Nat.one_le_pow rem (m + 1) (by omega)
      have hpow_ge : m + 1 ≤ (m + 1) ^ (rem + 1) := by
        calc m + 1 = (m + 1) * 1 := by ring
          _ ≤ (m + 1) * (m + 1) ^ rem := Nat.mul_le_mul_left _ hpow1
          _ = (m + 1) ^ (rem + 1) := by rw [pow_succ']
      have hsmall : m * (2 * idx + 2) + 1 ≤ (2 * h + 4) * (m + 1) ^ (rem + 1) := by
        have h1 : m * (2 * idx + 2) + 1 ≤ (2 * h + 4) * (m + 1) := by nlinarith
        exact h1.trans (Nat.mul_le_mul_left _ hpow_ge)
      have hexp : (2 * h + 4) * (m + 1) ^ (rem + 1 + 1) =
          m * ((2 * h + 4) * (m + 1) ^ (rem + 1)) + (2 * h + 4) * (m + 1) ^ (rem + 1) := by
        rw [pow_succ]; ring
      have hexp2 : m * (2 * idx + 1 + (2 * h + 4) * (m + 1) ^ (rem + 1) + 1) + 1 =
          m * ((2 * h + 4) * (m + 1) ^ (rem + 1)) + (m * (2 * idx + 2) + 1) := by ring
      omega
  exact haux h 0 (by omega) (Nat.zero_le h) Fin.elim0

/-! ### 5. Main Deterministic Subgraph Algorithm, Exactness, and 3-Regime Runtime Bounds -/

/-- Deterministic tick-accounted algorithm deciding whether `H` occurs as a subgraph of `G`
given by an adjacency list `adj`, with degree threshold `Δ` and neighborhood radius `r`. -/
def findSubgraphAlg {h n : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (r Δ : ℕ) (adj : Fin n → List (Fin n)) : TimeM ℕ Bool :=
  if h ≤ 1 then
    TimeM.tick 1 *> pure (decide (h ≤ n))
  else do
    let okDeg ← checkMaxDegM n Δ adj
    if okDeg then
      anyListM (fun v : Fin n ↦ do
        let verts ← bfsBallM r adj v
        let mat ← buildAdjMatM adj verts
        let edgeCount ← countEdgesMatM mat
        let N := graphOfMat mat
        TimeM.tick 1
        if edgeCount ≤ verts.length then
          decideSmallExcessSubgraphM H N
        else
          bruteForceSubgraphM H N) (List.finRange n)
    else
      let mat ← buildAdjMatM adj (List.finRange n)
      bruteForceSubgraphM H (graphOfMat mat)

private lemma exists_center_edist_le {h : ℕ} {H : SimpleGraph (Fin h)} (hH : H.Connected)
    {r : ℕ} (hr : H.radius ≤ (r : ℕ∞)) :
    ∃ c : Fin h, ∀ u : Fin h, H.edist c u ≤ (r : ℕ∞) := by
  have : Nonempty (Fin h) := hH.nonempty
  obtain ⟨c, hc⟩ := H.exists_eccent_eq_radius
  exact ⟨c, fun u ↦ (H.edist_le_eccent (u := c) (v := u)).trans (hc.le.trans hr)⟩

private lemma isContained_iff_exists_closedBallFinset {h n : ℕ} {H : SimpleGraph (Fin h)}
    (hH : H.Connected) {r : ℕ} (hr : H.radius ≤ (r : ℕ∞)) (G : SimpleGraph (Fin n)) :
    H ⊑ G ↔ ∃ v : Fin n, H ⊑ G.induce (G.closedBallFinset v r : Set (Fin n)) := by
  constructor
  · intro hsub
    rw [SimpleGraph.isContained_iff_exists_le_comap] at hsub
    obtain ⟨φ, hφ⟩ := hsub
    obtain ⟨c, hc⟩ := exists_center_edist_le hH hr
    refine ⟨φ c, ?_⟩
    rw [SimpleGraph.isContained_iff_exists_le_comap]
    let hom : H →g G := ⟨φ, fun hadj ↦ hφ hadj⟩
    have hmem : ∀ u : Fin h, φ u ∈ (G.closedBallFinset (φ c) r : Set (Fin n)) := by
      intro u
      rw [Finset.mem_coe, SimpleGraph.mem_closedBallFinset]
      have hcu := hc u
      have hne : H.edist c u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcu
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
      calc G.edist (φ c) (φ u) ≤ ((p.map hom).length : ℕ∞) := SimpleGraph.edist_le (p.map hom)
        _ = (p.length : ℕ∞) := by rw [Walk.length_map]
        _ = H.edist c u := hp
        _ ≤ (r : ℕ∞) := hcu
    refine ⟨⟨fun u ↦ ⟨φ u, hmem u⟩,
      fun u₁ u₂ heq ↦ φ.injective (congrArg Subtype.val heq)⟩, fun u₁ u₂ hu ↦ hφ hu⟩
  · rintro ⟨v, hsub⟩
    rw [SimpleGraph.isContained_iff_exists_le_comap] at hsub ⊢
    obtain ⟨φ, hφ⟩ := hsub
    refine ⟨⟨fun u ↦ (φ u).1, fun u₁ u₂ heq ↦ φ.injective (Subtype.ext heq)⟩,
      fun u₁ u₂ hu ↦ hφ hu⟩

/-- Unconditional exactness of `findSubgraphAlg`: for every connected `H` with `H.radius ≤ r`,
every `n`, `Δ`, every host graph `G : SimpleGraph (Fin n)`, and every valid adjacency list `adj`,
`(findSubgraphAlg H r Δ adj).ret = true ↔ H ⊑ G`. -/
theorem findSubgraphAlg_correct {h n : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (hH : H.Connected) {r : ℕ} (hr : H.radius ≤ (r : ℕ∞)) (Δ : ℕ)
    (G : SimpleGraph (Fin n)) {adj : Fin n → List (Fin n)} (hv : IsValidAdjList G adj) :
    (findSubgraphAlg H r Δ adj).ret = true ↔ H ⊑ G := by
  classical
  unfold findSubgraphAlg
  split_ifs with hh
  · simp only [TimeM.ret_seqRight, TimeM.ret_pure, decide_eq_true_eq,
      SimpleGraph.isContained_iff_exists_le_comap]
    constructor
    · intro hle
      refine ⟨⟨fun u ↦ ⟨u.val, by omega⟩, fun a b heq ↦ Fin.ext (Fin.mk.inj heq)⟩,
        fun a b hab ↦ ?_⟩
      have heq : a = b := Fin.ext (by omega)
      exact absurd (heq ▸ hab) (H.loopless.irrefl _)
    · rintro ⟨φ, _⟩
      have := Fintype.card_le_of_injective φ φ.injective
      simpa using this
  · simp only [TimeM.ret_bind]
    split_ifs with hdeg
    · simp only [anyListM_ret, List.mem_finRange, true_and, TimeM.ret_bind]
      rw [isContained_iff_exists_closedBallFinset hH hr G]
      refine exists_congr fun v ↦ ?_
      obtain ⟨hnd, hball⟩ := bfsBallM_spec hv r v
      obtain ⟨iso⟩ := graphOfMat_iso_induce hv hnd hball
      have hN_conn : (graphOfMat (buildAdjMatM adj (bfsBallM r adj v).ret).ret).Connected :=
        iso.symm.connected_iff.mp (closedBallFinset_induce_connected G v r)
      have hsub_iff :
          H ⊑ graphOfMat (buildAdjMatM adj (bfsBallM r adj v).ret).ret ↔
            H ⊑ G.induce (G.closedBallFinset v r : Set (Fin n)) := by
        constructor
        · intro h1
          exact h1.trans (SimpleGraph.isContained_iff_exists_le_comap.mpr
            ⟨iso.toEquiv.toEmbedding, fun a b hab ↦ iso.map_rel_iff.mpr hab⟩)
        · intro h1
          exact h1.trans (SimpleGraph.isContained_iff_exists_le_comap.mpr
            ⟨iso.symm.toEquiv.toEmbedding, fun a b hab ↦ iso.symm.map_rel_iff.mpr hab⟩)
      rw [← hsub_iff]
      split_ifs with hedge
      · rw [countEdgesMatM_ret] at hedge
        exact decideSmallExcessSubgraphM_correct H _ hH hN_conn hedge
      · exact bruteForceSubgraphM_correct H _
    · obtain ⟨iso⟩ := graphOfMat_iso_induce hv (List.nodup_finRange n)
        (S := Finset.univ) (fun x ↦ by simp)
      simp only [TimeM.ret_bind]
      rw [bruteForceSubgraphM_correct]
      constructor
      · intro h1
        rw [SimpleGraph.isContained_iff_exists_le_comap] at h1 ⊢
        obtain ⟨φ, hφ⟩ := h1
        refine ⟨⟨fun u ↦ (iso (φ u)).1, fun a b heq ↦
          φ.injective (iso.injective (Subtype.ext heq))⟩, fun a b hab ↦ ?_⟩
        exact iso.map_rel_iff.mpr (hφ hab)
      · intro h1
        rw [SimpleGraph.isContained_iff_exists_le_comap] at h1 ⊢
        obtain ⟨φ, hφ⟩ := h1
        refine ⟨⟨fun u ↦ iso.symm ⟨φ u, Finset.mem_coe.mpr (Finset.mem_univ _)⟩,
          fun a b heq ↦ φ.injective (congrArg Subtype.val (iso.symm.injective heq))⟩,
          fun a b hab ↦ ?_⟩
        exact iso.symm.map_rel_iff.mpr (hφ hab)

private lemma card_closedBallFinset_le_of_maxDeg {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v : Fin n, G.degree v ≤ Δ) (v : Fin n) (r : ℕ) :
    (G.closedBallFinset v r).card ≤ (Δ + 1) ^ r := by
  have heq : G.closedBallFinset v r = Finset.univ.filter fun u ↦ G.edist v u ≤ r :=
    SimpleGraph.closedBallFinset_def G v r
  rw [heq]
  exact SimpleGraph.card_edist_le_le hΔ v r

private lemma neighborhoodEdgeCard_eq_mat_count {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → List (Fin n)} (hv : IsValidAdjList G adj) (r : ℕ) (v : Fin n) :
    (countEdgesMatM (buildAdjMatM adj (bfsBallM r adj v).ret).ret).ret =
      neighborhoodEdgeCard G v r := by
  obtain ⟨hnd, hball⟩ := bfsBallM_spec hv r v
  obtain ⟨iso⟩ := graphOfMat_iso_induce hv hnd hball
  rw [countEdgesMatM_ret, neighborhoodEdgeCard_eq]
  classical
  rw [← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun e _ ↦ Sym2.map iso e) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ a b => exact iso.map_rel_iff.mpr he
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective iso.injective heq
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      refine ⟨s(iso.symm a, iso.symm b), ?_, by simp⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact iso.symm.map_rel_iff.mpr he

/-- Shared per-vertex BFS + matrix extraction + edge counting overhead bound. -/
private lemma local_overhead_time_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (hv : IsValidAdjList G adj) {Δ : ℕ}
    (hΔ : ∀ u : Fin n, G.degree u ≤ Δ) (r : ℕ) (v : Fin n) :
    let B := (Δ + 1) ^ r
    (bfsBallM r adj v).time + (buildAdjMatM adj (bfsBallM r adj v).ret).time +
      (countEdgesMatM (buildAdjMatM adj (bfsBallM r adj v).ret).ret).time + 1 ≤
      11 * (Δ + 2) * (B + 1) ^ 2 := by
  intro B
  obtain ⟨hnd, hball⟩ := bfsBallM_spec hv r v
  have hlen_eq : (bfsBallM r adj v).ret.length = (G.closedBallFinset v r).card := by
    rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext x; simp [hball x]
  have hcb : (G.closedBallFinset v r).card ≤ B := card_closedBallFinset_le_of_maxDeg hΔ v r
  have hlen_le : (bfsBallM r adj v).ret.length ≤ B := hlen_eq ▸ hcb
  have hbfs := bfsBallM_time_le hv hΔ r v
  have hmat := buildAdjMatM_time_le adj (bfsBallM r adj v).ret (D := Δ)
    (fun u _ ↦ by rw [validAdjList_length_eq_degree hv u]; exact hΔ u)
  have hcnt := countEdgesMatM_time_le (buildAdjMatM adj (bfsBallM r adj v).ret).ret
  have h1 : (G.closedBallFinset v r).card * (Δ * ((G.closedBallFinset v r).card + 1) + 2) ≤
      B * (Δ * (B + 1) + 2) := by gcongr
  have h2 : (bfsBallM r adj v).ret.length *
      ((bfsBallM r adj v).ret.length * (Δ + 2) + 2) ≤ B * (B * (Δ + 2) + 2) := by gcongr
  have h3 : (bfsBallM r adj v).ret.length * ((bfsBallM r adj v).ret.length + 1) ≤
      B * (B + 1) := by gcongr
  have hB1 : 1 ≤ B := Nat.one_le_pow r (Δ + 1) (by omega)
  have hpoly : B * (Δ * (B + 1) + 2) + 1 + (B * (B * (Δ + 2) + 2) + 2) + (B * (B + 1) + 1) + 1 ≤
      11 * (Δ + 2) * (B + 1) ^ 2 := by nlinarith
  omega

/-- Helper combining `checkMaxDegM` and `anyListM` bounds into the `10000 * W * (n + 1)` bound. -/
private lemma combine_regime_time {tChk tAny n Δ perV W : ℕ}
    (hW_ge : Δ + 2 ≤ W) (hchk : tChk ≤ n * (Δ + 2) + 1)
    (hany : tAny ≤ n * (perV + 1) + 1) (hperV : perV ≤ 8640 * W) :
    tChk + tAny ≤ 10000 * W * (n + 1) := by
  have h1 : 1 ≤ W := by omega
  have hper : n * (perV + 1) ≤ 8641 * W * n := by
    calc n * (perV + 1) ≤ n * (8640 * W + W) := Nat.mul_le_mul_left n (Nat.add_le_add hperV h1)
      _ = 8641 * W * n := by ring
  have hch : n * (Δ + 2) ≤ W * n := by
    calc n * (Δ + 2) ≤ n * W := Nat.mul_le_mul_left n hW_ge
      _ = W * n := by ring
  have hmul : 10000 * W * (n + 1) = 10000 * W * n + 10000 * W := by ring
  have h8642 : 8641 * W * n + W * n ≤ 10000 * W * n := by
    have : 8641 * W * n + W * n = 8642 * (W * n) := by ring
    have : 10000 * W * n = 10000 * (W * n) := by ring
    have : 8642 * (W * n) ≤ 10000 * (W * n) := Nat.mul_le_mul_right _ (by omega)
    omega
  omega

/-- Constant-time bound when `h ≤ 1` (including radius-`0` single-vertex patterns). -/
theorem findSubgraphAlg_time_le_one {h n : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (hh : h ≤ 1) (r Δ : ℕ) (adj : Fin n → List (Fin n)) :
    (findSubgraphAlg H r Δ adj).time ≤ 1 := by
  simp [findSubgraphAlg, hh]

/-- **Regime 1 runtime bound**: when every vertex has degree at most `Δ` and every
`r`-neighborhood has at most as many edges as vertices, `findSubgraphAlg` runs in
`O((h + 1)^5 * 2^h * (Δ + 2)^(4r + 1) * (n + 1))` ticks. -/
theorem findSubgraphAlg_time_regime1 {h n : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (r Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (hv : IsValidAdjList G adj)
    (hΔ : ∀ v : Fin n, G.degree v ≤ Δ)
    (hsparse : ∀ v : Fin n, neighborhoodEdgeCard G v r ≤ (G.closedBallFinset v r).card) :
    (findSubgraphAlg H r Δ adj).time ≤
      10000 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) ^ (4 * r + 1) * (n + 1) := by
  let W := (h + 1) ^ 5 * 2 ^ h * (Δ + 2) ^ (4 * r + 1)
  have hW_ge : Δ + 2 ≤ W := by
    have hh5 : 1 ≤ (h + 1) ^ 5 := Nat.one_le_pow 5 (h + 1) (by omega)
    have h2h : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have hDr : 1 ≤ (Δ + 2) ^ (4 * r) := Nat.one_le_pow (4 * r) (Δ + 2) (by omega)
    calc Δ + 2 = 1 * 1 * (1 * (Δ + 2)) := by ring
      _ ≤ (h + 1) ^ 5 * 2 ^ h * ((Δ + 2) ^ (4 * r) * (Δ + 2)) := by gcongr
      _ = W := by dsimp only [W]; rw [pow_succ (Δ + 2)]
  unfold findSubgraphAlg
  split_ifs with hh
  · simp only [TimeM.time_seqRight, TimeM.time_tick, TimeM.time_pure]
    have : 1 ≤ 10000 * W * (n + 1) := by nlinarith
    simpa [W, mul_assoc] using this
  · have hok : (checkMaxDegM n Δ adj).ret = true := (checkMaxDegM_ret hv Δ).mpr hΔ
    simp only [TimeM.time_bind, hok, ↓reduceIte]
    let B := (Δ + 1) ^ r
    have hB1 : 1 ≤ B := Nat.one_le_pow r (Δ + 1) (by omega)
    have hB_pow4 : (B + 1) ^ 4 ≤ 16 * (Δ + 2) ^ (4 * r) := by
      have h1 : B + 1 ≤ 2 * (Δ + 2) ^ r := by
        have hle : (Δ + 1) ^ r ≤ (Δ + 2) ^ r := Nat.pow_le_pow_left (by omega) r
        have hge1 : 1 ≤ (Δ + 2) ^ r := Nat.one_le_pow r (Δ + 2) (by omega)
        dsimp only [B]; omega
      calc (B + 1) ^ 4 ≤ (2 * (Δ + 2) ^ r) ^ 4 := Nat.pow_le_pow_left h1 4
        _ = 16 * ((Δ + 2) ^ r) ^ 4 := by ring
        _ = 16 * (Δ + 2) ^ (4 * r) := by rw [← pow_mul, mul_comm r 4]
    let perV := 540 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ 4
    have hany := anyListM_time_le (B := perV)
      (fun v : Fin n ↦ do
        let verts ← bfsBallM r adj v
        let mat ← buildAdjMatM adj verts
        let edgeCount ← countEdgesMatM mat
        let N := graphOfMat mat
        TimeM.tick 1
        if edgeCount ≤ verts.length then decideSmallExcessSubgraphM H N
        else bruteForceSubgraphM H N) (List.finRange n)
      (fun v _ ↦ by
        simp only [TimeM.time_bind, TimeM.time_tick]
        obtain ⟨hnd, hball⟩ := bfsBallM_spec hv r v
        have hlen_eq : (bfsBallM r adj v).ret.length = (G.closedBallFinset v r).card := by
          rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext x; simp [hball x]
        have hlen_le : (bfsBallM r adj v).ret.length ≤ B :=
          hlen_eq ▸ card_closedBallFinset_le_of_maxDeg hΔ v r
        have hover_t := local_overhead_time_le hv hΔ r v
        dsimp only at hover_t
        have hbranch_cond : (countEdgesMatM (buildAdjMatM adj (bfsBallM r adj v).ret).ret).ret ≤
            (bfsBallM r adj v).ret.length := by
          rw [neighborhoodEdgeCard_eq_mat_count hv r v, hlen_eq]; exact hsparse v
        simp only [hbranch_cond, ↓reduceIte]
        have hdp_t := decideSmallExcessSubgraphM_time_le H
          (graphOfMat (buildAdjMatM adj (bfsBallM r adj v).ret).ret)
        have hdp_B : 512 * (h + 1) ^ 5 * 2 ^ h * ((bfsBallM r adj v).ret.length + 1) ^ 4 ≤
            512 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ 4 := by
          have h1 : ((bfsBallM r adj v).ret.length + 1) ^ 4 ≤ (B + 1) ^ 4 :=
            Nat.pow_le_pow_left (by omega) 4
          have h2 : 1 ≤ Δ + 2 := by omega
          calc 512 * (h + 1) ^ 5 * 2 ^ h * ((bfsBallM r adj v).ret.length + 1) ^ 4
              ≤ 512 * (h + 1) ^ 5 * 2 ^ h * (B + 1) ^ 4 := Nat.mul_le_mul_left _ h1
            _ = 512 * (h + 1) ^ 5 * 2 ^ h * 1 * (B + 1) ^ 4 := by ring
            _ ≤ 512 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ 4 := by gcongr
        have hover_B : 11 * (Δ + 2) * (B + 1) ^ 2 ≤
            28 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ 4 := by
          have hh5 : 1 ≤ (h + 1) ^ 5 := Nat.one_le_pow 5 (h + 1) (by omega)
          have h2h : 1 ≤ 2 ^ h := Nat.one_le_two_pow
          have hB24 : (B + 1) ^ 2 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          calc 11 * (Δ + 2) * (B + 1) ^ 2 = 11 * 1 * 1 * (Δ + 2) * (B + 1) ^ 2 := by ring
            _ ≤ 28 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ 4 := by gcongr; omega
        have hsum : 28 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ 4 +
            512 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ 4 =
            540 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ 4 := by ring
        dsimp only [perV, B] at hover_B hdp_B hsum ⊢; omega)
    rw [List.length_finRange] at hany
    have hperV_bd : perV ≤ 8640 * W := by
      calc perV = 540 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ 4 := rfl
        _ ≤ 540 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (16 * (Δ + 2) ^ (4 * r)) :=
            Nat.mul_le_mul_left _ hB_pow4
        _ = 8640 * ((h + 1) ^ 5 * 2 ^ h * ((Δ + 2) ^ (4 * r) * (Δ + 2))) := by ring
        _ = 8640 * W := by dsimp only [W]; rw [pow_succ (Δ + 2)]
    simpa [W, mul_assoc] using
      combine_regime_time hW_ge (checkMaxDegM_time_le n Δ adj) hany hperV_bd

/-- **Regime 2 runtime bound**: when every vertex has degree at most `Δ` (without any local
excess assumption), `findSubgraphAlg` runs in
`O((h + 1)^5 * 4^h * (Δ + 2)^((h + 4)r + 1) * (n + 1))` ticks. -/
theorem findSubgraphAlg_time_regime2 {h n : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (r Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (hv : IsValidAdjList G adj)
    (hΔ : ∀ v : Fin n, G.degree v ≤ Δ) :
    (findSubgraphAlg H r Δ adj).time ≤
      10000 * (h + 1) ^ 5 * 4 ^ h * (Δ + 2) ^ ((h + 4) * r + 1) * (n + 1) := by
  let W := (h + 1) ^ 5 * 4 ^ h * (Δ + 2) ^ ((h + 4) * r + 1)
  have hW_ge : Δ + 2 ≤ W := by
    have hh5 : 1 ≤ (h + 1) ^ 5 := Nat.one_le_pow 5 (h + 1) (by omega)
    have h4h : 1 ≤ 4 ^ h := Nat.one_le_pow h 4 (by omega)
    have hDr : 1 ≤ (Δ + 2) ^ ((h + 4) * r) := Nat.one_le_pow ((h + 4) * r) (Δ + 2) (by omega)
    calc Δ + 2 = 1 * 1 * (1 * (Δ + 2)) := by ring
      _ ≤ (h + 1) ^ 5 * 4 ^ h * ((Δ + 2) ^ ((h + 4) * r) * (Δ + 2)) := by gcongr
      _ = W := by dsimp only [W]; rw [pow_succ (Δ + 2)]
  unfold findSubgraphAlg
  split_ifs with hh
  · simp only [TimeM.time_seqRight, TimeM.time_tick, TimeM.time_pure]
    have : 1 ≤ 10000 * W * (n + 1) := by nlinarith
    simpa [W, mul_assoc] using this
  · have hok : (checkMaxDegM n Δ adj).ret = true := (checkMaxDegM_ret hv Δ).mpr hΔ
    simp only [TimeM.time_bind, hok, ↓reduceIte]
    let B := (Δ + 1) ^ r
    have hB1 : 1 ≤ B := Nat.one_le_pow r (Δ + 1) (by omega)
    have hB_pow : (B + 1) ^ (h + 4) ≤ 16 * 2 ^ h * (Δ + 2) ^ ((h + 4) * r) := by
      have h1 : B + 1 ≤ 2 * (Δ + 2) ^ r := by
        have hle : (Δ + 1) ^ r ≤ (Δ + 2) ^ r := Nat.pow_le_pow_left (by omega) r
        have hge1 : 1 ≤ (Δ + 2) ^ r := Nat.one_le_pow r (Δ + 2) (by omega)
        dsimp only [B]; omega
      calc (B + 1) ^ (h + 4) ≤ (2 * (Δ + 2) ^ r) ^ (h + 4) := Nat.pow_le_pow_left h1 (h + 4)
        _ = 2 ^ (h + 4) * ((Δ + 2) ^ r) ^ (h + 4) := mul_pow _ _ _
        _ = 16 * 2 ^ h * (Δ + 2) ^ ((h + 4) * r) := by
            rw [pow_add, ← pow_mul, mul_comm r (h + 4)]; ring
    let perV := 540 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ (h + 4)
    have hany := anyListM_time_le (B := perV)
      (fun v : Fin n ↦ do
        let verts ← bfsBallM r adj v
        let mat ← buildAdjMatM adj verts
        let edgeCount ← countEdgesMatM mat
        let N := graphOfMat mat
        TimeM.tick 1
        if edgeCount ≤ verts.length then decideSmallExcessSubgraphM H N
        else bruteForceSubgraphM H N) (List.finRange n)
      (fun v _ ↦ by
        simp only [TimeM.time_bind, TimeM.time_tick]
        obtain ⟨hnd, hball⟩ := bfsBallM_spec hv r v
        have hlen_eq : (bfsBallM r adj v).ret.length = (G.closedBallFinset v r).card := by
          rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext x; simp [hball x]
        have hlen_le : (bfsBallM r adj v).ret.length ≤ B :=
          hlen_eq ▸ card_closedBallFinset_le_of_maxDeg hΔ v r
        have hover_t := local_overhead_time_le hv hΔ r v
        dsimp only at hover_t
        have hB2_le : (B + 1) ^ 2 ≤ (B + 1) ^ (h + 4) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hB4_le : (B + 1) ^ 4 ≤ (B + 1) ^ (h + 4) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hBh1_le : (B + 1) ^ (h + 1) ≤ (B + 1) ^ (h + 4) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hover_B : 11 * (Δ + 2) * (B + 1) ^ 2 ≤
            28 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ (h + 4) := by
          have hh5 : 1 ≤ (h + 1) ^ 5 := Nat.one_le_pow 5 (h + 1) (by omega)
          have h2h : 1 ≤ 2 ^ h := Nat.one_le_two_pow
          calc 11 * (Δ + 2) * (B + 1) ^ 2 = 11 * 1 * 1 * (Δ + 2) * (B + 1) ^ 2 := by ring
            _ ≤ 28 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ (h + 4) := by gcongr; omega
        have hbranch : (if (countEdgesMatM (buildAdjMatM adj (bfsBallM r adj v).ret).ret).ret ≤
              (bfsBallM r adj v).ret.length then
              decideSmallExcessSubgraphM H
                (graphOfMat (buildAdjMatM adj (bfsBallM r adj v).ret).ret)
            else
              bruteForceSubgraphM H
                (graphOfMat (buildAdjMatM adj (bfsBallM r adj v).ret).ret)).time ≤
            512 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ (h + 4) := by
          split_ifs
          · have hdp := decideSmallExcessSubgraphM_time_le H
              (graphOfMat (buildAdjMatM adj (bfsBallM r adj v).ret).ret)
            have h1 : ((bfsBallM r adj v).ret.length + 1) ^ 4 ≤ (B + 1) ^ (h + 4) :=
              (Nat.pow_le_pow_left (by omega) 4).trans hB4_le
            have hD1 : 1 ≤ Δ + 2 := by omega
            calc (decideSmallExcessSubgraphM H _).time
                ≤ 512 * (h + 1) ^ 5 * 2 ^ h * ((bfsBallM r adj v).ret.length + 1) ^ 4 := hdp
              _ ≤ 512 * (h + 1) ^ 5 * 2 ^ h * (B + 1) ^ (h + 4) := Nat.mul_le_mul_left _ h1
              _ = 512 * (h + 1) ^ 5 * 2 ^ h * 1 * (B + 1) ^ (h + 4) := by ring
              _ ≤ 512 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ (h + 4) := by gcongr
          · have hbf := bruteForceSubgraphM_time_le H
              (graphOfMat (buildAdjMatM adj (bfsBallM r adj v).ret).ret)
            have h1 : ((bfsBallM r adj v).ret.length + 1) ^ (h + 1) ≤ (B + 1) ^ (h + 4) :=
              (Nat.pow_le_pow_left (by omega) (h + 1)).trans hBh1_le
            have h2h4 : 2 * h + 4 ≤ 512 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) := by
              have h1' : h + 1 ≤ (h + 1) ^ 5 := by
                calc h + 1 = (h + 1) ^ 1 := (pow_one _).symm
                  _ ≤ (h + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
              have h2h : 1 ≤ 2 ^ h := Nat.one_le_two_pow
              have hD1 : 1 ≤ Δ + 2 := by omega
              have h4 : 4 * (h + 1) ≤ 512 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) := by
                calc 4 * (h + 1) = 4 * (h + 1) * 1 * 1 := by ring
                  _ ≤ 512 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) := by gcongr; omega
              omega
            exact hbf.trans (Nat.mul_le_mul h2h4 h1)
        have hsum : 28 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ (h + 4) +
            512 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ (h + 4) =
            540 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ (h + 4) := by ring
        dsimp only [perV, B] at hover_B hbranch hsum ⊢; omega)
    rw [List.length_finRange] at hany
    have h24 : 2 ^ h * 2 ^ h = 4 ^ h := by rw [← mul_pow]; norm_num
    have hperV_bd : perV ≤ 8640 * W := by
      calc perV = 540 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) * (B + 1) ^ (h + 4) := rfl
        _ ≤ 540 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) *
              (16 * 2 ^ h * (Δ + 2) ^ ((h + 4) * r)) := Nat.mul_le_mul_left _ hB_pow
        _ = 8640 * ((h + 1) ^ 5 * (2 ^ h * 2 ^ h) * ((Δ + 2) ^ ((h + 4) * r) * (Δ + 2))) := by
            ring
        _ = 8640 * W := by dsimp only [W]; rw [h24, pow_succ (Δ + 2)]
    simpa [W, mul_assoc] using
      combine_regime_time hW_ge (checkMaxDegM_time_le n Δ adj) hany hperV_bd

/-- **Regime 3 runtime bound**: when some vertex has degree strictly exceeding `Δ`,
`findSubgraphAlg` falls back to brute force and runs in `O((h + 1) * (n + 1)^(h + 3))` ticks. -/
theorem findSubgraphAlg_time_regime3 {h n : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (r Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (hv : IsValidAdjList G adj)
    (hhigh : ∃ v : Fin n, Δ < G.degree v) :
    (findSubgraphAlg H r Δ adj).time ≤ 10 * (h + 1) * (n + 1) ^ (h + 3) := by
  unfold findSubgraphAlg
  split_ifs with hh
  · simp only [TimeM.time_seqRight, TimeM.time_tick, TimeM.time_pure]
    have : 1 ≤ (n + 1) ^ (h + 3) := Nat.one_le_pow (h + 3) (n + 1) (by omega)
    nlinarith
  · have hnot : ¬ ∀ v : Fin n, G.degree v ≤ Δ := by push Not; exact hhigh
    have hchk_false : (checkMaxDegM n Δ adj).ret = false :=
      Bool.eq_false_iff.mpr fun h1 ↦ hnot ((checkMaxDegM_ret hv Δ).mp h1)
    obtain ⟨v₀, hv₀⟩ := hhigh
    have hΔ_lt_n : Δ < n := by
      have hlt := G.degree_lt_card_verts v₀
      simp only [Fintype.card_fin] at hlt
      omega
    simp only [TimeM.time_bind, hchk_false, Bool.false_eq_true, ↓reduceIte]
    have hchk := checkMaxDegM_time_le n Δ adj
    have hmat_raw := buildAdjMatM_time_le adj (List.finRange n) (D := n)
      (fun u _ ↦ validAdjList_length_le_n hv u)
    have hmat : (buildAdjMatM adj (List.finRange n)).time ≤ n * (n * (n + 2) + 2) + 2 :=
      hmat_raw.trans (by rw [List.length_finRange])
    have hbf_raw := bruteForceSubgraphM_time_le H
      (graphOfMat (buildAdjMatM adj (List.finRange n)).ret)
    have hbf : (bruteForceSubgraphM H
        (graphOfMat (buildAdjMatM adj (List.finRange n)).ret)).time ≤
        (2 * h + 4) * (n + 1) ^ (h + 1) :=
      hbf_raw.trans (by rw [List.length_finRange])
    have hchk_le : n * (Δ + 2) + 1 ≤ 2 * (n + 1) ^ 3 := by
      have : n * (Δ + 2) ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
      nlinarith
    have hmat_le : n * (n * (n + 2) + 2) + 2 ≤ 4 * (n + 1) ^ 3 := by nlinarith
    have hn3_le : (n + 1) ^ 3 ≤ (n + 1) ^ (h + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hnh1_le : (n + 1) ^ (h + 1) ≤ (n + 1) ^ (h + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hbf_le : (2 * h + 4) * (n + 1) ^ (h + 1) ≤ 4 * (h + 1) * (n + 1) ^ (h + 3) :=
      Nat.mul_le_mul (by omega) hnh1_le
    have h6_le : 6 * (n + 1) ^ 3 ≤ 6 * (h + 1) * (n + 1) ^ (h + 3) := by
      calc 6 * (n + 1) ^ 3 = 6 * 1 * (n + 1) ^ 3 := by ring
        _ ≤ 6 * (h + 1) * (n + 1) ^ (h + 3) := by gcongr; omega
    linarith

end SubgraphAlgorithm

end Papers.arxiv_1709_09152
