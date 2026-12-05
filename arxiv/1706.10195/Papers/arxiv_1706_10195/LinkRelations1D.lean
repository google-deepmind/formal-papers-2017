module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thom Castermans, Bettina Speckmann, Frank
   Staals, Kevin Verbeek, "Agglomerative Clustering of Growing Squares", arXiv:1706.10195,
   https://arxiv.org/abs/1706.10195. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1706_10195.LeafTree
public import Papers.arxiv_1706_10195.BBQuarterTree

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Dominance Link-Count Analysis (`Section 4.1`)

Formalizes Section 4 of Castermans, Speckmann, Staals, and Verbeek, *Agglomerative Clustering of
Growing Squares* (`arXiv:1706.10195`, `main.tex:902-1053`), proving
that the number of mutual canonical-cover links between two `BB[α]` range trees on `n` and `m`
points in `ℝ^d` (`n ≥ m`) is `O(n + m)` in 1D and `O(n (log n log log n)^{d - 1})` in `d`
dimensions.

## Main definitions

- `Papers.«arxiv-1706.10195».LeafTree.map`
- `Papers.«arxiv-1706.10195».AreLinked1D`, `numLinks1D`, `AreLinked1DClosed`, `numLinks1DClosed`
- `Papers.«arxiv-1706.10195».splitCoord`, `nodeInterval`, `isChargedTo`,
  `maxHeightR`, `maxHeightB`, `chargedLinks`, `nodesAssocAtHeightR`
- `Papers.«arxiv-1706.10195».RangeTree`, `RangeTree.IsValid`, `numLinksD`
- `Papers.«arxiv-1706.10195».logBound`, `logLogBound`

## Main results

- `observation_once_per_level` (`obs:once_per_level`, `main.tex:947-951`)
- `lemma_num_spanning_intervals_node` (`lem:num_spanning_intervals_node`, `main.tex:968-971`)
- `lemma_nodes_at_height` (`lem:nodes-at-height`, `main.tex:1022-1024`)
- `theorem_link_count_1d` (`thm:link-count-1d`, `main.tex:1038-1041`)
- `theorem_link_count_nd` (`thm:link-count-nd`, `main.tex:1047-1053`)
-/

public section

namespace Papers.arxiv_1706_10195

open LeafTree

/-! ### Mapping Leaves of a `LeafTree` and Elementary Sums -/

/-- Apply a coordinate projection `f` to every leaf of a `LeafTree`. -/
def LeafTree.map {α β : Type*} (f : α → β) : LeafTree α → LeafTree β
  | .leaf a => .leaf (f a)
  | .node l r => .node (l.map f) (r.map f)

@[simp]
theorem LeafTree.map_leaf {α β : Type*} (f : α → β) (a : α) :
    (leaf a).map f = leaf (f a) := by rfl

@[simp]
theorem LeafTree.map_node {α β : Type*} (f : α → β) (l r : LeafTree α) :
    (node l r).map f = node (l.map f) (r.map f) := by rfl

@[simp]
theorem LeafTree.toList_map {α β : Type*} (f : α → β) (t : LeafTree α) :
    (t.map f).toList = t.toList.map f := by
  induction t with
  | leaf a => simp [LeafTree.map]
  | node l r ihl ihr => simp [LeafTree.map, ihl, ihr]

@[simp]
theorem LeafTree.leafCount_map {α β : Type*} (f : α → β) (t : LeafTree α) :
    (t.map f).leafCount = t.leafCount := by
  induction t with
  | leaf a => simp [LeafTree.map]
  | node l r ihl ihr => simp [LeafTree.map, ihl, ihr]

@[simp]
theorem LeafTree.height_map {α β : Type*} (f : α → β) (t : LeafTree α) :
    (t.map f).height = t.height := by
  induction t with
  | leaf a => simp [LeafTree.map]
  | node l r ihl ihr => simp [LeafTree.map, ihl, ihr]

@[simp]
theorem LeafTree.minLeaf_map {α β : Type*} (f : α → β) (t : LeafTree α) :
    (t.map f).minLeaf = f t.minLeaf := by
  induction t with
  | leaf a => simp [LeafTree.map]
  | node l r ihl _ => simp [LeafTree.map, ihl]

@[simp]
theorem LeafTree.maxLeaf_map {α β : Type*} (f : α → β) (t : LeafTree α) :
    (t.map f).maxLeaf = f t.maxLeaf := by
  induction t with
  | leaf a => simp [LeafTree.map]
  | node l r _ ihr => simp [LeafTree.map, ihr]

theorem LeafTree.subtreeAt_map {α β : Type*} (f : α → β) (t : LeafTree α) (u : NodePath) :
    (t.map f).subtreeAt u = (t.subtreeAt u).map (LeafTree.map f) := by
  induction t generalizing u with
  | leaf a =>
    cases u with
    | nil => simp [LeafTree.map]
    | cons _ _ => simp [LeafTree.map]
  | node l r ihl ihr =>
    cases u with
    | nil => simp [LeafTree.map]
    | cons d rest =>
      cases d
      · simp [LeafTree.map, ihl rest]
      · simp [LeafTree.map, ihr rest]

@[simp]
theorem LeafTree.paths_map {α β : Type*} (f : α → β) (t : LeafTree α) :
    (t.map f).paths = t.paths := by
  induction t with
  | leaf a => simp [LeafTree.map]
  | node l r ihl ihr => simp [LeafTree.map, ihl, ihr]

theorem LeafTree.isBBAlpha_map {α β : Type*} {α_bal : ℝ} (f : α → β) {t : LeafTree α}
    (hb : t.IsBBAlpha α_bal) : (t.map f).IsBBAlpha α_bal := by
  induction t with
  | leaf a => exact isBBAlpha_leaf α_bal (f a)
  | node l r ihl ihr =>
    rw [isBBAlpha_node_iff] at hb
    rw [LeafTree.map, isBBAlpha_node_iff]
    exact ⟨ihl hb.1, ihr hb.2.1, by simpa using hb.2.2.1, by simpa using hb.2.2.2⟩

/-- Positive logarithmic factor `L(n) = ⌊log₂ n⌋ + 2` (always `≥ 2`). -/
@[expose] def logBound (n : ℕ) : ℕ :=
  Nat.log 2 n + 2

/-- Positive iterated logarithmic factor `LL(n) = ⌊log₂ (⌊log₂ n⌋ + 2)⌋ + 2` (always `≥ 2`). -/
@[expose] def logLogBound (n : ℕ) : ℕ :=
  Nat.log 2 (logBound n) + 2

theorem logBound_eq (n : ℕ) : logBound n = Nat.log 2 n + 2 := by rfl

theorem logLogBound_eq (n : ℕ) : logLogBound n = Nat.log 2 (logBound n) + 2 := by rfl

theorem two_le_logBound (n : ℕ) : 2 ≤ logBound n := by
  simp only [logBound]; omega

theorem two_le_logLogBound (n : ℕ) : 2 ≤ logLogBound n := by
  simp only [logLogBound]; omega

theorem logBound_mono : Monotone logBound :=
  fun _ _ h ↦ Nat.add_le_add_right (Nat.log_mono_right h) 2

theorem logLogBound_mono : Monotone logLogBound :=
  fun _ _ h ↦ Nat.add_le_add_right (Nat.log_mono_right (logBound_mono h)) 2

theorem exists_pow_ge_real {c : ℝ} (hc : 1 < c) (M : ℝ) : ∃ K : ℕ, M ≤ c ^ K := by
  have hδ : 0 < c - 1 := by linarith
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (c - 1) ≤ c ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hc1 : 1 ≤ c := le_of_lt hc
      have hnn : 0 ≤ (n : ℝ) * (c - 1) := by positivity
      nlinarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((M - 1) / (c - 1))
  refine ⟨K, ?_⟩
  have h1 : M - 1 < (K : ℝ) * (c - 1) := (div_lt_iff₀ hδ).mp hK
  linarith [hbern K]

theorem bbAlpha_height_le_const_mul_logBound {α : Type*} {α_bal : ℝ}
    (hα0 : 0 < α_bal) (hα1 : α_bal < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ (t : LeafTree α), t.IsBBAlpha α_bal →
      t.height ≤ C * logBound t.leafCount := by
  set c : ℝ := 1 / (1 - α_bal)
  have h1m : 0 < 1 - α_bal := by linarith
  have hc1 : 1 < c := by rw [one_lt_div h1m]; linarith
  obtain ⟨K, hK⟩ := exists_pow_ge_real hc1 2
  refine ⟨K + 1, by omega, fun t hb ↦ ?_⟩
  have h1 : c ^ (t.height - 1) ≤ (t.leafCount : ℝ) := pow_height_le_leafCount hα1 hb
  have h2 : (t.leafCount : ℝ) < (2 : ℝ) ^ (Nat.log 2 t.leafCount + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) t.leafCount
  have h3 : (2 : ℝ) ^ (Nat.log 2 t.leafCount + 1) ≤ c ^ (K * (Nat.log 2 t.leafCount + 1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hK _
  have hpow : c ^ (t.height - 1) ≤ c ^ (K * (Nat.log 2 t.leafCount + 1)) :=
    le_trans h1 (le_trans (le_of_lt h2) h3)
  have hle : t.height - 1 ≤ K * (Nat.log 2 t.leafCount + 1) :=
    (pow_le_pow_iff_right₀ hc1).mp hpow
  have hpos := t.one_le_height
  have hle' : t.height ≤ K * (Nat.log 2 t.leafCount + 1) + 1 := by omega
  simp only [logBound]
  nlinarith

theorem sum_leafCount_paths_le {α : Type*} (t : LeafTree α) :
    (∑ u ∈ t.paths.toFinset,
      match t.subtreeAt u with | some sub => sub.leafCount | none => 0) ≤
      t.height * t.leafCount := by
  induction t with
  | leaf a => simp
  | node l r ihl ihr =>
    have hdisj : Disjoint (l.paths.map (false :: ·)).toFinset
        (r.paths.map (true :: ·)).toFinset := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      rcases List.mem_map.mp (List.mem_toFinset.mp h1) with ⟨_, _, rfl⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp h2) with ⟨_, _, h⟩
      exact Bool.noConfusion (List.cons.inj h).1
    have hnil_not : ([] : NodePath) ∉
        (l.paths.map (false :: ·)).toFinset ∪ (r.paths.map (true :: ·)).toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, not_or]
      exact ⟨fun ⟨_, _, h⟩ ↦ (by cases h), fun ⟨_, _, h⟩ ↦ (by cases h)⟩
    have hset : (node l r).paths.toFinset =
        insert [] ((l.paths.map (false :: ·)).toFinset ∪ (r.paths.map (true :: ·)).toFinset) := by
      ext u; simp
    have hLmap : (l.paths.map (false :: ·)).toFinset = l.paths.toFinset.image (false :: ·) := by
      ext u; simp
    have hRmap : (r.paths.map (true :: ·)).toFinset = r.paths.toFinset.image (true :: ·) := by
      ext u; simp
    have hsumL : (∑ u ∈ (l.paths.map (false :: ·)).toFinset,
          match (node l r).subtreeAt u with | some sub => sub.leafCount | none => 0) =
        ∑ u ∈ l.paths.toFinset,
          match l.subtreeAt u with | some sub => sub.leafCount | none => 0 := by
      rw [hLmap, Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
      refine Finset.sum_congr rfl (fun x _ ↦ by simp)
    have hsumR : (∑ u ∈ (r.paths.map (true :: ·)).toFinset,
          match (node l r).subtreeAt u with | some sub => sub.leafCount | none => 0) =
        ∑ u ∈ r.paths.toFinset,
          match r.subtreeAt u with | some sub => sub.leafCount | none => 0 := by
      rw [hRmap, Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
      refine Finset.sum_congr rfl (fun x _ ↦ by simp)
    rw [hset, Finset.sum_insert hnil_not, Finset.sum_union hdisj, hsumL, hsumR]
    simp only [subtreeAt_nil, leafCount_node, height_node]
    have h1 : l.height * l.leafCount ≤ max l.height r.height * l.leafCount :=
      Nat.mul_le_mul_right _ (le_max_left _ _)
    have h2 : r.height * r.leafCount ≤ max l.height r.height * r.leafCount :=
      Nat.mul_le_mul_right _ (le_max_right _ _)
    nlinarith

private theorem card_paths_at_depth_le {α : Type*} (t : LeafTree α) :
    ∀ d, (t.paths.toFinset.filter (fun u ↦ u.length = d)).card ≤ 2 ^ d := by
  induction t with
  | leaf a =>
    intro d
    cases d with
    | zero => exact le_trans (Finset.card_filter_le _ _) (by simp)
    | succ d' =>
      have hemp : ((leaf a).paths.toFinset.filter (fun u ↦ u.length = d' + 1)) = ∅ := by
        ext u
        simp only [paths_leaf, List.toFinset_cons, List.toFinset_nil, Finset.mem_filter,
          Finset.mem_insert, Finset.notMem_empty, or_false, iff_false, not_and]
        rintro rfl; simp
      rw [hemp]; simp
  | node l r ihl ihr =>
    intro d
    cases d with
    | zero =>
      have hsub : ((node l r).paths.toFinset.filter (fun u ↦ u.length = 0)) ⊆ {[]} := by
        intro u hu
        have hlen := (Finset.mem_filter.mp hu).2
        exact Finset.mem_singleton.mpr (List.eq_nil_of_length_eq_zero hlen)
      exact le_trans (Finset.card_le_card hsub) (by simp)
    | succ d' =>
      have hsub : ((node l r).paths.toFinset.filter (fun u ↦ u.length = d' + 1)) ⊆
          (l.paths.toFinset.filter (fun u ↦ u.length = d')).image (false :: ·) ∪
          (r.paths.toFinset.filter (fun u ↦ u.length = d')).image (true :: ·) := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hmem, hlen⟩
        rw [List.mem_toFinset, paths_node] at hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · simp at hlen
        · rw [Finset.mem_union]
          rcases List.mem_append.mp hmem' with hL | hR
          · left
            rcases List.mem_map.mp hL with ⟨v, hv, rfl⟩
            exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr hv, by simpa using hlen⟩, rfl⟩
          · right
            rcases List.mem_map.mp hR with ⟨v, hv, rfl⟩
            exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr hv, by simpa using hlen⟩, rfl⟩
      calc
        ((node l r).paths.toFinset.filter (fun u ↦ u.length = d' + 1)).card
            ≤ ((l.paths.toFinset.filter (fun u ↦ u.length = d')).image (false :: ·) ∪
               (r.paths.toFinset.filter (fun u ↦ u.length = d')).image (true :: ·)).card :=
              Finset.card_le_card hsub
        _ ≤ ((l.paths.toFinset.filter (fun u ↦ u.length = d')).image (false :: ·)).card +
            ((r.paths.toFinset.filter (fun u ↦ u.length = d')).image (true :: ·)).card :=
              Finset.card_union_le _ _
        _ ≤ (l.paths.toFinset.filter (fun u ↦ u.length = d')).card +
            (r.paths.toFinset.filter (fun u ↦ u.length = d')).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 2 ^ d' + 2 ^ d' := Nat.add_le_add (ihl d') (ihr d')
        _ = 2 ^ (d' + 1) := by rw [Nat.pow_succ]; omega

private theorem card_paths_depth_le {α : Type*} (t : LeafTree α) (d : ℕ) :
    (t.paths.toFinset.filter (fun u ↦ u.length ≤ d)).card ≤ 2 * 2 ^ d := by
  have hsub : t.paths.toFinset.filter (fun u ↦ u.length ≤ d) ⊆
      (Finset.range (d + 1)).biUnion (fun k ↦ t.paths.toFinset.filter (fun u ↦ u.length = k)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hmem, hlen⟩
    exact Finset.mem_biUnion.mpr ⟨u.length, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
  have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), 2 ^ k) + 1 = 2 * 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ]
      omega
  calc
    (t.paths.toFinset.filter (fun u ↦ u.length ≤ d)).card
        ≤ ((Finset.range (d + 1)).biUnion
            (fun k ↦ t.paths.toFinset.filter (fun u ↦ u.length = k))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (d + 1), (t.paths.toFinset.filter (fun u ↦ u.length = k)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (d + 1), 2 ^ k :=
          Finset.sum_le_sum (fun k _ ↦ card_paths_at_depth_le t k)
    _ ≤ 2 * 2 ^ d := by have := hgeom d; omega

theorem sum_geom_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hmul : (1 - r) * (∑ k ∈ Finset.range N, r ^ k) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  rw [le_div_iff₀ h1r]
  nlinarith

private theorem sum_cube_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ 3) * r ^ k ≤ 24 / (1 - r) ^ 4 := by
  have h1r : 0 < 1 - r := by linarith
  have hparts : ∀ (f : ℕ → ℝ), (∀ k, 0 ≤ f k) →
      (1 - r) * (∑ k ∈ Finset.range N, f k * r ^ k) ≤
        f 0 + ∑ k ∈ Finset.range N, (f (k + 1) - f k) * r ^ (k + 1) := by
    intro f hf
    have htel : ∀ m, (1 - r) * (∑ k ∈ Finset.range m, f k * r ^ k) =
        f 0 * (1 - if m = 0 then 1 else 0) +
        (∑ k ∈ Finset.range m, (f (k + 1) - f k) * r ^ (k + 1)) -
        (if m = 0 then 0 else f m * r ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ihm]
        cases m with
        | zero => simp [pow_succ]; ring
        | succ m' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ]
          ring
    cases N with
    | zero => simp [hf 0]
    | succ M =>
      have hM := htel (M + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, mul_one] at hM
      have hnn : 0 ≤ f (M + 1) * r ^ (M + 1) := mul_nonneg (hf _) (pow_nonneg hr0 _)
      linarith
  have hS0 : ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := sum_geom_pow_le hr0 hr1 N
  have hS1 : ∑ k ∈ Finset.range N, (k + 1 : ℝ) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
    have h1 := hparts (fun k ↦ (k + 1 : ℝ)) (fun k ↦ by positivity)
    have hdiff : ∑ k ∈ Finset.range N, (((k + 1 : ℕ) + 1 : ℝ) - (k + 1 : ℝ)) * r ^ (k + 1) =
        r * ∑ k ∈ Finset.range N, r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      push_cast; rw [pow_succ]; ring
    rw [hdiff] at h1
    have h1' : (1 - r) * (∑ k ∈ Finset.range N, (k + 1 : ℝ) * r ^ k) ≤ 1 / (1 - r) := by
      have hmul : r * (∑ k ∈ Finset.range N, r ^ k) ≤ r * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hS0 hr0
      have hcomb : 1 + r * (1 / (1 - r)) = 1 / (1 - r) := by field_simp; ring
      simp only [Nat.cast_zero, zero_add] at h1
      linarith
    rw [le_div_iff₀ (pow_pos h1r 2)]
    have h2 : (1 - r) * ((1 - r) * ∑ k ∈ Finset.range N, (k + 1 : ℝ) * r ^ k) ≤
        (1 - r) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left h1' (le_of_lt h1r)
    rw [mul_one_div_cancel (ne_of_gt h1r)] at h2
    nlinarith
  have hS2 : ∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ 2) * r ^ k ≤ 3 / (1 - r) ^ 3 := by
    have h1 := hparts (fun k ↦ (k + 1 : ℝ) ^ 2) (fun k ↦ by positivity)
    have hdiff : ∑ k ∈ Finset.range N,
        ((((k + 1 : ℕ) + 1 : ℝ) ^ 2) - (k + 1 : ℝ) ^ 2) * r ^ (k + 1) =
        2 * r * (∑ k ∈ Finset.range N, (k + 1 : ℝ) * r ^ k) +
        r * (∑ k ∈ Finset.range N, r ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      push_cast; rw [pow_succ]; ring
    rw [hdiff] at h1
    simp only [Nat.cast_zero, zero_add, one_pow] at h1
    have h1r_le : 1 - r ≤ 1 := by linarith
    have hbound : 1 + 2 * r * (1 / (1 - r) ^ 2) + r * (1 / (1 - r)) ≤ 3 / (1 - r) ^ 2 := by
      rw [le_div_iff₀ (pow_pos h1r 2)]
      have hc1 : r * (1 / (1 - r) ^ 2) * (1 - r) ^ 2 = r := by field_simp
      have hc2 : r * (1 / (1 - r)) * (1 - r) ^ 2 = r * (1 - r) := by field_simp
      nlinarith
    have h1' : (1 - r) * (∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ 2) * r ^ k) ≤ 3 / (1 - r) ^ 2 := by
      have ha : 2 * r * (∑ k ∈ Finset.range N, (k + 1 : ℝ) * r ^ k) ≤
          2 * r * (1 / (1 - r) ^ 2) := mul_le_mul_of_nonneg_left hS1 (by positivity)
      have hb : r * (∑ k ∈ Finset.range N, r ^ k) ≤ r * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hS0 hr0
      linarith
    rw [le_div_iff₀ (pow_pos h1r 3)]
    have hmul := mul_le_mul_of_nonneg_left h1' (le_of_lt (pow_pos h1r 2))
    have hc : (1 - r) ^ 2 * (3 / (1 - r) ^ 2) = 3 := by field_simp
    rw [hc] at hmul
    nlinarith
  have h1 := hparts (fun k ↦ (k + 1 : ℝ) ^ 3) (fun k ↦ by positivity)
  have hdiff : ∑ k ∈ Finset.range N,
      ((((k + 1 : ℕ) + 1 : ℝ) ^ 3) - (k + 1 : ℝ) ^ 3) * r ^ (k + 1) ≤
      7 * ∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ 2) * r ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ ↦ ?_)
    have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hrle : r ≤ 1 := le_of_lt hr1
    have hpoly : (((k + 1 : ℕ) + 1 : ℝ) ^ 3 - (k + 1 : ℝ) ^ 3) ≤ 7 * (k + 1 : ℝ) ^ 2 := by
      push_cast; nlinarith
    have hrstep : r ^ (k + 1) ≤ r ^ k := by rw [pow_succ]; nlinarith
    have hmul := mul_le_mul hpoly hrstep (pow_nonneg hr0 (k + 1)) (by positivity)
    linarith
  simp only [Nat.cast_zero, zero_add, one_pow] at h1
  have h1_le : (1 : ℝ) ≤ 1 / (1 - r) ^ 3 := by
    rw [one_le_div (pow_pos h1r 3)]
    have h1r_le : 1 - r ≤ 1 := by linarith
    have h1r_sq : (1 - r) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h7S2 : 7 * ∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ 2) * r ^ k ≤ 21 / (1 - r) ^ 3 := by
    calc
      7 * ∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ 2) * r ^ k ≤ 7 * (3 / (1 - r) ^ 3) :=
        mul_le_mul_of_nonneg_left hS2 (by norm_num)
      _ = 21 / (1 - r) ^ 3 := by ring
  have h1' : (1 - r) * (∑ k ∈ Finset.range N, ((k + 1 : ℝ) ^ 3) * r ^ k) ≤ 24 / (1 - r) ^ 3 := by
    have h22 : 1 / (1 - r) ^ 3 + 21 / (1 - r) ^ 3 ≤ 24 / (1 - r) ^ 3 := by
      have heq : 24 / (1 - r) ^ 3 - (1 / (1 - r) ^ 3 + 21 / (1 - r) ^ 3) =
          2 / (1 - r) ^ 3 := by ring
      have hpos : (0 : ℝ) < 2 / (1 - r) ^ 3 := by positivity
      linarith
    linarith
  rw [le_div_iff₀ (pow_pos h1r 4)]
  have hmul := mul_le_mul_of_nonneg_left h1' (le_of_lt (pow_pos h1r 3))
  have hc : (1 - r) ^ 3 * (24 / (1 - r) ^ 3) = 24 := by field_simp
  rw [hc] at hmul
  nlinarith

/-! ### 1D Links, Analysis Tree `T`, Observation 13, and Lemma 14 -/

/-- Two 1D tree nodes `r ∈ T^R` and `b ∈ T^B` are strictly linked (`main.tex:907, 973`) when
`b ∈ C(T^B, (max P_r, ∞))` and `r ∈ C(T^R, (-∞, min P_b))`. -/
@[expose] def AreLinked1D (tR tB : LeafTree ℝ) (r b : NodePath) : Prop :=
  ∃ subR subB, tR.subtreeAt r = some subR ∧ tB.subtreeAt b = some subB ∧
    InCanonicalCover tB (Set.Ioi subR.maxLeaf) b ∧
    InCanonicalCover tR (Set.Iio subB.minLeaf) r

/-- Finite set of all strictly linked pairs `(r, b)` between `tR` and `tB`. -/
noncomputable def links1D (tR tB : LeafTree ℝ) : Finset (NodePath × NodePath) := by
  classical
  exact (tR.paths.toFinset ×ˢ tB.paths.toFinset).filter (fun p ↦ AreLinked1D tR tB p.1 p.2)

/-- Number of strict 1D links `numLinks(T^R, T^B)`. -/
noncomputable def numLinks1D (tR tB : LeafTree ℝ) : ℕ :=
  (links1D tR tB).card

@[simp]
theorem numLinks1D_eq (tR tB : LeafTree ℝ) : numLinks1D tR tB = (links1D tR tB).card := by rfl

theorem mem_links1D_iff (tR tB : LeafTree ℝ) (r b : NodePath) :
    (r, b) ∈ links1D tR tB ↔ AreLinked1D tR tB r b := by
  classical
  simp only [links1D, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, mem_paths_iff,
    and_iff_right_iff_imp]
  rintro ⟨subR, subB, hr, hb, _, _⟩
  exact ⟨by simp [hr], by simp [hb]⟩

/-- Midpoint splitting coordinate of an internal node of the analysis tree `T`
(`main.tex:937-940`). -/
noncomputable def splitCoord : LeafTree ℝ → ℝ
  | .leaf a => a
  | .node l r => (l.maxLeaf + r.minLeaf) / 2

/-- Top-down open associated interval `I_u` of node `u` in analysis tree `T` (`main.tex:927-940`),
strictly separating left and right subtrees at every internal node's midpoint splitting
coordinate. -/
noncomputable def nodeBoundsAux (lo : WithBot ℝ) (hi : WithTop ℝ) :
    LeafTree ℝ → NodePath → Set ℝ
  | _, [] => {x | lo < (x : WithBot ℝ) ∧ (x : WithTop ℝ) < hi}
  | .leaf _, _ :: _ => ∅
  | .node l r, false :: rest =>
      nodeBoundsAux lo (min hi ((splitCoord (.node l r) : ℝ) : WithTop ℝ)) l rest
  | .node l r, true :: rest =>
      nodeBoundsAux (max lo ((splitCoord (.node l r) : ℝ) : WithBot ℝ)) hi r rest

/-- Open associated interval `I_u` of node `u` in analysis tree `T`. -/
noncomputable def nodeInterval (T : LeafTree ℝ) (u : NodePath) : Set ℝ :=
  nodeBoundsAux ⊥ ⊤ T u

private theorem nodeBoundsAux_subset (lo : WithBot ℝ) (hi : WithTop ℝ)
    (T : LeafTree ℝ) (u : NodePath) :
    nodeBoundsAux lo hi T u ⊆ {x | lo < (x : WithBot ℝ) ∧ (x : WithTop ℝ) < hi} := by
  induction T generalizing lo hi u with
  | leaf a =>
    cases u with
    | nil => exact Set.Subset.rfl
    | cons _ _ => exact Set.empty_subset _
  | node l r ihl ihr =>
    cases u with
    | nil => exact Set.Subset.rfl
    | cons d rest =>
      cases d
      · intro x hx
        have h1 := ihl lo _ rest hx
        exact ⟨h1.1, lt_of_lt_of_le h1.2 (min_le_left _ _)⟩
      · intro x hx
        have h1 := ihr _ hi rest hx
        exact ⟨lt_of_le_of_lt (le_max_left _ _) h1.1, h1.2⟩

private theorem nodeBoundsAux_disjoint_same_depth (lo : WithBot ℝ) (hi : WithTop ℝ)
    (T : LeafTree ℝ) :
    ∀ {u₁ u₂ : NodePath}, u₁.length = u₂.length → u₁ ≠ u₂ →
      Disjoint (nodeBoundsAux lo hi T u₁) (nodeBoundsAux lo hi T u₂) := by
  induction T generalizing lo hi with
  | leaf a =>
    intro u₁ u₂ hlen hne
    cases u₁ with
    | nil =>
      cases u₂ with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
    | cons _ _ =>
      rw [Set.disjoint_left]; intro _ hx; cases hx
  | node l r ihl ihr =>
    intro u₁ u₂ hlen hne
    cases u₁ with
    | nil =>
      cases u₂ with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
    | cons d₁ r₁ =>
      cases u₂ with
      | nil => simp at hlen
      | cons d₂ r₂ =>
        cases d₁ <;> cases d₂
        · exact ihl _ _ (by simpa using hlen) (fun h ↦ hne (congrArg (false :: ·) h))
        · rw [Set.disjoint_left]
          intro x hx₁ hx₂
          have h1 := nodeBoundsAux_subset lo _ l r₁ hx₁
          have h2 := nodeBoundsAux_subset _ hi r r₂ hx₂
          have hlt1 : (x : WithTop ℝ) < ((splitCoord (node l r) : ℝ) : WithTop ℝ) :=
            lt_of_lt_of_le h1.2 (min_le_right _ _)
          have hlt2 : ((splitCoord (node l r) : ℝ) : WithBot ℝ) < (x : WithBot ℝ) :=
            lt_of_le_of_lt (le_max_right _ _) h2.1
          exact not_lt_of_gt (WithBot.coe_lt_coe.mp hlt2) (WithTop.coe_lt_coe.mp hlt1)
        · rw [Set.disjoint_left]
          intro x hx₁ hx₂
          have h1 := nodeBoundsAux_subset _ hi r r₁ hx₁
          have h2 := nodeBoundsAux_subset lo _ l r₂ hx₂
          have hlt1 : ((splitCoord (node l r) : ℝ) : WithBot ℝ) < (x : WithBot ℝ) :=
            lt_of_le_of_lt (le_max_right _ _) h1.1
          have hlt2 : (x : WithTop ℝ) < ((splitCoord (node l r) : ℝ) : WithTop ℝ) :=
            lt_of_lt_of_le h2.2 (min_le_right _ _)
          exact not_lt_of_gt (WithBot.coe_lt_coe.mp hlt1) (WithTop.coe_lt_coe.mp hlt2)
        · exact ihr _ _ (by simpa using hlen) (fun h ↦ hne (congrArg (true :: ·) h))

/-- **Observation 13 (`obs:once_per_level`, `main.tex:947-951`)**:
Every node of `T^R` or `T^B` (represented by its endpoint `x : ℝ`) is associated with at most one
node per level (depth `d`) of the analysis tree `T`. -/
theorem observation_once_per_level (T : LeafTree ℝ) (x : ℝ) (d : ℕ)
    {w₁ w₂ : NodePath} (h₁ : w₁.length = d) (h₂ : w₂.length = d)
    (hx₁ : x ∈ nodeInterval T w₁) (hx₂ : x ∈ nodeInterval T w₂) :
    w₁ = w₂ := by
  by_contra hne
  exact Set.disjoint_left.mp
    (nodeBoundsAux_disjoint_same_depth ⊥ ⊤ T (h₁.trans h₂.symm) hne) hx₁ hx₂

/-- Spanning interval `[a, b]` is charged to internal node `w` of analysis tree `T`
(`main.tex:960-962`): `[a, b] ⊆ I_w` and the splitting coordinate of `w` strictly separates
`a` and `b`. -/
@[expose] def isChargedTo (T : LeafTree ℝ) (w : NodePath) (a b : ℝ) : Prop :=
  ∃ l r, T.subtreeAt w = some (.node l r) ∧
    a ∈ nodeInterval T w ∧ b ∈ nodeInterval T w ∧
    a < splitCoord (.node l r) ∧ splitCoord (.node l r) < b

private theorem existsUnique_isChargedTo_aux (lo : WithBot ℝ) (hi : WithTop ℝ)
    {T : LeafTree ℝ} (hT : T.IsBST)
    (hbd : ∀ y ∈ T.toList, lo < (y : WithBot ℝ) ∧ (y : WithTop ℝ) < hi)
    {a b : ℝ} (ha : a ∈ T.toList) (hb : b ∈ T.toList) (hab : a < b) :
    ∃! w : NodePath, ∃ l r, T.subtreeAt w = some (.node l r) ∧
      a ∈ nodeBoundsAux lo hi T w ∧ b ∈ nodeBoundsAux lo hi T w ∧
      a < splitCoord (.node l r) ∧ splitCoord (.node l r) < b := by
  induction T generalizing lo hi with
  | leaf x =>
    simp only [toList_leaf, List.mem_singleton] at ha hb
    linarith
  | node l r ihl ihr =>
    rw [isBST_node_iff] at hT
    have hsL : l.maxLeaf < splitCoord (node l r) := by simp only [splitCoord]; linarith [hT.2.2]
    have hsR : splitCoord (node l r) < r.minLeaf := by simp only [splitCoord]; linarith [hT.2.2]
    have hbdL : ∀ y ∈ l.toList, lo < (y : WithBot ℝ) ∧
        (y : WithTop ℝ) < min hi ((splitCoord (node l r) : ℝ) : WithTop ℝ) := by
      intro y hy
      have h1 := hbd y (by rw [toList_node]; exact List.mem_append_left _ hy)
      exact ⟨h1.1, lt_min h1.2 (WithTop.coe_lt_coe.mpr
        (lt_of_le_of_lt (isBST_le_maxLeaf hT.1 hy) hsL))⟩
    have hbdR : ∀ y ∈ r.toList,
        max lo ((splitCoord (node l r) : ℝ) : WithBot ℝ) < (y : WithBot ℝ) ∧
        (y : WithTop ℝ) < hi := by
      intro y hy
      have h1 := hbd y (by rw [toList_node]; exact List.mem_append_right _ hy)
      exact ⟨max_lt h1.1 (WithBot.coe_lt_coe.mpr
        (lt_of_lt_of_le hsR (isBST_minLeaf_le hT.2.1 hy))), h1.2⟩
    rw [toList_node] at ha hb
    rcases List.mem_append.mp ha with haL | haR <;>
    rcases List.mem_append.mp hb with hbL | hbR
    · -- Both in left subtree
      obtain ⟨w, hw, hw_uniq⟩ := ihl lo _ hT.1 hbdL haL hbL
      refine ⟨false :: w, by simpa only [subtreeAt_node_false, nodeBoundsAux] using hw, ?_⟩
      intro w' hw'
      cases w' with
      | nil =>
        obtain ⟨l', r', hsub, _, _, _, hsb⟩ := hw'
        simp only [subtreeAt_nil, Option.some.injEq] at hsub
        cases hsub
        exact absurd (lt_of_le_of_lt (isBST_le_maxLeaf hT.1 hbL) hsL) (not_lt_of_gt hsb)
      | cons d rest =>
        cases d
        · exact congrArg (false :: ·) (hw_uniq rest
            (by simpa only [subtreeAt_node_false, nodeBoundsAux] using hw'))
        · obtain ⟨_, _, _, ha', _, _, _⟩ := hw'
          have h1 := nodeBoundsAux_subset _ hi r rest ha'
          have hlt := WithBot.coe_lt_coe.mp (lt_of_le_of_lt (le_max_right _ _) h1.1)
          exact absurd (lt_of_le_of_lt (isBST_le_maxLeaf hT.1 haL) hsL) (not_lt_of_gt hlt)
    · -- `a` in left subtree, `b` in right subtree → charged uniquely to root `[]`!
      have ha_lt : a < splitCoord (node l r) := lt_of_le_of_lt (isBST_le_maxLeaf hT.1 haL) hsL
      have hb_gt : splitCoord (node l r) < b := lt_of_lt_of_le hsR (isBST_minLeaf_le hT.2.1 hbR)
      refine ⟨[], ⟨l, r, subtreeAt_nil (node l r),
        hbd a (by rw [toList_node]; exact List.mem_append_left _ haL),
        hbd b (by rw [toList_node]; exact List.mem_append_right _ hbR), ha_lt, hb_gt⟩, ?_⟩
      intro w' hw'
      cases w' with
      | nil => rfl
      | cons d rest =>
        cases d
        · obtain ⟨_, _, _, _, hb', _, _⟩ := hw'
          have h1 := nodeBoundsAux_subset lo _ l rest hb'
          have hlt := WithTop.coe_lt_coe.mp (lt_of_lt_of_le h1.2 (min_le_right _ _))
          exact absurd hb_gt (not_lt_of_gt hlt)
        · obtain ⟨_, _, _, ha', _, _, _⟩ := hw'
          have h1 := nodeBoundsAux_subset _ hi r rest ha'
          have hlt := WithBot.coe_lt_coe.mp (lt_of_le_of_lt (le_max_right _ _) h1.1)
          exact absurd ha_lt (not_lt_of_gt hlt)
    · -- `a` in right, `b` in left: impossible since `b < a`
      have h1 := isBST_le_maxLeaf hT.1 hbL
      have h2 := isBST_minLeaf_le hT.2.1 haR
      linarith [hT.2.2]
    · -- Both in right subtree
      obtain ⟨w, hw, hw_uniq⟩ := ihr _ hi hT.2.1 hbdR haR hbR
      refine ⟨true :: w, by simpa only [subtreeAt_node_true, nodeBoundsAux] using hw, ?_⟩
      intro w' hw'
      cases w' with
      | nil =>
        obtain ⟨l', r', hsub, _, _, hsa, _⟩ := hw'
        simp only [subtreeAt_nil, Option.some.injEq] at hsub
        cases hsub
        exact absurd (lt_of_lt_of_le hsR (isBST_minLeaf_le hT.2.1 haR)) (not_lt_of_gt hsa)
      | cons d rest =>
        cases d
        · obtain ⟨_, _, _, _, hb', _, _⟩ := hw'
          have h1 := nodeBoundsAux_subset lo _ l rest hb'
          have hlt := WithTop.coe_lt_coe.mp (lt_of_lt_of_le h1.2 (min_le_right _ _))
          exact absurd (lt_of_lt_of_le hsR (isBST_minLeaf_le hT.2.1 hbR)) (not_lt_of_gt hlt)
        · exact congrArg (true :: ·) (hw_uniq rest
            (by simpa only [subtreeAt_node_true, nodeBoundsAux] using hw'))

/-- Every spanning interval `[a, b]` with `a, b ∈ T.toList` and `a < b` is charged to a unique
node `w` of the analysis tree `T` (`main.tex:960-962`). -/
theorem existsUnique_isChargedTo {T : LeafTree ℝ} (hT : T.IsBST)
    {a b : ℝ} (ha : a ∈ T.toList) (hb : b ∈ T.toList) (hab : a < b) :
    ∃! w : NodePath, isChargedTo T w a b :=
  existsUnique_isChargedTo_aux ⊥ ⊤ hT (fun y _ ↦ ⟨WithBot.bot_lt_coe y, WithTop.coe_lt_top y⟩)
    ha hb hab

/-- Nodes of `tR` associated with node `u` of `T` (right endpoint `max P_r ∈ I_u`). -/
noncomputable def associatedNodesR (tR T : LeafTree ℝ) (u : NodePath) : Finset NodePath := by
  classical
  exact tR.paths.toFinset.filter (fun r ↦
    ∃ subR, tR.subtreeAt r = some subR ∧ subR.maxLeaf ∈ nodeInterval T u)

/-- Nodes of `tB` associated with node `u` of `T` (left endpoint `min P_b ∈ I_u`). -/
noncomputable def associatedNodesB (tB T : LeafTree ℝ) (u : NodePath) : Finset NodePath := by
  classical
  exact tB.paths.toFinset.filter (fun b ↦
    ∃ subB, tB.subtreeAt b = some subB ∧ subB.minLeaf ∈ nodeInterval T u)

/-- Maximum 1-indexed height `h_R(u)` of a node of `T^R` associated with `u ∈ T` (`0` if none). -/
noncomputable def maxHeightR (tR T : LeafTree ℝ) (u : NodePath) : ℕ :=
  (associatedNodesR tR T u).sup (fun r ↦
    match tR.subtreeAt r with | some subR => subR.height | none => 0)

/-- Maximum 1-indexed height `h_B(u)` of a node of `T^B` associated with `u ∈ T` (`0` if none). -/
noncomputable def maxHeightB (tB T : LeafTree ℝ) (u : NodePath) : ℕ :=
  (associatedNodesB tB T u).sup (fun b ↦
    match tB.subtreeAt b with | some subB => subB.height | none => 0)

/-- Strict 1D links between `tR` and `tB` charged to node `u` of `T`. -/
noncomputable def chargedLinks (tR tB T : LeafTree ℝ) (u : NodePath) :
    Finset (NodePath × NodePath) := by
  classical
  exact (links1D tR tB).filter (fun p ↦
    ∃ subR subB, tR.subtreeAt p.1 = some subR ∧ tB.subtreeAt p.2 = some subB ∧
      isChargedTo T u subR.maxLeaf subB.minLeaf)

private theorem card_cover_subset_le_const_mul_maxHeight {α_bal : ℝ}
    (hα0 : 0 < α_bal) (hα1 : α_bal < 1) :
    ∃ K : ℕ, ∀ (t : LeafTree ℝ), t.IsBST → t.IsBBAlpha α_bal →
      ∀ (I : Set ℝ), (IsUpwardClosed I ∨ IsDownwardClosed I) →
      ∀ (S : Finset NodePath) (H : ℕ),
        (∀ v ∈ S, InCanonicalCover t I v ∧
          ∃ sub, t.subtreeAt v = some sub ∧ sub.height ≤ H) →
        S.card ≤ (K + 2) * H := by
  set c : ℝ := 1 / (1 - α_bal)
  have h1m : 0 < 1 - α_bal := by linarith
  have hc1 : 1 < c := by rw [one_lt_div h1m]; linarith
  obtain ⟨K₁, hK₁⟩ := exists_pow_ge_real hc1 2
  obtain ⟨K₂, hK₂⟩ := exists_pow_ge_real hc1 ((1 - α_bal) / α_bal)
  refine ⟨max K₁ K₂, fun t ht hb I hI S H hS ↦ ?_⟩
  set K := max K₁ K₂
  have hK_two : (2 : ℝ) ≤ c ^ K :=
    le_trans hK₁ (pow_le_pow_right₀ (le_of_lt hc1) (le_max_left K₁ K₂))
  have hK_rat : (1 - α_bal) / α_bal ≤ c ^ K :=
    le_trans hK₂ (pow_le_pow_right₀ (le_of_lt hc1) (le_max_right K₁ K₂))
  by_cases hemp : S = ∅
  · subst hemp; simp
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨v₀, hv₀, hv₀_min⟩ := Finset.exists_min_image S List.length hne
    obtain ⟨hv₀_cov, sub₀, hsub₀, hH₀⟩ := hS v₀ hv₀
    have hH_pos : 1 ≤ H := le_trans sub₀.one_le_height hH₀
    by_cases hsing : S.erase v₀ = ∅
    · have hcard1 : S.card = 1 := by
        have := Finset.card_erase_of_mem hv₀
        rw [hsing, Finset.card_empty] at this
        have hpos := Finset.card_pos.mpr hne
        omega
      rw [hcard1]; nlinarith
    · have hne' : (S.erase v₀).Nonempty := Finset.nonempty_iff_ne_empty.mpr hsing
      obtain ⟨v₁, hv₁⟩ := hne'
      rcases Finset.mem_erase.mp hv₁ with ⟨hv₁_ne, hv₁_mem⟩
      obtain ⟨hv₁_cov, _, _, _⟩ := hS v₁ hv₁_mem
      have hlen_lt : v₀.length < v₁.length := lt_of_le_of_ne (hv₀_min v₁ hv₁_mem) (fun h ↦
        hv₁_ne (canonicalOneSided_distinct_depths ht hI hv₀_cov hv₁_cov h).symm)
      -- Extract parent `p` and sibling `p ++ [!d]` of `v₀` containing all of `S.erase v₀`!
      have hdesc : ∀ v ∈ S.erase v₀, ∃ p d, v₀ = p ++ [d] ∧ (p ++ [!d]) <+: v := by
        intro v hv
        rcases Finset.mem_erase.mp hv with ⟨hne_v, hv_mem⟩
        obtain ⟨hv_cov, _, _, _⟩ := hS v hv_mem
        have hlt_v : v₀.length < v.length := lt_of_le_of_ne (hv₀_min v hv_mem) (fun h ↦
          hne_v (canonicalOneSided_distinct_depths ht hI hv₀_cov hv_cov h).symm)
        rcases hI with hup | hdn
        · rcases canonicalUpward_structure ht hup hv₀_cov hv_cov (le_of_lt hlt_v) with
            rfl | ⟨p, hp1, hp2⟩
          · exact absurd rfl hne_v
          · exact ⟨p, true, hp1, hp2⟩
        · rcases canonicalDownward_structure ht hdn hv₀_cov hv_cov (le_of_lt hlt_v) with
            rfl | ⟨p, hp1, hp2⟩
          · exact absurd rfl hne_v
          · exact ⟨p, false, hp1, hp2⟩
      obtain ⟨p, d, hv₀_eq, _⟩ := hdesc v₁ hv₁
      obtain ⟨subP, hsubP, hch⟩ := subtreeAt_prefix (hv₀_eq ▸ hsub₀)
      cases subP with
      | leaf a => simp at hch
      | node l r =>
        have hbP := isBBAlpha_subtreeAt hb hsubP
        rw [isBBAlpha_node_iff] at hbP
        set sib := if d then l else r
        have hsib_at : t.subtreeAt (p ++ [!d]) = some sib := by
          rw [subtreeAt_append, hsubP]; cases d <;> simp [sib]
        have hsub₀_eq : sub₀ = if d then r else l := by
          cases d <;> (simp only [subtreeAt_node_true, subtreeAt_node_false, subtreeAt_nil,
            Option.some.injEq] at hch; exact hch.symm)
        have hsib_bb : sib.IsBBAlpha α_bal := isBBAlpha_subtreeAt hb hsib_at
        -- Every `v ∈ S.erase v₀` extends `p ++ [!d]`, so `v.length < p.length + 1 + sib.height`.
        have hinj : Set.InjOn List.length ((S.erase v₀ : Finset NodePath) : Set NodePath) := by
          intro a ha b hb_mem hlen_ab
          exact canonicalOneSided_distinct_depths ht hI
            (hS a (Finset.mem_of_mem_erase ha)).1 (hS b (Finset.mem_of_mem_erase hb_mem)).1 hlen_ab
        have himg : (S.erase v₀).image List.length ⊆
            Finset.Ico (p.length + 1) (p.length + 1 + sib.height) := by
          intro len hlen_mem
          rcases Finset.mem_image.mp hlen_mem with ⟨v, hv, rfl⟩
          obtain ⟨p', d', hv₀_eq', hpref'⟩ := hdesc v hv
          have hpd : p' = p ∧ d' = d := by
            have heq := hv₀_eq'.symm.trans hv₀_eq
            have h1 := congrArg List.dropLast heq
            simp only [List.dropLast_concat] at h1
            subst h1
            have h2 := congrArg (List.drop p'.length) heq
            simp only [List.drop_left'] at h2
            exact ⟨rfl, List.cons.inj h2 |>.1⟩
          rcases hpd with ⟨rfl, rfl⟩
          rcases hpref' with ⟨w, rfl⟩
          obtain ⟨_, subV, hsubV, _⟩ := hS _ (Finset.mem_of_mem_erase hv)
          rw [subtreeAt_append, hsib_at, Option.bind_some] at hsubV
          have hd_lt := depth_lt_height hsubV
          have hw1 := subV.one_le_height
          simp only [Finset.mem_Ico, List.length_append, List.length_singleton]
          omega
        have hcard_er : (S.erase v₀).card ≤ sib.height := by
          calc
            (S.erase v₀).card = ((S.erase v₀).image List.length).card :=
              (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Ico (p.length + 1) (p.length + 1 + sib.height)).card :=
              Finset.card_le_card himg
            _ = sib.height := by simp
        -- Bound `sib.height` using `BB[α]` balance!
        have hsib_le_sub₀ : (sib.leafCount : ℝ) ≤ ((1 - α_bal) / α_bal) * (sub₀.leafCount : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hα0]
          cases d
          · simp only [Bool.false_eq_true, ↓reduceIte, sib] at hsub₀_eq ⊢
            subst hsub₀_eq
            have h1 := hbP.2.2.1; push_cast at h1 ⊢; linarith
          · simp only [↓reduceIte, sib] at hsub₀_eq ⊢
            subst hsub₀_eq
            have h1 := hbP.2.2.2; push_cast at h1 ⊢; linarith
        have hsub₀_pow : (sub₀.leafCount : ℝ) ≤ (2 : ℝ) ^ (H - 1) := by
          have h1 : sub₀.leafCount ≤ 2 ^ (sub₀.height - 1) := leafCount_le_two_pow_height sub₀
          have h2 : 2 ^ (sub₀.height - 1) ≤ 2 ^ (H - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast le_trans h1 h2
        have hpow_sib : c ^ (sib.height - 1) ≤ c ^ (K * H) := by
          have h1 : c ^ (sib.height - 1) ≤ (sib.leafCount : ℝ) :=
            pow_height_le_leafCount hα1 hsib_bb
          have h2 : (2 : ℝ) ^ (H - 1) ≤ c ^ (K * (H - 1)) := by
            rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) hK_two _
          have h3 : ((1 - α_bal) / α_bal) * (2 : ℝ) ^ (H - 1) ≤ c ^ K * c ^ (K * (H - 1)) :=
            mul_le_mul hK_rat h2 (by positivity) (by positivity)
          have h4 : c ^ K * c ^ (K * (H - 1)) = c ^ (K * H) := by
            rw [← pow_add]
            congr 1
            have hH1 : 1 + (H - 1) = H := by omega
            calc
              K + K * (H - 1) = K * (1 + (H - 1)) := by ring
              _ = K * H := by rw [hH1]
          exact le_trans h1 (le_trans hsib_le_sub₀
            (le_trans (mul_le_mul_of_nonneg_left hsub₀_pow (by positivity)) (h4 ▸ h3)))
        have hsib_h : sib.height - 1 ≤ K * H := (pow_le_pow_iff_right₀ hc1).mp hpow_sib
        have hsib_h' : sib.height ≤ K * H + 1 := by omega
        have hcardS : S.card = (S.erase v₀).card + 1 := (Finset.card_erase_add_one hv₀).symm
        have hmul_eq : (K + 2) * H = K * H + 2 * H := by ring
        omega

/-- **Lemma 14 (`lem:num_spanning_intervals_node`, `main.tex:968-971`)**:
The number of spanning intervals (links between `T^R` and `T^B`) charged to any node `u` of the
analysis tree `T` is `O(h_R(u) · h_B(u))`. -/
theorem lemma_num_spanning_intervals_node {α_bal : ℝ} (hα0 : 0 < α_bal) (hα1 : α_bal < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ (tR tB T : LeafTree ℝ),
      tR.IsBST → tB.IsBST → tR.IsBBAlpha α_bal → tB.IsBBAlpha α_bal →
      ∀ u ∈ T.paths,
        (chargedLinks tR tB T u).card ≤ C * maxHeightR tR T u * maxHeightB tB T u := by
  obtain ⟨K, hK⟩ := card_cover_subset_le_const_mul_maxHeight hα0 hα1
  refine ⟨(K + 2) ^ 2, by positivity, fun tR tB T hR hB hbR hbB u _ ↦ ?_⟩
  classical
  cases hu : T.subtreeAt u with
  | none =>
    have hemp : chargedLinks tR tB T u = ∅ := by
      ext ⟨r, b⟩
      simp only [chargedLinks, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro _ ⟨_, _, _, _, l, r', hsub, _⟩
      rw [hu] at hsub; cases hsub
    rw [hemp]; simp
  | some subU =>
    cases subU with
    | leaf _ =>
      have hemp : chargedLinks tR tB T u = ∅ := by
        ext ⟨r, b⟩
        simp only [chargedLinks, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro _ ⟨_, _, _, _, l, r', hsub, _⟩
        rw [hu] at hsub; cases hsub
      rw [hemp]; simp
    | node lT rT =>
      set x := splitCoord (node lT rT)
      let SR : Finset NodePath := (associatedNodesR tR T u).filter (fun r ↦
        InCanonicalCover tR (Set.Iic x) r)
      let SB : Finset NodePath := (associatedNodesB tB T u).filter (fun b ↦
        InCanonicalCover tB (Set.Ici x) b)
      have hsub_prod : chargedLinks tR tB T u ⊆ SR ×ˢ SB := by
        rintro ⟨r, b⟩ hmem
        rcases Finset.mem_filter.mp hmem with
          ⟨hlnk, subR, subB, hr, hb, l', r', hsubU, haI, hbI, hax, hxb⟩
        rw [hu, Option.some.injEq] at hsubU
        cases hsubU
        obtain ⟨subR', subB', hr', hb', hcb, hcr⟩ := (mem_links1D_iff tR tB r b).mp hlnk
        rw [hr] at hr'; cases hr'
        rw [hb] at hb'; cases hb'
        rw [Finset.mem_product]
        constructor
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr ((mem_paths_iff tR r).mpr (by simp [hr])), subR, hr, haI⟩, ?_⟩
          -- Prove `InCanonicalCover tR (Set.Iic x) r` (`main.tex:973`).
          refine ⟨⟨subR, hr, fun a ha ↦
            le_of_lt (lt_of_le_of_lt (isBST_le_maxLeaf (isBST_subtreeAt hR hr) ha) hax)⟩, ?_⟩
          intro p hp hpar
          apply hcr.2 p hp
          obtain ⟨subP, hsubP, hsubPI⟩ := hpar
          exact ⟨subP, hsubP, fun a ha ↦ lt_of_le_of_lt (hsubPI a ha) hxb⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr ((mem_paths_iff tB b).mpr (by simp [hb])), subB, hb, hbI⟩, ?_⟩
          -- Prove `InCanonicalCover tB (Set.Ici x) b` (`main.tex:973`).
          refine ⟨⟨subB, hb, fun a ha ↦
            le_of_lt (lt_of_lt_of_le hxb (isBST_minLeaf_le (isBST_subtreeAt hB hb) ha))⟩, ?_⟩
          intro p hp hpar
          apply hcb.2 p hp
          obtain ⟨subP, hsubP, hsubPI⟩ := hpar
          exact ⟨subP, hsubP, fun a ha ↦ lt_of_lt_of_le hax (hsubPI a ha)⟩
      have hSR_le : SR.card ≤ (K + 2) * maxHeightR tR T u := by
        apply hK tR hR hbR (Set.Iic x) (Or.inr (isDownwardClosed_Iic x)) SR (maxHeightR tR T u)
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrA, hrC⟩
        obtain ⟨_, subR, hsubR, _⟩ := Finset.mem_filter.mp hrA
        refine ⟨hrC, subR, hsubR, ?_⟩
        have hle := Finset.le_sup (f := fun r ↦
          match tR.subtreeAt r with | some s => s.height | none => 0) hrA
        simpa [maxHeightR, hsubR] using hle
      have hSB_le : SB.card ≤ (K + 2) * maxHeightB tB T u := by
        apply hK tB hB hbB (Set.Ici x) (Or.inl (isUpwardClosed_Ici x)) SB (maxHeightB tB T u)
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbA, hbC⟩
        obtain ⟨_, subB, hsubB, _⟩ := Finset.mem_filter.mp hbA
        refine ⟨hbC, subB, hsubB, ?_⟩
        have hle := Finset.le_sup (f := fun b ↦
          match tB.subtreeAt b with | some s => s.height | none => 0) hbA
        simpa [maxHeightB, hsubB] using hle
      have hcard := Finset.card_le_card hsub_prod
      rw [Finset.card_product] at hcard
      nlinarith

/-! ### Lemma 15 (`lem:nodes-at-height`) and Theorem 16 (`thm:link-count-1d`) -/

/-- Nodes `u ∈ T` having at least one height-`h` node of `t` whose endpoint `ep` lies in `I_u`. -/
private noncomputable def nodesAssocAtHeightGeneral (t T : LeafTree ℝ)
    (ep : LeafTree ℝ → ℝ) (h : ℕ) : Finset NodePath := by
  classical
  exact T.paths.toFinset.filter (fun u ↦
    ∃ v ∈ t.nodesAtHeight h, ∃ sub, t.subtreeAt v = some sub ∧ ep sub ∈ nodeInterval T u)

/-- Nodes `u ∈ T` that have at least one height-`h` node of `tR` associated with `u`. -/
noncomputable def nodesAssocAtHeightR (tR T : LeafTree ℝ) (h : ℕ) : Finset NodePath :=
  nodesAssocAtHeightGeneral tR T LeafTree.maxLeaf h

/-- Nodes `u ∈ T` that have at least one height-`h` node of `tB` associated with `u`. -/
noncomputable def nodesAssocAtHeightB (tB T : LeafTree ℝ) (h : ℕ) : Finset NodePath :=
  nodesAssocAtHeightGeneral tB T LeafTree.minLeaf h

private theorem nodesAssocAtHeight_card_le_general {α_bal : ℝ} (hα0 : 0 < α_bal) (hα1 : α_bal < 1)
    (ep : LeafTree ℝ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t T : LeafTree ℝ), t.IsBBAlpha α_bal →
      ∀ (m : ℕ), T.height ≤ Nat.log 2 (t.leafCount + m) + 2 →
      ∀ (h : ℕ), 1 ≤ h →
        ((nodesAssocAtHeightGeneral t T ep h).card : ℝ) ≤
          C * (((t.leafCount + m : ℕ) : ℝ) * (h : ℝ) / (1 / (1 - α_bal)) ^ h) := by
  classical
  set c : ℝ := 1 / (1 - α_bal)
  have h1m : 0 < 1 - α_bal := by linarith
  have hc1 : 1 < c := by rw [one_lt_div h1m]; linarith
  have hc_pos : 0 < c := by positivity
  obtain ⟨Kc, hKc⟩ := exists_pow_ge_real (by norm_num : (1 : ℝ) < 2) c
  refine ⟨((Kc + 8 : ℕ) : ℝ) * c, by positivity, fun t T hb m hTh h hh ↦ ?_⟩
  set S := nodesAssocAtHeightGeneral t T ep h
  have hS_def : S = T.paths.toFinset.filter (fun u ↦
      ∃ v ∈ t.nodesAtHeight h, ∃ sub, t.subtreeAt v = some sub ∧ ep sub ∈ nodeInterval T u) := by
    simp only [S, nodesAssocAtHeightGeneral]
  set A := (t.nodesAtHeight h).card
  have hA_le : (A : ℝ) * c ^ (h - 1) ≤ (t.leafCount : ℝ) := nodesAtHeight_card_le hα1 hb h
  have hA_div : (A : ℝ) ≤ (t.leafCount : ℝ) / c ^ (h - 1) :=
    (le_div_iff₀ (pow_pos hc_pos _)).mpr hA_le
  by_cases hA0 : A = 0
  · have hS0 : S = ∅ := by
      rw [hS_def]; ext u
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro _ ⟨v, hv, _⟩
      exact absurd (Finset.card_pos.mpr ⟨v, hv⟩) (by omega)
    rw [hS0, Finset.card_empty, Nat.cast_zero]
    positivity
  · set B : ℕ := Nat.floor ((t.leafCount : ℝ) / c ^ (h - 1))
    have hAB : A ≤ B := Nat.le_floor hA_div
    have hB_pos : 1 ≤ B := by omega
    have hB_le : (B : ℝ) ≤ (t.leafCount : ℝ) / c ^ (h - 1) := Nat.floor_le (by positivity)
    have hdiv_lt : (t.leafCount : ℝ) / c ^ (h - 1) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    set dCut := Nat.log 2 B
    let Stop := S.filter (fun u ↦ u.length ≤ dCut)
    let Sbot := S.filter (fun u ↦ dCut < u.length)
    have hS_card : S.card = Stop.card + Sbot.card := by
      have hunion : S = Stop ∪ Sbot := by
        ext u; simp only [Stop, Sbot, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hu; rcases le_or_gt u.length dCut with hle | hgt
          · exact Or.inl ⟨hu, hle⟩
          · exact Or.inr ⟨hu, hgt⟩
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      have hdisj : Disjoint Stop Sbot := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have htop_card : Stop.card ≤ 2 * B := by
      have hsub : Stop ⊆ T.paths.toFinset.filter (fun u ↦ u.length ≤ dCut) := fun u hu ↦ by
        rcases Finset.mem_filter.mp hu with ⟨huS, hlen⟩
        rw [hS_def] at huS
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huS).1, hlen⟩
      have h1 := le_trans (Finset.card_le_card hsub) (card_paths_depth_le T dCut)
      have h2 : 2 ^ dCut ≤ B := Nat.pow_log_le_self 2 (by omega)
      omega
    -- Every bottom level `d ∈ Ioo dCut T.height` contributes at most `A` nodes by Observation 13!
    have hbot_level : ∀ d : ℕ, (Sbot.filter (fun u ↦ u.length = d)).card ≤ A := by
      intro d
      let Ld := Sbot.filter (fun u ↦ u.length = d)
      -- Map each `u ∈ Ld` to a witness `v ∈ t.nodesAtHeight h`; this map is injective by Obs 13!
      have hex : ∀ u ∈ Ld, ∃ v ∈ t.nodesAtHeight h,
          ∃ sub, t.subtreeAt v = some sub ∧ ep sub ∈ nodeInterval T u := fun u hu ↦ by
        have huS : u ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        rw [hS_def] at huS
        exact (Finset.mem_filter.mp huS).2
      let witness (u : NodePath) : NodePath :=
        if hu : u ∈ Ld then (hex u hu).choose else []
      have hinj : Set.InjOn witness (Ld : Set NodePath) := by
        intro u₁ hu₁ u₂ hu₂ hweq
        have hu₁' : u₁ ∈ Ld := Finset.mem_coe.mp hu₁
        have hu₂' : u₂ ∈ Ld := Finset.mem_coe.mp hu₂
        have hw1 : witness u₁ = (hex u₁ hu₁').choose := by simp only [witness, hu₁', ↓reduceDIte]
        have hw2 : witness u₂ = (hex u₂ hu₂').choose := by simp only [witness, hu₂', ↓reduceDIte]
        have hspec1 := (hex u₁ hu₁').choose_spec
        have hspec2 := (hex u₂ hu₂').choose_spec
        obtain ⟨_, sub₁, hsub₁, hep₁⟩ := hspec1
        obtain ⟨_, sub₂, hsub₂, hep₂⟩ := hspec2
        have hveq : (hex u₁ hu₁').choose = (hex u₂ hu₂').choose := hw1.symm.trans (hweq.trans hw2)
        rw [hveq, hsub₂, Option.some.injEq] at hsub₁
        subst hsub₁
        exact observation_once_per_level T (ep sub₂) d
          (Finset.mem_filter.mp hu₁').2 (Finset.mem_filter.mp hu₂').2 hep₁ hep₂
      have himg : Ld.image witness ⊆ t.nodesAtHeight h := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        simp only [witness, hu, ↓reduceDIte]
        exact (hex u hu).choose_spec.1
      calc
        Ld.card = (Ld.image witness).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (t.nodesAtHeight h).card := Finset.card_le_card himg
    have hbot_card : Sbot.card ≤ (T.height - 1 - dCut) * A := by
      have hsub : Sbot ⊆ (Finset.Ico (dCut + 1) T.height).biUnion
          (fun d ↦ Sbot.filter (fun u ↦ u.length = d)) := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huS, hgt⟩
        rw [hS_def] at huS
        have huP := List.mem_toFinset.mp (Finset.mem_filter.mp huS).1
        obtain ⟨subU, hsubU⟩ := Option.isSome_iff_exists.mp ((mem_paths_iff T u).mp huP)
        have hlt := depth_lt_height hsubU
        have h1 := subU.one_le_height
        exact Finset.mem_biUnion.mpr ⟨u.length, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
      calc
        Sbot.card ≤ ((Finset.Ico (dCut + 1) T.height).biUnion
            (fun d ↦ Sbot.filter (fun u ↦ u.length = d))).card := Finset.card_le_card hsub
        _ ≤ ∑ d ∈ Finset.Ico (dCut + 1) T.height, (Sbot.filter (fun u ↦ u.length = d)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ Finset.Ico (dCut + 1) T.height, A :=
            Finset.sum_le_sum (fun d _ ↦ hbot_level d)
        _ = (T.height - 1 - dCut) * A := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]; congr 1; omega
    -- Bound the bottom height `dBot := Nat.log 2 (t.leafCount + m) - dCut`!
    set N := t.leafCount + m
    set dBot := Nat.log 2 N - dCut
    have hM_bound : dBot ≤ 3 + m / t.leafCount + Kc * (h - 1) := by
      by_cases hle : Nat.log 2 N ≤ dCut
      · have hd0 : dBot = 0 := Nat.sub_eq_zero_of_le hle
        rw [hd0]; exact Nat.zero_le _
      · push Not at hle
        have hpow_N : 2 ^ (dCut + dBot) ≤ N := by
          rw [show dCut + dBot = Nat.log 2 N by omega]
          exact Nat.pow_log_le_self 2 (by have := t.one_le_leafCount; omega)
        have hB_lt : B < 2 ^ (dCut + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
        have hN_mul : (B : ℝ) * (2 : ℝ) ^ dBot ≤ 2 * (N : ℝ) := by
          have h1 : (B : ℝ) ≤ 2 * (2 : ℝ) ^ dCut := by
            have : B ≤ 2 * 2 ^ dCut := by rw [Nat.pow_succ] at hB_lt; omega
            exact_mod_cast this
          have h2 : (2 : ℝ) ^ dCut * (2 : ℝ) ^ dBot ≤ (N : ℝ) := by
            rw [← pow_add]; exact_mod_cast hpow_N
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) dBot]
        have hB_ge : (t.leafCount : ℝ) / c ^ (h - 1) ≤ 2 * (B : ℝ) := by
          have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
          linarith
        have hpow_c : c ^ (h - 1) ≤ (2 : ℝ) ^ (Kc * (h - 1)) := by
          rw [pow_mul]; exact pow_le_pow_left₀ (le_of_lt hc_pos) hKc _
        set q := m / t.leafCount
        have hN_le_q : N ≤ (q + 2) * t.leafCount := by
          have hmod : t.leafCount * q + m % t.leafCount = m := Nat.div_add_mod m t.leafCount
          have hlt := Nat.mod_lt m t.one_le_leafCount
          have hmul : (q + 2) * t.leafCount = t.leafCount * q + t.leafCount + t.leafCount := by ring
          omega
        have hq_pow : q + 2 ≤ 2 ^ (q + 1) := by
          have haux : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
            intro k; induction k with
            | zero => simp
            | succ k ih => rw [Nat.pow_succ]; omega
          exact haux (q + 1)
        have h2dBot : (2 : ℝ) ^ dBot ≤ (2 : ℝ) ^ (3 + q + Kc * (h - 1)) := by
          have htn : (0 : ℝ) < (t.leafCount : ℝ) := by exact_mod_cast t.one_le_leafCount
          have hstep1 : ((t.leafCount : ℝ) / c ^ (h - 1)) * (2 : ℝ) ^ dBot ≤ 4 * (N : ℝ) := by
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) dBot]
          have hstep2 : (t.leafCount : ℝ) * (2 : ℝ) ^ dBot ≤ 4 * (N : ℝ) * c ^ (h - 1) := by
            have := mul_le_mul_of_nonneg_right hstep1 (le_of_lt (pow_pos hc_pos (h - 1)))
            rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ (ne_of_gt (pow_pos hc_pos (h - 1)))] at this
          have hstep3 : (N : ℝ) ≤ ((q + 2 : ℕ) : ℝ) * (t.leafCount : ℝ) := by exact_mod_cast hN_le_q
          have hstep4 : (2 : ℝ) ^ dBot ≤ 4 * ((q + 2 : ℕ) : ℝ) * c ^ (h - 1) := by
            nlinarith [pow_pos hc_pos (h - 1)]
          have hstep5 : 4 * ((q + 2 : ℕ) : ℝ) * c ^ (h - 1) ≤
              (2 : ℝ) ^ 2 * (2 : ℝ) ^ (q + 1) * (2 : ℝ) ^ (Kc * (h - 1)) := by
            have hqR : ((q + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (q + 1) := by exact_mod_cast hq_pow
            have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            rw [h4]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hqR (by positivity)) hpow_c
              (by positivity) (by positivity)
          have hstep6 : (2 : ℝ) ^ 2 * (2 : ℝ) ^ (q + 1) * (2 : ℝ) ^ (Kc * (h - 1)) =
              (2 : ℝ) ^ (3 + q + Kc * (h - 1)) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          exact le_trans hstep4 (hstep6 ▸ hstep5)
        have hdBot_le : dBot ≤ 3 + q + Kc * (h - 1) :=
          (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2dBot
        exact hdBot_le
    -- Combine top and bottom!
    have hbot_h : T.height - 1 - dCut ≤ 4 + m / t.leafCount + Kc * (h - 1) := by omega
    have hS_le : (S.card : ℝ) ≤
        ((Kc + 8 : ℕ) : ℝ) * (((t.leafCount + m : ℕ) : ℝ) * (h : ℝ) / c ^ (h - 1)) := by
      have hqm : ((m / t.leafCount : ℕ) : ℝ) * (t.leafCount : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self m t.leafCount
      have h1 : (S.card : ℝ) ≤ 2 * (B : ℝ) + ((T.height - 1 - dCut : ℕ) : ℝ) * (A : ℝ) := by
        exact_mod_cast (show S.card ≤ 2 * B + (T.height - 1 - dCut) * A by omega)
      have h2 : ((T.height - 1 - dCut : ℕ) : ℝ) ≤
          (4 : ℝ) + ((m / t.leafCount : ℕ) : ℝ) + (Kc : ℝ) * (h : ℝ) := by
        have : T.height - 1 - dCut ≤ 4 + m / t.leafCount + Kc * h := by
          have : Kc * (h - 1) ≤ Kc * h := Nat.mul_le_mul_left Kc (Nat.sub_le h 1)
          omega
        exact_mod_cast this
      have h3 : (S.card : ℝ) ≤
          (6 + (m / t.leafCount : ℕ) + (Kc : ℝ) * (h : ℝ)) * ((t.leafCount : ℝ) / c ^ (h - 1)) := by
        have hA_nn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
        have hA_d : (A : ℝ) ≤ (t.leafCount : ℝ) / c ^ (h - 1) := hA_div
        have hnn : (0 : ℝ) ≤ 4 + ((m / t.leafCount : ℕ) : ℝ) + (Kc : ℝ) * (h : ℝ) := by positivity
        nlinarith [mul_le_mul h2 hA_d hA_nn hnn]
      have h4 : (6 + ((m / t.leafCount : ℕ) : ℝ) + (Kc : ℝ) * (h : ℝ)) * (t.leafCount : ℝ) ≤
          ((Kc + 8 : ℕ) : ℝ) * (((t.leafCount + m : ℕ) : ℝ) * (h : ℝ)) := by
        have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        have htl : (t.leafCount : ℝ) ≤ (t.leafCount : ℝ) * (h : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) t.leafCount]
        have hml : (m : ℝ) ≤ (m : ℝ) * (h : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have hKcm : (0 : ℝ) ≤ (Kc : ℝ) * ((m : ℝ) * (h : ℝ)) := by positivity
        push_cast
        nlinarith [hqm, htl, hml, hKcm]
      calc
        (S.card : ℝ) ≤ (6 + ((m / t.leafCount : ℕ) : ℝ) + (Kc : ℝ) * (h : ℝ)) *
            ((t.leafCount : ℝ) / c ^ (h - 1)) := h3
        _ = ((6 + ((m / t.leafCount : ℕ) : ℝ) + (Kc : ℝ) * (h : ℝ)) * (t.leafCount : ℝ)) /
            c ^ (h - 1) := by ring
        _ ≤ (((Kc + 8 : ℕ) : ℝ) * (((t.leafCount + m : ℕ) : ℝ) * (h : ℝ))) / c ^ (h - 1) :=
            div_le_div_of_nonneg_right h4 (by positivity)
        _ = ((Kc + 8 : ℕ) : ℝ) * (((t.leafCount + m : ℕ) : ℝ) * (h : ℝ) / c ^ (h - 1)) := by ring
    have hc_pow : c ^ h = c * c ^ (h - 1) := by
      conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ']
    calc
      (S.card : ℝ) ≤ ((Kc + 8 : ℕ) : ℝ) * (((t.leafCount + m : ℕ) : ℝ) * (h : ℝ) / c ^ (h - 1)) :=
        hS_le
      _ = (((Kc + 8 : ℕ) : ℝ) * c) * (((t.leafCount + m : ℕ) : ℝ) * (h : ℝ) / c ^ h) := by
        rw [hc_pow]; field_simp

/-- **Lemma 15 (`lem:nodes-at-height`, `main.tex:1022-1024`)**:
In the perfectly balanced analysis tree `T` on `R ∪ B`, the number `n_T(h)` of nodes of `T` having
an associated height-`h` node of `T^R` satisfies `n_T(h) = O((n + m) · h / c^h)` where
`c = 1 / (1 - α)`. -/
theorem lemma_nodes_at_height {α_bal : ℝ} (hα0 : 0 < α_bal) (hα1 : α_bal < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (tR T : LeafTree ℝ), tR.IsBBAlpha α_bal →
      ∀ (m : ℕ), T.height ≤ Nat.log 2 (tR.leafCount + m) + 2 →
      ∀ (h : ℕ), 1 ≤ h →
        ((nodesAssocAtHeightR tR T h).card : ℝ) ≤
          C * (((tR.leafCount + m : ℕ) : ℝ) * (h : ℝ) / (1 / (1 - α_bal)) ^ h) :=
  nodesAssocAtHeight_card_le_general hα0 hα1 LeafTree.maxLeaf

private theorem dedupSorted_spec (xs : List ℝ) (hne : xs ≠ []) :
    ∃ ys : List ℝ, ys ≠ [] ∧ ys.Pairwise (· < ·) ∧
      (∀ x, x ∈ ys ↔ x ∈ xs) ∧ ys.length ≤ xs.length := by
  let sorted := xs.mergeSort (fun a b ↦ decide (a ≤ b))
  let ys := sorted.dedup
  have hperm : sorted.Perm xs := List.mergeSort_perm _ _
  have hpw_le : sorted.Pairwise (· ≤ ·) := by
    have h1 := List.pairwise_mergeSort (le := fun a b : ℝ ↦ decide (a ≤ b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b) xs
    exact h1.imp (fun h ↦ of_decide_eq_true h)
  have hsub : ys.Sublist sorted := List.dedup_sublist sorted
  have hpw_ys_le : ys.Pairwise (· ≤ ·) := hpw_le.sublist hsub
  have hnd_ys : ys.Nodup := List.nodup_dedup sorted
  have hpw_lt : ys.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hpw_ys_le ⊢
    intro i j hi hj hij
    have hle := hpw_ys_le i j hi hj hij
    have hne' : ys[i] ≠ ys[j] := fun h ↦ by
      have hinj := List.nodup_iff_injective_getElem.mp hnd_ys
      have := hinj (a₁ := (⟨i, hi⟩ : Fin ys.length)) (a₂ := (⟨j, hj⟩ : Fin ys.length)) h
      simp only [Fin.mk.injEq] at this
      omega
    exact lt_of_le_of_ne hle hne'
  have hmem : ∀ x, x ∈ ys ↔ x ∈ xs := fun x ↦ by
    rw [List.mem_dedup, hperm.mem_iff]
  have hys_ne : ys ≠ [] := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons a _ =>
      intro hemp
      have : a ∈ ys := (hmem a).mpr (by simp)
      rw [hemp] at this; cases this
  have hlen : ys.length ≤ xs.length := by
    calc
      ys.length ≤ sorted.length := hsub.length_le
      _ = xs.length := hperm.length_eq
  exact ⟨ys, hys_ne, hpw_lt, hmem, hlen⟩

/-- **Theorem 16 (`thm:link-count-1d`, `main.tex:1038-1041`)**:
The number of strict links between two 1-dimensional `BB[α]` range trees `T^R` and `T^B` containing
`n` and `m` points is `O(n + m)`. -/
theorem theorem_link_count_1d {α_bal : ℝ} (hα0 : 0 < α_bal) (hα1 : α_bal < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (tR tB : LeafTree ℝ),
      tR.IsBST → tB.IsBST → tR.IsBBAlpha α_bal → tB.IsBBAlpha α_bal →
      (numLinks1D tR tB : ℝ) ≤ C * ((tR.leafCount + tB.leafCount : ℕ) : ℝ) := by
  classical
  obtain ⟨C14, hC14_pos, h14⟩ := lemma_num_spanning_intervals_node hα0 hα1
  obtain ⟨C15R, hC15R_pos, h15R⟩ := nodesAssocAtHeight_card_le_general hα0 hα1 LeafTree.maxLeaf
  obtain ⟨C15B, hC15B_pos, h15B⟩ := nodesAssocAtHeight_card_le_general hα0 hα1 LeafTree.minLeaf
  set c : ℝ := 1 / (1 - α_bal)
  set r : ℝ := 1 - α_bal
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  have h1r : 1 - r = α_bal := by ring
  set C15 := max C15R C15B
  refine ⟨(C14 : ℝ) * (2 * C15 * (24 / α_bal ^ 4)), by positivity,
    fun tR tB hR hB hbR hbB ↦ ?_⟩
  -- Build the perfectly balanced analysis tree `T` on sorted deduplicated `tR.toList ++ tB.toList`.
  have hall_ne : tR.toList ++ tB.toList ≠ [] := by
    intro h; exact tR.toList_ne_nil (List.append_eq_nil_iff.mp h).1
  obtain ⟨pts, hpts_ne, hpts_sort, hpts_mem, hpts_len⟩ := dedupSorted_spec _ hall_ne
  set T := buildBalanced pts hpts_ne
  have hT_bst : T.IsBST := buildBalanced_isBST pts hpts_ne hpts_sort
  have hT_mem : ∀ x, x ∈ T.toList ↔ x ∈ tR.toList ∨ x ∈ tB.toList := fun x ↦ by
    rw [buildBalanced_toList, hpts_mem, List.mem_append]
  have hT_h : T.height ≤ Nat.log 2 (tR.leafCount + tB.leafCount) + 2 := by
    have h1 := buildBalanced_height_le pts hpts_ne
    have hlen_le : pts.length ≤ tR.leafCount + tB.leafCount := by
      simpa [List.length_append, toList_length] using hpts_len
    exact le_trans h1 (Nat.add_le_add_right (Nat.log_mono_right hlen_le) 2)
  -- Every link `(r, b) ∈ links1D tR tB` is charged to some `u ∈ T.paths`.
  have hcover : links1D tR tB ⊆ T.paths.toFinset.biUnion (fun u ↦ chargedLinks tR tB T u) := by
    rintro ⟨rp, bp⟩ hlnk
    obtain ⟨subR, subB, hr, hb, _, hcr⟩ := (mem_links1D_iff tR tB rp bp).mp hlnk
    have hlt : subR.maxLeaf < subB.minLeaf := by
      obtain ⟨s, hs, hI⟩ := hcr.1; rw [hr] at hs; cases hs
      exact hI subR.maxLeaf subR.maxLeaf_mem
    have haT : subR.maxLeaf ∈ T.toList :=
      (hT_mem _).mpr (Or.inl (mem_toList_of_subtreeAt hr subR.maxLeaf_mem))
    have hbT : subB.minLeaf ∈ T.toList :=
      (hT_mem _).mpr (Or.inr (mem_toList_of_subtreeAt hb subB.minLeaf_mem))
    obtain ⟨u, hu, _⟩ := existsUnique_isChargedTo hT_bst haT hbT hlt
    have hu_cp := hu
    obtain ⟨l, r', hsubU, _⟩ := hu_cp
    exact Finset.mem_biUnion.mpr
      ⟨u, List.mem_toFinset.mpr ((mem_paths_iff T u).mpr (by simp [hsubU])),
        Finset.mem_filter.mpr ⟨hlnk, subR, subB, hr, hb, hu⟩⟩
  have hsum_links : (numLinks1D tR tB : ℝ) ≤
      (C14 : ℝ) * ((∑ u ∈ T.paths.toFinset, ((maxHeightR tR T u : ℝ) ^ 2)) +
        (∑ u ∈ T.paths.toFinset, ((maxHeightB tB T u : ℝ) ^ 2))) := by
    have h1 : numLinks1D tR tB ≤ ∑ u ∈ T.paths.toFinset, (chargedLinks tR tB T u).card :=
      le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    have h2 : ∑ u ∈ T.paths.toFinset, (chargedLinks tR tB T u).card ≤
        ∑ u ∈ T.paths.toFinset, C14 * maxHeightR tR T u * maxHeightB tB T u :=
      Finset.sum_le_sum (fun u hu ↦ h14 tR tB T hR hB hbR hbB u (List.mem_toFinset.mp hu))
    have h12 : (numLinks1D tR tB : ℝ) ≤
        ∑ u ∈ T.paths.toFinset, (C14 : ℝ) * (maxHeightR tR T u : ℝ) * (maxHeightB tB T u : ℝ) := by
      exact_mod_cast le_trans h1 h2
    have hsq : ∀ u ∈ T.paths.toFinset,
        (C14 : ℝ) * (maxHeightR tR T u : ℝ) * (maxHeightB tB T u : ℝ) ≤
          (C14 : ℝ) * ((maxHeightR tR T u : ℝ) ^ 2 + (maxHeightB tB T u : ℝ) ^ 2) := fun u _ ↦ by
      have : (maxHeightR tR T u : ℝ) * (maxHeightB tB T u : ℝ) ≤
          (maxHeightR tR T u : ℝ) ^ 2 + (maxHeightB tB T u : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((maxHeightR tR T u : ℝ) - (maxHeightB tB T u : ℝ))]
      nlinarith [Nat.cast_nonneg (α := ℝ) C14]
    have h3 := le_trans h12 (Finset.sum_le_sum hsq)
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h3
    exact h3
  -- Bound `∑ u, (maxHeightR tR T u)^2` and `∑ u, (maxHeightB tB T u)^2` by grouping by height `h`!
  have hsum_sq : ∀ (t : LeafTree ℝ) (m : ℕ) (ep : LeafTree ℝ → ℝ) (Ct : ℝ)
      (hbt : t.IsBBAlpha α_bal) (hTm : T.height ≤ Nat.log 2 (t.leafCount + m) + 2)
      (h15 : ∀ h, 1 ≤ h →
        ((nodesAssocAtHeightGeneral t T ep h).card : ℝ) ≤
          Ct * (((t.leafCount + m : ℕ) : ℝ) * (h : ℝ) / c ^ h)),
      (∑ u ∈ T.paths.toFinset,
        ((((t.paths.toFinset.filter (fun v ↦
            ∃ sub, t.subtreeAt v = some sub ∧ ep sub ∈ nodeInterval T u)).sup
              (fun v ↦ match t.subtreeAt v with | some s => s.height | none => 0) : ℕ) : ℝ) ^ 2)) ≤
        Ct * (24 / α_bal ^ 4) * ((t.leafCount + m : ℕ) : ℝ) := by
    intro t m ep Ct hbt hTm h15
    let assoc (u : NodePath) := t.paths.toFinset.filter (fun v ↦
      ∃ sub, t.subtreeAt v = some sub ∧ ep sub ∈ nodeInterval T u)
    let hMax (u : NodePath) : ℕ :=
      (assoc u).sup (fun v ↦ match t.subtreeAt v with | some s => s.height | none => 0)
    let nSet (h : ℕ) := nodesAssocAtHeightGeneral t T ep h
    have hnSet_def : ∀ h, nSet h = T.paths.toFinset.filter (fun u ↦
        ∃ v ∈ t.nodesAtHeight h, ∃ sub, t.subtreeAt v = some sub ∧ ep sub ∈ nodeInterval T u) := by
      intro h; simp only [nSet, nodesAssocAtHeightGeneral]
    have hgroup : (∑ u ∈ T.paths.toFinset, ((hMax u : ℝ) ^ 2)) ≤
        ∑ k ∈ Finset.range t.height, ((nSet (k + 1)).card : ℝ) * ((k + 1 : ℝ) ^ 2) := by
      -- Partition `T.paths.toFinset` by `hMax u`: `0` adds 0, `1 ≤ hMax u ≤ t.height`!
      have hterm : ∀ u ∈ T.paths.toFinset,
          ((hMax u : ℝ) ^ 2) ≤ ∑ k ∈ Finset.range t.height,
            if u ∈ nSet (k + 1) then ((k + 1 : ℝ) ^ 2) else 0 := by
        intro u hu
        by_cases h0 : hMax u = 0
        · rw [h0]
          simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          exact Finset.sum_nonneg (fun _ _ ↦ by split_ifs <;> positivity)
        · have hne : (assoc u).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            simp [hMax, hemp] at h0
          obtain ⟨v, hv, hv_max⟩ := Finset.exists_mem_eq_sup (assoc u) hne
            (fun v ↦ match t.subtreeAt v with | some s => s.height | none => 0)
          obtain ⟨hvP, subV, hsubV, hepV⟩ := Finset.mem_filter.mp hv
          have hveq : hMax u = subV.height := by simpa [hMax, hsubV] using hv_max
          have hv_le : subV.height ≤ t.height := by
            have := depth_lt_height hsubV; omega
          have hv_pos : 1 ≤ subV.height := subV.one_le_height
          have hmem_n : u ∈ nSet subV.height := by
            rw [hnSet_def]
            exact Finset.mem_filter.mpr ⟨hu, v,
              (mem_nodesAtHeight_iff t subV.height v).mpr ⟨subV, hsubV, rfl⟩, subV, hsubV, hepV⟩
          have hmem_r : subV.height - 1 ∈ Finset.range t.height :=
            Finset.mem_range.mpr (by omega)
          have hcast_h : ((subV.height - 1 : ℕ) : ℝ) + 1 = (subV.height : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hv_pos
          calc
            ((hMax u : ℝ) ^ 2)
                = if u ∈ nSet ((subV.height - 1) + 1) then
                    (((subV.height - 1 : ℕ) + 1 : ℝ) ^ 2) else 0 := by
                  rw [show subV.height - 1 + 1 = subV.height by omega,
                    ite_eq_left_iff.mpr (fun hn ↦ absurd hmem_n hn), hveq, hcast_h]
            _ ≤ ∑ k ∈ Finset.range t.height,
                  if u ∈ nSet (k + 1) then ((k + 1 : ℝ) ^ 2) else 0 :=
                Finset.single_le_sum
                  (f := fun k ↦ if u ∈ nSet (k + 1) then ((k + 1 : ℝ) ^ 2) else 0)
                  (fun k _ ↦ by split_ifs <;> positivity) hmem_r
      calc
        ∑ u ∈ T.paths.toFinset, ((hMax u : ℝ) ^ 2)
            ≤ ∑ u ∈ T.paths.toFinset,
                ∑ k ∈ Finset.range t.height, if u ∈ nSet (k + 1) then ((k + 1 : ℝ) ^ 2) else 0 :=
              Finset.sum_le_sum hterm
        _ = ∑ k ∈ Finset.range t.height,
              ∑ u ∈ T.paths.toFinset, if u ∈ nSet (k + 1) then ((k + 1 : ℝ) ^ 2) else 0 :=
              Finset.sum_comm
        _ = ∑ k ∈ Finset.range t.height, ((nSet (k + 1)).card : ℝ) * ((k + 1 : ℝ) ^ 2) := by
              refine Finset.sum_congr rfl (fun k _ ↦ ?_)
              rw [Finset.sum_ite_mem,
                Finset.inter_eq_right.mpr (by rw [hnSet_def]; exact Finset.filter_subset _ _),
                Finset.sum_const, nsmul_eq_mul]
    have hterm_le : ∀ k ∈ Finset.range t.height,
        ((nSet (k + 1)).card : ℝ) * ((k + 1 : ℝ) ^ 2) ≤
          Ct * ((t.leafCount + m : ℕ) : ℝ) * (((k + 1 : ℝ) ^ 3) * r ^ k) := by
      intro k _
      have h1 := h15 (k + 1) (by omega)
      have hrk : (1 / c ^ (k + 1)) ≤ r ^ k := by
        have hcr : 1 / c = r := by simp only [c, r, one_div, inv_inv]
        rw [one_div, ← inv_pow, ← one_div, hcr, pow_succ]
        have hrk_nn : 0 ≤ r ^ k := pow_nonneg hr0 k
        nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ) ^ 2)
      have hrw : Ct * (((t.leafCount + m : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / c ^ (k + 1)) *
            ((k + 1 : ℝ) ^ 2) =
          Ct * ((t.leafCount + m : ℕ) : ℝ) * (((k + 1 : ℝ) ^ 3) * (1 / c ^ (k + 1))) := by
        push_cast; ring
      rw [hrw] at h2
      have hCt_nn : 0 ≤ Ct := by
        have h0 := h15 1 le_rfl
        have hden : 0 < ((t.leafCount + m : ℕ) : ℝ) * (1 : ℝ) / c ^ 1 := by
          have : 0 < t.leafCount + m := by have := t.one_le_leafCount; omega
          positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) (nSet 1).card]
      exact le_trans h2 (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrk (by positivity)) (by positivity))
    calc
      ∑ u ∈ T.paths.toFinset, ((hMax u : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.range t.height, ((nSet (k + 1)).card : ℝ) * ((k + 1 : ℝ) ^ 2) := hgroup
      _ ≤ ∑ k ∈ Finset.range t.height,
            Ct * ((t.leafCount + m : ℕ) : ℝ) * (((k + 1 : ℝ) ^ 3) * r ^ k) :=
            Finset.sum_le_sum hterm_le
      _ = Ct * ((t.leafCount + m : ℕ) : ℝ) *
            ∑ k ∈ Finset.range t.height, ((k + 1 : ℝ) ^ 3) * r ^ k := (Finset.mul_sum ..).symm
      _ ≤ Ct * ((t.leafCount + m : ℕ) : ℝ) * (24 / α_bal ^ 4) := by
            have hCt_nn : 0 ≤ Ct := by
              have h0 := h15 1 le_rfl
              have : 0 < t.leafCount + m := by have := t.one_le_leafCount; omega
              have hden : 0 < ((t.leafCount + m : ℕ) : ℝ) * (1 : ℝ) / c ^ 1 := by positivity
              nlinarith [Nat.cast_nonneg (α := ℝ) (nSet 1).card]
            have hcube := sum_cube_mul_pow_le hr0 hr1 t.height
            rw [h1r] at hcube
            exact mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = Ct * (24 / α_bal ^ 4) * ((t.leafCount + m : ℕ) : ℝ) := by ring
  have hT_h' : T.height ≤ Nat.log 2 (tB.leafCount + tR.leafCount) + 2 := by
    rwa [Nat.add_comm tB.leafCount tR.leafCount]
  have hsumR := hsum_sq tR tB.leafCount LeafTree.maxLeaf C15R hbR hT_h
    (fun h hh ↦ h15R tR T hbR tB.leafCount hT_h h hh)
  have hsumB := hsum_sq tB tR.leafCount LeafTree.minLeaf C15B hbB hT_h'
    (fun h hh ↦ h15B tB T hbB tR.leafCount hT_h' h hh)
  have hCR : C15R ≤ C15 := le_max_left _ _
  have hCB : C15B ≤ C15 := le_max_right _ _
  have hcomm : ((tB.leafCount + tR.leafCount : ℕ) : ℝ) =
      ((tR.leafCount + tB.leafCount : ℕ) : ℝ) := by
    rw [Nat.add_comm]
  rw [hcomm] at hsumB
  have hnn_sum : (0 : ℝ) ≤ (24 / α_bal ^ 4) * ((tR.leafCount + tB.leafCount : ℕ) : ℝ) := by
    positivity
  have hR' : (∑ u ∈ T.paths.toFinset, ((maxHeightR tR T u : ℝ) ^ 2)) ≤
      C15 * (24 / α_bal ^ 4) * ((tR.leafCount + tB.leafCount : ℕ) : ℝ) := by
    have : C15R * (24 / α_bal ^ 4) * ((tR.leafCount + tB.leafCount : ℕ) : ℝ) ≤
        C15 * (24 / α_bal ^ 4) * ((tR.leafCount + tB.leafCount : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_right hCR hnn_sum; linarith
    exact le_trans hsumR this
  have hB' : (∑ u ∈ T.paths.toFinset, ((maxHeightB tB T u : ℝ) ^ 2)) ≤
      C15 * (24 / α_bal ^ 4) * ((tR.leafCount + tB.leafCount : ℕ) : ℝ) := by
    have : C15B * (24 / α_bal ^ 4) * ((tR.leafCount + tB.leafCount : ℕ) : ℝ) ≤
        C15 * (24 / α_bal ^ 4) * ((tR.leafCount + tB.leafCount : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_right hCB hnn_sum; linarith
    exact le_trans hsumB this
  nlinarith [Nat.cast_nonneg (α := ℝ) C14]

end Papers.arxiv_1706_10195
