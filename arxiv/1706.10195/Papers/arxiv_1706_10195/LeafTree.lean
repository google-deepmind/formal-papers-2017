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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.WithBot

import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leaf-Oriented Binary Search Trees, Canonical Subsets, and General BB[α] Bounds

Formalizes leaf-oriented binary search trees, canonical range-query covers `C(T, I)`,
constant-time ancestor testing (`obs:ancestor_testing`), matching pairs (`lem:matching_pairs`),
and general `BB[α]` height, nodes-at-height, and geometric canonical-cover decay bounds for
Castermans, Speckmann, Staals, and Verbeek, *Agglomerative Clustering of Growing Squares*
(`arXiv:1706.10195`, `main.tex`).

## Main definitions

- `Papers.«arxiv-1706.10195».NodePath`, `parentPath?`, `parentPath?_nil`, `LeafTree`.
- `Papers.«arxiv-1706.10195».LeafTree.IsBST`, `SubtreeSubset`, `InCanonicalCover`,
  `parentMin`, `parentMax`, `canonicalCoverFinset`.
- `Papers.«arxiv-1706.10195».LeafTree.IsBBAlpha`, `nodesAtHeight`.

## Main results

- `LeafTree.observation_ancestor_testing` (`obs:ancestor_testing`, `main.tex:792-799`).
- `LeafTree.lemma_matching_pairs` (`lem:matching_pairs`, `main.tex:571-587`) and
  `LeafTree.lemma_matching_pairs_open`.
- `LeafTree.canonicalCover_card_le_height`, `LeafTree.nodesAtHeight_card_le`, and
  `LeafTree.canonicalCover_sizes_geometric`.
-/

public section

namespace Papers.arxiv_1706_10195

/-- A root-to-node path in a binary tree (`false` descends left, `true` descends right). -/
abbrev NodePath : Type := List Bool

/-- The parent path of a node path, or `none` at the root `[]`. -/
def parentPath? (u : NodePath) : Option NodePath :=
  if u.isEmpty then none else some u.dropLast

theorem parentPath?_nil : parentPath? [] = none := by rfl

theorem parentPath?_append_singleton (p : NodePath) (d : Bool) :
    parentPath? (p ++ [d]) = some p := by
  simp [parentPath?]

/-- A nonempty leaf-oriented binary tree storing elements of `α` in its leaves. -/
inductive LeafTree (α : Type*) : Type _ where
  /-- A leaf node storing a single element. -/
  | leaf (a : α) : LeafTree α
  /-- An internal binary node with left and right subtrees. -/
  | node (left right : LeafTree α) : LeafTree α

namespace LeafTree

variable {α : Type*}

/-- Inorder list of leaf elements stored in a tree. -/
def toList : LeafTree α → List α
  | .leaf a => [a]
  | .node l r => l.toList ++ r.toList

/-- Number of leaves in a tree (the weight `|P_u|` of the subtree). -/
def leafCount : LeafTree α → ℕ
  | .leaf _ => 1
  | .node l r => l.leafCount + r.leafCount

/-- Total number of nodes (internal + leaves) in a tree. -/
def nodeCount : LeafTree α → ℕ
  | .leaf _ => 1
  | .node l r => 1 + l.nodeCount + r.nodeCount

/-- 1-indexed height of a tree: a leaf has height `1`, and an internal node has height
`1 + max l.height r.height`. -/
def height : LeafTree α → ℕ
  | .leaf _ => 1
  | .node l r => 1 + max l.height r.height

/-- Leftmost leaf element of a tree (equals `min P_u` when `IsBST`). -/
def minLeaf : LeafTree α → α
  | .leaf a => a
  | .node l _ => l.minLeaf

/-- Rightmost leaf element of a tree (equals `max P_u` when `IsBST`). -/
def maxLeaf : LeafTree α → α
  | .leaf a => a
  | .node _ r => r.maxLeaf

/-- The subtree located at path `u`, if `u` is a valid node path in `t`. -/
def subtreeAt : LeafTree α → NodePath → Option (LeafTree α)
  | t, [] => some t
  | .leaf _, _ :: _ => none
  | .node l _, false :: rest => l.subtreeAt rest
  | .node _ r, true :: rest => r.subtreeAt rest

/-- The list of all valid node paths in `t` in preorder. -/
def paths : LeafTree α → List NodePath
  | .leaf _ => [[]]
  | .node l r => [] :: (l.paths.map (false :: ·) ++ r.paths.map (true :: ·))

@[simp]
theorem toList_leaf (a : α) : (leaf a).toList = [a] := by rfl

@[simp]
theorem toList_node (l r : LeafTree α) : (node l r).toList = l.toList ++ r.toList := by rfl

@[simp]
theorem leafCount_leaf (a : α) : (leaf a).leafCount = 1 := by rfl

@[simp]
theorem leafCount_node (l r : LeafTree α) :
    (node l r).leafCount = l.leafCount + r.leafCount := by rfl

@[simp]
theorem nodeCount_leaf (a : α) : (leaf a).nodeCount = 1 := by rfl

@[simp]
theorem nodeCount_node (l r : LeafTree α) :
    (node l r).nodeCount = 1 + l.nodeCount + r.nodeCount := by rfl

@[simp]
theorem height_leaf (a : α) : (leaf a).height = 1 := by rfl

@[simp]
theorem height_node (l r : LeafTree α) :
    (node l r).height = 1 + max l.height r.height := by rfl

@[simp]
theorem minLeaf_leaf (a : α) : (leaf a).minLeaf = a := by rfl

@[simp]
theorem minLeaf_node (l r : LeafTree α) : (node l r).minLeaf = l.minLeaf := by rfl

@[simp]
theorem maxLeaf_leaf (a : α) : (leaf a).maxLeaf = a := by rfl

@[simp]
theorem maxLeaf_node (l r : LeafTree α) : (node l r).maxLeaf = r.maxLeaf := by rfl

@[simp]
theorem subtreeAt_nil (t : LeafTree α) : t.subtreeAt [] = some t := by
  cases t <;> rfl

@[simp]
theorem subtreeAt_leaf_cons (a : α) (b : Bool) (u : NodePath) :
    (leaf a).subtreeAt (b :: u) = none := by rfl

@[simp]
theorem subtreeAt_node_false (l r : LeafTree α) (u : NodePath) :
    (node l r).subtreeAt (false :: u) = l.subtreeAt u := by rfl

@[simp]
theorem subtreeAt_node_true (l r : LeafTree α) (u : NodePath) :
    (node l r).subtreeAt (true :: u) = r.subtreeAt u := by rfl

@[simp] theorem paths_leaf (a : α) : (leaf a).paths = [[]] := by rfl

@[simp] theorem paths_node (l r : LeafTree α) :
    (node l r).paths = [] :: (l.paths.map (false :: ·) ++ r.paths.map (true :: ·)) := by rfl

theorem toList_length (t : LeafTree α) : t.toList.length = t.leafCount := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp [toList, leafCount, ihl, ihr]

theorem one_le_leafCount (t : LeafTree α) : 1 ≤ t.leafCount := by
  induction t with
  | leaf a => exact le_rfl
  | node l r ihl _ => simp only [leafCount]; omega

theorem one_le_height (t : LeafTree α) : 1 ≤ t.height := by
  cases t <;> simp [height]

theorem nodeCount_eq_two_mul_leafCount_sub_one (t : LeafTree α) :
    t.nodeCount + 1 = 2 * t.leafCount := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp only [nodeCount, leafCount]; omega

theorem toList_ne_nil (t : LeafTree α) : t.toList ≠ [] := by
  intro h
  have := t.one_le_leafCount
  rw [← t.toList_length, h] at this
  simp only [List.length_nil] at this
  omega

theorem minLeaf_mem (t : LeafTree α) : t.minLeaf ∈ t.toList := by
  induction t with
  | leaf a => simp
  | node l r ihl _ => simp [ihl]

theorem maxLeaf_mem (t : LeafTree α) : t.maxLeaf ∈ t.toList := by
  induction t with
  | leaf a => simp
  | node l r _ ihr => simp [ihr]

theorem subtreeAt_append (t : LeafTree α) (u v : NodePath) :
    t.subtreeAt (u ++ v) = (t.subtreeAt u).bind (fun sub ↦ sub.subtreeAt v) := by
  induction t generalizing u with
  | leaf a =>
    cases u with
    | nil => simp
    | cons d rest => simp
  | node l r ihl ihr =>
    cases u with
    | nil => simp
    | cons d rest =>
      cases d
      · simp [ihl]
      · simp [ihr]

theorem mem_paths_iff (t : LeafTree α) (u : NodePath) :
    u ∈ t.paths ↔ (t.subtreeAt u).isSome := by
  induction t generalizing u with
  | leaf a =>
    cases u <;> simp [paths]
  | node l r ihl ihr =>
    cases u with
    | nil => simp [paths]
    | cons d rest =>
      cases d
      · simp [paths, ihl]
      · simp [paths, ihr]

theorem paths_nodup (t : LeafTree α) : t.paths.Nodup := by
  induction t with
  | leaf a => simp [paths]
  | node l r ihl ihr =>
    rw [paths, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, not_or]
      exact ⟨fun ⟨_, _, h⟩ ↦ (by cases h), fun ⟨_, _, h⟩ ↦ (by cases h)⟩
    · rw [List.nodup_append]
      refine ⟨ihl.map (fun _ _ h ↦ (List.cons.inj h).2),
        ihr.map (fun _ _ h ↦ (List.cons.inj h).2), ?_⟩
      intro x hx y hy hxy
      subst hxy
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨_, _, h⟩
      exact Bool.noConfusion (List.cons.inj h).1

theorem paths_length (t : LeafTree α) : t.paths.length = t.nodeCount := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr =>
    simp only [paths, List.length_cons, List.length_append, List.length_map, nodeCount, ihl, ihr]
    omega

theorem depth_lt_height {t sub : LeafTree α} {u : NodePath} (h : t.subtreeAt u = some sub) :
    u.length + sub.height ≤ t.height := by
  induction t generalizing u with
  | leaf a =>
    cases u with
    | nil =>
      simp only [subtreeAt_nil, Option.some.injEq] at h
      subst h; simp
    | cons d rest => simp at h
  | node l r ihl ihr =>
    cases u with
    | nil =>
      simp only [subtreeAt_nil, Option.some.injEq] at h
      subst h; simp
    | cons d rest =>
      cases d
      · have := ihl h; simp only [List.length_cons, height]; omega
      · have := ihr h; simp only [List.length_cons, height]; omega

theorem mem_toList_of_subtreeAt {t sub : LeafTree α} {u : NodePath}
    (h : t.subtreeAt u = some sub) {a : α} (ha : a ∈ sub.toList) : a ∈ t.toList := by
  induction t generalizing u with
  | leaf x =>
    cases u with
    | nil =>
      simp only [subtreeAt_nil, Option.some.injEq] at h
      subst h; exact ha
    | cons _ _ => simp at h
  | node l r ihl ihr =>
    cases u with
    | nil =>
      simp only [subtreeAt_nil, Option.some.injEq] at h
      subst h; exact ha
    | cons d rest =>
      cases d
      · exact List.mem_append_left _ (ihl h)
      · exact List.mem_append_right _ (ihr h)

theorem leafCount_le_of_prefix {t subU subV : LeafTree α} {u v : NodePath}
    (hu : t.subtreeAt u = some subU) (hv : t.subtreeAt v = some subV) (hpref : u <+: v) :
    subV.leafCount ≤ subU.leafCount := by
  rcases hpref with ⟨w, rfl⟩
  rw [subtreeAt_append, hu] at hv
  simp only [Option.bind_some] at hv
  clear hu
  induction subU generalizing w with
  | leaf a =>
    cases w with
    | nil =>
      simp only [subtreeAt_nil, Option.some.injEq] at hv
      subst hv; exact le_rfl
    | cons _ _ => simp at hv
  | node l r ihl ihr =>
    cases w with
    | nil =>
      simp only [subtreeAt_nil, Option.some.injEq] at hv
      subst hv; exact le_rfl
    | cons d rest =>
      cases d
      · have := ihl rest hv; simp only [leafCount_node]; omega
      · have := ihr rest hv; simp only [leafCount_node]; omega

/-- Binary search tree invariant for a leaf-oriented tree: every leaf in a left subtree is
strictly smaller than every leaf in the right subtree (`main.tex:419-424`). -/
def IsBST [LinearOrder α] : LeafTree α → Prop
  | .leaf _ => True
  | .node l r => l.IsBST ∧ r.IsBST ∧ l.maxLeaf < r.minLeaf

@[simp]
theorem isBST_leaf [LinearOrder α] (a : α) : (leaf a).IsBST := trivial

theorem isBST_node_iff [LinearOrder α] (l r : LeafTree α) :
    (node l r).IsBST ↔ l.IsBST ∧ r.IsBST ∧ l.maxLeaf < r.minLeaf := Iff.rfl

theorem isBST_minLeaf_le_maxLeaf [LinearOrder α] {t : LeafTree α} (ht : t.IsBST) :
    t.minLeaf ≤ t.maxLeaf := by
  induction t with
  | leaf a => exact le_rfl
  | node l r ihl ihr =>
    exact le_trans (ihl ht.1) (le_trans (le_of_lt ht.2.2) (ihr ht.2.1))

theorem isBST_minLeaf_le [LinearOrder α] {t : LeafTree α} (ht : t.IsBST) {a : α}
    (ha : a ∈ t.toList) : t.minLeaf ≤ a := by
  induction t with
  | leaf x =>
    simp only [toList_leaf, List.mem_singleton] at ha
    subst ha; exact le_rfl
  | node l r ihl ihr =>
    simp only [toList_node, List.mem_append] at ha
    rcases ha with hl | hr
    · exact ihl ht.1 hl
    · simp only [minLeaf_node]
      exact le_trans (isBST_minLeaf_le_maxLeaf ht.1) (le_trans (le_of_lt ht.2.2) (ihr ht.2.1 hr))

theorem isBST_le_maxLeaf [LinearOrder α] {t : LeafTree α} (ht : t.IsBST) {a : α}
    (ha : a ∈ t.toList) : a ≤ t.maxLeaf := by
  induction t with
  | leaf x =>
    simp only [toList_leaf, List.mem_singleton] at ha
    subst ha; exact le_rfl
  | node l r ihl ihr =>
    simp only [toList_node, List.mem_append] at ha
    rcases ha with hl | hr
    · exact le_trans (ihl ht.1 hl)
        (le_trans (le_of_lt ht.2.2) (isBST_minLeaf_le_maxLeaf ht.2.1))
    · exact ihr ht.2.1 hr

theorem isBST_toList_pairwise [LinearOrder α] {t : LeafTree α} (ht : t.IsBST) :
    t.toList.Pairwise (· < ·) := by
  induction t with
  | leaf a => simp
  | node l r ihl ihr =>
    rw [toList_node, List.pairwise_append]
    refine ⟨ihl ht.1, ihr ht.2.1, fun x hx y hy ↦ ?_⟩
    exact lt_of_le_of_lt (isBST_le_maxLeaf ht.1 hx)
      (lt_of_lt_of_le ht.2.2 (isBST_minLeaf_le ht.2.1 hy))

theorem isBST_toList_nodup [LinearOrder α] {t : LeafTree α} (ht : t.IsBST) :
    t.toList.Nodup :=
  (isBST_toList_pairwise ht).imp ne_of_lt

theorem isBST_subtreeAt [LinearOrder α] {t sub : LeafTree α} (ht : t.IsBST) {u : NodePath}
    (h : t.subtreeAt u = some sub) : sub.IsBST := by
  induction t generalizing u with
  | leaf a =>
    cases u with
    | nil =>
      simp only [subtreeAt_nil, Option.some.injEq] at h
      subst h; exact ht
    | cons _ _ => simp at h
  | node l r ihl ihr =>
    cases u with
    | nil =>
      simp only [subtreeAt_nil, Option.some.injEq] at h
      subst h; exact ht
    | cons d rest =>
      cases d
      · exact ihl ht.1 h
      · exact ihr ht.2.1 h

/-- For any element `a ∈ t.toList`, there is a valid leaf path `u` with
`t.subtreeAt u = some (leaf a)`. -/
theorem exists_leaf_path {t : LeafTree α} {a : α} (ha : a ∈ t.toList) :
    ∃ u : NodePath, t.subtreeAt u = some (leaf a) := by
  induction t with
  | leaf x =>
    simp only [toList_leaf, List.mem_singleton] at ha
    subst ha; exact ⟨[], rfl⟩
  | node l r ihl ihr =>
    simp only [toList_node, List.mem_append] at ha
    rcases ha with hl | hr
    · obtain ⟨u, hu⟩ := ihl hl
      exact ⟨false :: u, hu⟩
    · obtain ⟨u, hu⟩ := ihr hr
      exact ⟨true :: u, hu⟩

/-- Any prefix of a valid path is valid, and its subtree contains the descendant's leaves. -/
theorem subtreeAt_prefix {t sub : LeafTree α} {u v : NodePath}
    (h : t.subtreeAt (u ++ v) = some sub) :
    ∃ anc, t.subtreeAt u = some anc ∧ anc.subtreeAt v = some sub := by
  rw [subtreeAt_append] at h
  cases hu : t.subtreeAt u with
  | none => rw [hu] at h; simp at h
  | some anc =>
    rw [hu] at h
    exact ⟨anc, rfl, h⟩

/-- Two valid paths that are prefix-incomparable have disjoint leaf lists in a BST. -/
theorem disjoint_toList_of_incomparable [LinearOrder α] {t sub₁ sub₂ : LeafTree α}
    (ht : t.IsBST) {u₁ u₂ : NodePath}
    (h₁ : t.subtreeAt u₁ = some sub₁) (h₂ : t.subtreeAt u₂ = some sub₂)
    (h12 : ¬ u₁ <+: u₂) (h21 : ¬ u₂ <+: u₁) :
    ∀ a, a ∈ sub₁.toList → a ∉ sub₂.toList := by
  induction t generalizing u₁ u₂ with
  | leaf x =>
    cases u₁ with
    | nil => exact absurd List.nil_prefix h12
    | cons _ _ => simp at h₁
  | node l r ihl ihr =>
    cases u₁ with
    | nil => exact absurd List.nil_prefix h12
    | cons d₁ r₁ =>
      cases u₂ with
      | nil => exact absurd List.nil_prefix h21
      | cons d₂ r₂ =>
        cases d₁ <;> cases d₂
        · exact ihl ht.1 h₁ h₂
            (fun hp ↦ h12 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))
            (fun hp ↦ h21 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))
        · intro a ha₁ ha₂
          rw [subtreeAt_node_false] at h₁
          rw [subtreeAt_node_true] at h₂
          have h1 := isBST_le_maxLeaf ht.1 (mem_toList_of_subtreeAt h₁ ha₁)
          have h2 := isBST_minLeaf_le ht.2.1 (mem_toList_of_subtreeAt h₂ ha₂)
          exact not_lt_of_ge (le_trans h2 h1) ht.2.2
        · intro a ha₁ ha₂
          rw [subtreeAt_node_true] at h₁
          rw [subtreeAt_node_false] at h₂
          have h1 := isBST_minLeaf_le ht.2.1 (mem_toList_of_subtreeAt h₁ ha₁)
          have h2 := isBST_le_maxLeaf ht.1 (mem_toList_of_subtreeAt h₂ ha₂)
          exact not_lt_of_ge (le_trans h1 h2) ht.2.2
        · exact ihr ht.2.1 h₁ h₂
            (fun hp ↦ h12 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))
            (fun hp ↦ h21 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))

/-! ### Canonical Subsets, Observation 8, and Lemma 5 -/

/-- The canonical subset `P_u` of node `u` in `t` is contained in `I`. -/
@[expose] def SubtreeSubset (t : LeafTree α) (u : NodePath) (I : Set α) : Prop :=
  ∃ sub, t.subtreeAt u = some sub ∧ ∀ a ∈ sub.toList, a ∈ I

/-- Minimal canonical cover membership `u ∈ C(T, I)` (`main.tex:584-586, 796`): `P_u ⊆ I`, and if
`u` has a parent `p`, then `P_p ⊄ I`. -/
@[expose] def InCanonicalCover (t : LeafTree α) (I : Set α) (u : NodePath) : Prop :=
  SubtreeSubset t u I ∧ ∀ p, parentPath? u = some p → ¬ SubtreeSubset t p I

/-- The minimum element `min P_p` of the parent `p` of `u`, or `⊥` (`-∞`) at the root
(`main.tex:795-796`). -/
def parentMin (t : LeafTree α) (u : NodePath) : WithBot α :=
  match parentPath? u with
  | none => ⊥
  | some p =>
    match t.subtreeAt p with
    | none => ⊥
    | some subP => (subP.minLeaf : WithBot α)

/-- The maximum element `max P_p` of the parent `p` of `u`, or `⊤` (`+∞`) at the root. -/
def parentMax (t : LeafTree α) (u : NodePath) : WithTop α :=
  match parentPath? u with
  | none => ⊤
  | some p =>
    match t.subtreeAt p with
    | none => ⊤
    | some subP => (subP.maxLeaf : WithTop α)

theorem subtreeSubset_Ici_iff [LinearOrder α] {t sub : LeafTree α} (ht : t.IsBST)
    {u : NodePath} (hu : t.subtreeAt u = some sub) (q : α) :
    SubtreeSubset t u (Set.Ici q) ↔ q ≤ sub.minLeaf := by
  constructor
  · rintro ⟨sub', hu', hsub⟩
    rw [hu] at hu'; cases hu'
    exact hsub sub.minLeaf sub.minLeaf_mem
  · intro hq
    exact ⟨sub, hu, fun a ha ↦ le_trans hq (isBST_minLeaf_le (isBST_subtreeAt ht hu) ha)⟩

theorem subtreeSubset_Ioi_iff [LinearOrder α] {t sub : LeafTree α} (ht : t.IsBST)
    {u : NodePath} (hu : t.subtreeAt u = some sub) (q : α) :
    SubtreeSubset t u (Set.Ioi q) ↔ q < sub.minLeaf := by
  constructor
  · rintro ⟨sub', hu', hsub⟩
    rw [hu] at hu'; cases hu'
    exact hsub sub.minLeaf sub.minLeaf_mem
  · intro hq
    exact ⟨sub, hu, fun a ha ↦ lt_of_lt_of_le hq (isBST_minLeaf_le (isBST_subtreeAt ht hu) ha)⟩

theorem subtreeSubset_Iic_iff [LinearOrder α] {t sub : LeafTree α} (ht : t.IsBST)
    {u : NodePath} (hu : t.subtreeAt u = some sub) (q : α) :
    SubtreeSubset t u (Set.Iic q) ↔ sub.maxLeaf ≤ q := by
  constructor
  · rintro ⟨sub', hu', hsub⟩
    rw [hu] at hu'; cases hu'
    exact hsub sub.maxLeaf sub.maxLeaf_mem
  · intro hq
    exact ⟨sub, hu, fun a ha ↦ le_trans (isBST_le_maxLeaf (isBST_subtreeAt ht hu) ha) hq⟩

theorem subtreeSubset_Iio_iff [LinearOrder α] {t sub : LeafTree α} (ht : t.IsBST)
    {u : NodePath} (hu : t.subtreeAt u = some sub) (q : α) :
    SubtreeSubset t u (Set.Iio q) ↔ sub.maxLeaf < q := by
  constructor
  · rintro ⟨sub', hu', hsub⟩
    rw [hu] at hu'; cases hu'
    exact hsub sub.maxLeaf sub.maxLeaf_mem
  · intro hq
    exact ⟨sub, hu, fun a ha ↦ lt_of_le_of_lt (isBST_le_maxLeaf (isBST_subtreeAt ht hu) ha) hq⟩

theorem parent_exists_of_subtreeAt {t sub : LeafTree α} {u p : NodePath}
    (hu : t.subtreeAt u = some sub) (hp : parentPath? u = some p) :
    ∃ subP, t.subtreeAt p = some subP := by
  have hne : u ≠ [] := by
    intro hnil; rw [hnil, parentPath?_nil] at hp; exact by cases hp
  have hsplit : u = u.dropLast ++ [u.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hpeq : p = u.dropLast := by
    simp only [parentPath?, List.isEmpty_iff, hne, ↓reduceIte, Option.some.injEq] at hp
    exact hp.symm
  rw [hpeq]
  rw [hsplit] at hu
  obtain ⟨anc, hanc, _⟩ := subtreeAt_prefix hu
  exact ⟨anc, hanc⟩

/-- **Observation 8 (`obs:ancestor_testing`, `main.tex:792-799`)**:
Let `q` be a query point in `α`, `w` a valid node in a BST `T` (`T.subtreeAt w = some sub`), and
`x_p = min P_p` of the parent `p` of `w` (or `⊥` at the root). Then `w ∈ C(T, [q, ∞))` iff
`q ≤ min P_w` and `x_p < q`. -/
theorem observation_ancestor_testing [LinearOrder α] {t sub : LeafTree α} (ht : t.IsBST)
    {w : NodePath} (hw : t.subtreeAt w = some sub) (q : α) :
    InCanonicalCover t (Set.Ici q) w ↔ q ≤ sub.minLeaf ∧ parentMin t w < (q : WithBot α) := by
  simp only [InCanonicalCover, subtreeSubset_Ici_iff ht hw, parentMin]
  cases hp : parentPath? w with
  | none =>
    simp [WithBot.bot_lt_coe]
  | some p =>
    obtain ⟨subP, hsubP⟩ := parent_exists_of_subtreeAt hw hp
    simp only [hsubP, Option.some.injEq, forall_eq', subtreeSubset_Ici_iff ht hsubP,
      WithBot.coe_lt_coe, not_le]

/-- Open-interval right-ray variant of Observation 8 (`obs:ancestor_testing`):
`w ∈ C(T, (q, ∞))` iff `q < min P_w` and `x_p ≤ q`. -/
theorem observation_ancestor_testing_open [LinearOrder α] {t sub : LeafTree α} (ht : t.IsBST)
    {w : NodePath} (hw : t.subtreeAt w = some sub) (q : α) :
    InCanonicalCover t (Set.Ioi q) w ↔ q < sub.minLeaf ∧ parentMin t w ≤ (q : WithBot α) := by
  simp only [InCanonicalCover, subtreeSubset_Ioi_iff ht hw, parentMin]
  cases hp : parentPath? w with
  | none =>
    simp [bot_le]
  | some p =>
    obtain ⟨subP, hsubP⟩ := parent_exists_of_subtreeAt hw hp
    simp only [hsubP, Option.some.injEq, forall_eq', subtreeSubset_Ioi_iff ht hsubP,
      WithBot.coe_le_coe, not_lt]

/-- Symmetric closed left-ray variant of Observation 8: `w ∈ C(T, (-∞, q])` iff
`max P_w ≤ q` and `q < parentMax t w`. -/
theorem observation_ancestor_testing_left [LinearOrder α] {t sub : LeafTree α} (ht : t.IsBST)
    {w : NodePath} (hw : t.subtreeAt w = some sub) (q : α) :
    InCanonicalCover t (Set.Iic q) w ↔ sub.maxLeaf ≤ q ∧ (q : WithTop α) < parentMax t w := by
  simp only [InCanonicalCover, subtreeSubset_Iic_iff ht hw, parentMax]
  cases hp : parentPath? w with
  | none =>
    simp [WithTop.coe_lt_top]
  | some p =>
    obtain ⟨subP, hsubP⟩ := parent_exists_of_subtreeAt hw hp
    simp only [hsubP, Option.some.injEq, forall_eq', subtreeSubset_Iic_iff ht hsubP,
      WithTop.coe_lt_coe, not_le]

/-- Symmetric open left-ray variant of Observation 8: `w ∈ C(T, (-∞, q))` iff
`max P_w < q` and `q ≤ parentMax t w`. -/
theorem observation_ancestor_testing_left_open [LinearOrder α] {t sub : LeafTree α} (ht : t.IsBST)
    {w : NodePath} (hw : t.subtreeAt w = some sub) (q : α) :
    InCanonicalCover t (Set.Iio q) w ↔ sub.maxLeaf < q ∧ (q : WithTop α) ≤ parentMax t w := by
  simp only [InCanonicalCover, subtreeSubset_Iio_iff ht hw, parentMax]
  cases hp : parentPath? w with
  | none =>
    simp [le_top]
  | some p =>
    obtain ⟨subP, hsubP⟩ := parent_exists_of_subtreeAt hw hp
    simp only [hsubP, Option.some.injEq, forall_eq', subtreeSubset_Iio_iff ht hsubP,
      WithTop.coe_le_coe, not_lt]

/-- For any leaf `a ∈ t.toList` lying in `I`, there exists an ancestor `u` of the leaf path of `a`
belonging to the canonical cover `C(T, I)`. -/
theorem exists_canonicalCover_of_mem {t : LeafTree α} {I : Set α} {a : α}
    (ha : a ∈ t.toList) (hI : a ∈ I) :
    ∃ u sub, t.subtreeAt u = some sub ∧ a ∈ sub.toList ∧ InCanonicalCover t I u := by
  obtain ⟨leafU, hleaf⟩ := exists_leaf_path ha
  have hwalk : ∀ k (u : NodePath), u.length = k →
      (∃ sub, t.subtreeAt u = some sub ∧ a ∈ sub.toList) → SubtreeSubset t u I →
      ∃ v subV, t.subtreeAt v = some subV ∧ a ∈ subV.toList ∧ InCanonicalCover t I v := by
    intro k
    induction k with
    | zero =>
      intro u hlen ⟨sub, hu, hasub⟩ hsubI
      have hnil : u = [] := List.eq_nil_of_length_eq_zero hlen
      refine ⟨u, sub, hu, hasub, hsubI, fun p hp ↦ ?_⟩
      rw [hnil, parentPath?_nil] at hp
      exact by cases hp
    | succ k ih =>
      intro u hlen ⟨sub, hu, hasub⟩ hsubI
      have hne : u ≠ [] := by intro h; simp [h] at hlen
      have hsplit : u = u.dropLast ++ [u.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hp : parentPath? u = some u.dropLast := by
        simp [parentPath?, hne]
      by_cases hpar : SubtreeSubset t u.dropLast I
      · obtain ⟨anc, hanc, hchild⟩ := subtreeAt_prefix (hsplit ▸ hu)
        have haanc : a ∈ anc.toList := mem_toList_of_subtreeAt hchild hasub
        exact ih u.dropLast (by simp [hlen]) ⟨anc, hanc, haanc⟩ hpar
      · refine ⟨u, sub, hu, hasub, hsubI, fun p hp' ↦ ?_⟩
        rw [hp] at hp'
        cases hp'
        exact hpar
  refine hwalk leafU.length leafU rfl ⟨leaf a, hleaf, by simp⟩ ⟨leaf a, hleaf, ?_⟩
  intro x hx
  simp only [toList_leaf, List.mem_singleton] at hx
  subst hx; exact hI

/-- **Lemma 5 (`lem:matching_pairs`, `main.tex:571-587`)**:
Given two BSTs `T_B` and `T_R` with leaves `p ∈ T_B` and `q ∈ T_R` satisfying `q < p`, there exist
nodes `b ∈ T_B` and `r ∈ T_R` such that:
- `p ∈ P_b` and `b ∈ C(T_B, [max P_r, ∞))`, and
- `q ∈ P_r` and `r ∈ C(T_R, (-∞, min P_b])`. -/
theorem lemma_matching_pairs [LinearOrder α] {tB tR : LeafTree α}
    (hB : tB.IsBST) (hR : tR.IsBST) {p q : α}
    (hp : p ∈ tB.toList) (hq : q ∈ tR.toList) (hqp : q < p) :
    ∃ (b r : NodePath) (subB subR : LeafTree α),
      tB.subtreeAt b = some subB ∧ tR.subtreeAt r = some subR ∧
      p ∈ subB.toList ∧ q ∈ subR.toList ∧
      InCanonicalCover tB (Set.Ici subR.maxLeaf) b ∧
      InCanonicalCover tR (Set.Iic subB.minLeaf) r := by
  obtain ⟨b, subB, hb, hpB, hcb⟩ :=
    exists_canonicalCover_of_mem hp (show p ∈ Set.Ici q from le_of_lt hqp)
  have hqx : q ≤ subB.minLeaf := (observation_ancestor_testing hB hb q).mp hcb |>.1
  obtain ⟨r, subR, hr, hqR, hcr⟩ :=
    exists_canonicalCover_of_mem hq (show q ∈ Set.Iic subB.minLeaf from hqx)
  have hx'x : subR.maxLeaf ≤ subB.minLeaf :=
    (observation_ancestor_testing_left hR hr subB.minLeaf).mp hcr |>.1
  have hqx' : q ≤ subR.maxLeaf := isBST_le_maxLeaf (isBST_subtreeAt hR hr) hqR
  refine ⟨b, r, subB, subR, hb, hr, hpB, hqR, ?_, hcr⟩
  rw [observation_ancestor_testing hB hb subR.maxLeaf]
  have hparq : parentMin tB b < (q : WithBot α) :=
    (observation_ancestor_testing hB hb q).mp hcb |>.2
  exact ⟨hx'x, lt_of_lt_of_le hparq (WithBot.coe_le_coe.mpr hqx')⟩

/-- Strict open-interval variant of Lemma 5 (`lem:matching_pairs`, matching `q ≤ x' < x ≤ p` in
`main.tex:610`): guarantees `subR.maxLeaf < subB.minLeaf`, so `P_b` and `P_r` are strictly
separated even when `B = R`. -/
theorem lemma_matching_pairs_open [LinearOrder α] {tB tR : LeafTree α}
    (hB : tB.IsBST) (hR : tR.IsBST) {p q : α}
    (hp : p ∈ tB.toList) (hq : q ∈ tR.toList) (hqp : q < p) :
    ∃ (b r : NodePath) (subB subR : LeafTree α),
      tB.subtreeAt b = some subB ∧ tR.subtreeAt r = some subR ∧
      p ∈ subB.toList ∧ q ∈ subR.toList ∧
      q ≤ subR.maxLeaf ∧ subR.maxLeaf < subB.minLeaf ∧ subB.minLeaf ≤ p ∧
      InCanonicalCover tB (Set.Ioi subR.maxLeaf) b ∧
      InCanonicalCover tR (Set.Iio subB.minLeaf) r := by
  obtain ⟨b, subB, hb, hpB, hcb⟩ :=
    exists_canonicalCover_of_mem hp (show p ∈ Set.Ioi q from hqp)
  have hqx : q < subB.minLeaf := (observation_ancestor_testing_open hB hb q).mp hcb |>.1
  obtain ⟨r, subR, hr, hqR, hcr⟩ :=
    exists_canonicalCover_of_mem hq (show q ∈ Set.Iio subB.minLeaf from hqx)
  have hx'x : subR.maxLeaf < subB.minLeaf :=
    (observation_ancestor_testing_left_open hR hr subB.minLeaf).mp hcr |>.1
  have hqx' : q ≤ subR.maxLeaf := isBST_le_maxLeaf (isBST_subtreeAt hR hr) hqR
  have hxp : subB.minLeaf ≤ p := isBST_minLeaf_le (isBST_subtreeAt hB hb) hpB
  refine ⟨b, r, subB, subR, hb, hr, hpB, hqR, hqx', hx'x, hxp, ?_, hcr⟩
  rw [observation_ancestor_testing_open hB hb subR.maxLeaf]
  have hparq : parentMin tB b ≤ (q : WithBot α) :=
    (observation_ancestor_testing_open hB hb q).mp hcb |>.2
  exact ⟨hx'x, le_trans hparq (WithBot.coe_le_coe.mpr hqx')⟩

/-! ### Structural Geometry of One-Sided Canonical Covers -/

/-- Upward-closed sets (including `[q, ∞)` and `(q, ∞)`). -/
@[expose] def IsUpwardClosed [LinearOrder α] (I : Set α) : Prop :=
  ∀ ⦃a b : α⦄, a ∈ I → a < b → b ∈ I

/-- Downward-closed sets (including `(-∞, q]` and `(-∞, q)`). -/
@[expose] def IsDownwardClosed [LinearOrder α] (I : Set α) : Prop :=
  ∀ ⦃a b : α⦄, b ∈ I → a < b → a ∈ I

theorem isUpwardClosed_Ici [LinearOrder α] (q : α) : IsUpwardClosed (Set.Ici q) :=
  fun _ _ ha hab ↦ le_of_lt (lt_of_le_of_lt ha hab)

theorem isUpwardClosed_Ioi [LinearOrder α] (q : α) : IsUpwardClosed (Set.Ioi q) :=
  fun _ _ ha hab ↦ lt_trans ha hab

theorem isDownwardClosed_Iic [LinearOrder α] (q : α) : IsDownwardClosed (Set.Iic q) :=
  fun _ _ hb hab ↦ le_of_lt (lt_of_lt_of_le hab hb)

theorem isDownwardClosed_Iio [LinearOrder α] (q : α) : IsDownwardClosed (Set.Iio q) :=
  fun _ _ hb hab ↦ lt_trans hab hb

private theorem inCanonicalCover_child {l r : LeafTree α} {I : Set α}
    (d : Bool) (rest : NodePath) (hc : InCanonicalCover (node l r) I (d :: rest)) :
    InCanonicalCover (if d then r else l) I rest := by
  obtain ⟨sub, hsub, hsubI⟩ := hc.1
  have hsub' : (if d then r else l).subtreeAt rest = some sub := by
    cases d <;> simpa using hsub
  refine ⟨⟨sub, hsub', hsubI⟩, fun p hp hpar ↦ ?_⟩
  have hrest_ne : rest ≠ [] := by
    intro hr; rw [hr, parentPath?_nil] at hp; exact by cases hp
  simp only [parentPath?, List.isEmpty_iff, hrest_ne, ↓reduceIte, Option.some.injEq] at hp
  have hdp : parentPath? (d :: rest) = some (d :: p) := by
    simp only [parentPath?, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.dropLast_cons_of_ne_nil hrest_ne, hp]
  apply hc.2 (d :: p) hdp
  obtain ⟨sp, hsp, hspI⟩ := hpar
  refine ⟨sp, ?_, hspI⟩
  cases d <;> simpa using hsp

private theorem not_inCanonicalCover_proper_desc {t sub : LeafTree α} {I : Set α}
    {u w : NodePath} (hsub : t.subtreeAt u = some sub)
    (hI : ∀ a ∈ sub.toList, a ∈ I) (hw : w ≠ []) :
    ¬ InCanonicalCover t I (u ++ w) := by
  intro hc
  obtain ⟨subW, hsubW, _⟩ := hc.1
  have hsplit : u ++ w = (u ++ w.dropLast) ++ [w.getLast hw] := by
    rw [List.append_assoc, List.dropLast_append_getLast hw]
  have hpar : parentPath? (u ++ w) = some (u ++ w.dropLast) := by
    rw [hsplit, parentPath?_append_singleton]
  obtain ⟨anc, hanc, _⟩ := subtreeAt_prefix (hsplit ▸ hsubW)
  have hanc' : sub.subtreeAt w.dropLast = some anc := by
    rw [subtreeAt_append, hsub] at hanc
    simpa using hanc
  exact hc.2 (u ++ w.dropLast) hpar ⟨anc, hanc, fun a ha ↦ hI a (mem_toList_of_subtreeAt hanc' ha)⟩

/-- Key structural theorem for upward-closed canonical covers (`[q, ∞)` or `(q, ∞)`):
any two nodes `u, v ∈ C(T, I)` with `u.length ≤ v.length` either coincide, or `u = p ++ [true]`
and `p ++ [false]` is a prefix of `v`. -/
theorem canonicalUpward_structure [LinearOrder α] {t : LeafTree α} (ht : t.IsBST)
    {I : Set α} (hI : IsUpwardClosed I) {u v : NodePath}
    (hu : InCanonicalCover t I u) (hv : InCanonicalCover t I v) (hlen : u.length ≤ v.length) :
    u = v ∨ ∃ p, u = p ++ [true] ∧ (p ++ [false]) <+: v := by
  induction t generalizing u v with
  | leaf a =>
    obtain ⟨_, hu1, _⟩ := hu.1
    obtain ⟨_, hv1, _⟩ := hv.1
    cases u with
    | nil =>
      cases v with
      | nil => exact Or.inl rfl
      | cons _ _ => simp at hv1
    | cons _ _ => simp at hu1
  | node l r ihl ihr =>
    cases u with
    | nil =>
      cases v with
      | nil => exact Or.inl rfl
      | cons d₂ r₂ =>
        obtain ⟨root, hroot, hrootI⟩ := hu.1
        simp only [subtreeAt_nil, Option.some.injEq] at hroot
        subst hroot
        exact absurd hv
          (not_inCanonicalCover_proper_desc (u := []) rfl hrootI (List.cons_ne_nil _ _))
    | cons d₁ r₁ =>
      cases v with
      | nil => simp at hlen
      | cons d₂ r₂ =>
        have hlenr : r₁.length ≤ r₂.length := by simpa using hlen
        have hrAll_of_left : ∀ {w : NodePath}, SubtreeSubset l w I → ∀ a ∈ r.toList, a ∈ I := by
          intro w ⟨subW, hsubW, hsubWI⟩ a ha
          have haL := mem_toList_of_subtreeAt hsubW subW.minLeaf_mem
          have hlt : subW.minLeaf < a :=
            lt_of_le_of_lt (isBST_le_maxLeaf ht.1 haL)
              (lt_of_lt_of_le ht.2.2 (isBST_minLeaf_le ht.2.1 ha))
          exact hI (hsubWI subW.minLeaf subW.minLeaf_mem) hlt
        cases d₁ <;> cases d₂
        · rcases ihl ht.1 (inCanonicalCover_child false r₁ hu)
              (inCanonicalCover_child false r₂ hv) hlenr with rfl | ⟨p, hp1, hp2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨false :: p, by simp [hp1], List.cons_prefix_cons.mpr ⟨rfl, hp2⟩⟩
        · -- u = false :: r₁, v = true :: r₂: since l hits I, all of r is in I.
          have hrAll : ∀ a ∈ r.toList, a ∈ I := hrAll_of_left (inCanonicalCover_child false r₁ hu).1
          cases r₂ with
          | nil =>
            -- Then r₁ = [] as well, so u = [false] and all of l and r are in I.
            have hr₁ : r₁ = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenr)
            subst hr₁
            obtain ⟨subL, hsubL, hsubLI⟩ := hu.1
            simp only [subtreeAt_node_false, subtreeAt_nil, Option.some.injEq] at hsubL
            subst hsubL
            exfalso
            apply hu.2 [] (by simp [parentPath?])
            refine ⟨node l r, rfl, fun a ha ↦ ?_⟩
            rcases List.mem_append.mp ha with haL | haR
            · exact hsubLI a haL
            · exact hrAll a haR
          | cons d₃ r₃ =>
            exfalso
            exact not_inCanonicalCover_proper_desc (u := [true]) (by simp) hrAll
              (List.cons_ne_nil d₃ r₃) hv
        · -- u = true :: r₁, v = false :: r₂: since l hits I (via v), all of r is in I!
          have hrAll : ∀ a ∈ r.toList, a ∈ I := hrAll_of_left (inCanonicalCover_child false r₂ hv).1
          cases r₁ with
          | nil =>
            exact Or.inr ⟨[], rfl, List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩⟩
          | cons d₃ r₃ =>
            exfalso
            exact not_inCanonicalCover_proper_desc (u := [true]) (by simp) hrAll
              (List.cons_ne_nil d₃ r₃) hu
        · rcases ihr ht.2.1 (inCanonicalCover_child true r₁ hu)
              (inCanonicalCover_child true r₂ hv) hlenr with rfl | ⟨p, hp1, hp2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨true :: p, by simp [hp1], List.cons_prefix_cons.mpr ⟨rfl, hp2⟩⟩

/-- Dual structural theorem for downward-closed canonical covers (`(-∞, q]` or `(-∞, q)`):
any two nodes `u, v ∈ C(T, I)` with `u.length ≤ v.length` either coincide, or `u = p ++ [false]`
and `p ++ [true]` is a prefix of `v`. -/
theorem canonicalDownward_structure [LinearOrder α] {t : LeafTree α} (ht : t.IsBST)
    {I : Set α} (hI : IsDownwardClosed I) {u v : NodePath}
    (hu : InCanonicalCover t I u) (hv : InCanonicalCover t I v) (hlen : u.length ≤ v.length) :
    u = v ∨ ∃ p, u = p ++ [false] ∧ (p ++ [true]) <+: v := by
  induction t generalizing u v with
  | leaf a =>
    obtain ⟨_, hu1, _⟩ := hu.1
    obtain ⟨_, hv1, _⟩ := hv.1
    cases u with
    | nil =>
      cases v with
      | nil => exact Or.inl rfl
      | cons _ _ => simp at hv1
    | cons _ _ => simp at hu1
  | node l r ihl ihr =>
    cases u with
    | nil =>
      cases v with
      | nil => exact Or.inl rfl
      | cons d₂ r₂ =>
        obtain ⟨root, hroot, hrootI⟩ := hu.1
        simp only [subtreeAt_nil, Option.some.injEq] at hroot
        subst hroot
        exact absurd hv
          (not_inCanonicalCover_proper_desc (u := []) rfl hrootI (List.cons_ne_nil _ _))
    | cons d₁ r₁ =>
      cases v with
      | nil => simp at hlen
      | cons d₂ r₂ =>
        have hlenr : r₁.length ≤ r₂.length := by simpa using hlen
        have hlAll_of_right : ∀ {w : NodePath}, SubtreeSubset r w I → ∀ a ∈ l.toList, a ∈ I := by
          intro w ⟨subW, hsubW, hsubWI⟩ a ha
          have haR := mem_toList_of_subtreeAt hsubW subW.maxLeaf_mem
          have hlt : a < subW.maxLeaf :=
            lt_of_le_of_lt (isBST_le_maxLeaf ht.1 ha)
              (lt_of_lt_of_le ht.2.2 (isBST_minLeaf_le ht.2.1 haR))
          exact hI (hsubWI subW.maxLeaf subW.maxLeaf_mem) hlt
        cases d₁ <;> cases d₂
        · rcases ihl ht.1 (inCanonicalCover_child false r₁ hu)
              (inCanonicalCover_child false r₂ hv) hlenr with rfl | ⟨p, hp1, hp2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨false :: p, by simp [hp1], List.cons_prefix_cons.mpr ⟨rfl, hp2⟩⟩
        · -- u = false :: r₁, v = true :: r₂: since r hits I, all of l is in I.
          have hlAll : ∀ a ∈ l.toList, a ∈ I := hlAll_of_right (inCanonicalCover_child true r₂ hv).1
          cases r₁ with
          | nil =>
            exact Or.inr ⟨[], rfl, List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩⟩
          | cons d₃ r₃ =>
            exfalso
            exact not_inCanonicalCover_proper_desc (u := [false]) (by simp) hlAll
              (List.cons_ne_nil d₃ r₃) hu
        · -- u = true :: r₁, v = false :: r₂: since r hits I, all of l is in I.
          have hlAll : ∀ a ∈ l.toList, a ∈ I := hlAll_of_right (inCanonicalCover_child true r₁ hu).1
          cases r₂ with
          | nil =>
            have hr₁ : r₁ = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenr)
            subst hr₁
            obtain ⟨subR, hsubR, hsubRI⟩ := hu.1
            simp only [subtreeAt_node_true, subtreeAt_nil, Option.some.injEq] at hsubR
            subst hsubR
            exfalso
            apply hu.2 [] (by simp [parentPath?])
            refine ⟨node l r, rfl, fun a ha ↦ ?_⟩
            rcases List.mem_append.mp ha with haL | haR
            · exact hlAll a haL
            · exact hsubRI a haR
          | cons d₃ r₃ =>
            exfalso
            exact not_inCanonicalCover_proper_desc (u := [false]) (by simp) hlAll
              (List.cons_ne_nil d₃ r₃) hv
        · rcases ihr ht.2.1 (inCanonicalCover_child true r₁ hu)
              (inCanonicalCover_child true r₂ hv) hlenr with rfl | ⟨p, hp1, hp2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨true :: p, by simp [hp1], List.cons_prefix_cons.mpr ⟨rfl, hp2⟩⟩

/-- Nodes in any one-sided (upward- or downward-closed) canonical cover have distinct depths. -/
theorem canonicalOneSided_distinct_depths [LinearOrder α] {t : LeafTree α} (ht : t.IsBST)
    {I : Set α} (hI : IsUpwardClosed I ∨ IsDownwardClosed I)
    {u v : NodePath} (hu : InCanonicalCover t I u) (hv : InCanonicalCover t I v)
    (hlen : u.length = v.length) : u = v := by
  rcases hI with hup | hdn
  · rcases canonicalUpward_structure ht hup hu hv (le_of_eq hlen) with rfl | ⟨p, hp1, hp2⟩
    · rfl
    · have hveq : v = p ++ [false] := by
        rcases hp2 with ⟨w, hw⟩
        have hw0 : w.length = 0 := by
          have := congrArg List.length hw
          rw [hp1] at hlen
          simp only [List.length_append, List.length_singleton] at this hlen
          omega
        rw [List.eq_nil_of_length_eq_zero hw0, List.append_nil] at hw
        exact hw.symm
      -- Now u = p ++ [true] and v = p ++ [false] are siblings in C(T, I), so parent p ⊆ I!
      obtain ⟨subU, hsubU, hsubUI⟩ := hu.1
      obtain ⟨subV, hsubV, hsubVI⟩ := hv.1
      obtain ⟨subP, hsubP⟩ := parent_exists_of_subtreeAt hsubU
        (by rw [hp1, parentPath?_append_singleton])
      exfalso
      apply hu.2 p (by rw [hp1, parentPath?_append_singleton])
      cases subP with
      | leaf a =>
        rw [hp1, subtreeAt_append, hsubP] at hsubU; simp at hsubU
      | node l r =>
        rw [hp1, subtreeAt_append, hsubP] at hsubU
        rw [hveq, subtreeAt_append, hsubP] at hsubV
        simp only [Option.bind_some, subtreeAt_node_true, subtreeAt_node_false,
          subtreeAt_nil, Option.some.injEq] at hsubU hsubV
        subst hsubU; subst hsubV
        refine ⟨node l r, hsubP, fun a ha ↦ ?_⟩
        rcases List.mem_append.mp ha with haL | haR
        · exact hsubVI a haL
        · exact hsubUI a haR
  · rcases canonicalDownward_structure ht hdn hu hv (le_of_eq hlen) with rfl | ⟨p, hp1, hp2⟩
    · rfl
    · have hveq : v = p ++ [true] := by
        rcases hp2 with ⟨w, hw⟩
        have hw0 : w.length = 0 := by
          have := congrArg List.length hw
          rw [hp1] at hlen
          simp only [List.length_append, List.length_singleton] at this hlen
          omega
        rw [List.eq_nil_of_length_eq_zero hw0, List.append_nil] at hw
        exact hw.symm
      obtain ⟨subU, hsubU, hsubUI⟩ := hu.1
      obtain ⟨subV, hsubV, hsubVI⟩ := hv.1
      obtain ⟨subP, hsubP⟩ := parent_exists_of_subtreeAt hsubU
        (by rw [hp1, parentPath?_append_singleton])
      exfalso
      apply hu.2 p (by rw [hp1, parentPath?_append_singleton])
      cases subP with
      | leaf a =>
        rw [hp1, subtreeAt_append, hsubP] at hsubU; simp at hsubU
      | node l r =>
        rw [hp1, subtreeAt_append, hsubP] at hsubU
        rw [hveq, subtreeAt_append, hsubP] at hsubV
        simp only [Option.bind_some, subtreeAt_node_true, subtreeAt_node_false,
          subtreeAt_nil, Option.some.injEq] at hsubU hsubV
        subst hsubU; subst hsubV
        refine ⟨node l r, hsubP, fun a ha ↦ ?_⟩
        rcases List.mem_append.mp ha with haL | haR
        · exact hsubUI a haL
        · exact hsubVI a haR

/-- The finite set of canonical cover nodes `C(T, I)` in `t`. -/
noncomputable def canonicalCoverFinset (t : LeafTree α) (I : Set α) : Finset NodePath := by
  classical
  exact t.paths.toFinset.filter (fun u ↦ InCanonicalCover t I u)

theorem mem_canonicalCoverFinset_iff (t : LeafTree α) (I : Set α) (u : NodePath) :
    u ∈ t.canonicalCoverFinset I ↔ InCanonicalCover t I u := by
  classical
  simp only [canonicalCoverFinset, Finset.mem_filter, List.mem_toFinset, mem_paths_iff,
    and_iff_right_iff_imp]
  intro hc
  obtain ⟨sub, hsub, _⟩ := hc.1
  simp [hsub]

/-- Every one-sided canonical cover `C(T, I)` has cardinality at most `t.height`. -/
theorem canonicalCover_card_le_height [LinearOrder α] {t : LeafTree α} (ht : t.IsBST)
    {I : Set α} (hI : IsUpwardClosed I ∨ IsDownwardClosed I) :
    (t.canonicalCoverFinset I).card ≤ t.height := by
  have hinj : Set.InjOn List.length (t.canonicalCoverFinset I : Set NodePath) := by
    intro u₁ hu₁ u₂ hu₂ hlen
    rw [Finset.mem_coe, mem_canonicalCoverFinset_iff] at hu₁ hu₂
    exact canonicalOneSided_distinct_depths ht hI hu₁ hu₂ hlen
  have himg : (t.canonicalCoverFinset I).image List.length ⊆ Finset.range t.height := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨u, hu, rfl⟩
    rw [mem_canonicalCoverFinset_iff] at hu
    obtain ⟨sub, hsub, _⟩ := hu.1
    have h1 := depth_lt_height hsub
    have h2 := sub.one_le_height
    exact Finset.mem_range.mpr (by omega)
  calc
    (t.canonicalCoverFinset I).card = ((t.canonicalCoverFinset I).image List.length).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range t.height).card := Finset.card_le_card himg
    _ = t.height := Finset.card_range t.height

/-! ### General `BB[α]` Weight-Balanced Trees -/

/-- The `BB[α]` weight-balance invariant: at every internal node `node l r`, both subtrees carry
at least an `α_bal` fraction of the leaves (`main.tex:419-420, 1012-1016`). -/
def IsBBAlpha (α_bal : ℝ) : LeafTree α → Prop
  | .leaf _ => True
  | .node l r =>
    l.IsBBAlpha α_bal ∧ r.IsBBAlpha α_bal ∧
    α_bal * ((l.leafCount + r.leafCount : ℕ) : ℝ) ≤ (l.leafCount : ℝ) ∧
    α_bal * ((l.leafCount + r.leafCount : ℕ) : ℝ) ≤ (r.leafCount : ℝ)

@[simp]
theorem isBBAlpha_leaf (α_bal : ℝ) (a : α) : (leaf a).IsBBAlpha α_bal := trivial

theorem isBBAlpha_node_iff (α_bal : ℝ) (l r : LeafTree α) :
    (node l r).IsBBAlpha α_bal ↔
      l.IsBBAlpha α_bal ∧ r.IsBBAlpha α_bal ∧
      α_bal * ((l.leafCount + r.leafCount : ℕ) : ℝ) ≤ (l.leafCount : ℝ) ∧
      α_bal * ((l.leafCount + r.leafCount : ℕ) : ℝ) ≤ (r.leafCount : ℝ) := Iff.rfl

theorem isBBAlpha_subtreeAt {α_bal : ℝ} {t sub : LeafTree α} (hb : t.IsBBAlpha α_bal)
    {u : NodePath} (h : t.subtreeAt u = some sub) : sub.IsBBAlpha α_bal := by
  induction t generalizing u with
  | leaf a =>
    cases u with
    | nil =>
      simp only [subtreeAt_nil, Option.some.injEq] at h
      subst h; exact hb
    | cons _ _ => simp at h
  | node l r ihl ihr =>
    cases u with
    | nil =>
      simp only [subtreeAt_nil, Option.some.injEq] at h
      subst h; exact hb
    | cons d rest =>
      cases d
      · exact ihl hb.1 h
      · exact ihr hb.2.1 h

/-- Any `BB[α]` tree of height `h` has at least `c^(h - 1)` leaves where `c = 1 / (1 - α)`
(`main.tex:1013-1016`). -/
theorem pow_height_le_leafCount {α_bal : ℝ} (hα1 : α_bal < 1)
    {t : LeafTree α} (hb : t.IsBBAlpha α_bal) :
    (1 / (1 - α_bal)) ^ (t.height - 1) ≤ (t.leafCount : ℝ) := by
  have h1m : 0 < 1 - α_bal := by linarith
  have hc_pos : 0 < 1 / (1 - α_bal) := by positivity
  induction t with
  | leaf a => simp
  | node l r ihl ihr =>
    have hL := ihl hb.1
    have hR := ihr hb.2.1
    have hstepL : (1 / (1 - α_bal)) * (l.leafCount : ℝ) ≤ (l.leafCount + r.leafCount : ℕ) := by
      rw [one_div, inv_mul_le_iff₀ h1m]
      have := hb.2.2.2; push_cast at this ⊢; linarith
    have hstepR : (1 / (1 - α_bal)) * (r.leafCount : ℝ) ≤ (l.leafCount + r.leafCount : ℕ) := by
      rw [one_div, inv_mul_le_iff₀ h1m]
      have := hb.2.2.1; push_cast at this ⊢; linarith
    have hhl : 1 ≤ l.height := l.one_le_height
    have hhr : 1 ≤ r.height := r.one_le_height
    simp only [height_node, leafCount_node, Nat.add_sub_cancel_left]
    rcases le_total l.height r.height with hlr | hrl
    · rw [max_eq_right hlr]
      have hpow : (1 / (1 - α_bal)) ^ r.height =
          (1 / (1 - α_bal)) * (1 / (1 - α_bal)) ^ (r.height - 1) := by
        conv_lhs => rw [show r.height = (r.height - 1) + 1 by omega, pow_succ']
      rw [hpow]
      exact le_trans (mul_le_mul_of_nonneg_left hR (le_of_lt hc_pos)) hstepR
    · rw [max_eq_left hrl]
      have hpow : (1 / (1 - α_bal)) ^ l.height =
          (1 / (1 - α_bal)) * (1 / (1 - α_bal)) ^ (l.height - 1) := by
        conv_lhs => rw [show l.height = (l.height - 1) + 1 by omega, pow_succ']
      rw [hpow]
      exact le_trans (mul_le_mul_of_nonneg_left hL (le_of_lt hc_pos)) hstepL

/-- Any binary tree has at most `2^(t.height - 1)` leaves. -/
theorem leafCount_le_two_pow_height (t : LeafTree α) :
    t.leafCount ≤ 2 ^ (t.height - 1) := by
  induction t with
  | leaf a => simp
  | node l r ihl ihr =>
    have hhl := l.one_le_height
    have hhr := r.one_le_height
    simp only [leafCount_node, height_node, Nat.add_sub_cancel_left]
    have h1 : 2 ^ (l.height - 1) ≤ 2 ^ (max l.height r.height - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (r.height - 1) ≤ 2 ^ (max l.height r.height - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ max l.height r.height = 2 * 2 ^ (max l.height r.height - 1) := by
      conv_lhs => rw [show max l.height r.height = (max l.height r.height - 1) + 1 by omega,
        pow_succ']
    omega

/-- The finite set of nodes in `t` of exact height `h`. -/
noncomputable def nodesAtHeight (t : LeafTree α) (h : ℕ) : Finset NodePath := by
  classical
  exact t.paths.toFinset.filter (fun u ↦ ∃ sub, t.subtreeAt u = some sub ∧ sub.height = h)

theorem mem_nodesAtHeight_iff (t : LeafTree α) (h : ℕ) (u : NodePath) :
    u ∈ t.nodesAtHeight h ↔ ∃ sub, t.subtreeAt u = some sub ∧ sub.height = h := by
  classical
  simp only [nodesAtHeight, Finset.mem_filter, List.mem_toFinset, mem_paths_iff,
    and_iff_right_iff_imp]; rintro ⟨s, hs, _⟩; simp [hs]

/-- Nodes of the same exact height in `t` are pairwise prefix-incomparable. -/
theorem incomparable_of_same_height {t sub₁ sub₂ : LeafTree α} {u₁ u₂ : NodePath}
    (h₁ : t.subtreeAt u₁ = some sub₁) (h₂ : t.subtreeAt u₂ = some sub₂)
    (heq : sub₁.height = sub₂.height) (hne : u₁ ≠ u₂) :
    ¬ u₁ <+: u₂ ∧ ¬ u₂ <+: u₁ := by
  constructor
  · rintro ⟨w, rfl⟩
    have hwne : w ≠ [] := by intro hw; subst hw; simp at hne
    rw [subtreeAt_append, h₁] at h₂
    simp only [Option.bind_some] at h₂
    have hlt := depth_lt_height h₂
    have hwpos : 1 ≤ w.length := List.length_pos_iff.mpr hwne
    omega
  · rintro ⟨w, rfl⟩
    have hwne : w ≠ [] := by intro hw; subst hw; simp at hne
    rw [subtreeAt_append, h₂] at h₁
    simp only [Option.bind_some] at h₁
    have hlt := depth_lt_height h₁
    have hwpos : 1 ≤ w.length := List.length_pos_iff.mpr hwne
    omega

/-- The sum of `leafCount` over any set of pairwise prefix-incomparable valid nodes is at most
`t.leafCount`. -/
theorem sum_leafCount_le_of_antichain {t : LeafTree α} {S : Finset NodePath}
    (hval : ∀ u ∈ S, (t.subtreeAt u).isSome)
    (hanti : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ → ¬ u₁ <+: u₂) :
    (∑ u ∈ S, match t.subtreeAt u with | some sub => sub.leafCount | none => 0) ≤
      t.leafCount := by
  induction t generalizing S with
  | leaf a =>
    by_cases hnil : ([] : NodePath) ∈ S
    · have hS : S = {[]} := by
        ext u; simp only [Finset.mem_singleton]
        constructor
        · intro hu
          have hv := hval u hu
          cases u with
          | nil => rfl
          | cons _ _ => simp at hv
        · rintro rfl; exact hnil
      subst hS; simp
    · have hS : S = ∅ := by
        ext u; simp only [Finset.notMem_empty, iff_false]
        intro hu
        have hv := hval u hu
        cases u with
        | nil => exact hnil hu
        | cons _ _ => simp at hv
      subst hS; simp
  | node l r ihl ihr =>
    by_cases hnil : ([] : NodePath) ∈ S
    · have hS : S = {[]} := by
        ext u; simp only [Finset.mem_singleton]
        constructor
        · intro hu
          by_contra hne
          exact hanti [] hnil u hu (Ne.symm hne) List.nil_prefix
        · rintro rfl; exact hnil
      subst hS; simp
    · classical
      let SL : Finset NodePath := (S.filter (fun u ↦ u.head? = some false)).image List.tail
      let SR : Finset NodePath := (S.filter (fun u ↦ u.head? = some true)).image List.tail
      have hSL_val : ∀ u ∈ SL, (l.subtreeAt u).isSome := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
        rcases Finset.mem_filter.mp hv with ⟨hv1, hv2⟩
        cases v with
        | nil => simp at hv2
        | cons d rest =>
          simp only [List.head?_cons, Option.some.injEq] at hv2
          subst hv2
          simpa using hval (false :: rest) hv1
      have hSR_val : ∀ u ∈ SR, (r.subtreeAt u).isSome := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
        rcases Finset.mem_filter.mp hv with ⟨hv1, hv2⟩
        cases v with
        | nil => simp at hv2
        | cons d rest =>
          simp only [List.head?_cons, Option.some.injEq] at hv2
          subst hv2
          simpa using hval (true :: rest) hv1
      have hSL_anti : ∀ u₁ ∈ SL, ∀ u₂ ∈ SL, u₁ ≠ u₂ → ¬ u₁ <+: u₂ := by
        intro u₁ hu₁ u₂ hu₂ hne hp
        rcases Finset.mem_image.mp hu₁ with ⟨v₁, hv₁, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨v₂, hv₂, rfl⟩
        rcases Finset.mem_filter.mp hv₁ with ⟨hv₁a, hv₁b⟩
        rcases Finset.mem_filter.mp hv₂ with ⟨hv₂a, hv₂b⟩
        cases v₁ with
        | nil => simp at hv₁b
        | cons d₁ r₁ =>
          cases v₂ with
          | nil => simp at hv₂b
          | cons d₂ r₂ =>
            simp only [List.head?_cons, Option.some.injEq] at hv₁b hv₂b
            subst hv₁b; subst hv₂b
            exact hanti (false :: r₁) hv₁a (false :: r₂) hv₂a
              (fun h ↦ hne (List.cons.inj h).2) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
      have hSR_anti : ∀ u₁ ∈ SR, ∀ u₂ ∈ SR, u₁ ≠ u₂ → ¬ u₁ <+: u₂ := by
        intro u₁ hu₁ u₂ hu₂ hne hp
        rcases Finset.mem_image.mp hu₁ with ⟨v₁, hv₁, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨v₂, hv₂, rfl⟩
        rcases Finset.mem_filter.mp hv₁ with ⟨hv₁a, hv₁b⟩
        rcases Finset.mem_filter.mp hv₂ with ⟨hv₂a, hv₂b⟩
        cases v₁ with
        | nil => simp at hv₁b
        | cons d₁ r₁ =>
          cases v₂ with
          | nil => simp at hv₂b
          | cons d₂ r₂ =>
            simp only [List.head?_cons, Option.some.injEq] at hv₁b hv₂b
            subst hv₁b; subst hv₂b
            exact hanti (true :: r₁) hv₁a (true :: r₂) hv₂a
              (fun h ↦ hne (List.cons.inj h).2) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
      have hpart : S = S.filter (fun u ↦ u.head? = some false) ∪
          S.filter (fun u ↦ u.head? = some true) := by
        ext u
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hu
          cases u with
          | nil => exact absurd hu hnil
          | cons d rest => cases d <;> simp [hu]
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      have hdisj : Disjoint (S.filter (fun u ↦ u.head? = some false))
          (S.filter (fun u ↦ u.head? = some true)) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        rcases Finset.mem_filter.mp h1 with ⟨_, h1b⟩
        rcases Finset.mem_filter.mp h2 with ⟨_, h2b⟩
        rw [h1b] at h2b
        exact Bool.noConfusion (Option.some.inj h2b)
      have hsumL : (∑ u ∈ S.filter (fun u ↦ u.head? = some false),
            match (node l r).subtreeAt u with | some sub => sub.leafCount | none => 0) =
          ∑ u ∈ SL, match l.subtreeAt u with | some sub => sub.leafCount | none => 0 := by
        symm
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨_, hv2⟩
          cases v with
          | nil => simp at hv2
          | cons d rest =>
            simp only [List.head?_cons, Option.some.injEq] at hv2
            subst hv2; rfl
        · intro v₁ hv₁ v₂ hv₂ htail
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hv₁) with ⟨_, hv₁b⟩
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hv₂) with ⟨_, hv₂b⟩
          cases v₁ with
          | nil => simp at hv₁b
          | cons d₁ r₁ =>
            cases v₂ with
            | nil => simp at hv₂b
            | cons d₂ r₂ =>
              simp only [List.head?_cons, Option.some.injEq] at hv₁b hv₂b
              subst hv₁b; subst hv₂b
              simp only [List.tail_cons] at htail
              subst htail; rfl
      have hsumR : (∑ u ∈ S.filter (fun u ↦ u.head? = some true),
            match (node l r).subtreeAt u with | some sub => sub.leafCount | none => 0) =
          ∑ u ∈ SR, match r.subtreeAt u with | some sub => sub.leafCount | none => 0 := by
        symm
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨_, hv2⟩
          cases v with
          | nil => simp at hv2
          | cons d rest =>
            simp only [List.head?_cons, Option.some.injEq] at hv2
            subst hv2; rfl
        · intro v₁ hv₁ v₂ hv₂ htail
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hv₁) with ⟨_, hv₁b⟩
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hv₂) with ⟨_, hv₂b⟩
          cases v₁ with
          | nil => simp at hv₁b
          | cons d₁ r₁ =>
            cases v₂ with
            | nil => simp at hv₂b
            | cons d₂ r₂ =>
              simp only [List.head?_cons, Option.some.injEq] at hv₁b hv₂b
              subst hv₁b; subst hv₂b
              simp only [List.tail_cons] at htail
              subst htail; rfl
      rw [hpart, Finset.sum_union hdisj, hsumL, hsumR, leafCount_node]
      exact Nat.add_le_add (ihl hSL_val hSL_anti) (ihr hSR_val hSR_anti)

/-- **BB[α] nodes-at-height bound (`main.tex:1013-1016`)**:
In a `BB[α]` tree `t` with `c = 1 / (1 - α)`, the number of nodes of exact 1-indexed height `h ≥ 1`
satisfies `|(nodesAtHeight t h)| * c^(h - 1) ≤ |t|`. -/
theorem nodesAtHeight_card_le {α_bal : ℝ} (hα1 : α_bal < 1)
    {t : LeafTree α} (hb : t.IsBBAlpha α_bal) (h : ℕ) :
    ((t.nodesAtHeight h).card : ℝ) * (1 / (1 - α_bal)) ^ (h - 1) ≤ (t.leafCount : ℝ) := by
  have hval : ∀ u ∈ t.nodesAtHeight h, (t.subtreeAt u).isSome := by
    intro u hu
    classical
    simp only [nodesAtHeight, Finset.mem_filter] at hu
    obtain ⟨sub, hsub, _⟩ := hu.2
    simp [hsub]
  have hanti : ∀ u₁ ∈ t.nodesAtHeight h, ∀ u₂ ∈ t.nodesAtHeight h, u₁ ≠ u₂ → ¬ u₁ <+: u₂ := by
    intro u₁ hu₁ u₂ hu₂ hne
    classical
    simp only [nodesAtHeight, Finset.mem_filter] at hu₁ hu₂
    obtain ⟨sub₁, hsub₁, hh₁⟩ := hu₁.2
    obtain ⟨sub₂, hsub₂, hh₂⟩ := hu₂.2
    exact (incomparable_of_same_height hsub₁ hsub₂ (hh₁.trans hh₂.symm) hne).1
  have hsum := sum_leafCount_le_of_antichain hval hanti
  set c : ℝ := 1 / (1 - α_bal)
  have hterm : ∀ u ∈ t.nodesAtHeight h,
      c ^ (h - 1) ≤
        ((match t.subtreeAt u with | some sub => sub.leafCount | none => 0 : ℕ) : ℝ) := by
    intro u hu
    classical
    simp only [nodesAtHeight, Finset.mem_filter] at hu
    obtain ⟨sub, hsub, hsh⟩ := hu.2
    rw [hsub, ← hsh]
    dsimp only
    exact pow_height_le_leafCount hα1 (isBBAlpha_subtreeAt hb hsub)
  have hcast : ∀ (S : Finset NodePath) (f : NodePath → ℕ),
      (∑ u ∈ S, (f u : ℝ)) = ((∑ u ∈ S, f u : ℕ) : ℝ) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  calc
    ((t.nodesAtHeight h).card : ℝ) * c ^ (h - 1)
        = ∑ _u ∈ t.nodesAtHeight h, c ^ (h - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ t.nodesAtHeight h,
          ((match t.subtreeAt u with | some sub => sub.leafCount | none => 0 : ℕ) : ℝ) :=
        Finset.sum_le_sum hterm
    _ = ((∑ u ∈ t.nodesAtHeight h,
          match t.subtreeAt u with | some sub => sub.leafCount | none => 0 : ℕ) : ℝ) :=
        hcast _ _
    _ ≤ (t.leafCount : ℝ) := by exact_mod_cast hsum

/-- Geometric decay of subtree sizes along any one-sided canonical cover in a `BB[α]` tree
(`main.tex:1052`): if `v₀, v₁, ..., v_r ∈ C(T, I)` are ordered by strictly increasing depth with
`|P_{v_i}| ≤ k`, then `|P_{v_i}| ≤ (k / α) * (1 - α)^i` for all `i`. -/
theorem canonicalCover_sizes_geometric [LinearOrder α] {α_bal : ℝ} (hα0 : 0 < α_bal)
    (hα1 : α_bal < 1) {t : LeafTree α} (ht : t.IsBST) (hb : t.IsBBAlpha α_bal)
    {I : Set α} (hI : IsUpwardClosed I ∨ IsDownwardClosed I)
    {vs : List NodePath}
    (hmem : ∀ v ∈ vs, InCanonicalCover t I v)
    (hsorted : vs.Pairwise (fun u v ↦ u.length < v.length))
    {k : ℕ} (hk0 : ∀ v ∈ vs, ∃ sub, t.subtreeAt v = some sub ∧ sub.leafCount ≤ k) :
    ∀ i (hi : i < vs.length) (sub : LeafTree α),
      t.subtreeAt (vs[i]) = some sub →
      (sub.leafCount : ℝ) ≤ (k : ℝ) / α_bal * (1 - α_bal) ^ i := by
  have h1m_pos : 0 < 1 - α_bal := by linarith
  have hdesc : ∀ {u v : NodePath}, InCanonicalCover t I u → InCanonicalCover t I v →
      u.length < v.length →
      ∃ p d, u = p ++ [d] ∧ (p ++ [!d]) <+: v := by
    intro u v hu hv hlt
    rcases hI with hup | hdn
    · rcases canonicalUpward_structure ht hup hu hv (le_of_lt hlt) with rfl | ⟨p, hp1, hp2⟩
      · exact absurd hlt (lt_irrefl _)
      · exact ⟨p, true, hp1, hp2⟩
    · rcases canonicalDownward_structure ht hdn hu hv (le_of_lt hlt) with rfl | ⟨p, hp1, hp2⟩
      · exact absurd hlt (lt_irrefl _)
      · exact ⟨p, false, hp1, hp2⟩
  have hchain : ∀ i (hi : i < vs.length),
      (i = 0 → ∀ sub, t.subtreeAt (vs[i]) = some sub →
        (sub.leafCount : ℝ) ≤ (k : ℝ) / α_bal) ∧
      (∀ (p : NodePath) (d : Bool) (subP : LeafTree α),
        vs[i] = p ++ [d] → t.subtreeAt p = some subP →
        (subP.leafCount : ℝ) ≤ (k : ℝ) / α_bal * (1 - α_bal) ^ i) := by
    intro i
    induction i with
    | zero =>
      intro hi
      obtain ⟨sub0, hsub0, hle0⟩ := hk0 (vs[0]) (List.getElem_mem hi)
      constructor
      · intro _ sub hsub
        rw [hsub0] at hsub; cases hsub
        have h1 : (sub0.leafCount : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle0
        have h2 : (k : ℝ) ≤ (k : ℝ) / α_bal := by
          rw [le_div_iff₀ hα0]
          nlinarith
        exact le_trans h1 h2
      · intro p d subP heq hsubP
        have hch : subP.subtreeAt [d] = some sub0 := by
          rw [heq, subtreeAt_append, hsubP] at hsub0
          simpa using hsub0
        cases subP with
        | leaf a => simp at hch
        | node l r =>
          have hbP := isBBAlpha_subtreeAt hb hsubP
          have hle_k : (sub0.leafCount : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle0
          simp only [pow_zero, mul_one]
          rw [le_div_iff₀ hα0]
          cases d
          · simp only [subtreeAt_node_false, subtreeAt_nil, Option.some.injEq] at hch
            subst hch
            exact le_trans (by simpa [mul_comm] using hbP.2.2.1) hle_k
          · simp only [subtreeAt_node_true, subtreeAt_nil, Option.some.injEq] at hch
            subst hch
            exact le_trans (by simpa [mul_comm] using hbP.2.2.2) hle_k
    | succ i ih =>
      intro hi
      have hi' : i < vs.length := by omega
      have hlt : (vs[i]).length < (vs[i + 1]).length :=
        (List.pairwise_iff_getElem.mp hsorted) i (i + 1) hi' hi (by omega)
      obtain ⟨p₀, d₀, heq₀, hpref⟩ :=
        hdesc (hmem _ (List.getElem_mem hi')) (hmem _ (List.getElem_mem hi)) hlt
      obtain ⟨sub_i, hsub_i, _⟩ := hk0 (vs[i]) (List.getElem_mem hi')
      obtain ⟨subP₀, hsubP₀, hch₀⟩ := subtreeAt_prefix (heq₀ ▸ hsub_i)
      have hP₀_bound := (ih hi').2 p₀ d₀ subP₀ heq₀ hsubP₀
      constructor
      · intro h0; omega
      · intro p d subP heq hsubP
        have hpref_p : (p₀ ++ [!d₀]) <+: p := by
          rcases hpref with ⟨w, hw⟩
          cases w with
          | nil =>
            have hlen_eq : (vs[i + 1]).length = (vs[i]).length := by
              rw [← hw, heq₀]; simp
            omega
          | cons d' rest =>
            have hne' : (d' :: rest) ≠ [] := List.cons_ne_nil _ _
            have hsplit : p₀ ++ [!d₀] ++ (d' :: rest) =
                (p₀ ++ [!d₀] ++ (d' :: rest).dropLast) ++ [(d' :: rest).getLast hne'] := by
              rw [List.append_assoc (p₀ ++ [!d₀]), List.dropLast_append_getLast hne']
            rw [heq] at hw
            have hpeq : p = p₀ ++ [!d₀] ++ (d' :: rest).dropLast := by
              have h1 := congrArg List.dropLast (hw.symm.trans hsplit)
              simpa only [List.dropLast_concat] using h1
            exact ⟨(d' :: rest).dropLast, hpeq.symm⟩
        cases subP₀ with
        | leaf a => simp at hch₀
        | node l r =>
          have hbP₀ := isBBAlpha_subtreeAt hb hsubP₀
          have hsib : t.subtreeAt (p₀ ++ [!d₀]) = some (if d₀ then l else r) := by
            rw [subtreeAt_append, hsubP₀]
            cases d₀ <;> simp
          have hle_sib : subP.leafCount ≤ (if d₀ then l else r).leafCount :=
            leafCount_le_of_prefix hsib hsubP hpref_p
          have hsib_le : ((if d₀ then l else r).leafCount : ℝ) ≤
              (1 - α_bal) * ((l.leafCount + r.leafCount : ℕ) : ℝ) := by
            cases d₀
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have := hbP₀.2.2.1; push_cast at this ⊢; linarith
            · simp only [↓reduceIte]
              have := hbP₀.2.2.2; push_cast at this ⊢; linarith
          calc
            (subP.leafCount : ℝ) ≤ ((if d₀ then l else r).leafCount : ℝ) := by
              exact_mod_cast hle_sib
            _ ≤ (1 - α_bal) * ((node l r).leafCount : ℝ) := hsib_le
            _ ≤ (1 - α_bal) * ((k : ℝ) / α_bal * (1 - α_bal) ^ i) :=
              mul_le_mul_of_nonneg_left hP₀_bound (le_of_lt h1m_pos)
            _ = (k : ℝ) / α_bal * (1 - α_bal) ^ (i + 1) := by rw [pow_succ]; ring
  intro i hi sub hsub
  cases i with
  | zero =>
    simpa using (hchain 0 hi).1 rfl sub hsub
  | succ i' =>
    have hi0 : 0 < vs.length := by omega
    have hlt : (vs[0]).length < (vs[i' + 1]).length :=
      (List.pairwise_iff_getElem.mp hsorted) 0 (i' + 1) hi0 hi (by omega)
    have hne : vs[i' + 1] ≠ [] := by intro h; simp [h] at hlt
    have hsplit : vs[i' + 1] = (vs[i' + 1]).dropLast ++ [(vs[i' + 1]).getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    obtain ⟨subP, hsubP, _⟩ := subtreeAt_prefix (hsplit ▸ hsub)
    have hleP : sub.leafCount ≤ subP.leafCount :=
      leafCount_le_of_prefix hsubP hsub ⟨[(vs[i' + 1]).getLast hne], hsplit.symm⟩
    exact le_trans (by exact_mod_cast hleP)
      ((hchain (i' + 1) hi).2 (vs[i' + 1]).dropLast ((vs[i' + 1]).getLast hne) subP hsplit hsubP)

end LeafTree

end Papers.arxiv_1706_10195
