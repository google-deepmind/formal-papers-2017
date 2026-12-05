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

public import Papers.arxiv_1706_10195.KineticDetection
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Augmented `BB[1/4]` Trees and Layer 1–2 Dynamic Updates

Formalizes the generic augmented `BB[1/4]` tree (`AugTree`) with rotation-driven rebuilds
(`fig:rotation`, `main.tex:734-766`), concrete 2-layer and 3-layer `BB[1/4]` range trees
(`Layer2Tree`, `Layer3Tree`), the three-layer Mehlhorn rebalancing potential (`potential2D`,
`potential3D`), and the Layer-1 (`γ`) and Layer-2 (`y`) dynamic insert/delete operations used by
`KineticUpdates.lean` for Castermans, Speckmann, Staals, and Verbeek, *Agglomerative Clustering of
Growing Squares* (`arXiv:1706.10195`).

## Main definitions

- `Papers.«arxiv-1706.10195».axisKey`, `squareLinearOrder`: total lexicographic order on
  `GrowingSquare` respecting axis `0` (`x`), `1` (`y`), or `2` (`γ = x - y`).
- `Papers.«arxiv-1706.10195».AugTree`, `AugTree.buildAugBalanced`, `AugTree.rebalanceAug`:
  generic augmented `BB[1/4]` leaf tree and single/double rotation preserving associated structures.
- `Papers.«arxiv-1706.10195».Layer1Tree`, `Layer2Tree`, `Layer3Tree`,
  `Layer3Tree.toKineticRangeTree3D`, `buildBalancedLayer2`, `buildBalancedLayer3`.
- `Papers.«arxiv-1706.10195».DynamicStepResult`, `potential2D`, `potential3D`,
  `insertLayer1`, `deleteLayer1`, `insertLayer2`, `deleteLayer2`.

## Main results

- `AugTree.rebalanceAug_skeleton`, `AugTree.rebalanceAug_sumAssocPot_le`,
  `AugTree.rebalanceAug_isValidAssoc`.
- `Layer3Tree.toKineticRangeTree3D_isValid`, `buildBalancedLayer3_isValid`,
  `buildBalancedLayer3_potential3D_zero`.
- `insertLayer2_spec`, `deleteLayer2_spec`: `O(log^2 n)` amortized 2-layer `BB[1/4]` updates.
-/

public section

namespace Papers.arxiv_1706_10195

open LeafTree

/-! ### Lexicographic Total Orders on `GrowingSquare` by Axis -/

/-- Coordinate projection by axis (`0` = `x`, `1` = `y`, `2` = `γ`). -/
@[expose] def axisKey : Fin 3 → GrowingSquare → ℝ
  | ⟨0, _⟩, p => p.x
  | ⟨1, _⟩, p => p.y
  | ⟨2, _⟩, p => p.gammaCoord

private def lexKey (axis : Fin 3) (p : GrowingSquare) : ℝ ×ₗ ℝ ×ₗ ℝ :=
  match axis with
  | ⟨0, _⟩ => toLex (p.x, toLex (p.y, p.weight))
  | ⟨1, _⟩ => toLex (p.y, toLex (p.x, p.weight))
  | ⟨2, _⟩ => toLex (p.gammaCoord, toLex (p.x, p.weight))

private theorem lexKey_injective (axis : Fin 3) : Function.Injective (lexKey axis) := by
  intro p q h
  rcases axis with ⟨i, hi⟩
  match i, hi, h with
  | 0, _, h =>
    simp only [lexKey, toLex_inj, Prod.mk.injEq] at h; exact GrowingSquare.ext h.1 h.2.1 h.2.2
  | 1, _, h =>
    simp only [lexKey, toLex_inj, Prod.mk.injEq] at h; exact GrowingSquare.ext h.2.1 h.1 h.2.2
  | 2, _, h =>
    simp only [lexKey, toLex_inj, Prod.mk.injEq, GrowingSquare.gammaCoord_eq] at h
    exact GrowingSquare.ext h.2.1 (by linarith) h.2.2

/-- Total lexicographic linear order on `GrowingSquare` whose primary key is `axisKey axis`
(`0` = `x`, `1` = `y`, `2` = `γ = x - y`). -/
@[instance_reducible]
noncomputable def squareLinearOrder (axis : Fin 3) : LinearOrder GrowingSquare :=
  LinearOrder.lift' (lexKey axis) (lexKey_injective axis)

private theorem lexKey_fst_eq (axis : Fin 3) (p : GrowingSquare) :
    (ofLex (lexKey axis p)).1 = axisKey axis p := by
  rcases axis with ⟨i, hi⟩
  match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl

private theorem squareLinearOrder_lt_of_key_lt (axis : Fin 3) {p q : GrowingSquare}
    (h : axisKey axis p < axisKey axis q) : (squareLinearOrder axis).lt p q := by
  change lexKey axis p < lexKey axis q
  rw [Prod.Lex.lt_iff, lexKey_fst_eq, lexKey_fst_eq]; exact Or.inl h

private theorem key_le_of_squareLinearOrder_lt (axis : Fin 3) {p q : GrowingSquare}
    (h : (squareLinearOrder axis).lt p q) :
    axisKey axis p ≤ axisKey axis q := by
  change lexKey axis p < lexKey axis q at h
  rw [Prod.Lex.lt_iff, lexKey_fst_eq, lexKey_fst_eq] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

theorem isBST_squareLinearOrder_of_map (axis : Fin 3) {t : LeafTree GrowingSquare}
    (h : (t.map (axisKey axis)).IsBST) :
    @LeafTree.IsBST GrowingSquare (squareLinearOrder axis) t := by
  let _ : LinearOrder GrowingSquare := squareLinearOrder axis
  induction t with
  | leaf a => exact isBST_leaf a
  | node l r ihl ihr =>
    rw [LeafTree.map_node, isBST_node_iff] at h
    rw [isBST_node_iff]
    refine ⟨ihl h.1, ihr h.2.1, ?_⟩
    have hord : axisKey axis l.maxLeaf < axisKey axis r.minLeaf := by
      simpa only [LeafTree.maxLeaf_map, LeafTree.minLeaf_map] using h.2.2
    exact squareLinearOrder_lt_of_key_lt axis hord

theorem isBST_map_of_squareLinearOrder (axis : Fin 3) {t : LeafTree GrowingSquare}
    (h : @LeafTree.IsBST GrowingSquare (squareLinearOrder axis) t)
    (huniq : ∀ a ∈ t.toList, ∀ b ∈ t.toList, a ≠ b → axisKey axis a ≠ axisKey axis b) :
    (t.map (axisKey axis)).IsBST := by
  let _ : LinearOrder GrowingSquare := squareLinearOrder axis
  induction t with
  | leaf a => simp [LeafTree.map_leaf]
  | node l r ihl ihr =>
    rcases (isBST_node_iff l r).mp h with ⟨hl, hr, hord⟩
    rw [LeafTree.map_node, isBST_node_iff]
    refine ⟨ihl hl (fun a ha b hb ↦ huniq a (by simp [ha]) b (by simp [hb])),
      ihr hr (fun a ha b hb ↦ huniq a (by simp [ha]) b (by simp [hb])), ?_⟩
    rw [LeafTree.maxLeaf_map, LeafTree.minLeaf_map]
    have hne : l.maxLeaf ≠ r.minLeaf := by
      intro heq
      have hlt : lexKey axis l.maxLeaf < lexKey axis r.minLeaf := hord
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    exact lt_of_le_of_ne (key_le_of_squareLinearOrder_lt axis hord)
      (huniq l.maxLeaf (by simp [maxLeaf_mem]) r.minLeaf (by simp [minLeaf_mem]) hne)

theorem isBST_nodup_gen {α : Type*} [LinearOrder α] {t : LeafTree α} (h : t.IsBST) :
    t.toList.Nodup := by
  induction t with
  | leaf a => simp
  | node l r ihl ihr =>
    rcases (isBST_node_iff l r).mp h with ⟨hl, hr, hord⟩
    rw [toList_node, List.nodup_append]
    refine ⟨ihl hl, ihr hr, fun a ha b hb hab ↦ ?_⟩
    subst hab
    exact not_lt_of_ge (le_trans (isBST_minLeaf_le hr hb) (isBST_le_maxLeaf hl ha)) hord

theorem imbalancePotential_eq_zero_of_leafCount_eq_one {α : Type*} {t : LeafTree α}
    (h : t.leafCount = 1) : t.imbalancePotential = 0 := by
  cases t with
  | leaf _ => exact imbalancePotential_leaf _
  | node l r =>
    have := l.one_le_leafCount; have := r.one_le_leafCount
    rw [leafCount_node] at h; omega

/-! ### Generic Augmented `BB[1/4]` Leaf Tree (`AugTree`) -/

/-- Leaf-oriented binary tree where every node (internal or leaf) stores an associated data
structure of type `Assoc` built on the leaves of its subtree. -/
inductive AugTree (α Assoc : Type*) where
  | leaf (a : α) (assoc : Assoc)
  | node (l r : AugTree α Assoc) (assoc : Assoc)

namespace AugTree

variable {α Assoc : Type*}

/-- Underlying leaf-oriented tree skeleton. -/
def skeleton : AugTree α Assoc → LeafTree α
  | .leaf a _ => LeafTree.leaf a
  | .node l r _ => LeafTree.node l.skeleton r.skeleton

@[simp]
theorem skeleton_leaf (a : α) (assoc : Assoc) :
    (AugTree.leaf a assoc).skeleton = LeafTree.leaf a := by rfl

@[simp]
theorem skeleton_node (l r : AugTree α Assoc) (assoc : Assoc) :
    (AugTree.node l r assoc).skeleton = LeafTree.node l.skeleton r.skeleton := by rfl

/-- Associated data structure stored at the root of an augmented tree. -/
def rootAssoc : AugTree α Assoc → Assoc
  | .leaf _ assoc => assoc
  | .node _ _ assoc => assoc

@[simp]
theorem rootAssoc_leaf (a : α) (assoc : Assoc) :
    (AugTree.leaf a assoc).rootAssoc = assoc := by rfl

@[simp]
theorem rootAssoc_node (l r : AugTree α Assoc) (assoc : Assoc) :
    (AugTree.node l r assoc).rootAssoc = assoc := by rfl

/-- Look up the associated data structure at node path `u` (falling back to `d` off-tree). -/
def assocAt (d : Assoc) : AugTree α Assoc → NodePath → Assoc
  | t, [] => t.rootAssoc
  | .leaf _ _, _ :: _ => d
  | .node l _ _, false :: rest => l.assocAt d rest
  | .node _ r _, true :: rest => r.assocAt d rest

/-- Sum of an associated potential function `pot` over every node of `t`. -/
def sumAssocPot (pot : Assoc → ℕ) : AugTree α Assoc → ℕ
  | .leaf _ assoc => pot assoc
  | .node l r assoc => l.sumAssocPot pot + r.sumAssocPot pot + pot assoc

@[simp]
theorem sumAssocPot_leaf (pot : Assoc → ℕ) (a : α) (assoc : Assoc) :
    (AugTree.leaf a assoc).sumAssocPot pot = pot assoc := by rfl

@[simp]
theorem sumAssocPot_node (pot : Assoc → ℕ) (l r : AugTree α Assoc) (assoc : Assoc) :
    (AugTree.node l r assoc).sumAssocPot pot =
      l.sumAssocPot pot + r.sumAssocPot pot + pot assoc := by rfl

/-- Validity of every node's associated data structure relative to its canonical leaf list. -/
def IsValidAssoc (ValidAssoc : List α → Assoc → Prop) : AugTree α Assoc → Prop
  | .leaf a assoc => ValidAssoc [a] assoc
  | .node l r assoc =>
    l.IsValidAssoc ValidAssoc ∧ r.IsValidAssoc ValidAssoc ∧
    ValidAssoc (l.skeleton.toList ++ r.skeleton.toList) assoc

theorem isValidAssoc_leaf_iff (ValidAssoc : List α → Assoc → Prop) (a : α) (assoc : Assoc) :
    (AugTree.leaf a assoc).IsValidAssoc ValidAssoc ↔ ValidAssoc [a] assoc := Iff.rfl

theorem isValidAssoc_node_iff (ValidAssoc : List α → Assoc → Prop)
    (l r : AugTree α Assoc) (assoc : Assoc) :
    (AugTree.node l r assoc).IsValidAssoc ValidAssoc ↔
      l.IsValidAssoc ValidAssoc ∧ r.IsValidAssoc ValidAssoc ∧
      ValidAssoc (l.skeleton.toList ++ r.skeleton.toList) assoc := Iff.rfl

theorem isValidAssoc_assocAt {ValidAssoc : List α → Assoc → Prop} (d : Assoc)
    {t : AugTree α Assoc} (h : t.IsValidAssoc ValidAssoc) {u : NodePath} {sub : LeafTree α}
    (hsub : t.skeleton.subtreeAt u = some sub) :
    ValidAssoc sub.toList (t.assocAt d u) := by
  induction t generalizing u with
  | leaf a assoc =>
    cases u with
    | nil =>
      simp only [skeleton_leaf, subtreeAt_nil, Option.some.injEq] at hsub
      subst hsub; rw [toList_leaf]; exact (isValidAssoc_leaf_iff _ _ _).mp h
    | cons _ _ => simp at hsub
  | node l r assoc ihl ihr =>
    rcases (isValidAssoc_node_iff _ _ _ _).mp h with ⟨hl, hr, ha⟩
    cases u with
    | nil =>
      simp only [skeleton_node, subtreeAt_nil, Option.some.injEq] at hsub
      subst hsub; simpa [assocAt] using ha
    | cons dir rest =>
      cases dir
      · rw [skeleton_node, subtreeAt_node_false] at hsub; exact ihl hl hsub
      · rw [skeleton_node, subtreeAt_node_true] at hsub; exact ihr hr hsub

/-- Build a perfectly balanced `AugTree` on a nonempty list `xs`, populating every node with
`buildAssoc`. -/
def buildAugBalanced (buildAssoc : (ys : List α) → ys ≠ [] → Assoc) :
    (xs : List α) → xs ≠ [] → AugTree α Assoc
  | [a], _ => leaf a (buildAssoc [a] (List.cons_ne_nil a []))
  | a :: b :: rest, hne =>
    let xs := a :: b :: rest
    let mid := xs.length / 2
    let left := xs.take mid
    let right := xs.drop mid
    have _hL : left.length < xs.length := by
      simp only [left, mid, xs, List.length_take, List.length_cons]; omega
    have _hR : right.length < xs.length := by
      simp only [right, mid, xs, List.length_drop, List.length_cons]; omega
    have hL_ne : left ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [left, mid, xs, List.length_take, List.length_cons, List.length_nil] at this; omega
    have hR_ne : right ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [right, mid, xs, List.length_drop, List.length_cons, List.length_nil] at this; omega
    node (buildAugBalanced buildAssoc left hL_ne) (buildAugBalanced buildAssoc right hR_ne)
      (buildAssoc xs hne)
termination_by xs _ => xs.length

theorem buildAugBalanced_skeleton (buildAssoc : (ys : List α) → ys ≠ [] → Assoc)
    (xs : List α) (hne : xs ≠ []) :
    (buildAugBalanced buildAssoc xs hne).skeleton = buildBalanced xs hne := by
  suffices ∀ n (ys : List α) (hy : ys ≠ []), ys.length = n →
      (buildAugBalanced buildAssoc ys hy).skeleton = buildBalanced ys hy from
    this xs.length xs hne rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ys hy hlen
    cases ys with
    | nil => exact absurd rfl hy
    | cons a rest =>
      cases rest with
      | nil => unfold buildAugBalanced buildBalanced; rfl
      | cons b tl =>
        unfold buildAugBalanced buildBalanced
        rw [skeleton_node]
        have hlenL : ((a :: b :: tl).take ((a :: b :: tl).length / 2)).length < n := by
          simp only [List.length_take, List.length_cons] at hlen ⊢; omega
        have hlenR : ((a :: b :: tl).drop ((a :: b :: tl).length / 2)).length < n := by
          simp only [List.length_drop, List.length_cons] at hlen ⊢; omega
        rw [ih _ hlenL _ _ rfl, ih _ hlenR _ _ rfl]

theorem buildAugBalanced_sumAssocPot_zero (buildAssoc : (ys : List α) → ys ≠ [] → Assoc)
    {pot : Assoc → ℕ} (hpot : ∀ ys hy, pot (buildAssoc ys hy) = 0)
    (xs : List α) (hne : xs ≠ []) :
    (buildAugBalanced buildAssoc xs hne).sumAssocPot pot = 0 := by
  suffices ∀ n (ys : List α) (hy : ys ≠ []), ys.length = n →
      (buildAugBalanced buildAssoc ys hy).sumAssocPot pot = 0 from
    this xs.length xs hne rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ys hy hlen
    cases ys with
    | nil => exact absurd rfl hy
    | cons a rest =>
      cases rest with
      | nil => unfold buildAugBalanced; simp [hpot]
      | cons b tl =>
        unfold buildAugBalanced
        rw [sumAssocPot_node]
        have hlenL : ((a :: b :: tl).take ((a :: b :: tl).length / 2)).length < n := by
          simp only [List.length_take, List.length_cons] at hlen ⊢; omega
        have hlenR : ((a :: b :: tl).drop ((a :: b :: tl).length / 2)).length < n := by
          simp only [List.length_drop, List.length_cons] at hlen ⊢; omega
        rw [ih _ hlenL _ _ rfl, ih _ hlenR _ _ rfl, hpot]

theorem buildAugBalanced_isValidAssoc (buildAssoc : (ys : List α) → ys ≠ [] → Assoc)
    {ValidAssoc : List α → Assoc → Prop}
    (xs : List α) (hne : xs ≠ [])
    (hbuild : ∀ ys (hy : ys ≠ []), (∀ a ∈ ys, a ∈ xs) → ys.Nodup →
      ValidAssoc ys (buildAssoc ys hy))
    (hnd : xs.Nodup) :
    (buildAugBalanced buildAssoc xs hne).IsValidAssoc ValidAssoc := by
  suffices ∀ n (ys : List α) (hy : ys ≠ []), ys.length = n → (∀ a ∈ ys, a ∈ xs) → ys.Nodup →
      (buildAugBalanced buildAssoc ys hy).IsValidAssoc ValidAssoc from
    this xs.length xs hne rfl (fun _ h ↦ h) hnd
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ys hy hlen hsub hndY
    cases ys with
    | nil => exact absurd rfl hy
    | cons a rest =>
      cases rest with
      | nil => unfold buildAugBalanced; exact hbuild [a] _ hsub hndY
      | cons b tl =>
        unfold buildAugBalanced
        set zs := a :: b :: tl
        set mid := zs.length / 2
        have hsplit : zs.take mid ++ zs.drop mid = zs := List.take_append_drop mid zs
        have hnd_app : (zs.take mid ++ zs.drop mid).Nodup := hsplit.symm ▸ hndY
        rw [List.nodup_append] at hnd_app
        have hlenL : (zs.take mid).length < n := by
          simp only [List.length_take, mid, zs, List.length_cons] at hlen ⊢; omega
        have hlenR : (zs.drop mid).length < n := by
          simp only [List.length_drop, mid, zs, List.length_cons] at hlen ⊢; omega
        have hsubL : ∀ x ∈ zs.take mid, x ∈ xs := fun x hx ↦
          hsub x (hsplit ▸ List.mem_append_left _ hx)
        have hsubR : ∀ x ∈ zs.drop mid, x ∈ xs := fun x hx ↦
          hsub x (hsplit ▸ List.mem_append_right _ hx)
        refine ⟨ih _ hlenL _ _ rfl hsubL hnd_app.1, ih _ hlenR _ _ rfl hsubR hnd_app.2.1, ?_⟩
        rw [buildAugBalanced_skeleton, buildAugBalanced_skeleton, buildBalanced_toList,
          buildBalanced_toList, hsplit]
        exact hbuild zs hy hsub hndY

/-- Output of `rebalanceAug`: the rotated `AugTree`, the exact `rebuiltWeight` matching
`LeafTree.rebalanceNode`, and the list of 0, 1, or 2 canonical leaf lists whose associated
structures were freshly rebuilt during the rotation (`fig:rotation`, `main.tex:741-766`). -/
structure AugRebalResult (α Assoc : Type*) where
  /-- Rebalanced augmented tree. -/
  tree : AugTree α Assoc
  /-- Weight of the rotated subtree (matches `(rebalanceNode l.skeleton r.skeleton).2`). -/
  rebuiltWeight : ℕ
  /-- Leaf lists of the 0, 1, or 2 newly formed internal nodes whose associated data was rebuilt. -/
  rebuiltSubtrees : List (List α)

/-- Single/double `BB[1/4]` rotation on an augmented node `(l, r, assocRoot)`, mirroring
`LeafTree.rebalanceNode` identically on the skeleton and rebuilding only the 1 or 2 new internal
nodes' associated structures via `buildAssoc` (`main.tex:741-766`). -/
def rebalanceAug (buildAssoc : (ys : List α) → ys ≠ [] → Assoc)
    (l r : AugTree α Assoc) (assocRoot : Assoc) : AugRebalResult α Assoc :=
  if 3 * l.skeleton.leafCount < r.skeleton.leafCount then
    match r with
    | .leaf _ _ => ⟨node l r assocRoot, 0, []⟩
    | .node rl rr _ =>
      let w := l.skeleton.leafCount + rl.skeleton.leafCount + rr.skeleton.leafCount
      if 2 * rl.skeleton.leafCount ≤ 3 * rr.skeleton.leafCount then
        let xs := l.skeleton.toList ++ rl.skeleton.toList
        have hne : xs ≠ [] := by simp [xs, LeafTree.toList_ne_nil]
        ⟨node (node l rl (buildAssoc xs hne)) rr assocRoot, w, [xs]⟩
      else
        match rl with
        | .leaf _ _ =>
          let xs := l.skeleton.toList ++ rl.skeleton.toList
          have hne : xs ≠ [] := by simp [xs, LeafTree.toList_ne_nil]
          ⟨node (node l rl (buildAssoc xs hne)) rr assocRoot, w, [xs]⟩
        | .node rll rlr _ =>
          let w2 := l.skeleton.leafCount + rll.skeleton.leafCount +
            rlr.skeleton.leafCount + rr.skeleton.leafCount
          let xs1 := l.skeleton.toList ++ rll.skeleton.toList
          let xs2 := rlr.skeleton.toList ++ rr.skeleton.toList
          have hne1 : xs1 ≠ [] := by simp [xs1, LeafTree.toList_ne_nil]
          have hne2 : xs2 ≠ [] := by simp [xs2, LeafTree.toList_ne_nil]
          ⟨node (node l rll (buildAssoc xs1 hne1)) (node rlr rr (buildAssoc xs2 hne2)) assocRoot,
            w2, [xs1, xs2]⟩
  else if 3 * r.skeleton.leafCount < l.skeleton.leafCount then
    match l with
    | .leaf _ _ => ⟨node l r assocRoot, 0, []⟩
    | .node ll lr _ =>
      let w := ll.skeleton.leafCount + lr.skeleton.leafCount + r.skeleton.leafCount
      if 2 * lr.skeleton.leafCount ≤ 3 * ll.skeleton.leafCount then
        let xs := lr.skeleton.toList ++ r.skeleton.toList
        have hne : xs ≠ [] := by simp [xs, LeafTree.toList_ne_nil]
        ⟨node ll (node lr r (buildAssoc xs hne)) assocRoot, w, [xs]⟩
      else
        match lr with
        | .leaf _ _ =>
          let xs := lr.skeleton.toList ++ r.skeleton.toList
          have hne : xs ≠ [] := by simp [xs, LeafTree.toList_ne_nil]
          ⟨node ll (node lr r (buildAssoc xs hne)) assocRoot, w, [xs]⟩
        | .node lrl lrr _ =>
          let w2 := ll.skeleton.leafCount + lrl.skeleton.leafCount +
            lrr.skeleton.leafCount + r.skeleton.leafCount
          let xs1 := ll.skeleton.toList ++ lrl.skeleton.toList
          let xs2 := lrr.skeleton.toList ++ r.skeleton.toList
          have hne1 : xs1 ≠ [] := by simp [xs1, LeafTree.toList_ne_nil]
          have hne2 : xs2 ≠ [] := by simp [xs2, LeafTree.toList_ne_nil]
          ⟨node (node ll lrl (buildAssoc xs1 hne1)) (node lrr r (buildAssoc xs2 hne2)) assocRoot,
            w2, [xs1, xs2]⟩
  else
    ⟨node l r assocRoot, 0, []⟩

theorem rebalanceAug_skeleton (buildAssoc : (ys : List α) → ys ≠ [] → Assoc)
    (l r : AugTree α Assoc) (assocRoot : Assoc) :
    (rebalanceAug buildAssoc l r assocRoot).tree.skeleton =
      (rebalanceNode l.skeleton r.skeleton).1 ∧
    (rebalanceAug buildAssoc l r assocRoot).rebuiltWeight =
      (rebalanceNode l.skeleton r.skeleton).2 := by
  unfold rebalanceAug rebalanceNode
  split_ifs with h1 h2
  · cases r with
    | leaf _ _ => simp
    | node rl rr _ =>
      dsimp only [skeleton_node]
      split_ifs with h3
      · simp [h3]
      · cases rl with
        | leaf _ _ => simp
        | node rll rlr _ => simp only [skeleton_node, leafCount_node] at h3; simp [h3]
  · cases l with
    | leaf _ _ => simp
    | node ll lr _ =>
      dsimp only [skeleton_node]
      split_ifs with h3
      · simp [h3]
      · cases lr with
        | leaf _ _ => simp
        | node lrl lrr _ => simp only [skeleton_node, leafCount_node] at h3; simp [h3]
  · simp

theorem rebalanceAug_rebuiltSubtrees_sum_le (buildAssoc : (ys : List α) → ys ≠ [] → Assoc)
    (l r : AugTree α Assoc) (assocRoot : Assoc) :
    ((rebalanceAug buildAssoc l r assocRoot).rebuiltSubtrees.map List.length).sum ≤
      (rebalanceAug buildAssoc l r assocRoot).rebuiltWeight := by
  unfold rebalanceAug
  split_ifs with h1 h2
  · cases r with
    | leaf _ _ => simp
    | node rl rr _ =>
      dsimp only; split_ifs
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.length_append, toList_length]; omega
      · cases rl <;> (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.length_append, toList_length]; omega)
  · cases l with
    | leaf _ _ => simp
    | node ll lr _ =>
      dsimp only; split_ifs
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.length_append, toList_length]; omega
      · cases lr <;> (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.length_append, toList_length]; omega)
  · simp

theorem rebalanceAug_sumAssocPot_le (buildAssoc : (ys : List α) → ys ≠ [] → Assoc)
    {pot : Assoc → ℕ} (hpot : ∀ ys hy, pot (buildAssoc ys hy) = 0)
    (l r : AugTree α Assoc) (assocRoot : Assoc) :
    (rebalanceAug buildAssoc l r assocRoot).tree.sumAssocPot pot ≤
      l.sumAssocPot pot + r.sumAssocPot pot + pot assocRoot := by
  unfold rebalanceAug
  split_ifs with h1 h2
  · cases r with
    | leaf _ _ => simp
    | node rl rr _ =>
      dsimp only; split_ifs
      · simp only [sumAssocPot_node, hpot]; omega
      · cases rl <;> (simp only [sumAssocPot_node, hpot]; omega)
  · cases l with
    | leaf _ _ => simp
    | node ll lr _ =>
      dsimp only; split_ifs
      · simp only [sumAssocPot_node, hpot]; omega
      · cases lr <;> (simp only [sumAssocPot_node, hpot]; omega)
  · simp

theorem rebalanceAug_isValidAssoc (buildAssoc : (ys : List α) → ys ≠ [] → Assoc)
    {ValidAssoc : List α → Assoc → Prop}
    (hperm : ∀ {xs ys a}, xs.Perm ys → ValidAssoc xs a → ValidAssoc ys a)
    {l r : AugTree α Assoc} {assocRoot : Assoc}
    (hl : l.IsValidAssoc ValidAssoc) (hr : r.IsValidAssoc ValidAssoc)
    (hroot : ValidAssoc (l.skeleton.toList ++ r.skeleton.toList) assocRoot)
    (hnd : (l.skeleton.toList ++ r.skeleton.toList).Nodup)
    (hbuild : ∀ ys (hy : ys ≠ []), (∀ a ∈ ys, a ∈ l.skeleton.toList ++ r.skeleton.toList) →
      ys.Nodup → ValidAssoc ys (buildAssoc ys hy)) :
    (rebalanceAug buildAssoc l r assocRoot).tree.IsValidAssoc ValidAssoc := by
  unfold rebalanceAug
  split_ifs with h1 h2
  · cases r with
    | leaf _ _ => exact ⟨hl, hr, hroot⟩
    | node rl rr _ =>
      dsimp only
      rw [skeleton_node, toList_node] at hroot hnd hbuild
      have hndA : ((l.skeleton.toList ++ rl.skeleton.toList) ++ rr.skeleton.toList).Nodup := by
        simpa only [List.append_assoc] using hnd
      split_ifs
      · refine ⟨⟨hl, hr.1, hbuild _ _ (fun a ha ↦ by simp only [List.mem_append] at ha ⊢; tauto)
            (List.nodup_append.mp hndA).1⟩, hr.2.1, hperm (by simp [List.append_assoc]) hroot⟩
      · cases rl with
        | leaf _ _ =>
          refine ⟨⟨hl, hr.1, hbuild _ _ (fun a ha ↦ by simp only [List.mem_append] at ha ⊢; tauto)
              (List.nodup_append.mp hndA).1⟩, hr.2.1, hperm (by simp [List.append_assoc]) hroot⟩
        | node rll rlr _ =>
          rw [skeleton_node, toList_node] at hroot hnd hndA hbuild
          have hndB : ((l.skeleton.toList ++ rll.skeleton.toList) ++
              (rlr.skeleton.toList ++ rr.skeleton.toList)).Nodup := by
            simpa only [List.append_assoc] using hnd
          refine ⟨⟨hl, hr.1.1, hbuild _ _ (fun a ha ↦ by simp only [List.mem_append] at ha ⊢; tauto)
              (List.nodup_append.mp hndB).1⟩,
            ⟨hr.1.2.1, hr.2.1, hbuild _ _ (fun a ha ↦ by simp only [List.mem_append] at ha ⊢; tauto)
              (List.nodup_append.mp hndB).2.1⟩, hperm (by simp [List.append_assoc]) hroot⟩
  · cases l with
    | leaf _ _ => exact ⟨hl, hr, hroot⟩
    | node ll lr _ =>
      dsimp only
      rw [skeleton_node, toList_node] at hroot hnd hbuild
      have hndA : (ll.skeleton.toList ++ (lr.skeleton.toList ++ r.skeleton.toList)).Nodup := by
        simpa only [List.append_assoc] using hnd
      split_ifs
      · refine ⟨hl.1, ⟨hl.2.1, hr, hbuild _ _
            (fun a ha ↦ by simp only [List.mem_append] at ha ⊢; tauto)
            (List.nodup_append.mp hndA).2.1⟩, hperm (by simp [List.append_assoc]) hroot⟩
      · cases lr with
        | leaf _ _ =>
          refine ⟨hl.1, ⟨hl.2.1, hr, hbuild _ _
              (fun a ha ↦ by simp only [List.mem_append] at ha ⊢; tauto)
              (List.nodup_append.mp hndA).2.1⟩, hperm (by simp [List.append_assoc]) hroot⟩
        | node lrl lrr _ =>
          rw [skeleton_node, toList_node] at hroot hnd hndA hbuild
          have hndB : ((ll.skeleton.toList ++ lrl.skeleton.toList) ++
              (lrr.skeleton.toList ++ r.skeleton.toList)).Nodup := by
            simpa only [List.append_assoc] using hnd
          refine ⟨⟨hl.1, hl.2.1.1, hbuild _ _
              (fun a ha ↦ by simp only [List.mem_append] at ha ⊢; tauto)
              (List.nodup_append.mp hndB).1⟩,
            ⟨hl.2.1.2.1, hr, hbuild _ _
              (fun a ha ↦ by simp only [List.mem_append] at ha ⊢; tauto)
              (List.nodup_append.mp hndB).2.1⟩, hperm (by simp [List.append_assoc]) hroot⟩
  · exact ⟨hl, hr, hroot⟩

end AugTree

/-! ### Concrete 3-Layer Dynamic `BB[1/4]` Trees (`Layer1Tree`, `Layer2Tree`, `Layer3Tree`) -/

/-- Layer 1 (ternary kinetic tournament): `BB[1/4]` leaf tree ordered by `γ = x - y`. -/
abbrev Layer1Tree := LeafTree GrowingSquare

/-- Layer 2 (secondary tree `T_u`): `BB[1/4]` leaf tree ordered by `y`, each node carrying a
ternary `Layer1Tree` ordered by `γ`. -/
abbrev Layer2Tree := AugTree GrowingSquare Layer1Tree

/-- Layer 3 (primary tree `T^L` or `T^R`): `BB[1/4]` leaf tree ordered by `x`, each node carrying
a secondary `Layer2Tree`. -/
abbrev Layer3Tree := AugTree GrowingSquare Layer2Tree

/-- Validity invariant for a ternary `Layer1Tree` representing element list `xs`. -/
@[expose] def ValidLayer1 (xs : List GrowingSquare) (t : Layer1Tree) : Prop :=
  (t.map (·.gammaCoord)).IsBST ∧ t.IsBBQuarter ∧ t.toList.Perm xs

/-- Validity invariant for a secondary `Layer2Tree` representing element list `xs`. -/
@[expose] def ValidLayer2 (xs : List GrowingSquare) (t2 : Layer2Tree) : Prop :=
  (t2.skeleton.map (·.y)).IsBST ∧ t2.skeleton.IsBBQuarter ∧
  t2.IsValidAssoc ValidLayer1 ∧ t2.skeleton.toList.Perm xs

/-- Validity invariant for a 3-layer dynamic `Layer3Tree`. -/
@[expose] def Layer3Tree.IsValid (t3 : Layer3Tree) : Prop :=
  (t3.skeleton.map (·.x)).IsBST ∧ t3.skeleton.IsBBQuarter ∧
  t3.IsValidAssoc ValidLayer2

/-- Convert a recursive 3-layer `Layer3Tree` to `KineticRangeTree3D`. -/
def Layer3Tree.toKineticRangeTree3D (t3 : Layer3Tree) : KineticRangeTree3D where
  primary := t3.skeleton
  secondary u := (t3.assocAt t3.rootAssoc u).skeleton
  ternary u v :=
    let s := t3.assocAt t3.rootAssoc u
    s.assocAt s.rootAssoc v

@[simp]
theorem Layer3Tree.toKineticRangeTree3D_primary (t3 : Layer3Tree) :
    t3.toKineticRangeTree3D.primary = t3.skeleton := by rfl

theorem Layer3Tree.toKineticRangeTree3D_isValid {t3 : Layer3Tree} (h : t3.IsValid) :
    t3.toKineticRangeTree3D.IsValid := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro u subU hsubU
    have h2 := AugTree.isValidAssoc_assocAt t3.rootAssoc h.2.2 hsubU
    exact ⟨h2.1, h2.2.1, h2.2.2.2⟩
  · intro u subU hsubU v subV hsubV
    have h2 := AugTree.isValidAssoc_assocAt t3.rootAssoc h.2.2 hsubU
    exact AugTree.isValidAssoc_assocAt _ h2.2.2.1 hsubV

private theorem isBST_map_buildBalanced_mergeSort (key : GrowingSquare → ℝ)
    (ps : List GrowingSquare) (hne : ps ≠ [])
    (huniq : ∀ a ∈ ps, ∀ b ∈ ps, a ≠ b → key a ≠ key b) (hnd : ps.Nodup) :
    ((buildBalanced (ps.mergeSort (fun a b ↦ decide (key a ≤ key b)))
      (fun h ↦ hne (List.eq_nil_of_length_eq_zero
        ((List.mergeSort_perm ps _).length_eq.symm.trans (by rw [h]; rfl))))).map key).IsBST := by
  let ys := ps.mergeSort (fun a b ↦ decide (key a ≤ key b))
  have hperm : ys.Perm ps := List.mergeSort_perm _ _
  have hnd' : ys.Nodup := hperm.nodup_iff.mpr hnd
  have hpw_le : ys.Pairwise (fun a b ↦ key a ≤ key b) :=
    (List.pairwise_mergeSort (le := fun a b : GrowingSquare ↦ decide (key a ≤ key b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) ps).imp
      (fun h ↦ of_decide_eq_true h)
  have hpw : (ys.map key).Pairwise (· < ·) := by
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    rw [List.pairwise_iff_getElem] at hpw_le
    intro i j hi hj hij
    have hne_el : ys[i] ≠ ys[j] := fun h ↦ by
      have hinj := List.nodup_iff_injective_getElem.mp hnd'
      have := hinj (a₁ := (⟨i, hi⟩ : Fin ys.length)) (a₂ := (⟨j, hj⟩ : Fin ys.length)) h
      simp only [Fin.mk.injEq] at this; omega
    exact lt_of_le_of_ne (hpw_le i j hi hj hij)
      (huniq _ (hperm.mem_iff.mp (List.getElem_mem hi))
        _ (hperm.mem_iff.mp (List.getElem_mem hj)) hne_el)
  have haux : ∀ t : LeafTree GrowingSquare, (t.toList.map key).Pairwise (· < ·) →
      (t.map key).IsBST := by
    intro t
    induction t with
    | leaf a => intro _; simp [LeafTree.map_leaf]
    | node l r ihl ihr =>
      intro h
      rw [toList_node, List.map_append, List.pairwise_append] at h
      rw [LeafTree.map_node, isBST_node_iff]
      exact ⟨ihl h.1, ihr h.2.1, h.2.2 _ (by rw [← LeafTree.toList_map]; exact maxLeaf_mem _)
        _ (by rw [← LeafTree.toList_map]; exact minLeaf_mem _)⟩
  exact haux _ (by rw [buildBalanced_toList]; exact hpw)

/-- Constructively build a perfectly balanced `Layer2Tree` sorted by `y` (with ternary trees sorted
by `γ`). -/
noncomputable def buildBalancedLayer2 (ps : List GrowingSquare) (hne : ps ≠ []) : Layer2Tree :=
  AugTree.buildAugBalanced (fun ys hy ↦ buildBalancedBy (·.gammaCoord) ys hy)
    (ps.mergeSort (fun a b ↦ decide (a.y ≤ b.y)))
    (fun h ↦ hne (List.eq_nil_of_length_eq_zero
      ((List.mergeSort_perm ps _).length_eq.symm.trans (by rw [h]; rfl))))

theorem buildBalancedLayer2_valid (ps : List GrowingSquare) (hne : ps ≠ [])
    (hy : ∀ a ∈ ps, ∀ b ∈ ps, a ≠ b → a.y ≠ b.y)
    (hg : ∀ a ∈ ps, ∀ b ∈ ps, a ≠ b → a.gammaCoord ≠ b.gammaCoord)
    (hnd : ps.Nodup) :
    ValidLayer2 ps (buildBalancedLayer2 ps hne) := by
  have hperm_s : (ps.mergeSort (fun a b ↦ decide (a.y ≤ b.y))).Perm ps := List.mergeSort_perm _ _
  refine ⟨by unfold buildBalancedLayer2; rw [AugTree.buildAugBalanced_skeleton]
             exact isBST_map_buildBalanced_mergeSort (·.y) ps hne hy hnd,
    by unfold buildBalancedLayer2; rw [AugTree.buildAugBalanced_skeleton]
       exact buildBalanced_isBBQuarter _ _, ?_,
    by unfold buildBalancedLayer2; rw [AugTree.buildAugBalanced_skeleton, buildBalanced_toList]
       exact hperm_s⟩
  apply AugTree.buildAugBalanced_isValidAssoc
  · intro ys hneY hsubY hndY
    exact ⟨buildBalancedBy_isBST (·.gammaCoord) ys hneY
        (fun a ha b hb ↦ hg a (hperm_s.mem_iff.mp (hsubY a ha)) b
          (hperm_s.mem_iff.mp (hsubY b hb))) hndY,
      buildBalancedBy_isBBQuarter (·.gammaCoord) ys hneY,
      buildBalancedBy_toList_perm (·.gammaCoord) ys hneY⟩
  · exact hperm_s.nodup_iff.mpr hnd

/-- Constructively build a perfectly balanced 3-layer `Layer3Tree` from a nonempty list `ps`. -/
noncomputable def buildBalancedLayer3 (ps : List GrowingSquare) (hne : ps ≠ []) : Layer3Tree :=
  AugTree.buildAugBalanced (fun ys hy ↦ buildBalancedLayer2 ys hy)
    (ps.mergeSort (fun a b ↦ decide (a.x ≤ b.x)))
    (fun h ↦ hne (List.eq_nil_of_length_eq_zero
      ((List.mergeSort_perm ps _).length_eq.symm.trans (by rw [h]; rfl))))

theorem buildBalancedLayer3_toList_perm (ps : List GrowingSquare) (hne : ps ≠ []) :
    (buildBalancedLayer3 ps hne).skeleton.toList.Perm ps := by
  unfold buildBalancedLayer3
  rw [AugTree.buildAugBalanced_skeleton, buildBalanced_toList]
  exact List.mergeSort_perm _ _

theorem buildBalancedLayer3_isValid {ps : List GrowingSquare} (hne : ps ≠ [])
    {P : Finset GrowingSquare} (hP : ps.Perm P.toList) (hgp : GeneralPosition P) :
    (buildBalancedLayer3 ps hne).IsValid := by
  have hnd : ps.Nodup := hP.nodup_iff.mpr P.nodup_toList
  have hmemP : ∀ a ∈ ps, a ∈ P := fun a ha ↦ Finset.mem_toList.mp (hP.mem_iff.mp ha)
  have hperm_s : (ps.mergeSort (fun a b ↦ decide (a.x ≤ b.x))).Perm ps := List.mergeSort_perm _ _
  refine ⟨by unfold buildBalancedLayer3; rw [AugTree.buildAugBalanced_skeleton]
             exact isBST_map_buildBalanced_mergeSort (·.x) ps hne
               (fun a ha b hb hne' ↦ (hgp a (hmemP a ha) b (hmemP b hb) hne').1) hnd,
    by unfold buildBalancedLayer3; rw [AugTree.buildAugBalanced_skeleton]
       exact buildBalanced_isBBQuarter _ _, ?_⟩
  apply AugTree.buildAugBalanced_isValidAssoc
  · intro ys hneY hsubY hndY
    have hmemY : ∀ a ∈ ys, a ∈ P := fun a ha ↦ hmemP a (hperm_s.mem_iff.mp (hsubY a ha))
    exact buildBalancedLayer2_valid ys hneY
      (fun a ha b hb hne' ↦ (hgp a (hmemY a ha) b (hmemY b hb) hne').2.1)
      (fun a ha b hb hne' ↦ (hgp a (hmemY a ha) b (hmemY b hb) hne').2.2) hndY
  · exact hperm_s.nodup_iff.mpr hnd

/-! ### Mehlhorn Potentials and Layer 1–2 Dynamic Updates -/

/-- Exact structural metrics returned by a dynamic insert/delete step on layer `k`. -/
structure DynamicStepResult (Tree : Type*) where
  /-- Resulting tree (`none` only when deleting the sole remaining square). -/
  tree : Option Tree
  /-- Concrete tree-update work (path visits + tournament/secondary rebuilds). -/
  treeWork : ℕ
  /-- Number of kinetic tournament nodes affected by this update (`main.tex:770-775`). -/
  affectedNodes : ℕ
  /-- New `(node, square)` entries added to `∑ |P*_w|` during this update (`main.tex:857-867`). -/
  pointEntries : ℕ

/-- Combined 2-layer Mehlhorn potential for a secondary tree `t2` under max active size `nMax`. -/
@[expose] def potential2D (nMax : ℕ) (t2 : Layer2Tree) : ℕ :=
  3 * logBound nMax * t2.skeleton.imbalancePotential +
    t2.sumAssocPot LeafTree.imbalancePotential

/-- Combined 3-layer Mehlhorn potential for a primary tree `t3` under maximum active size `nMax`. -/
@[expose] def potential3D (nMax : ℕ) (t3 : Layer3Tree) : ℕ :=
  9 * (logBound nMax) ^ 2 * t3.skeleton.imbalancePotential +
    t3.sumAssocPot (potential2D nMax)

theorem potential2D_eq (nMax : ℕ) (t2 : Layer2Tree) :
    potential2D nMax t2 =
      3 * logBound nMax * t2.skeleton.imbalancePotential +
        t2.sumAssocPot LeafTree.imbalancePotential := by rfl

theorem potential3D_eq (nMax : ℕ) (t3 : Layer3Tree) :
    potential3D nMax t3 =
      9 * (logBound nMax) ^ 2 * t3.skeleton.imbalancePotential +
        t3.sumAssocPot (potential2D nMax) := by rfl

theorem buildBalancedLayer2_potential2D_zero (nMax : ℕ) (ps : List GrowingSquare)
    (hne : ps ≠ []) : potential2D nMax (buildBalancedLayer2 ps hne) = 0 := by
  have h1 : (buildBalancedLayer2 ps hne).skeleton.imbalancePotential = 0 := by
    rw [buildBalancedLayer2, AugTree.buildAugBalanced_skeleton]
    exact buildBalanced_imbalancePotential _ _
  have h2 : (buildBalancedLayer2 ps hne).sumAssocPot LeafTree.imbalancePotential = 0 :=
    AugTree.buildAugBalanced_sumAssocPot_zero _
      (fun ys hy ↦ buildBalancedBy_imbalancePotential (·.gammaCoord) ys hy) _ _
  simp [potential2D, h1, h2]

theorem buildBalancedLayer3_potential3D_zero (nMax : ℕ) (ps : List GrowingSquare)
    (hne : ps ≠ []) : potential3D nMax (buildBalancedLayer3 ps hne) = 0 := by
  have h1 : (buildBalancedLayer3 ps hne).skeleton.imbalancePotential = 0 := by
    rw [buildBalancedLayer3, AugTree.buildAugBalanced_skeleton]
    exact buildBalanced_imbalancePotential _ _
  have h2 : (buildBalancedLayer3 ps hne).sumAssocPot (potential2D nMax) = 0 :=
    AugTree.buildAugBalanced_sumAssocPot_zero _
      (fun ys hy ↦ buildBalancedLayer2_potential2D_zero nMax ys hy) _ _
  simp [potential3D, h1, h2]

theorem potential2D_eq_zero_of_valid_singleton {nMax : ℕ} {a : GrowingSquare} {t2 : Layer2Tree}
    (hv : ValidLayer2 [a] t2) : potential2D nMax t2 = 0 := by
  cases t2 with
  | leaf b assoc =>
    have hlc : assoc.leafCount = 1 := by
      rw [← assoc.toList_length, hv.2.2.1.2.2.length_eq]; rfl
    simp [potential2D, imbalancePotential_eq_zero_of_leafCount_eq_one hlc]
  | node l r _ =>
    have hlen := hv.2.2.2.length_eq
    rw [AugTree.skeleton_node, toList_length, leafCount_node] at hlen
    have := l.skeleton.one_le_leafCount; have := r.skeleton.one_le_leafCount
    simp only [List.length_singleton] at hlen; omega

/-- Concrete Layer-1 (ternary `γ`-tournament) insertion via `LeafTree.insertBB`. -/
noncomputable def insertLayer1 (p : GrowingSquare) (t : Layer1Tree) :
    DynamicStepResult Layer1Tree :=
  let res := @LeafTree.insertBB GrowingSquare (squareLinearOrder 2) p t
  let cost := res.2.2 + res.2.1
  ⟨some res.1, cost, cost, cost⟩

/-- Concrete Layer-1 (ternary `γ`-tournament) deletion via `LeafTree.deleteBB`. -/
noncomputable def deleteLayer1 (p : GrowingSquare) (t : Layer1Tree) :
    DynamicStepResult Layer1Tree :=
  let res := @LeafTree.deleteBB GrowingSquare (squareLinearOrder 2) p t
  let cost := res.visited + res.rebuiltWeight
  ⟨res.tree, cost, cost, cost⟩

theorem insertLayer1_spec (p : GrowingSquare) {t : Layer1Tree} {xs : List GrowingSquare}
    (hv : ValidLayer1 xs t)
    (hg : ∀ a ∈ p :: xs, ∀ b ∈ p :: xs, a ≠ b → a.gammaCoord ≠ b.gammaCoord)
    {nMax : ℕ} (hn : t.leafCount ≤ nMax) :
    let res := insertLayer1 p t
    ∃ t', res.tree = some t' ∧
      (t'.map (·.gammaCoord)).IsBST ∧ t'.IsBBQuarter ∧
      (∀ y, y ∈ t'.toList ↔ y = p ∨ y ∈ xs) ∧
      2 * res.treeWork + t'.imbalancePotential ≤ t.imbalancePotential + 1206 * logBound nMax := by
  let _ : LinearOrder GrowingSquare := squareLinearOrder 2
  have hbst : t.IsBST := isBST_squareLinearOrder_of_map 2 hv.1
  have hres_bst := LeafTree.insertBB_isBST p hbst
  have hres_bb := LeafTree.insertBB_isBBQuarter p hv.2.1
  have hres_mem := LeafTree.insertBB_mem_iff p hbst
  have hres_vis := LeafTree.insertBB_visited_le_height p t
  have hres_am := LeafTree.insertBB_amortized p hv.2.1
  have hH : t.height ≤ 3 * logBound nMax :=
    le_trans (KineticRangeTree3D.height_le_three_mul_logBound hv.2.1)
      (Nat.mul_le_mul_left 3 (logBound_mono hn))
  refine ⟨(LeafTree.insertBB p t).1, rfl, ?_, hres_bb, fun y ↦ ?_, ?_⟩
  · apply isBST_map_of_squareLinearOrder 2 hres_bst.1
    intro a ha b hb hne
    have ha' : a ∈ p :: xs := by
      rcases (hres_mem a).mp ha with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem p (hv.2.2.mem_iff.mp h)
    have hb' : b ∈ p :: xs := by
      rcases (hres_mem b).mp hb with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem p (hv.2.2.mem_iff.mp h)
    exact hg a ha' b hb' hne
  · rw [hres_mem y, hv.2.2.mem_iff]
  · change 2 * ((LeafTree.insertBB p t).2.2 + (LeafTree.insertBB p t).2.1) +
        (LeafTree.insertBB p t).1.imbalancePotential ≤
      t.imbalancePotential + 1206 * logBound nMax
    omega

theorem deleteLayer1_spec (p : GrowingSquare) {t : Layer1Tree} {xs : List GrowingSquare}
    (hv : ValidLayer1 xs t)
    (hg : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → a.gammaCoord ≠ b.gammaCoord)
    {nMax : ℕ} (hn : t.leafCount ≤ nMax) :
    let res := deleteLayer1 p t
    (match res.tree with
    | none => t.toList = [p]
    | some t' =>
      (t'.map (·.gammaCoord)).IsBST ∧ t'.IsBBQuarter ∧
      ∀ y, y ∈ t'.toList ↔ y ≠ p ∧ y ∈ xs) ∧
    2 * res.treeWork + (match res.tree with | none => 0 | some t' => t'.imbalancePotential) ≤
      t.imbalancePotential + 1206 * logBound nMax := by
  have hbst := isBST_squareLinearOrder_of_map 2 hv.1
  have hspec := @LeafTree.deleteBB_spec GrowingSquare (squareLinearOrder 2) p t hbst
  have hbb := @LeafTree.deleteBB_isBBQuarter GrowingSquare (squareLinearOrder 2) p t hv.2.1
  have hvis := @LeafTree.deleteBB_visited_le_height GrowingSquare (squareLinearOrder 2) p t
  have ham := @LeafTree.deleteBB_amortized GrowingSquare (squareLinearOrder 2) p t hv.2.1
  have hH : t.height ≤ 3 * logBound nMax :=
    le_trans (KineticRangeTree3D.height_le_three_mul_logBound hv.2.1)
      (Nat.mul_le_mul_left 3 (logBound_mono hn))
  dsimp only [deleteLayer1]
  refine ⟨?_, ?_⟩
  · cases htr : (@LeafTree.deleteBB GrowingSquare (squareLinearOrder 2) p t).tree with
    | none => rw [htr] at hspec; exact hspec
    | some t' =>
      rw [htr] at hspec hbb
      refine ⟨?_, hbb, fun y ↦ by rw [hspec.2.2.2 y, hv.2.2.mem_iff]⟩
      apply isBST_map_of_squareLinearOrder 2 hspec.1
      intro a ha b hb hne
      exact hg a (hv.2.2.mem_iff.mp ((hspec.2.2.2 a).mp ha).2)
        b (hv.2.2.mem_iff.mp ((hspec.2.2.2 b).mp hb).2) hne
  · cases htr : (@LeafTree.deleteBB GrowingSquare (squareLinearOrder 2) p t).tree <;>
      (rw [htr] at ham; simp only at ham ⊢; omega)

/-- Concrete Layer-2 (secondary `y`-tree with ternary `γ`-tournaments) insertion. -/
noncomputable def insertLayer2 (nMax : ℕ) (p : GrowingSquare) :
    Layer2Tree → DynamicStepResult Layer2Tree
  | .leaf a assoc =>
    let _ : LinearOrder GrowingSquare := squareLinearOrder 1
    if p < a then
      let res1 := insertLayer1 p assoc
      let newAssoc := res1.tree.getD (LeafTree.leaf p)
      let t' := AugTree.node (AugTree.leaf p (LeafTree.leaf p)) (AugTree.leaf a assoc) newAssoc
      ⟨some t', res1.treeWork + 2, res1.affectedNodes + 2, res1.pointEntries + 2⟩
    else if a < p then
      let res1 := insertLayer1 p assoc
      let newAssoc := res1.tree.getD (LeafTree.leaf p)
      let t' := AugTree.node (AugTree.leaf a assoc) (AugTree.leaf p (LeafTree.leaf p)) newAssoc
      ⟨some t', res1.treeWork + 2, res1.affectedNodes + 2, res1.pointEntries + 2⟩
    else
      ⟨some (AugTree.leaf a assoc), 1, 1, 1⟩
  | .node l r assoc =>
    let _ : LinearOrder GrowingSquare := squareLinearOrder 1
    let resA := insertLayer1 p assoc
    let newAssoc := resA.tree.getD assoc
    if p ≤ l.skeleton.maxLeaf then
      let resL := insertLayer2 nMax p l
      let l' := resL.tree.getD l
      let rebal := AugTree.rebalanceAug (fun ys hy ↦ buildBalancedBy (·.gammaCoord) ys hy)
        l' r newAssoc
      let rwSum := (rebal.rebuiltSubtrees.map List.length).sum
      let L := logBound nMax
      ⟨some rebal.tree,
        resL.treeWork + resA.treeWork + rwSum + 1,
        resL.affectedNodes + resA.affectedNodes + 2 * rwSum + 1,
        resL.pointEntries + resA.pointEntries + 3 * L * rwSum + 1⟩
    else
      let resR := insertLayer2 nMax p r
      let r' := resR.tree.getD r
      let rebal := AugTree.rebalanceAug (fun ys hy ↦ buildBalancedBy (·.gammaCoord) ys hy)
        l r' newAssoc
      let rwSum := (rebal.rebuiltSubtrees.map List.length).sum
      let L := logBound nMax
      ⟨some rebal.tree,
        resR.treeWork + resA.treeWork + rwSum + 1,
        resR.affectedNodes + resA.affectedNodes + 2 * rwSum + 1,
        resR.pointEntries + resA.pointEntries + 3 * L * rwSum + 1⟩

theorem insertLayer2_skeleton_eq (nMax : ℕ) (p : GrowingSquare) (t2 : Layer2Tree) :
    ∃ t2', (insertLayer2 nMax p t2).tree = some t2' ∧
      t2'.skeleton = (@LeafTree.insertBB GrowingSquare (squareLinearOrder 1) p t2.skeleton).1 := by
  let _ : LinearOrder GrowingSquare := squareLinearOrder 1
  induction t2 with
  | leaf a assoc =>
    simp only [insertLayer2, AugTree.skeleton_leaf, LeafTree.insertBB_leaf_fst]
    split_ifs <;> exact ⟨_, rfl, rfl⟩
  | node l r assoc ihl ihr =>
    obtain ⟨l', hl'T, hl'S⟩ := ihl
    obtain ⟨r', hr'T, hr'S⟩ := ihr
    simp only [insertLayer2, AugTree.skeleton_node, LeafTree.insertBB_node_fst]
    split_ifs
    · rw [hl'T]; dsimp only [Option.getD_some]
      exact ⟨_, rfl, by simpa [hl'S] using (AugTree.rebalanceAug_skeleton _ l' r _).1⟩
    · rw [hr'T]; dsimp only [Option.getD_some]
      exact ⟨_, rfl, by simpa [hr'S] using (AugTree.rebalanceAug_skeleton _ l r' _).1⟩

/-- Factored potential/validity helper for the 3-metric Layer-2 rebalance step (left or right). -/
private theorem layer2_rebalance_combine {nMax : ℕ} {l l' r r' : Layer2Tree}
    {assoc a' : Layer1Tree} (wChild affChild entChild aCost : ℕ)
    (hL2 : 2 ≤ logBound nMax)
    (hl'Val : l'.IsValidAssoc ValidLayer1) (hr'Val : r'.IsValidAssoc ValidLayer1)
    (ha'Val : ValidLayer1 (l'.skeleton.toList ++ r'.skeleton.toList) a')
    (hndLR' : (l'.skeleton.toList ++ r'.skeleton.toList).Nodup)
    (hg : ∀ a ∈ l'.skeleton.toList ++ r'.skeleton.toList,
      ∀ b ∈ l'.skeleton.toList ++ r'.skeleton.toList, a ≠ b → a.gammaCoord ≠ b.gammaCoord)
    (hSkReb : 2 * (rebalanceNode l'.skeleton r'.skeleton).2 +
      (rebalanceNode l'.skeleton r'.skeleton).1.imbalancePotential ≤
      l'.skeleton.imbalancePotential + r'.skeleton.imbalancePotential +
        nodePotential l'.skeleton.leafCount r'.skeleton.leafCount + 200)
    (hNp : nodePotential l'.skeleton.leafCount r'.skeleton.leafCount ≤
      nodePotential l.skeleton.leafCount r.skeleton.leafCount + 200)
    (hAAm : 2 * aCost + a'.imbalancePotential ≤ assoc.imbalancePotential + 1206 * logBound nMax)
    (hPotW : 2 * wChild + (potential2D nMax l' + potential2D nMax r') ≤
      (potential2D nMax l + potential2D nMax r) +
        2410 * logBound nMax * (max l.skeleton.height r.skeleton.height))
    (hPotAff : 2 * affChild + (potential2D nMax l' + potential2D nMax r') ≤
      (potential2D nMax l + potential2D nMax r) +
        2410 * logBound nMax * (max l.skeleton.height r.skeleton.height))
    (hPotEnt : 2 * entChild + (potential2D nMax l' + potential2D nMax r') ≤
      (potential2D nMax l + potential2D nMax r) +
        2410 * logBound nMax * (max l.skeleton.height r.skeleton.height)) :
    let rebal := AugTree.rebalanceAug (fun zs hz ↦ buildBalancedBy (·.gammaCoord) zs hz) l' r' a'
    let rwSum := (rebal.rebuiltSubtrees.map List.length).sum
    let L := logBound nMax
    rebal.tree.IsValidAssoc ValidLayer1 ∧
    2 * (wChild + aCost + rwSum + 1) + potential2D nMax rebal.tree ≤
      potential2D nMax (AugTree.node l r assoc) +
        2410 * L * (AugTree.node l r assoc).skeleton.height ∧
    2 * (affChild + aCost + 2 * rwSum + 1) + potential2D nMax rebal.tree ≤
      potential2D nMax (AugTree.node l r assoc) +
        2410 * L * (AugTree.node l r assoc).skeleton.height ∧
    2 * (entChild + aCost + 3 * L * rwSum + 1) + potential2D nMax rebal.tree ≤
      potential2D nMax (AugTree.node l r assoc) +
        2410 * L * (AugTree.node l r assoc).skeleton.height := by
  set L := logBound nMax
  set rebal := AugTree.rebalanceAug (fun zs hz ↦ buildBalancedBy (·.gammaCoord) zs hz) l' r' a'
  have hreb_sk := AugTree.rebalanceAug_skeleton
    (fun zs hz ↦ buildBalancedBy (·.gammaCoord) zs hz) l' r' a'
  have hreb_sum := AugTree.rebalanceAug_rebuiltSubtrees_sum_le
    (fun zs hz ↦ buildBalancedBy (·.gammaCoord) zs hz) l' r' a'
  have hreb_pot := AugTree.rebalanceAug_sumAssocPot_le
    (fun zs hz ↦ buildBalancedBy (·.gammaCoord) zs hz)
    (fun zs hz ↦ buildBalancedBy_imbalancePotential (·.gammaCoord) zs hz) l' r' a'
  have hval : rebal.tree.IsValidAssoc ValidLayer1 :=
    AugTree.rebalanceAug_isValidAssoc _
      (fun hpr hv' ↦ ⟨hv'.1, hv'.2.1, hv'.2.2.trans hpr⟩) hl'Val hr'Val ha'Val hndLR'
      (fun zs hz hsubZ hndZ ↦ ⟨buildBalancedBy_isBST (·.gammaCoord) zs hz
          (fun a ha b hb ↦ hg a (hsubZ a ha) b (hsubZ b hb)) hndZ,
        buildBalancedBy_isBBQuarter (·.gammaCoord) zs hz,
        buildBalancedBy_toList_perm (·.gammaCoord) zs hz⟩)
  refine ⟨hval, ?_, ?_, ?_⟩
  all_goals
    simp only [potential2D, AugTree.skeleton_node, AugTree.sumAssocPot_node,
      imbalancePotential_node, height_node] at hPotW hPotAff hPotEnt ⊢
    rw [hreb_sk.1]
    have hrw_le : (rebal.rebuiltSubtrees.map List.length).sum ≤
        (rebalanceNode l'.skeleton r'.skeleton).2 := hreb_sk.2 ▸ hreb_sum
    have h1 : 3 * L * (2 * (rebalanceNode l'.skeleton r'.skeleton).2 +
        (rebalanceNode l'.skeleton r'.skeleton).1.imbalancePotential) ≤
        3 * L * (l'.skeleton.imbalancePotential + r'.skeleton.imbalancePotential +
          nodePotential l'.skeleton.leafCount r'.skeleton.leafCount + 200) :=
      Nat.mul_le_mul_left _ hSkReb
    have h2 : 3 * L * nodePotential l'.skeleton.leafCount r'.skeleton.leafCount ≤
        3 * L * (nodePotential l.skeleton.leafCount r.skeleton.leafCount + 200) :=
      Nat.mul_le_mul_left _ hNp
    have h3 : (rebal.rebuiltSubtrees.map List.length).sum * (3 * L) ≤
        (rebalanceNode l'.skeleton r'.skeleton).2 * (3 * L) := Nat.mul_le_mul_right _ hrw_le
    nlinarith

theorem insertLayer2_spec (nMax : ℕ) (p : GrowingSquare) {t2 : Layer2Tree}
    {xs : List GrowingSquare} (hv : ValidLayer2 xs t2)
    (hy : ∀ a ∈ p :: xs, ∀ b ∈ p :: xs, a ≠ b → a.y ≠ b.y)
    (hg : ∀ a ∈ p :: xs, ∀ b ∈ p :: xs, a ≠ b → a.gammaCoord ≠ b.gammaCoord)
    (hn : t2.skeleton.leafCount ≤ nMax) :
    let res := insertLayer2 nMax p t2
    ∃ t2', res.tree = some t2' ∧
      (t2'.skeleton.map (·.y)).IsBST ∧ t2'.skeleton.IsBBQuarter ∧
      t2'.IsValidAssoc ValidLayer1 ∧
      (∀ y, y ∈ t2'.skeleton.toList ↔ y = p ∨ y ∈ xs) ∧
      2 * res.treeWork + potential2D nMax t2' ≤
        potential2D nMax t2 + 7230 * (logBound nMax) ^ 2 ∧
      2 * res.affectedNodes + potential2D nMax t2' ≤
        potential2D nMax t2 + 7230 * (logBound nMax) ^ 2 ∧
      2 * res.pointEntries + potential2D nMax t2' ≤
        potential2D nMax t2 + 7230 * (logBound nMax) ^ 2 := by
  let _ : LinearOrder GrowingSquare := squareLinearOrder 1
  set L := logBound nMax
  have hL2 : 2 ≤ L := two_le_logBound nMax
  have hrec : ∀ (t : Layer2Tree) (ys : List GrowingSquare),
      ValidLayer2 ys t →
      (∀ a ∈ p :: ys, ∀ b ∈ p :: ys, a ≠ b → a.y ≠ b.y) →
      (∀ a ∈ p :: ys, ∀ b ∈ p :: ys, a ≠ b → a.gammaCoord ≠ b.gammaCoord) →
      t.skeleton.leafCount ≤ nMax →
      ∃ t', (insertLayer2 nMax p t).tree = some t' ∧
        t'.IsValidAssoc ValidLayer1 ∧
        2 * (insertLayer2 nMax p t).treeWork + potential2D nMax t' ≤
          potential2D nMax t + 2410 * L * t.skeleton.height ∧
        2 * (insertLayer2 nMax p t).affectedNodes + potential2D nMax t' ≤
          potential2D nMax t + 2410 * L * t.skeleton.height ∧
        2 * (insertLayer2 nMax p t).pointEntries + potential2D nMax t' ≤
          potential2D nMax t + 2410 * L * t.skeleton.height := by
    intro t
    induction t with
    | leaf a assoc =>
      intro ys hvT _ hgT hnT
      have hvalA : ValidLayer1 [a] assoc := (AugTree.isValidAssoc_leaf_iff _ _ _).mp hvT.2.2.1
      have hcntA : assoc.leafCount ≤ nMax := by
        rw [← assoc.toList_length, hvalA.2.2.length_eq]
        simpa only [AugTree.skeleton_leaf, leafCount_leaf, List.length_singleton] using hnT
      have hpotA0 : assoc.imbalancePotential = 0 :=
        imbalancePotential_eq_zero_of_leafCount_eq_one
          (by rw [← assoc.toList_length, hvalA.2.2.length_eq]; rfl)
      have hmem_pa : ∀ u ∈ p :: [a], u ∈ p :: ys := fun u hu ↦ by
        rcases List.mem_cons.mp hu with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem p (hvT.2.2.2.mem_iff.mp (by simpa using h'))
      have h1 := insertLayer1_spec p hvalA (fun u hu v hv' ↦ hgT u (hmem_pa u hu) v (hmem_pa v hv'))
        hcntA
      rcases h1 with ⟨a', ha'T, ha'BST, ha'BB, ha'Mem, ha'Am⟩
      have hnp : nodePotential 1 1 = 0 := nodePotential_eq_zero_of_lt (by omega)
      have hndA' : a'.toList.Nodup :=
        @isBST_nodup_gen GrowingSquare (squareLinearOrder 2) _
          (isBST_squareLinearOrder_of_map 2 ha'BST)
      unfold insertLayer2; dsimp only
      split_ifs with hlt1 hlt2
      · refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
        · have hperm2 : a'.toList.Perm ([p] ++ [a]) :=
            (List.perm_ext_iff_of_nodup hndA' (by simp [ne_of_lt hlt1])).mpr
              (fun y ↦ by rw [ha'Mem]; simp)
          rw [AugTree.isValidAssoc_node_iff]
          refine ⟨(AugTree.isValidAssoc_leaf_iff _ _ _).mpr
              ⟨by simp [LeafTree.map_leaf], isBBQuarter_leaf p, by simp⟩,
            hvT.2.2.1, ?_⟩
          rw [ha'T]; simp only [Option.getD_some, AugTree.skeleton_leaf, toList_leaf]
          exact ⟨ha'BST, ha'BB, hperm2⟩
        all_goals
          rw [ha'T]
          simp only [Option.getD_some, potential2D, AugTree.skeleton_node, AugTree.skeleton_leaf,
            imbalancePotential_node, imbalancePotential_leaf, leafCount_leaf,
            AugTree.sumAssocPot_node, AugTree.sumAssocPot_leaf, height_leaf, mul_one, hnp, hpotA0]
          change 2 * ((insertLayer1 p assoc).treeWork + 2) + _ ≤ _
          omega
      · refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
        · have hperm2 : a'.toList.Perm ([a] ++ [p]) :=
            (List.perm_ext_iff_of_nodup hndA' (by simp [ne_of_lt hlt2])).mpr
              (fun y ↦ by rw [ha'Mem]; simp [or_comm])
          rw [AugTree.isValidAssoc_node_iff]
          refine ⟨hvT.2.2.1, (AugTree.isValidAssoc_leaf_iff _ _ _).mpr
              ⟨by simp [LeafTree.map_leaf], isBBQuarter_leaf p, by simp⟩, ?_⟩
          rw [ha'T]; simp only [Option.getD_some, AugTree.skeleton_leaf, toList_leaf]
          exact ⟨ha'BST, ha'BB, hperm2⟩
        all_goals
          rw [ha'T]
          simp only [Option.getD_some, potential2D, AugTree.skeleton_node, AugTree.skeleton_leaf,
            imbalancePotential_node, imbalancePotential_leaf, leafCount_leaf,
            AugTree.sumAssocPot_node, AugTree.sumAssocPot_leaf, height_leaf, mul_one, hnp, hpotA0]
          change 2 * ((insertLayer1 p assoc).treeWork + 2) + _ ≤ _
          omega
      · refine ⟨_, rfl, hvT.2.2.1, ?_, ?_, ?_⟩ <;>
          (simp only [potential2D, AugTree.skeleton_leaf, height_leaf, mul_one]; omega)
    | node l r assoc ihl ihr =>
      intro ys hvT hyT hgT hnT
      rcases hvT with ⟨hbstT, hbbT, hvalNode, hpermT⟩
      rcases (AugTree.isValidAssoc_node_iff _ _ _ _).mp hvalNode with ⟨hvalL, hvalR, hvalA⟩
      rw [AugTree.skeleton_node, LeafTree.map_node, isBST_node_iff] at hbstT
      rw [AugTree.skeleton_node, isBBQuarter_node_iff] at hbbT
      rw [AugTree.skeleton_node, leafCount_node] at hnT
      have hsubL : ∀ a ∈ l.skeleton.toList, a ∈ ys := fun a ha ↦ hpermT.mem_iff.mp (by simp [ha])
      have hsubR : ∀ a ∈ r.skeleton.toList, a ∈ ys := fun a ha ↦ hpermT.mem_iff.mp (by simp [ha])
      have hsubLR : ∀ a ∈ l.skeleton.toList ++ r.skeleton.toList, a ∈ ys := fun a ha ↦
        hpermT.mem_iff.mp (by simpa using ha)
      have liftC : ∀ {zs : List GrowingSquare}, (∀ x ∈ zs, x ∈ ys) →
          ∀ x ∈ p :: zs, x ∈ p :: ys := fun hsub x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem p (hsub x h')
      have hcntA : assoc.leafCount ≤ nMax := by
        rw [← assoc.toList_length, hvalA.2.2.length_eq, List.length_append, toList_length,
          toList_length]; omega
      have hA := insertLayer1_spec p hvalA
        (fun a ha b hb ↦ hgT a (liftC hsubLR a ha) b (liftC hsubLR b hb)) hcntA
      rcases hA with ⟨a', ha'T, ha'BST, ha'BB, ha'Mem, ha'Am⟩
      have hbst_sk : (LeafTree.node l.skeleton r.skeleton).IsBST :=
        isBST_squareLinearOrder_of_map 1 (by rw [LeafTree.map_node, isBST_node_iff]; exact hbstT)
      have hndA' : a'.toList.Nodup :=
        @isBST_nodup_gen GrowingSquare (squareLinearOrder 2) _
          (isBST_squareLinearOrder_of_map 2 ha'BST)
      unfold insertLayer2; dsimp only
      split_ifs with hle
      · have hL_ih := ihl l.skeleton.toList ⟨hbstT.1, hbbT.1, hvalL, List.Perm.refl _⟩
          (fun a ha b hb ↦ hyT a (liftC hsubL a ha) b (liftC hsubL b hb))
          (fun a ha b hb ↦ hgT a (liftC hsubL a ha) b (liftC hsubL b hb)) (by omega)
        rcases hL_ih with ⟨l', hl'T, hl'Val, hl'W, hl'Aff, hl'Ent⟩
        obtain ⟨l'_, hl'_T, hl'_S⟩ := insertLayer2_skeleton_eq nMax p l
        rw [hl'T, Option.some.injEq] at hl'_T; subst hl'_T
        dsimp only; rw [hl'T, ha'T]; dsimp only [Option.getD_some]
        have hl'_cnt := LeafTree.insertBB_leafCount_le p l.skeleton
        have hl'_bb := LeafTree.insertBB_isBBQuarter p hbbT.1
        have hreb_sk_pot := LeafTree.rebalanceNode_potential (l := l'.skeleton) (r := r.skeleton)
          (hl'_S ▸ hl'_bb) hbbT.2.1 (by rw [hl'_S]; omega) (by rw [hl'_S]; omega)
        rw [imbalancePotential_node] at hreb_sk_pot
        have hndLR' : (l'.skeleton.toList ++ r.skeleton.toList).Nodup := by
          have hnd_all := isBST_nodup_gen (LeafTree.insertBB_isBST p hbst_sk).1
          simp only [LeafTree.insertBB_node_fst, hle, ↓reduceIte] at hnd_all
          rw [rebalanceNode_toList, ← hl'_S] at hnd_all; exact hnd_all
        have hmemLR' : ∀ y, y ∈ l'.skeleton.toList ++ r.skeleton.toList ↔
            y = p ∨ y ∈ l.skeleton.toList ++ r.skeleton.toList := fun y ↦ by
          have hbstL := (isBST_node_iff l.skeleton r.skeleton).mp hbst_sk
          rw [List.mem_append, List.mem_append, hl'_S, LeafTree.insertBB_mem_iff p hbstL.1]; tauto
        have hsubLR' : ∀ x ∈ l'.skeleton.toList ++ r.skeleton.toList, x ∈ p :: ys := fun x hx ↦
          liftC hsubLR x (List.mem_cons.mpr ((hmemLR' x).mp hx))
        have hmL := Nat.mul_le_mul_left (2410 * L) (le_max_left l.skeleton.height r.skeleton.height)
        have hcomb := layer2_rebalance_combine (nMax := nMax) (l := l) (l' := l') (r := r) (r' := r)
          (assoc := assoc) (a' := a')
          (insertLayer2 nMax p l).treeWork (insertLayer2 nMax p l).affectedNodes
          (insertLayer2 nMax p l).pointEntries (insertLayer1 p assoc).treeWork hL2 hl'Val hvalR
          ⟨ha'BST, ha'BB, (List.perm_ext_iff_of_nodup hndA' hndLR').mpr
            (fun y ↦ by rw [ha'Mem, hmemLR'])⟩ hndLR'
          (fun a ha b hb ↦ hgT a (hsubLR' a ha) b (hsubLR' b hb))
          hreb_sk_pot (nodePotential_add_one_left_le hbbT.2.2.1 hbbT.2.2.2 (hl'_S ▸ hl'_cnt))
          ha'Am (by change _ ≤ _ + 2410 * L * _; linarith)
          (by change _ ≤ _ + 2410 * L * _; linarith) (by change _ ≤ _ + 2410 * L * _; linarith)
        exact ⟨_, rfl, hcomb.1, hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2⟩
      · have hR_ih := ihr r.skeleton.toList ⟨hbstT.2.1, hbbT.2.1, hvalR, List.Perm.refl _⟩
          (fun a ha b hb ↦ hyT a (liftC hsubR a ha) b (liftC hsubR b hb))
          (fun a ha b hb ↦ hgT a (liftC hsubR a ha) b (liftC hsubR b hb)) (by omega)
        rcases hR_ih with ⟨r', hr'T, hr'Val, hr'W, hr'Aff, hr'Ent⟩
        obtain ⟨r'_, hr'_T, hr'_S⟩ := insertLayer2_skeleton_eq nMax p r
        rw [hr'T, Option.some.injEq] at hr'_T; subst hr'_T
        dsimp only; rw [hr'T, ha'T]; dsimp only [Option.getD_some]
        have hr'_cnt := LeafTree.insertBB_leafCount_le p r.skeleton
        have hr'_bb := LeafTree.insertBB_isBBQuarter p hbbT.2.1
        have hreb_sk_pot := LeafTree.rebalanceNode_potential (l := l.skeleton) (r := r'.skeleton)
          hbbT.1 (hr'_S ▸ hr'_bb) (by rw [hr'_S]; omega) (by rw [hr'_S]; omega)
        rw [imbalancePotential_node] at hreb_sk_pot
        have hndLR' : (l.skeleton.toList ++ r'.skeleton.toList).Nodup := by
          have hnd_all := isBST_nodup_gen (LeafTree.insertBB_isBST p hbst_sk).1
          simp only [LeafTree.insertBB_node_fst, hle, ↓reduceIte] at hnd_all
          rw [rebalanceNode_toList, ← hr'_S] at hnd_all; exact hnd_all
        have hmemLR' : ∀ y, y ∈ l.skeleton.toList ++ r'.skeleton.toList ↔
            y = p ∨ y ∈ l.skeleton.toList ++ r.skeleton.toList := fun y ↦ by
          have hbstR := (isBST_node_iff l.skeleton r.skeleton).mp hbst_sk
          rw [List.mem_append, List.mem_append, hr'_S, LeafTree.insertBB_mem_iff p hbstR.2.1]; tauto
        have hsubLR' : ∀ x ∈ l.skeleton.toList ++ r'.skeleton.toList, x ∈ p :: ys := fun x hx ↦
          liftC hsubLR x (List.mem_cons.mpr ((hmemLR' x).mp hx))
        have hmR := Nat.mul_le_mul_left (2410 * L)
          (le_max_right l.skeleton.height r.skeleton.height)
        have hcomb := layer2_rebalance_combine (nMax := nMax) (l := l) (l' := l) (r := r) (r' := r')
          (assoc := assoc) (a' := a')
          (insertLayer2 nMax p r).treeWork (insertLayer2 nMax p r).affectedNodes
          (insertLayer2 nMax p r).pointEntries (insertLayer1 p assoc).treeWork hL2 hvalL hr'Val
          ⟨ha'BST, ha'BB, (List.perm_ext_iff_of_nodup hndA' hndLR').mpr
            (fun y ↦ by rw [ha'Mem, hmemLR'])⟩ hndLR'
          (fun a ha b hb ↦ hgT a (hsubLR' a ha) b (hsubLR' b hb))
          hreb_sk_pot (nodePotential_add_one_right_le hbbT.2.2.1 hbbT.2.2.2 (hr'_S ▸ hr'_cnt))
          ha'Am (by change _ ≤ _ + 2410 * L * _; linarith)
          (by change _ ≤ _ + 2410 * L * _; linarith) (by change _ ≤ _ + 2410 * L * _; linarith)
        exact ⟨_, rfl, hcomb.1, hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2⟩
  obtain ⟨t2', ht2'T, ht2'Val, ht2'W, ht2'Aff, ht2'Ent⟩ := hrec t2 xs hv hy hg hn
  obtain ⟨t2'_, ht2'_T, ht2'_S⟩ := insertLayer2_skeleton_eq nMax p t2
  rw [ht2'T, Option.some.injEq] at ht2'_T; subst ht2'_T
  have hbst_sk : t2.skeleton.IsBST := isBST_squareLinearOrder_of_map 1 hv.1
  have hbst' := (LeafTree.insertBB_isBST p hbst_sk).1
  have hbb' := LeafTree.insertBB_isBBQuarter p hv.2.1
  have hmem' := LeafTree.insertBB_mem_iff p hbst_sk
  have hH : t2.skeleton.height ≤ 3 * L :=
    le_trans (KineticRangeTree3D.height_le_three_mul_logBound hv.2.1)
      (Nat.mul_le_mul_left 3 (logBound_mono hn))
  have hmul : 2410 * L * t2.skeleton.height ≤ 7230 * L ^ 2 := by nlinarith
  refine ⟨t2', ht2'T, ?_, ht2'_S ▸ hbb', ht2'Val,
    fun y ↦ by rw [ht2'_S, hmem' y, hv.2.2.2.mem_iff],
    le_trans ht2'W (Nat.add_le_add_left hmul _),
    le_trans ht2'Aff (Nat.add_le_add_left hmul _),
    le_trans ht2'Ent (Nat.add_le_add_left hmul _)⟩
  apply isBST_map_of_squareLinearOrder 1 (ht2'_S ▸ hbst')
  intro a ha b hb hne
  have ha' : a ∈ p :: xs := by
    rw [ht2'_S, hmem' a, hv.2.2.2.mem_iff] at ha
    rcases ha with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h
  have hb' : b ∈ p :: xs := by
    rw [ht2'_S, hmem' b, hv.2.2.2.mem_iff] at hb
    rcases hb with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h
  exact hy a ha' b hb' hne

/-- Concrete Layer-2 (secondary `y`-tree with ternary `γ`-tournaments) deletion. -/
noncomputable def deleteLayer2 (nMax : ℕ) (p : GrowingSquare) :
    Layer2Tree → DynamicStepResult Layer2Tree
  | .leaf a assoc =>
    let _ : LinearOrder GrowingSquare := squareLinearOrder 1
    if p = a then ⟨none, 1, 1, 1⟩ else ⟨some (AugTree.leaf a assoc), 1, 1, 1⟩
  | .node l r assoc =>
    let _ : LinearOrder GrowingSquare := squareLinearOrder 1
    if p ≤ l.skeleton.maxLeaf then
      let resL := deleteLayer2 nMax p l
      match resL.tree with
      | none =>
        ⟨some r, resL.treeWork + 1, resL.affectedNodes + 1, resL.pointEntries + 1⟩
      | some l' =>
        let resA := deleteLayer1 p assoc
        let newAssoc := resA.tree.getD assoc
        let rebal := AugTree.rebalanceAug (fun ys hy ↦ buildBalancedBy (·.gammaCoord) ys hy)
          l' r newAssoc
        let rwSum := (rebal.rebuiltSubtrees.map List.length).sum
        let L := logBound nMax
        ⟨some rebal.tree,
          resL.treeWork + resA.treeWork + rwSum + 1,
          resL.affectedNodes + resA.affectedNodes + 2 * rwSum + 1,
          resL.pointEntries + resA.pointEntries + 3 * L * rwSum + 1⟩
    else
      let resR := deleteLayer2 nMax p r
      match resR.tree with
      | none =>
        ⟨some l, resR.treeWork + 1, resR.affectedNodes + 1, resR.pointEntries + 1⟩
      | some r' =>
        let resA := deleteLayer1 p assoc
        let newAssoc := resA.tree.getD assoc
        let rebal := AugTree.rebalanceAug (fun ys hy ↦ buildBalancedBy (·.gammaCoord) ys hy)
          l r' newAssoc
        let rwSum := (rebal.rebuiltSubtrees.map List.length).sum
        let L := logBound nMax
        ⟨some rebal.tree,
          resR.treeWork + resA.treeWork + rwSum + 1,
          resR.affectedNodes + resA.affectedNodes + 2 * rwSum + 1,
          resR.pointEntries + resA.pointEntries + 3 * L * rwSum + 1⟩

theorem deleteLayer2_skeleton_eq (nMax : ℕ) (p : GrowingSquare) (t2 : Layer2Tree) :
    (deleteLayer2 nMax p t2).tree.map AugTree.skeleton =
      (@LeafTree.deleteBB GrowingSquare (squareLinearOrder 1) p t2.skeleton).tree := by
  let _ : LinearOrder GrowingSquare := squareLinearOrder 1
  induction t2 with
  | leaf a assoc =>
    simp only [deleteLayer2, AugTree.skeleton_leaf, LeafTree.deleteBB_leaf_tree]
    split_ifs <;> rfl
  | node l r assoc ihl ihr =>
    simp only [deleteLayer2, AugTree.skeleton_node, LeafTree.deleteBB_node_tree]
    split_ifs
    · cases hL : (deleteLayer2 nMax p l).tree with
      | none => rw [hL] at ihl; simp only [Option.map_none] at ihl; rw [← ihl]; rfl
      | some l' =>
        rw [hL] at ihl; simp only [Option.map_some] at ihl; rw [← ihl]
        simpa using congrArg Option.some (AugTree.rebalanceAug_skeleton _ l' r _).1
    · cases hR : (deleteLayer2 nMax p r).tree with
      | none => rw [hR] at ihr; simp only [Option.map_none] at ihr; rw [← ihr]; rfl
      | some r' =>
        rw [hR] at ihr; simp only [Option.map_some] at ihr; rw [← ihr]
        simpa using congrArg Option.some (AugTree.rebalanceAug_skeleton _ l r' _).1

theorem deleteLayer2_spec (nMax : ℕ) (p : GrowingSquare) {t2 : Layer2Tree}
    {xs : List GrowingSquare} (hv : ValidLayer2 xs t2)
    (hy : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → a.y ≠ b.y)
    (hg : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → a.gammaCoord ≠ b.gammaCoord)
    (hn : t2.skeleton.leafCount ≤ nMax) :
    let res := deleteLayer2 nMax p t2
    (match res.tree with
    | none => t2.skeleton.toList = [p]
    | some t2' =>
      (t2'.skeleton.map (·.y)).IsBST ∧ t2'.skeleton.IsBBQuarter ∧
      t2'.IsValidAssoc ValidLayer1 ∧
      ∀ y, y ∈ t2'.skeleton.toList ↔ y ≠ p ∧ y ∈ xs) ∧
    2 * res.treeWork + (match res.tree with | none => 0 | some t2' => potential2D nMax t2') ≤
      potential2D nMax t2 + 7230 * (logBound nMax) ^ 2 ∧
    2 * res.affectedNodes + (match res.tree with | none => 0 | some t2' => potential2D nMax t2') ≤
      potential2D nMax t2 + 7230 * (logBound nMax) ^ 2 ∧
    2 * res.pointEntries + (match res.tree with | none => 0 | some t2' => potential2D nMax t2') ≤
      potential2D nMax t2 + 7230 * (logBound nMax) ^ 2 := by
  let _ : LinearOrder GrowingSquare := squareLinearOrder 1
  set L := logBound nMax
  have hL2 : 2 ≤ L := two_le_logBound nMax
  have hrec : ∀ (t : Layer2Tree) (ys : List GrowingSquare),
      ValidLayer2 ys t →
      (∀ a ∈ ys, ∀ b ∈ ys, a ≠ b → a.y ≠ b.y) →
      (∀ a ∈ ys, ∀ b ∈ ys, a ≠ b → a.gammaCoord ≠ b.gammaCoord) →
      t.skeleton.leafCount ≤ nMax →
      (match (deleteLayer2 nMax p t).tree with
      | none => True
      | some t' => t'.IsValidAssoc ValidLayer1) ∧
      2 * (deleteLayer2 nMax p t).treeWork +
        (match (deleteLayer2 nMax p t).tree with | none => 0 | some t' => potential2D nMax t') ≤
        potential2D nMax t + 2410 * L * t.skeleton.height ∧
      2 * (deleteLayer2 nMax p t).affectedNodes +
        (match (deleteLayer2 nMax p t).tree with | none => 0 | some t' => potential2D nMax t') ≤
        potential2D nMax t + 2410 * L * t.skeleton.height ∧
      2 * (deleteLayer2 nMax p t).pointEntries +
        (match (deleteLayer2 nMax p t).tree with | none => 0 | some t' => potential2D nMax t') ≤
        potential2D nMax t + 2410 * L * t.skeleton.height := by
    intro t
    induction t with
    | leaf a assoc =>
      intro ys hvT _ _ _
      unfold deleteLayer2; dsimp only; split_ifs
      · refine ⟨trivial, ?_, ?_, ?_⟩ <;>
          (simp only [AugTree.skeleton_leaf, height_leaf, mul_one]; omega)
      · refine ⟨hvT.2.2.1, ?_, ?_, ?_⟩ <;>
          (simp only [AugTree.skeleton_leaf, height_leaf, mul_one]; omega)
    | node l r assoc ihl ihr =>
      intro ys hvT hyT hgT hnT
      rcases hvT with ⟨hbstT, hbbT, hvalNode, hpermT⟩
      rcases (AugTree.isValidAssoc_node_iff _ _ _ _).mp hvalNode with ⟨hvalL, hvalR, hvalA⟩
      rw [AugTree.skeleton_node, LeafTree.map_node, isBST_node_iff] at hbstT
      rw [AugTree.skeleton_node, isBBQuarter_node_iff] at hbbT
      rw [AugTree.skeleton_node, leafCount_node] at hnT
      have hsubL : ∀ a ∈ l.skeleton.toList, a ∈ ys := fun a ha ↦ hpermT.mem_iff.mp (by simp [ha])
      have hsubR : ∀ a ∈ r.skeleton.toList, a ∈ ys := fun a ha ↦ hpermT.mem_iff.mp (by simp [ha])
      have hsubLR : ∀ a ∈ l.skeleton.toList ++ r.skeleton.toList, a ∈ ys := fun a ha ↦
        hpermT.mem_iff.mp (by simpa using ha)
      have hcntA : assoc.leafCount ≤ nMax := by
        rw [← assoc.toList_length, hvalA.2.2.length_eq, List.length_append, toList_length,
          toList_length]; omega
      have hA_ge2 : 2 ≤ assoc.leafCount := by
        rw [← assoc.toList_length, hvalA.2.2.length_eq, List.length_append, toList_length,
          toList_length]
        have := l.skeleton.one_le_leafCount; have := r.skeleton.one_le_leafCount; omega
      have hA_some : ∃ a', (deleteLayer1 p assoc).tree = some a' := by
        have hlc := @LeafTree.deleteBB_leafCount GrowingSquare (squareLinearOrder 2) p assoc
        cases htr : (@LeafTree.deleteBB GrowingSquare (squareLinearOrder 2) p assoc).tree with
        | none => rw [htr] at hlc; omega
        | some a' => exact ⟨a', by unfold deleteLayer1; exact htr⟩
      rcases hA_some with ⟨a', ha'T⟩
      have hA := deleteLayer1_spec p hvalA
        (fun a ha b hb ↦ hgT a (hsubLR a ha) b (hsubLR b hb)) hcntA
      dsimp only at hA; rw [ha'T] at hA
      rcases hA with ⟨⟨ha'BST, ha'BB, ha'Mem⟩, ha'Am⟩
      have hbst_sk : (LeafTree.node l.skeleton r.skeleton).IsBST :=
        isBST_squareLinearOrder_of_map 1 (by rw [LeafTree.map_node, isBST_node_iff]; exact hbstT)
      have hndA' : a'.toList.Nodup :=
        @isBST_nodup_gen GrowingSquare (squareLinearOrder 2) _
          (isBST_squareLinearOrder_of_map 2 ha'BST)
      unfold deleteLayer2; dsimp only
      split_ifs with hle
      · have hL_ih := ihl l.skeleton.toList ⟨hbstT.1, hbbT.1, hvalL, List.Perm.refl _⟩
          (fun a ha b hb ↦ hyT a (hsubL a ha) b (hsubL b hb))
          (fun a ha b hb ↦ hgT a (hsubL a ha) b (hsubL b hb)) (by omega)
        rcases hL_ih with ⟨hl'Val, hl'W, hl'Aff, hl'Ent⟩
        have hskL := deleteLayer2_skeleton_eq nMax p l
        cases htrL : (deleteLayer2 nMax p l).tree with
        | none =>
          rw [htrL] at hl'W hl'Aff hl'Ent
          refine ⟨hvalR, ?_, ?_, ?_⟩
          all_goals
            simp only [potential2D, AugTree.skeleton_node, AugTree.sumAssocPot_node,
              imbalancePotential_node, height_node] at hl'W hl'Aff hl'Ent ⊢
            have hmul : 2410 * L * (l.skeleton.height + 1) ≤
                2410 * L * (max l.skeleton.height r.skeleton.height + 1) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_max_left _ _) 1)
            nlinarith
        | some l' =>
          rw [htrL] at hl'Val hl'W hl'Aff hl'Ent hskL
          have hskL' : (LeafTree.deleteBB p l.skeleton).tree = some l'.skeleton := hskL.symm
          rw [ha'T]; dsimp only [Option.getD_some]
          have hl'_cnt := LeafTree.deleteBB_leafCount p l.skeleton; rw [hskL'] at hl'_cnt
          have hl'_bb := LeafTree.deleteBB_isBBQuarter p hbbT.1; rw [hskL'] at hl'_bb
          have hreb_sk_pot := LeafTree.rebalanceNode_potential (l := l'.skeleton) (r := r.skeleton)
            hl'_bb hbbT.2.1 (by omega) (by omega)
          rw [imbalancePotential_node] at hreb_sk_pot
          have hspec_all := LeafTree.deleteBB_spec p hbst_sk
          have htr_all : (LeafTree.deleteBB p (LeafTree.node l.skeleton r.skeleton)).tree =
              some (rebalanceNode l'.skeleton r.skeleton).1 := by
            rw [LeafTree.deleteBB_node_tree]; simp only [hle, ↓reduceIte, hskL']
          rw [htr_all] at hspec_all
          have hndLR' : (l'.skeleton.toList ++ r.skeleton.toList).Nodup := by
            rw [← rebalanceNode_toList]; exact isBST_nodup_gen hspec_all.1
          have hmemLR' : ∀ y, y ∈ l'.skeleton.toList ++ r.skeleton.toList ↔
              y ≠ p ∧ y ∈ l.skeleton.toList ++ r.skeleton.toList := fun y ↦ by
            rw [← rebalanceNode_toList, hspec_all.2.2.2 y, toList_node]
          have hmL := Nat.mul_le_mul_left (2410 * L)
            (le_max_left l.skeleton.height r.skeleton.height)
          exact layer2_rebalance_combine (nMax := nMax) (l := l) (l' := l') (r := r) (r' := r)
            (assoc := assoc) (a' := a')
            (deleteLayer2 nMax p l).treeWork (deleteLayer2 nMax p l).affectedNodes
            (deleteLayer2 nMax p l).pointEntries (deleteLayer1 p assoc).treeWork hL2 hl'Val hvalR
            ⟨ha'BST, ha'BB, (List.perm_ext_iff_of_nodup hndA' hndLR').mpr
              (fun y ↦ by rw [ha'Mem, hmemLR'])⟩ hndLR'
            (fun a ha b hb ↦ hgT a (hsubLR a ((hmemLR' a).mp ha).2)
              b (hsubLR b ((hmemLR' b).mp hb).2))
            hreb_sk_pot (nodePotential_sub_one_left_le hl'_cnt) ha'Am
            (by change _ ≤ _ + 2410 * L * _; linarith)
            (by change _ ≤ _ + 2410 * L * _; linarith)
            (by change _ ≤ _ + 2410 * L * _; linarith)
      · have hR_ih := ihr r.skeleton.toList ⟨hbstT.2.1, hbbT.2.1, hvalR, List.Perm.refl _⟩
          (fun a ha b hb ↦ hyT a (hsubR a ha) b (hsubR b hb))
          (fun a ha b hb ↦ hgT a (hsubR a ha) b (hsubR b hb)) (by omega)
        rcases hR_ih with ⟨hr'Val, hr'W, hr'Aff, hr'Ent⟩
        have hskR := deleteLayer2_skeleton_eq nMax p r
        cases htrR : (deleteLayer2 nMax p r).tree with
        | none =>
          rw [htrR] at hr'W hr'Aff hr'Ent
          refine ⟨hvalL, ?_, ?_, ?_⟩
          all_goals
            simp only [potential2D, AugTree.skeleton_node, AugTree.sumAssocPot_node,
              imbalancePotential_node, height_node] at hr'W hr'Aff hr'Ent ⊢
            have hmul : 2410 * L * (r.skeleton.height + 1) ≤
                2410 * L * (max l.skeleton.height r.skeleton.height + 1) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_max_right _ _) 1)
            nlinarith
        | some r' =>
          rw [htrR] at hr'Val hr'W hr'Aff hr'Ent hskR
          have hskR' : (LeafTree.deleteBB p r.skeleton).tree = some r'.skeleton := hskR.symm
          rw [ha'T]; dsimp only [Option.getD_some]
          have hr'_cnt := LeafTree.deleteBB_leafCount p r.skeleton; rw [hskR'] at hr'_cnt
          have hr'_bb := LeafTree.deleteBB_isBBQuarter p hbbT.2.1; rw [hskR'] at hr'_bb
          have hreb_sk_pot := LeafTree.rebalanceNode_potential (l := l.skeleton) (r := r'.skeleton)
            hbbT.1 hr'_bb (by omega) (by omega)
          rw [imbalancePotential_node] at hreb_sk_pot
          have hspec_all := LeafTree.deleteBB_spec p hbst_sk
          have htr_all : (LeafTree.deleteBB p (LeafTree.node l.skeleton r.skeleton)).tree =
              some (rebalanceNode l.skeleton r'.skeleton).1 := by
            rw [LeafTree.deleteBB_node_tree]; simp only [hle, ↓reduceIte, hskR']
          rw [htr_all] at hspec_all
          have hndLR' : (l.skeleton.toList ++ r'.skeleton.toList).Nodup := by
            rw [← rebalanceNode_toList]; exact isBST_nodup_gen hspec_all.1
          have hmemLR' : ∀ y, y ∈ l.skeleton.toList ++ r'.skeleton.toList ↔
              y ≠ p ∧ y ∈ l.skeleton.toList ++ r.skeleton.toList := fun y ↦ by
            rw [← rebalanceNode_toList, hspec_all.2.2.2 y, toList_node]
          have hmR := Nat.mul_le_mul_left (2410 * L)
            (le_max_right l.skeleton.height r.skeleton.height)
          exact layer2_rebalance_combine (nMax := nMax) (l := l) (l' := l) (r := r) (r' := r')
            (assoc := assoc) (a' := a')
            (deleteLayer2 nMax p r).treeWork (deleteLayer2 nMax p r).affectedNodes
            (deleteLayer2 nMax p r).pointEntries (deleteLayer1 p assoc).treeWork hL2 hvalL hr'Val
            ⟨ha'BST, ha'BB, (List.perm_ext_iff_of_nodup hndA' hndLR').mpr
              (fun y ↦ by rw [ha'Mem, hmemLR'])⟩ hndLR'
            (fun a ha b hb ↦ hgT a (hsubLR a ((hmemLR' a).mp ha).2)
              b (hsubLR b ((hmemLR' b).mp hb).2))
            hreb_sk_pot (nodePotential_sub_one_right_le hr'_cnt) ha'Am
            (by change _ ≤ _ + 2410 * L * _; linarith)
            (by change _ ≤ _ + 2410 * L * _; linarith)
            (by change _ ≤ _ + 2410 * L * _; linarith)
  obtain ⟨ht2'Val, ht2'W, ht2'Aff, ht2'Ent⟩ := hrec t2 xs hv hy hg hn
  have hsk := deleteLayer2_skeleton_eq nMax p t2
  have hbst_sk : t2.skeleton.IsBST := isBST_squareLinearOrder_of_map 1 hv.1
  have hspec_sk := LeafTree.deleteBB_spec p hbst_sk
  have hbb_sk := LeafTree.deleteBB_isBBQuarter p hv.2.1
  have hH : t2.skeleton.height ≤ 3 * L :=
    le_trans (KineticRangeTree3D.height_le_three_mul_logBound hv.2.1)
      (Nat.mul_le_mul_left 3 (logBound_mono hn))
  have hmul : 2410 * L * t2.skeleton.height ≤ 7230 * L ^ 2 := by nlinarith
  refine ⟨?_, le_trans ht2'W (Nat.add_le_add_left hmul _),
    le_trans ht2'Aff (Nat.add_le_add_left hmul _),
    le_trans ht2'Ent (Nat.add_le_add_left hmul _)⟩
  cases htr : (deleteLayer2 nMax p t2).tree with
  | none =>
    rw [htr] at hsk; simp only [Option.map_none] at hsk; rw [← hsk] at hspec_sk; exact hspec_sk
  | some t2' =>
    rw [htr] at ht2'Val hsk; simp only [Option.map_some] at hsk; rw [← hsk] at hspec_sk hbb_sk
    refine ⟨?_, hbb_sk, ht2'Val, fun y ↦ by rw [hspec_sk.2.2.2 y, hv.2.2.2.mem_iff]⟩
    apply isBST_map_of_squareLinearOrder 1 hspec_sk.1
    intro a ha b hb hne
    have ha' : a ∈ xs := hv.2.2.2.mem_iff.mp ((hspec_sk.2.2.2 a).mp ha).2
    have hb' : b ∈ xs := hv.2.2.2.mem_iff.mp ((hspec_sk.2.2.2 b).mp hb).2
    exact hy a ha' b hb' hne

end Papers.arxiv_1706_10195
