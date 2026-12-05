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

public import Papers.arxiv_1706_10195.LeafTree
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete `BB[1/4]` Trees, Rotations, and Mehlhorn's Amortized Rebalancing Potential

Formalizes concrete `BB[1/4]` weight-balanced leaf-oriented binary search trees with balanced
construction (`buildBalanced`), single and double rotations (`rebalanceNode`), insertion
(`insertBB`), deletion (`deleteBB`), `O(log n)` height bounds, and Mehlhorn's amortized
rebalancing potential theorem (`main.tex:734-757`) for Castermans, Speckmann, Staals, and
Verbeek, *Agglomerative Clustering of Growing Squares* (`arXiv:1706.10195`).

## Main definitions

- `Papers.«arxiv-1706.10195».LeafTree.IsBBQuarter`: exact integer `BB[1/4]` invariant.
- `Papers.«arxiv-1706.10195».LeafTree.buildBalanced`: balanced construction from a nonempty list.
- `Papers.«arxiv-1706.10195».LeafTree.nodePotential`, `imbalancePotential`.
- `Papers.«arxiv-1706.10195».LeafTree.rebalanceNode`, `BBUpdateResult`, `insertBB`, `deleteBB`.

## Main results

- `LeafTree.isBBQuarter_iff_isBBAlpha`, `LeafTree.isBBQuarter_height_le_log`.
- `LeafTree.rebalanceNode_isBBQuarter`, `LeafTree.rebalanceNode_potential`.
- `LeafTree.insertBB_isBST`, `LeafTree.insertBB_isBBQuarter`, `LeafTree.insertBB_amortized`.
- `LeafTree.deleteBB_spec`, `LeafTree.deleteBB_isBBQuarter`, `LeafTree.deleteBB_amortized`.
-/

public section

namespace Papers.arxiv_1706_10195

namespace LeafTree

variable {α : Type*}

/-- Exact integer `BB[1/4]` balance invariant: at every internal node `node l r`,
`l.leafCount ≤ 3 * r.leafCount` and `r.leafCount ≤ 3 * l.leafCount`. -/
def IsBBQuarter : LeafTree α → Prop
  | .leaf _ => True
  | .node l r =>
    l.IsBBQuarter ∧ r.IsBBQuarter ∧
    l.leafCount ≤ 3 * r.leafCount ∧ r.leafCount ≤ 3 * l.leafCount

@[simp]
theorem isBBQuarter_leaf (a : α) : (leaf a).IsBBQuarter := trivial

theorem isBBQuarter_node_iff (l r : LeafTree α) :
    (node l r).IsBBQuarter ↔
      l.IsBBQuarter ∧ r.IsBBQuarter ∧
      l.leafCount ≤ 3 * r.leafCount ∧ r.leafCount ≤ 3 * l.leafCount := Iff.rfl

theorem isBBQuarter_iff_isBBAlpha (t : LeafTree α) :
    t.IsBBQuarter ↔ t.IsBBAlpha (1 / 4) := by
  induction t with
  | leaf a => simp
  | node l r ihl ihr =>
    rw [isBBQuarter_node_iff, isBBAlpha_node_iff, ihl, ihr]
    constructor <;> rintro ⟨hl, hr, h1, h2⟩ <;> refine ⟨hl, hr, ?_, ?_⟩
    · have : (r.leafCount : ℝ) ≤ 3 * (l.leafCount : ℝ) := by exact_mod_cast h2
      push_cast; linarith
    · have : (l.leafCount : ℝ) ≤ 3 * (r.leafCount : ℝ) := by exact_mod_cast h1
      push_cast; linarith
    · push_cast at h2
      have : (l.leafCount : ℝ) ≤ 3 * (r.leafCount : ℝ) := by linarith
      exact_mod_cast this
    · push_cast at h1
      have : (r.leafCount : ℝ) ≤ 3 * (l.leafCount : ℝ) := by linarith
      exact_mod_cast this

theorem isBBQuarter_subtreeAt {t sub : LeafTree α} (hb : t.IsBBQuarter)
    {u : NodePath} (h : t.subtreeAt u = some sub) : sub.IsBBQuarter :=
  (isBBQuarter_iff_isBBAlpha sub).mpr
    (isBBAlpha_subtreeAt ((isBBQuarter_iff_isBBAlpha t).mp hb) h)

/-- Height bound for `BB[1/4]` trees: `t.height ≤ 3 * Nat.log 2 t.leafCount + 3`. -/
theorem isBBQuarter_height_le_log {t : LeafTree α} (hb : t.IsBBQuarter) :
    t.height ≤ 3 * Nat.log 2 t.leafCount + 3 := by
  have hpow := pow_height_le_leafCount (α_bal := 1 / 4) (by norm_num)
    ((isBBQuarter_iff_isBBAlpha t).mp hb)
  have hbase : (1 : ℝ) / (1 - 1 / 4) = 4 / 3 := by norm_num
  rw [hbase] at hpow
  set q := (t.height - 1) / 3
  have h2le : (2 : ℝ) ^ q ≤ (4 / 3 : ℝ) ^ (t.height - 1) := by
    have hcube : (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 := by norm_num
    calc
      (2 : ℝ) ^ q ≤ ((4 / 3 : ℝ) ^ 3) ^ q := pow_le_pow_left₀ (by norm_num) hcube q
      _ = (4 / 3 : ℝ) ^ (3 * q) := by rw [← pow_mul]
      _ ≤ (4 / 3 : ℝ) ^ (t.height - 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le (t.height - 1) 3)
  have h2nat : 2 ^ q ≤ t.leafCount := by
    have : ((2 ^ q : ℕ) : ℝ) ≤ (t.leafCount : ℝ) := by
      push_cast; exact le_trans h2le hpow
    exact_mod_cast this
  have hqle : q ≤ Nat.log 2 t.leafCount :=
    Nat.le_log_of_pow_le (by norm_num) h2nat
  omega

/-- Local imbalance potential at an internal node `(l, r)` for Mehlhorn's amortized `BB[1/4]`
rebalancing analysis: zero for small nodes (`w < 100`) or well-balanced nodes
(`|w_L - w_R| ≤ (23/50) w`), and at least `2 * w` whenever `1/4`-balance fails with `w ≥ 100`. -/
def nodePotential (wL wR : ℕ) : ℕ :=
  if wL + wR < 100 then 0
  else 50 * Int.natAbs ((wL : ℤ) - (wR : ℤ)) - 23 * (wL + wR)

theorem nodePotential_eq_zero_of_lt {wL wR : ℕ} (h : wL + wR < 100) :
    nodePotential wL wR = 0 := by
  simp [nodePotential, h]

private theorem nodePotential_eq_zero_of_balanced {wL wR : ℕ}
    (h1 : 27 * wL ≤ 73 * wR) (h2 : 27 * wR ≤ 73 * wL) :
    nodePotential wL wR = 0 := by
  unfold nodePotential
  split_ifs
  · rfl
  · omega

private theorem two_mul_le_nodePotential_of_unbalanced {wL wR : ℕ}
    (hbig : 100 ≤ wL + wR) (hunb : 3 * wL < wR ∨ 3 * wR < wL) :
    2 * (wL + wR) ≤ nodePotential wL wR := by
  unfold nodePotential
  split_ifs with hlt
  · omega
  · rcases hunb with h | h <;> omega

theorem nodePotential_add_one_left_le {wL wL' wR : ℕ}
    (hb1 : wL ≤ 3 * wR) (hb2 : wR ≤ 3 * wL) (h1 : wL ≤ wL' ∧ wL' ≤ wL + 1) :
    nodePotential wL' wR ≤ nodePotential wL wR + 200 := by
  unfold nodePotential
  split_ifs <;> omega

theorem nodePotential_add_one_right_le {wL wR wR' : ℕ}
    (hb1 : wL ≤ 3 * wR) (hb2 : wR ≤ 3 * wL) (h1 : wR ≤ wR' ∧ wR' ≤ wR + 1) :
    nodePotential wL wR' ≤ nodePotential wL wR + 200 := by
  unfold nodePotential
  split_ifs <;> omega

theorem nodePotential_sub_one_left_le {wL wL' wR : ℕ}
    (h1 : wL' ≤ wL ∧ wL ≤ wL' + 1) :
    nodePotential wL' wR ≤ nodePotential wL wR + 200 := by
  unfold nodePotential
  split_ifs <;> omega

theorem nodePotential_sub_one_right_le {wL wR wR' : ℕ}
    (h1 : wR' ≤ wR ∧ wR ≤ wR' + 1) :
    nodePotential wL wR' ≤ nodePotential wL wR + 200 := by
  unfold nodePotential
  split_ifs <;> omega

/-- Total imbalance potential summed over all internal nodes of a tree. -/
def imbalancePotential : LeafTree α → ℕ
  | .leaf _ => 0
  | .node l r => l.imbalancePotential + r.imbalancePotential + nodePotential l.leafCount r.leafCount

@[simp]
theorem imbalancePotential_leaf (a : α) : (leaf a).imbalancePotential = 0 := by rfl

@[simp]
theorem imbalancePotential_node (l r : LeafTree α) :
    (node l r).imbalancePotential =
      l.imbalancePotential + r.imbalancePotential + nodePotential l.leafCount r.leafCount := by rfl

/-- Build a perfectly balanced `LeafTree` from a nonempty list `xs`, splitting evenly at
`xs.length / 2`. -/
@[expose] def buildBalanced : (xs : List α) → xs ≠ [] → LeafTree α
  | [a], _ => leaf a
  | a :: b :: rest, _ =>
    let xs := a :: b :: rest
    let mid := xs.length / 2
    let left := xs.take mid
    let right := xs.drop mid
    have _hleft_lt : left.length < xs.length := by
      simp only [left, mid, xs, List.length_take, List.length_cons]; omega
    have _hright_lt : right.length < xs.length := by
      simp only [right, mid, xs, List.length_drop, List.length_cons]; omega
    have hleft_ne : left ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [left, mid, xs, List.length_take, List.length_cons, List.length_nil] at this; omega
    have hright_ne : right ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [right, mid, xs, List.length_drop, List.length_cons, List.length_nil] at this; omega
    node (buildBalanced left hleft_ne) (buildBalanced right hright_ne)
termination_by xs _ => xs.length

private theorem buildBalanced_ind {P : ∀ (ys : List α), ys ≠ [] → Prop}
    (hsingle : ∀ a, P [a] (List.cons_ne_nil _ _))
    (hstep : ∀ (a b : α) (tl : List α)
      (hL_ne : (a :: b :: tl).take ((a :: b :: tl).length / 2) ≠ [])
      (hR_ne : (a :: b :: tl).drop ((a :: b :: tl).length / 2) ≠ []),
      P ((a :: b :: tl).take ((a :: b :: tl).length / 2)) hL_ne →
      P ((a :: b :: tl).drop ((a :: b :: tl).length / 2)) hR_ne →
      P (a :: b :: tl) (List.cons_ne_nil _ _)) :
    ∀ (xs : List α) (hne : xs ≠ []), P xs hne := by
  intro xs hne
  suffices ∀ n (ys : List α) (hy : ys ≠ []), ys.length = n → P ys hy from
    this xs.length xs hne rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ys hy hlen
    cases ys with
    | nil => exact absurd rfl hy
    | cons a rest =>
      cases rest with
      | nil => exact hsingle a
      | cons b tl =>
        set zs := a :: b :: tl
        set mid := zs.length / 2
        have hlenL : (zs.take mid).length < n := by
          simp only [List.length_take, mid, zs, List.length_cons] at hlen ⊢; omega
        have hlenR : (zs.drop mid).length < n := by
          simp only [List.length_drop, mid, zs, List.length_cons] at hlen ⊢; omega
        have hL_ne : zs.take mid ≠ [] := by
          intro h; have := congrArg List.length h
          simp only [List.length_take, mid, zs, List.length_cons, List.length_nil] at this; omega
        have hR_ne : zs.drop mid ≠ [] := by
          intro h; have := congrArg List.length h
          simp only [List.length_drop, mid, zs, List.length_cons, List.length_nil] at this; omega
        exact hstep a b tl hL_ne hR_ne (ih _ hlenL _ hL_ne rfl) (ih _ hlenR _ hR_ne rfl)

theorem buildBalanced_toList (xs : List α) (hne : xs ≠ []) :
    (buildBalanced xs hne).toList = xs := by
  refine buildBalanced_ind (P := fun ys hy ↦ (buildBalanced ys hy).toList = ys)
    (fun a ↦ by simp [buildBalanced]) (fun a b tl hL hR ihL ihR ↦ ?_) xs hne
  unfold buildBalanced
  rw [toList_node, ihL, ihR, List.take_append_drop]

theorem buildBalanced_leafCount (xs : List α) (hne : xs ≠ []) :
    (buildBalanced xs hne).leafCount = xs.length := by
  rw [← toList_length, buildBalanced_toList]

theorem buildBalanced_isBST [LinearOrder α] (xs : List α) (hne : xs ≠ [])
    (hsort : xs.Pairwise (· < ·)) : (buildBalanced xs hne).IsBST := by
  refine buildBalanced_ind (P := fun ys hy ↦ ys.Pairwise (· < ·) → (buildBalanced ys hy).IsBST)
    (fun a _ ↦ by simp [buildBalanced]) (fun a b tl hL hR ihL ihR hys ↦ ?_) xs hne hsort
  unfold buildBalanced
  rw [isBST_node_iff]
  set zs := a :: b :: tl
  set mid := zs.length / 2
  have hsplit : zs = zs.take mid ++ zs.drop mid := (List.take_append_drop mid zs).symm
  have hsort' : (zs.take mid ++ zs.drop mid).Pairwise (· < ·) := hsplit ▸ hys
  rw [List.pairwise_append] at hsort'
  refine ⟨ihL hsort'.1, ihR hsort'.2.1, ?_⟩
  have hmax : (buildBalanced (zs.take mid) hL).maxLeaf ∈ zs.take mid := by
    have h1 := maxLeaf_mem (buildBalanced (zs.take mid) hL)
    rwa [buildBalanced_toList] at h1
  have hmin : (buildBalanced (zs.drop mid) hR).minLeaf ∈ zs.drop mid := by
    have h1 := minLeaf_mem (buildBalanced (zs.drop mid) hR)
    rwa [buildBalanced_toList] at h1
  exact hsort'.2.2 _ hmax _ hmin

theorem buildBalanced_isBBQuarter (xs : List α) (hne : xs ≠ []) :
    (buildBalanced xs hne).IsBBQuarter := by
  refine buildBalanced_ind (P := fun ys hy ↦ (buildBalanced ys hy).IsBBQuarter)
    (fun a ↦ by simp [buildBalanced]) (fun a b tl hL hR ihL ihR ↦ ?_) xs hne
  unfold buildBalanced
  rw [isBBQuarter_node_iff]
  refine ⟨ihL, ihR, ?_, ?_⟩ <;>
  · rw [buildBalanced_leafCount, buildBalanced_leafCount]
    simp only [List.length_take, List.length_drop, List.length_cons]; omega

theorem buildBalanced_imbalancePotential (xs : List α) (hne : xs ≠ []) :
    (buildBalanced xs hne).imbalancePotential = 0 := by
  refine buildBalanced_ind (P := fun ys hy ↦ (buildBalanced ys hy).imbalancePotential = 0)
    (fun a ↦ by simp [buildBalanced]) (fun a b tl hL hR ihL ihR ↦ ?_) xs hne
  unfold buildBalanced
  rw [imbalancePotential_node, ihL, ihR, zero_add, zero_add,
    buildBalanced_leafCount, buildBalanced_leafCount]
  apply nodePotential_eq_zero_of_balanced <;>
    simp only [List.length_take, List.length_drop, List.length_cons] <;> omega

/-- Height of a perfectly balanced `buildBalanced` tree: at most `Nat.log 2 xs.length + 2`. -/
theorem buildBalanced_height_le (xs : List α) (hne : xs ≠ []) :
    (buildBalanced xs hne).height ≤ Nat.log 2 xs.length + 2 := by
  have haux : ∀ n (ys : List α) (hy : ys ≠ []), ys.length ≤ 2 ^ n →
      (buildBalanced ys hy).height ≤ n + 1 := by
    intro n
    induction n with
    | zero =>
      intro ys hy hlen
      cases ys with
      | nil => exact absurd rfl hy
      | cons a rest =>
        cases rest with
        | nil => simp [buildBalanced]
        | cons b tl => simp only [List.length_cons, pow_zero] at hlen; omega
    | succ n ih =>
      intro ys hy hlen
      cases ys with
      | nil => exact absurd rfl hy
      | cons a rest =>
        cases rest with
        | nil => simp [buildBalanced]
        | cons b tl =>
          unfold buildBalanced
          rw [height_node]
          have hL : ((a :: b :: tl).take ((a :: b :: tl).length / 2)).length ≤ 2 ^ n := by
            simp only [List.length_take, List.length_cons] at hlen ⊢
            rw [Nat.pow_succ] at hlen
            omega
          have hR : ((a :: b :: tl).drop ((a :: b :: tl).length / 2)).length ≤ 2 ^ n := by
            simp only [List.length_drop, List.length_cons] at hlen ⊢
            rw [Nat.pow_succ] at hlen
            omega
          have hL_ne : (a :: b :: tl).take ((a :: b :: tl).length / 2) ≠ [] := by
            intro h; have := congrArg List.length h
            simp only [List.length_take, List.length_cons, List.length_nil] at this; omega
          have hR_ne : (a :: b :: tl).drop ((a :: b :: tl).length / 2) ≠ [] := by
            intro h; have := congrArg List.length h
            simp only [List.length_drop, List.length_cons, List.length_nil] at this; omega
          have ihL := ih _ hL_ne hL
          have ihR := ih _ hR_ne hR
          omega
  have hlt : xs.length < 2 ^ (Nat.log 2 xs.length + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) xs.length
  exact haux (Nat.log 2 xs.length + 1) xs hne (le_of_lt hlt)

/-- Rebalance an internal node `(l, r)` via single or double `BB[1/4]` rotation when unbalanced.
Returns `(rebalancedTree, rebuiltWeight)` where `rebuiltWeight` is `0` if no rotation occurred
and `l.leafCount + r.leafCount` if a rotation occurred. -/
@[expose] def rebalanceNode (l r : LeafTree α) : LeafTree α × ℕ :=
  if 3 * l.leafCount < r.leafCount then
    match r with
    | .leaf _ => (node l r, 0)
    | .node rl rr =>
      if 2 * rl.leafCount ≤ 3 * rr.leafCount then
        (node (node l rl) rr, l.leafCount + rl.leafCount + rr.leafCount)
      else
        match rl with
        | .leaf _ => (node (node l rl) rr, l.leafCount + rl.leafCount + rr.leafCount)
        | .node rll rlr =>
          (node (node l rll) (node rlr rr),
            l.leafCount + rll.leafCount + rlr.leafCount + rr.leafCount)
  else if 3 * r.leafCount < l.leafCount then
    match l with
    | .leaf _ => (node l r, 0)
    | .node ll lr =>
      if 2 * lr.leafCount ≤ 3 * ll.leafCount then
        (node ll (node lr r), ll.leafCount + lr.leafCount + r.leafCount)
      else
        match lr with
        | .leaf _ => (node ll (node lr r), ll.leafCount + lr.leafCount + r.leafCount)
        | .node lrl lrr =>
          (node (node ll lrl) (node lrr r),
            ll.leafCount + lrl.leafCount + lrr.leafCount + r.leafCount)
  else
    (node l r, 0)

theorem rebalanceNode_toList (l r : LeafTree α) :
    (rebalanceNode l r).1.toList = l.toList ++ r.toList := by
  unfold rebalanceNode
  split_ifs with h1 h2
  · cases r with
    | leaf _ => simp
    | node rl rr =>
      dsimp only
      split_ifs
      · simp [List.append_assoc]
      · cases rl with
        | leaf _ => simp [List.append_assoc]
        | node rll rlr => simp [List.append_assoc]
  · cases l with
    | leaf _ => simp
    | node ll lr =>
      dsimp only
      split_ifs
      · simp [List.append_assoc]
      · cases lr with
        | leaf _ => simp [List.append_assoc]
        | node lrl lrr => simp [List.append_assoc]
  · simp

theorem rebalanceNode_leafCount (l r : LeafTree α) :
    (rebalanceNode l r).1.leafCount = l.leafCount + r.leafCount := by
  rw [← toList_length, rebalanceNode_toList, List.length_append, toList_length, toList_length]

theorem rebalanceNode_isBST [LinearOrder α] {l r : LeafTree α}
    (hl : l.IsBST) (hr : r.IsBST) (hord : l.maxLeaf < r.minLeaf) :
    (rebalanceNode l r).1.IsBST := by
  unfold rebalanceNode
  split_ifs with h1 h2
  · cases r with
    | leaf _ => exact (isBST_node_iff l _).mpr ⟨hl, hr, hord⟩
    | node rl rr =>
      dsimp only
      rcases (isBST_node_iff rl rr).mp hr with ⟨hrl, hrr, hrord⟩
      rw [minLeaf_node] at hord
      split_ifs
      · exact (isBST_node_iff _ _).mpr
          ⟨(isBST_node_iff _ _).mpr ⟨hl, hrl, hord⟩, hrr, by simpa using hrord⟩
      · cases rl with
        | leaf _ =>
          exact (isBST_node_iff _ _).mpr
            ⟨(isBST_node_iff _ _).mpr ⟨hl, hrl, hord⟩, hrr, by simpa using hrord⟩
        | node rll rlr =>
          rcases (isBST_node_iff rll rlr).mp hrl with ⟨hrll, hrlr, hrlord⟩
          rw [minLeaf_node] at hord
          rw [maxLeaf_node] at hrord
          exact (isBST_node_iff _ _).mpr
            ⟨(isBST_node_iff _ _).mpr ⟨hl, hrll, hord⟩,
             (isBST_node_iff _ _).mpr ⟨hrlr, hrr, hrord⟩, by simpa using hrlord⟩
  · cases l with
    | leaf _ => exact (isBST_node_iff _ r).mpr ⟨hl, hr, hord⟩
    | node ll lr =>
      dsimp only
      rcases (isBST_node_iff ll lr).mp hl with ⟨hll, hlr, hlord⟩
      rw [maxLeaf_node] at hord
      split_ifs
      · exact (isBST_node_iff _ _).mpr
          ⟨hll, (isBST_node_iff _ _).mpr ⟨hlr, hr, hord⟩, by simpa using hlord⟩
      · cases lr with
        | leaf _ =>
          exact (isBST_node_iff _ _).mpr
            ⟨hll, (isBST_node_iff _ _).mpr ⟨hlr, hr, hord⟩, by simpa using hlord⟩
        | node lrl lrr =>
          rcases (isBST_node_iff lrl lrr).mp hlr with ⟨hlrl, hlrr, hlrord⟩
          rw [maxLeaf_node] at hord
          rw [minLeaf_node] at hlord
          exact (isBST_node_iff _ _).mpr
            ⟨(isBST_node_iff _ _).mpr ⟨hll, hlrl, hlord⟩,
             (isBST_node_iff _ _).mpr ⟨hlrr, hr, hord⟩, by simpa using hlrord⟩
  · exact (isBST_node_iff l r).mpr ⟨hl, hr, hord⟩

/-- `rebalanceNode` restores `IsBBQuarter` whenever `l` and `r` are `IsBBQuarter` and the weight
ratio is off by at most one single-leaf update. -/
theorem rebalanceNode_isBBQuarter {l r : LeafTree α}
    (hl : l.IsBBQuarter) (hr : r.IsBBQuarter)
    (h1 : r.leafCount ≤ 3 * l.leafCount + 3) (h2 : l.leafCount ≤ 3 * r.leafCount + 3) :
    (rebalanceNode l r).1.IsBBQuarter := by
  have hlw := l.one_le_leafCount
  have hrw := r.one_le_leafCount
  unfold rebalanceNode
  split_ifs with hlt1 hlt2
  · cases r with
    | leaf _ => simp only [leafCount_leaf] at hlt1; omega
    | node rl rr =>
      dsimp only
      have hrlw := rl.one_le_leafCount
      have hrrw := rr.one_le_leafCount
      rcases (isBBQuarter_node_iff rl rr).mp hr with ⟨hrl, hrr, hrl1, hrl2⟩
      simp only [leafCount_node] at hlt1 h1 h2
      split_ifs with hcond
      · exact (isBBQuarter_node_iff _ _).mpr
          ⟨(isBBQuarter_node_iff _ _).mpr ⟨hl, hrl, by omega, by omega⟩, hrr,
            by simp only [leafCount_node]; omega, by simp only [leafCount_node]; omega⟩
      · cases rl with
        | leaf _ => simp only [leafCount_leaf] at hcond; omega
        | node rll rlr =>
          have hrllw := rll.one_le_leafCount
          have hrlrw := rlr.one_le_leafCount
          rcases (isBBQuarter_node_iff rll rlr).mp hrl with ⟨hrll, hrlr, hrll1, hrll2⟩
          simp only [leafCount_node] at hlt1 h1 h2 hrl1 hrl2 hcond
          exact (isBBQuarter_node_iff _ _).mpr
            ⟨(isBBQuarter_node_iff _ _).mpr ⟨hl, hrll, by omega, by omega⟩,
             (isBBQuarter_node_iff _ _).mpr ⟨hrlr, hrr, by omega, by omega⟩,
              by simp only [leafCount_node]; omega, by simp only [leafCount_node]; omega⟩
  · cases l with
    | leaf _ => simp only [leafCount_leaf] at hlt2; omega
    | node ll lr =>
      dsimp only
      have hllw := ll.one_le_leafCount
      have hlrw := lr.one_le_leafCount
      rcases (isBBQuarter_node_iff ll lr).mp hl with ⟨hll, hlr, hll1, hll2⟩
      simp only [leafCount_node] at hlt1 hlt2 h1 h2
      split_ifs with hcond
      · exact (isBBQuarter_node_iff _ _).mpr
          ⟨hll, (isBBQuarter_node_iff _ _).mpr ⟨hlr, hr, by omega, by omega⟩,
            by simp only [leafCount_node]; omega, by simp only [leafCount_node]; omega⟩
      · cases lr with
        | leaf _ => simp only [leafCount_leaf] at hcond; omega
        | node lrl lrr =>
          have hlrlw := lrl.one_le_leafCount
          have hlrrw := lrr.one_le_leafCount
          rcases (isBBQuarter_node_iff lrl lrr).mp hlr with ⟨hlrl, hlrr, hlrl1, hlrl2⟩
          simp only [leafCount_node] at hlt1 hlt2 h1 h2 hll1 hll2 hcond
          exact (isBBQuarter_node_iff _ _).mpr
            ⟨(isBBQuarter_node_iff _ _).mpr ⟨hll, hlrl, by omega, by omega⟩,
             (isBBQuarter_node_iff _ _).mpr ⟨hlrr, hr, by omega, by omega⟩,
              by simp only [leafCount_node]; omega, by simp only [leafCount_node]; omega⟩
  · exact (isBBQuarter_node_iff l r).mpr ⟨hl, hr, by omega, by omega⟩

/-- **Mehlhorn Potential Drop Lemma for `rebalanceNode`**:
Whenever `l, r` are `IsBBQuarter` and off by at most one update, `rebalanceNode` pays for its
entire rebuilt weight (up to constant `200` for small nodes of size `< 100`) from the drop in
`imbalancePotential`. -/
theorem rebalanceNode_potential {l r : LeafTree α}
    (hl : l.IsBBQuarter) (hr : r.IsBBQuarter)
    (h1 : r.leafCount ≤ 3 * l.leafCount + 3) (h2 : l.leafCount ≤ 3 * r.leafCount + 3) :
    2 * (rebalanceNode l r).2 + (rebalanceNode l r).1.imbalancePotential ≤
      (node l r).imbalancePotential + 200 := by
  have hlw := l.one_le_leafCount
  have hrw := r.one_le_leafCount
  unfold rebalanceNode
  split_ifs with hlt1 hlt2
  · cases r with
    | leaf _ => simp only [leafCount_leaf] at hlt1; omega
    | node rl rr =>
      dsimp only
      have hrlw := rl.one_le_leafCount
      have hrrw := rr.one_le_leafCount
      rcases (isBBQuarter_node_iff rl rr).mp hr with ⟨hrl, hrr, hrl1, hrl2⟩
      simp only [leafCount_node] at hlt1 h1 h2
      split_ifs with hcond
      · simp only [imbalancePotential_node, leafCount_node]
        by_cases hbig : 100 ≤ l.leafCount + (rl.leafCount + rr.leafCount)
        · have hp1 : nodePotential l.leafCount rl.leafCount = 0 :=
            nodePotential_eq_zero_of_balanced (by omega) (by omega)
          have hp2 : nodePotential (l.leafCount + rl.leafCount) rr.leafCount = 0 :=
            nodePotential_eq_zero_of_balanced (by omega) (by omega)
          have hdrop : 2 * (l.leafCount + (rl.leafCount + rr.leafCount)) ≤
              nodePotential l.leafCount (rl.leafCount + rr.leafCount) :=
            two_mul_le_nodePotential_of_unbalanced hbig (Or.inl hlt1)
          omega
        · have hp1 : nodePotential l.leafCount rl.leafCount = 0 :=
            nodePotential_eq_zero_of_lt (by omega)
          have hp2 : nodePotential (l.leafCount + rl.leafCount) rr.leafCount = 0 :=
            nodePotential_eq_zero_of_lt (by omega)
          omega
      · cases rl with
        | leaf _ => simp only [leafCount_leaf] at hcond; omega
        | node rll rlr =>
          have hrllw := rll.one_le_leafCount
          have hrlrw := rlr.one_le_leafCount
          rcases (isBBQuarter_node_iff rll rlr).mp hrl with ⟨hrll, hrlr, hrll1, hrll2⟩
          simp only [leafCount_node] at hlt1 h1 h2 hrl1 hrl2 hcond
          simp only [imbalancePotential_node, leafCount_node]
          by_cases hbig : 100 ≤ l.leafCount + (rll.leafCount + rlr.leafCount + rr.leafCount)
          · have hp1 : nodePotential l.leafCount rll.leafCount = 0 :=
              nodePotential_eq_zero_of_balanced (by omega) (by omega)
            have hp2 : nodePotential rlr.leafCount rr.leafCount = 0 :=
              nodePotential_eq_zero_of_balanced (by omega) (by omega)
            have hp3 : nodePotential (l.leafCount + rll.leafCount)
                (rlr.leafCount + rr.leafCount) = 0 :=
              nodePotential_eq_zero_of_balanced (by omega) (by omega)
            have hdrop : 2 * (l.leafCount + (rll.leafCount + rlr.leafCount + rr.leafCount)) ≤
                nodePotential l.leafCount (rll.leafCount + rlr.leafCount + rr.leafCount) :=
              two_mul_le_nodePotential_of_unbalanced hbig (Or.inl hlt1)
            omega
          · have hp1 : nodePotential l.leafCount rll.leafCount = 0 :=
              nodePotential_eq_zero_of_lt (by omega)
            have hp2 : nodePotential rlr.leafCount rr.leafCount = 0 :=
              nodePotential_eq_zero_of_lt (by omega)
            have hp3 : nodePotential (l.leafCount + rll.leafCount)
                (rlr.leafCount + rr.leafCount) = 0 :=
              nodePotential_eq_zero_of_lt (by omega)
            omega
  · cases l with
    | leaf _ => simp only [leafCount_leaf] at hlt2; omega
    | node ll lr =>
      dsimp only
      have hllw := ll.one_le_leafCount
      have hlrw := lr.one_le_leafCount
      rcases (isBBQuarter_node_iff ll lr).mp hl with ⟨hll, hlr, hll1, hll2⟩
      simp only [leafCount_node] at hlt1 hlt2 h1 h2
      split_ifs with hcond
      · simp only [imbalancePotential_node, leafCount_node]
        by_cases hbig : 100 ≤ ll.leafCount + lr.leafCount + r.leafCount
        · have hp1 : nodePotential lr.leafCount r.leafCount = 0 :=
            nodePotential_eq_zero_of_balanced (by omega) (by omega)
          have hp2 : nodePotential ll.leafCount (lr.leafCount + r.leafCount) = 0 :=
            nodePotential_eq_zero_of_balanced (by omega) (by omega)
          have hdrop : 2 * (ll.leafCount + lr.leafCount + r.leafCount) ≤
              nodePotential (ll.leafCount + lr.leafCount) r.leafCount :=
            two_mul_le_nodePotential_of_unbalanced hbig (Or.inr hlt2)
          omega
        · have hp1 : nodePotential lr.leafCount r.leafCount = 0 :=
            nodePotential_eq_zero_of_lt (by omega)
          have hp2 : nodePotential ll.leafCount (lr.leafCount + r.leafCount) = 0 :=
            nodePotential_eq_zero_of_lt (by omega)
          omega
      · cases lr with
        | leaf _ => simp only [leafCount_leaf] at hcond; omega
        | node lrl lrr =>
          have hlrlw := lrl.one_le_leafCount
          have hlrrw := lrr.one_le_leafCount
          rcases (isBBQuarter_node_iff lrl lrr).mp hlr with ⟨hlrl, hlrr, hlrl1, hlrl2⟩
          simp only [leafCount_node] at hlt1 hlt2 h1 h2 hll1 hll2 hcond
          simp only [imbalancePotential_node, leafCount_node]
          by_cases hbig : 100 ≤ ll.leafCount + (lrl.leafCount + lrr.leafCount) + r.leafCount
          · have hp1 : nodePotential ll.leafCount lrl.leafCount = 0 :=
              nodePotential_eq_zero_of_balanced (by omega) (by omega)
            have hp2 : nodePotential lrr.leafCount r.leafCount = 0 :=
              nodePotential_eq_zero_of_balanced (by omega) (by omega)
            have hp3 : nodePotential (ll.leafCount + lrl.leafCount)
                (lrr.leafCount + r.leafCount) = 0 :=
              nodePotential_eq_zero_of_balanced (by omega) (by omega)
            have hdrop : 2 * (ll.leafCount + (lrl.leafCount + lrr.leafCount) + r.leafCount) ≤
                nodePotential (ll.leafCount + (lrl.leafCount + lrr.leafCount)) r.leafCount :=
              two_mul_le_nodePotential_of_unbalanced hbig (Or.inr hlt2)
            omega
          · have hp1 : nodePotential ll.leafCount lrl.leafCount = 0 :=
              nodePotential_eq_zero_of_lt (by omega)
            have hp2 : nodePotential lrr.leafCount r.leafCount = 0 :=
              nodePotential_eq_zero_of_lt (by omega)
            have hp3 : nodePotential (ll.leafCount + lrl.leafCount)
                (lrr.leafCount + r.leafCount) = 0 :=
              nodePotential_eq_zero_of_lt (by omega)
            omega
  · simp only [mul_zero, zero_add]; omega

/-- Result of a `BB[1/4]` insertion or deletion, tracking the updated tree, the total rebuilt
subtree weight across all rotations, and the number of visited path nodes. -/
@[ext]
structure BBUpdateResult (α : Type*) where
  /-- The updated tree (or `none` if the last leaf was deleted). -/
  tree : Option (LeafTree α)
  /-- Total leaf weight of all nodes rotated during this update. -/
  rebuiltWeight : ℕ
  /-- Number of tree nodes visited along the search path. -/
  visited : ℕ

/-- Insert element `x` into a `BB[1/4]` BST (no-op if `x` is already present), returning the
updated tree, total rebuilt weight, and visited node count (`main.tex:735-748`). -/
@[expose] def insertBB [LinearOrder α] (x : α) : LeafTree α → LeafTree α × ℕ × ℕ
  | .leaf a =>
    if x < a then (node (leaf x) (leaf a), 0, 1)
    else if a < x then (node (leaf a) (leaf x), 0, 1)
    else (leaf a, 0, 1)
  | .node l r =>
    if x ≤ l.maxLeaf then
      let resL := insertBB x l
      let reb := rebalanceNode resL.1 r
      (reb.1, resL.2.1 + reb.2, resL.2.2 + 1)
    else
      let resR := insertBB x r
      let reb := rebalanceNode l resR.1
      (reb.1, resR.2.1 + reb.2, resR.2.2 + 1)

theorem insertBB_leaf_fst [LinearOrder α] (x a : α) :
    (insertBB x (leaf a)).1 =
      if x < a then node (leaf x) (leaf a)
      else if a < x then node (leaf a) (leaf x)
      else leaf a := by
  unfold insertBB; split_ifs <;> rfl

theorem insertBB_node_fst [LinearOrder α] (x : α) (l r : LeafTree α) :
    (insertBB x (node l r)).1 =
      if x ≤ l.maxLeaf then (rebalanceNode (insertBB x l).1 r).1
      else (rebalanceNode l (insertBB x r).1).1 := by
  conv_lhs => unfold insertBB
  split_ifs <;> rfl

theorem insertBB_leafCount_le [LinearOrder α] (x : α) (t : LeafTree α) :
    t.leafCount ≤ (insertBB x t).1.leafCount ∧ (insertBB x t).1.leafCount ≤ t.leafCount + 1 := by
  induction t with
  | leaf a =>
    unfold insertBB
    split_ifs <;> simp
  | node l r ihl ihr =>
    unfold insertBB
    split_ifs
    · dsimp only
      rw [rebalanceNode_leafCount, leafCount_node]; omega
    · dsimp only
      rw [rebalanceNode_leafCount, leafCount_node]; omega

theorem insertBB_visited_le_height [LinearOrder α] (x : α) (t : LeafTree α) :
    (insertBB x t).2.2 ≤ t.height := by
  induction t with
  | leaf a =>
    unfold insertBB; split_ifs <;> simp
  | node l r ihl ihr =>
    unfold insertBB
    split_ifs <;> simp only [height_node] <;> omega

theorem insertBB_mem_iff [LinearOrder α] (x : α) {t : LeafTree α} (ht : t.IsBST) (y : α) :
    y ∈ (insertBB x t).1.toList ↔ y = x ∨ y ∈ t.toList := by
  induction t with
  | leaf a =>
    unfold insertBB
    split_ifs with h1 h2
    · simp [or_comm]
    · simp [or_comm]
    · have hxa : x = a := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst hxa; simp
  | node l r ihl ihr =>
    rcases (isBST_node_iff l r).mp ht with ⟨hl, hr, _⟩
    unfold insertBB
    split_ifs with hle
    · dsimp only
      rw [rebalanceNode_toList, List.mem_append, ihl hl, toList_node, List.mem_append]
      tauto
    · dsimp only
      rw [rebalanceNode_toList, List.mem_append, ihr hr, toList_node, List.mem_append]
      tauto

theorem insertBB_isBST [LinearOrder α] (x : α) {t : LeafTree α} (ht : t.IsBST) :
    (insertBB x t).1.IsBST ∧
    (insertBB x t).1.minLeaf = min x t.minLeaf ∧
    (insertBB x t).1.maxLeaf = max x t.maxLeaf := by
  induction t with
  | leaf a =>
    unfold insertBB
    split_ifs with h1 h2
    · refine ⟨(isBST_node_iff _ _).mpr ⟨isBST_leaf x, isBST_leaf a, by simpa using h1⟩, ?_, ?_⟩
      · simp [min_eq_left (le_of_lt h1)]
      · simp [max_eq_right (le_of_lt h1)]
    · refine ⟨(isBST_node_iff _ _).mpr ⟨isBST_leaf a, isBST_leaf x, by simpa using h2⟩, ?_, ?_⟩
      · simp [min_eq_right (le_of_lt h2)]
      · simp [max_eq_left (le_of_lt h2)]
    · have hxa : x = a := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst hxa; exact ⟨isBST_leaf x, by simp, by simp⟩
  | node l r ihl ihr =>
    rcases (isBST_node_iff l r).mp ht with ⟨hl, hr, hordLR⟩
    unfold insertBB
    split_ifs with hle
    · dsimp only
      obtain ⟨hbstL, hminL, hmaxL⟩ := ihl hl
      have hord : (insertBB x l).1.maxLeaf < r.minLeaf := by
        rw [hmaxL, max_lt_iff]
        exact ⟨lt_of_le_of_lt hle hordLR, hordLR⟩
      have hbst := rebalanceNode_isBST hbstL hr hord
      refine ⟨hbst, ?_, ?_⟩
      · apply le_antisymm
        · have h1 : (insertBB x l).1.minLeaf ∈ (rebalanceNode (insertBB x l).1 r).1.toList := by
            rw [rebalanceNode_toList]; exact List.mem_append_left _ (minLeaf_mem _)
          have hle1 := isBST_minLeaf_le hbst h1
          rw [minLeaf_node]; rw [hminL] at hle1; exact hle1
        · have hmem : (rebalanceNode (insertBB x l).1 r).1.minLeaf ∈
              (insertBB x l).1.toList ++ r.toList := by
            rw [← rebalanceNode_toList]; exact minLeaf_mem _
          rcases List.mem_append.mp hmem with h1 | h2
          · rw [minLeaf_node, ← hminL]; exact isBST_minLeaf_le hbstL h1
          · rw [minLeaf_node]
            exact le_trans (min_le_right _ _)
              (le_trans (isBST_minLeaf_le_maxLeaf hl)
                (le_trans (le_of_lt hordLR) (isBST_minLeaf_le hr h2)))
      · apply le_antisymm
        · have hmem : (rebalanceNode (insertBB x l).1 r).1.maxLeaf ∈
              (insertBB x l).1.toList ++ r.toList := by
            rw [← rebalanceNode_toList]; exact maxLeaf_mem _
          rcases List.mem_append.mp hmem with h1 | h2
          · have hle1 : (rebalanceNode (insertBB x l).1 r).1.maxLeaf ≤ (insertBB x l).1.maxLeaf :=
              isBST_le_maxLeaf hbstL h1
            rw [hmaxL] at hle1
            rw [maxLeaf_node]
            exact le_trans hle1 (max_le (le_max_left _ _)
              (le_trans (le_of_lt hordLR)
                (le_trans (isBST_minLeaf_le_maxLeaf hr) (le_max_right _ _))))
          · rw [maxLeaf_node]; exact le_trans (isBST_le_maxLeaf hr h2) (le_max_right _ _)
        · have hrM : r.maxLeaf ∈ (rebalanceNode (insertBB x l).1 r).1.toList := by
            rw [rebalanceNode_toList]; exact List.mem_append_right _ (maxLeaf_mem _)
          have hxr : x ≤ r.maxLeaf :=
            le_trans hle (le_trans (le_of_lt hordLR) (isBST_minLeaf_le_maxLeaf hr))
          rw [maxLeaf_node]
          exact max_le (le_trans hxr (isBST_le_maxLeaf hbst hrM)) (isBST_le_maxLeaf hbst hrM)
    · dsimp only
      obtain ⟨hbstR, hminR, hmaxR⟩ := ihr hr
      push Not at hle
      have hord : l.maxLeaf < (insertBB x r).1.minLeaf := by
        rw [hminR, lt_min_iff]
        exact ⟨hle, hordLR⟩
      have hbst := rebalanceNode_isBST hl hbstR hord
      refine ⟨hbst, ?_, ?_⟩
      · apply le_antisymm
        · have hlM : l.minLeaf ∈ (rebalanceNode l (insertBB x r).1).1.toList := by
            rw [rebalanceNode_toList]; exact List.mem_append_left _ (minLeaf_mem _)
          have hlx : l.minLeaf ≤ x := le_trans (isBST_minLeaf_le_maxLeaf hl) (le_of_lt hle)
          rw [minLeaf_node]
          exact le_min (le_trans (isBST_minLeaf_le hbst hlM) hlx) (isBST_minLeaf_le hbst hlM)
        · have hmem : (rebalanceNode l (insertBB x r).1).1.minLeaf ∈
              l.toList ++ (insertBB x r).1.toList := by
            rw [← rebalanceNode_toList]; exact minLeaf_mem _
          rcases List.mem_append.mp hmem with h1 | h2
          · rw [minLeaf_node]; exact le_trans (min_le_right _ _) (isBST_minLeaf_le hl h1)
          · have hle2 := isBST_minLeaf_le hbstR h2
            rw [hminR] at hle2
            rw [minLeaf_node]
            exact le_trans (le_min (min_le_left _ _)
              (le_trans (min_le_right _ _)
                (le_trans (isBST_minLeaf_le_maxLeaf hl) (le_of_lt hordLR)))) hle2
      · apply le_antisymm
        · have hmem : (rebalanceNode l (insertBB x r).1).1.maxLeaf ∈
              l.toList ++ (insertBB x r).1.toList := by
            rw [← rebalanceNode_toList]; exact maxLeaf_mem _
          rcases List.mem_append.mp hmem with h1 | h2
          · rw [maxLeaf_node]
            exact le_trans (isBST_le_maxLeaf hl h1)
              (le_trans (le_of_lt hordLR)
                (le_trans (isBST_minLeaf_le_maxLeaf hr) (le_max_right _ _)))
          · rw [maxLeaf_node, ← hmaxR]; exact isBST_le_maxLeaf hbstR h2
        · have h1 : (insertBB x r).1.maxLeaf ∈ (rebalanceNode l (insertBB x r).1).1.toList := by
            rw [rebalanceNode_toList]; exact List.mem_append_right _ (maxLeaf_mem _)
          rw [maxLeaf_node, ← hmaxR]; exact isBST_le_maxLeaf hbst h1

theorem insertBB_isBBQuarter [LinearOrder α] (x : α) {t : LeafTree α} (hb : t.IsBBQuarter) :
    (insertBB x t).1.IsBBQuarter := by
  induction t with
  | leaf a =>
    unfold insertBB
    split_ifs <;> simp [isBBQuarter_node_iff]
  | node l r ihl ihr =>
    rcases (isBBQuarter_node_iff l r).mp hb with ⟨hbL, hbR, hb1, hb2⟩
    have hL := insertBB_leafCount_le x l
    have hR := insertBB_leafCount_le x r
    unfold insertBB
    split_ifs
    · dsimp only
      exact rebalanceNode_isBBQuarter (ihl hbL) hbR (by omega) (by omega)
    · dsimp only
      exact rebalanceNode_isBBQuarter hbL (ihr hbR) (by omega) (by omega)

/-- **Mehlhorn Amortized Rebalancing Bound for `insertBB` (`main.tex:744-748`)**:
Each insertion into a `BB[1/4]` tree pays for `2 * rebuiltWeight` plus the potential increase
with at most `400 * t.height` amortized credits. -/
theorem insertBB_amortized [LinearOrder α] (x : α) {t : LeafTree α} (hb : t.IsBBQuarter) :
    2 * (insertBB x t).2.1 + (insertBB x t).1.imbalancePotential ≤
      t.imbalancePotential + 400 * t.height := by
  induction t with
  | leaf a =>
    unfold insertBB
    split_ifs <;> simp [imbalancePotential, nodePotential]
  | node l r ihl ihr =>
    rcases (isBBQuarter_node_iff l r).mp hb with ⟨hbL, hbR, hb1, hb2⟩
    have hL := insertBB_leafCount_le x l
    have hR := insertBB_leafCount_le x r
    have hbalL := insertBB_isBBQuarter x hbL
    have hbalR := insertBB_isBBQuarter x hbR
    have hpot_inc_L := nodePotential_add_one_left_le (wR := r.leafCount) hb1 hb2 hL
    have hpot_inc_R := nodePotential_add_one_right_le (wL := l.leafCount) hb1 hb2 hR
    unfold insertBB
    split_ifs
    · have hreb := rebalanceNode_potential hbalL hbR (by omega) (by omega)
      have ih := ihl hbL
      simp only [imbalancePotential_node, height_node] at hreb ih ⊢
      omega
    · have hreb := rebalanceNode_potential hbL hbalR (by omega) (by omega)
      have ih := ihr hbR
      simp only [imbalancePotential_node, height_node] at hreb ih ⊢
      omega

/-- Delete element `x` from a `BB[1/4]` BST (no-op if `x` is absent), returning `BBUpdateResult`. -/
@[expose] def deleteBB [LinearOrder α] (x : α) : LeafTree α → BBUpdateResult α
  | .leaf a =>
    if x = a then ⟨none, 0, 1⟩ else ⟨some (leaf a), 0, 1⟩
  | .node l r =>
    if x ≤ l.maxLeaf then
      let resL := deleteBB x l
      match resL.tree with
      | none => ⟨some r, resL.rebuiltWeight, resL.visited + 1⟩
      | some l' =>
        let (t', rwHere) := rebalanceNode l' r
        ⟨some t', resL.rebuiltWeight + rwHere, resL.visited + 1⟩
    else
      let resR := deleteBB x r
      match resR.tree with
      | none => ⟨some l, resR.rebuiltWeight, resR.visited + 1⟩
      | some r' =>
        let (t', rwHere) := rebalanceNode l r'
        ⟨some t', resR.rebuiltWeight + rwHere, resR.visited + 1⟩

theorem deleteBB_leaf_tree [LinearOrder α] (x a : α) :
    (deleteBB x (leaf a)).tree = if x = a then none else some (leaf a) := by
  unfold deleteBB; split_ifs <;> rfl

theorem deleteBB_node_tree [LinearOrder α] (x : α) (l r : LeafTree α) :
    (deleteBB x (node l r)).tree =
      if x ≤ l.maxLeaf then
        match (deleteBB x l).tree with
        | none => some r
        | some l' => some (rebalanceNode l' r).1
      else
        match (deleteBB x r).tree with
        | none => some l
        | some r' => some (rebalanceNode l r').1 := by
  conv_lhs => unfold deleteBB
  split_ifs <;> dsimp only
  · cases (deleteBB x l).tree <;> rfl
  · cases (deleteBB x r).tree <;> rfl

theorem deleteBB_leafCount [LinearOrder α] (x : α) (t : LeafTree α) :
    match (deleteBB x t).tree with
    | none => t.leafCount = 1
    | some t' => t'.leafCount ≤ t.leafCount ∧ t.leafCount ≤ t'.leafCount + 1 := by
  induction t with
  | leaf a =>
    unfold deleteBB
    split_ifs <;> simp
  | node l r ihl ihr =>
    unfold deleteBB
    split_ifs
    · dsimp only
      cases hL : (deleteBB x l).tree with
      | none =>
        rw [hL] at ihl; simp only [leafCount_node]; omega
      | some l' =>
        rw [hL] at ihl
        simp only [rebalanceNode_leafCount, leafCount_node]; omega
    · dsimp only
      cases hR : (deleteBB x r).tree with
      | none =>
        rw [hR] at ihr; simp only [leafCount_node]; omega
      | some r' =>
        rw [hR] at ihr
        simp only [rebalanceNode_leafCount, leafCount_node]; omega

theorem deleteBB_visited_le_height [LinearOrder α] (x : α) (t : LeafTree α) :
    (deleteBB x t).visited ≤ t.height := by
  induction t with
  | leaf a =>
    unfold deleteBB; split_ifs <;> simp
  | node l r ihl ihr =>
    unfold deleteBB
    split_ifs <;> dsimp only
    · cases (deleteBB x l).tree <;> simp only [height_node] <;> omega
    · cases (deleteBB x r).tree <;> simp only [height_node] <;> omega

theorem deleteBB_spec [LinearOrder α] (x : α) {t : LeafTree α} (ht : t.IsBST) :
    match (deleteBB x t).tree with
    | none => t.toList = [x]
    | some t' =>
      t'.IsBST ∧ t.minLeaf ≤ t'.minLeaf ∧ t'.maxLeaf ≤ t.maxLeaf ∧
      ∀ y, y ∈ t'.toList ↔ y ≠ x ∧ y ∈ t.toList := by
  induction t with
  | leaf a =>
    unfold deleteBB
    split_ifs with hxa
    · subst hxa; exact toList_leaf x
    · refine ⟨isBST_leaf a, le_rfl, le_rfl, fun y ↦ ?_⟩
      simp only [toList_leaf, List.mem_singleton]
      exact ⟨fun h ↦ ⟨by rw [h]; exact Ne.symm hxa, h⟩, fun h ↦ h.2⟩
  | node l r ihl ihr =>
    rcases (isBST_node_iff l r).mp ht with ⟨hl, hr, hordLR⟩
    have hL := ihl hl
    have hR := ihr hr
    unfold deleteBB
    split_ifs with hle
    · dsimp only
      cases hres : (deleteBB x l).tree with
      | none =>
        rw [hres] at hL
        have hminL : l.minLeaf ≤ r.minLeaf :=
          le_trans (isBST_minLeaf_le_maxLeaf hl) (le_of_lt hordLR)
        rw [minLeaf_node, maxLeaf_node]
        refine ⟨hr, hminL, le_rfl, fun y ↦ ?_⟩
        rw [toList_node, hL, List.mem_append, List.mem_singleton]
        constructor
        · intro hy
          have hxr : x < y := by
            have hxL : x = l.maxLeaf := by
              have hmem : l.maxLeaf ∈ [x] := hL ▸ l.maxLeaf_mem
              exact (List.mem_singleton.mp hmem).symm
            rw [hxL]
            exact lt_of_lt_of_le hordLR (isBST_minLeaf_le hr hy)
          exact ⟨ne_of_gt hxr, Or.inr hy⟩
        · rintro ⟨hne, rfl | hy⟩
          · exact absurd rfl hne
          · exact hy
      | some l' =>
        rw [hres] at hL
        obtain ⟨hbstL', hminL', hmaxL', hmemL'⟩ := hL
        have hord : l'.maxLeaf < r.minLeaf := lt_of_le_of_lt hmaxL' hordLR
        have hbst := rebalanceNode_isBST hbstL' hr hord
        refine ⟨hbst, ?_, ?_, fun y ↦ ?_⟩
        · have hmem : (rebalanceNode l' r).1.minLeaf ∈ l'.toList ++ r.toList := by
            rw [← rebalanceNode_toList]; exact minLeaf_mem _
          rw [minLeaf_node]
          rcases List.mem_append.mp hmem with h1 | h2
          · exact le_trans hminL' (isBST_minLeaf_le hbstL' h1)
          · exact le_trans (isBST_minLeaf_le_maxLeaf hl)
              (le_trans (le_of_lt hordLR) (isBST_minLeaf_le hr h2))
        · have hmem : (rebalanceNode l' r).1.maxLeaf ∈ l'.toList ++ r.toList := by
            rw [← rebalanceNode_toList]; exact maxLeaf_mem _
          rw [maxLeaf_node]
          rcases List.mem_append.mp hmem with h1 | h2
          · exact le_trans (isBST_le_maxLeaf hbstL' h1)
              (le_trans (le_of_lt hord) (isBST_minLeaf_le_maxLeaf hr))
          · exact isBST_le_maxLeaf hr h2
        · rw [rebalanceNode_toList, List.mem_append, hmemL', toList_node, List.mem_append]
          constructor
          · rintro (⟨hne, hyl⟩ | hyr)
            · exact ⟨hne, Or.inl hyl⟩
            · have hxy : x < y :=
                lt_of_le_of_lt hle (lt_of_lt_of_le hordLR (isBST_minLeaf_le hr hyr))
              exact ⟨ne_of_gt hxy, Or.inr hyr⟩
          · rintro ⟨hne, hyl | hyr⟩
            · exact Or.inl ⟨hne, hyl⟩
            · exact Or.inr hyr
    · dsimp only
      push Not at hle
      cases hres : (deleteBB x r).tree with
      | none =>
        rw [hres] at hR
        have hmaxR : l.maxLeaf ≤ r.maxLeaf :=
          le_trans (le_of_lt hordLR) (isBST_minLeaf_le_maxLeaf hr)
        rw [minLeaf_node, maxLeaf_node]
        refine ⟨hl, le_rfl, hmaxR, fun y ↦ ?_⟩
        rw [toList_node, hR, List.mem_append, List.mem_singleton]
        constructor
        · intro hy
          have hyx : y < x := lt_of_le_of_lt (isBST_le_maxLeaf hl hy) hle
          exact ⟨ne_of_lt hyx, Or.inl hy⟩
        · rintro ⟨hne, hy | rfl⟩
          · exact hy
          · exact absurd rfl hne
      | some r' =>
        rw [hres] at hR
        obtain ⟨hbstR', hminR', hmaxR', hmemR'⟩ := hR
        have hord : l.maxLeaf < r'.minLeaf := lt_of_lt_of_le hordLR hminR'
        have hbst := rebalanceNode_isBST hl hbstR' hord
        refine ⟨hbst, ?_, ?_, fun y ↦ ?_⟩
        · have hmem : (rebalanceNode l r').1.minLeaf ∈ l.toList ++ r'.toList := by
            rw [← rebalanceNode_toList]; exact minLeaf_mem _
          rw [minLeaf_node]
          rcases List.mem_append.mp hmem with h1 | h2
          · exact isBST_minLeaf_le hl h1
          · exact le_trans (isBST_minLeaf_le_maxLeaf hl)
              (le_trans (le_of_lt hord) (isBST_minLeaf_le hbstR' h2))
        · have hmem : (rebalanceNode l r').1.maxLeaf ∈ l.toList ++ r'.toList := by
            rw [← rebalanceNode_toList]; exact maxLeaf_mem _
          rw [maxLeaf_node]
          rcases List.mem_append.mp hmem with h1 | h2
          · exact le_trans (isBST_le_maxLeaf hl h1)
              (le_trans (le_of_lt hordLR) (isBST_minLeaf_le_maxLeaf hr))
          · exact le_trans (isBST_le_maxLeaf hbstR' h2) hmaxR'
        · rw [rebalanceNode_toList, List.mem_append, hmemR', toList_node, List.mem_append]
          constructor
          · rintro (hyl | ⟨hne, hyr⟩)
            · have hyx : y < x := lt_of_le_of_lt (isBST_le_maxLeaf hl hyl) hle
              exact ⟨ne_of_lt hyx, Or.inl hyl⟩
            · exact ⟨hne, Or.inr hyr⟩
          · rintro ⟨hne, hyl | hyr⟩
            · exact Or.inl hyl
            · exact Or.inr ⟨hne, hyr⟩

theorem deleteBB_isBBQuarter [LinearOrder α] (x : α) {t : LeafTree α} (hb : t.IsBBQuarter) :
    match (deleteBB x t).tree with
    | none => True
    | some t' => t'.IsBBQuarter := by
  induction t with
  | leaf a =>
    unfold deleteBB; split_ifs <;> simp
  | node l r ihl ihr =>
    rcases (isBBQuarter_node_iff l r).mp hb with ⟨hbL, hbR, hb1, hb2⟩
    have hL := deleteBB_leafCount x l
    have hR := deleteBB_leafCount x r
    have hbalL := ihl hbL
    have hbalR := ihr hbR
    unfold deleteBB
    split_ifs <;> dsimp only
    · cases hres : (deleteBB x l).tree with
      | none => exact hbR
      | some l' =>
        rw [hres] at hL hbalL
        exact rebalanceNode_isBBQuarter hbalL hbR (by omega) (by omega)
    · cases hres : (deleteBB x r).tree with
      | none => exact hbL
      | some r' =>
        rw [hres] at hR hbalR
        exact rebalanceNode_isBBQuarter hbL hbalR (by omega) (by omega)

/-- **Mehlhorn Amortized Rebalancing Bound for `deleteBB` (`main.tex:744-748`)**:
Each deletion from a `BB[1/4]` tree pays for `2 * rebuiltWeight` plus the potential increase
with at most `400 * t.height` amortized credits. -/
theorem deleteBB_amortized [LinearOrder α] (x : α) {t : LeafTree α} (hb : t.IsBBQuarter) :
    2 * (deleteBB x t).rebuiltWeight +
      (match (deleteBB x t).tree with | none => 0 | some t' => t'.imbalancePotential) ≤
      t.imbalancePotential + 400 * t.height := by
  induction t with
  | leaf a =>
    unfold deleteBB; split_ifs <;> simp
  | node l r ihl ihr =>
    rcases (isBBQuarter_node_iff l r).mp hb with ⟨hbL, hbR, hb1, hb2⟩
    have hL := deleteBB_leafCount x l
    have hR := deleteBB_leafCount x r
    have hbalL := deleteBB_isBBQuarter x hbL
    have hbalR := deleteBB_isBBQuarter x hbR
    have ihL := ihl hbL
    have ihR := ihr hbR
    unfold deleteBB
    split_ifs <;> dsimp only
    · cases hres : (deleteBB x l).tree with
      | none =>
        rw [hres] at ihL
        simp only [imbalancePotential_node, height_node] at ihL ⊢
        omega
      | some l' =>
        rw [hres] at hL hbalL ihL
        have hpot_inc := nodePotential_sub_one_left_le (wR := r.leafCount) hL
        have hreb := rebalanceNode_potential hbalL hbR (by omega) (by omega)
        simp only [imbalancePotential_node, height_node] at hreb ihL ⊢
        omega
    · cases hres : (deleteBB x r).tree with
      | none =>
        rw [hres] at ihR
        simp only [imbalancePotential_node, height_node] at ihR ⊢
        omega
      | some r' =>
        rw [hres] at hR hbalR ihR
        have hpot_inc := nodePotential_sub_one_right_le (wL := l.leafCount) hR
        have hreb := rebalanceNode_potential hbL hbalR (by omega) (by omega)
        simp only [imbalancePotential_node, height_node] at hreb ihR ⊢
        omega

end LeafTree

end Papers.arxiv_1706_10195
