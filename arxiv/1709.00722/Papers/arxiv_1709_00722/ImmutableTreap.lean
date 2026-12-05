module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kjell Winblad, "Faster Concurrent Range
   Queries with Contention Adapting Search Trees Using Immutable Data", arXiv:1709.00722,
   https://arxiv.org/abs/1709.00722. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_00722.OrderedSetSpec

/-!
# Immutable Treap Sequential Ordered Set

Formalizes the purely functional (immutable) treap sequential data structure used in the
implementation of the optimized contention adapting search tree (`Im-Tr-CA`, Section 4,
lines 158–161 of `arXiv:1709.00722`, citing Seidel and Aragon 1996), including:

1. Purely functional `lookup`, `split`, `join`, `insert`, `remove`, and pruned `rangeQuery` on
   `Treap K V`, preserving both strict binary-search-tree ordering (`IsBST`) and the max-heap
   priority invariant (`IsMaxHeap`);
2. Exact node-visit complexity bounds for pruned range queries (`r ≤ visits ≤ 2 * height + r`,
   formalizing the linear-in-`r` sequential traversal lower bound of Section 3, line 152 and the
   $O(\mathrm{height} + r)$ bound of Section 4, line 160);
3. The concrete `ImmutableOrderedSet` instance for `ValidTreap`.

## Main definitions

* `Papers.arxiv_1709_00722.Treap`, `Papers.arxiv_1709_00722.ValidTreap`: immutable treap
  carrying key-value items and heap priorities.
* `Papers.arxiv_1709_00722.Treap.rangeQueryVisits`: exact count of treap nodes inspected during
  a pruned range query.
* `Papers.arxiv_1709_00722.ValidTreap.immutableOrderedSet`: verified `ImmutableOrderedSet`
  instance backed by an immutable treap.

## Main results

* `Papers.arxiv_1709_00722.Treap.isValid_split`, `Papers.arxiv_1709_00722.Treap.isValid_join`,
  `Papers.arxiv_1709_00722.Treap.isValid_insert`,
  `Papers.arxiv_1709_00722.Treap.isValid_remove`: preservation of BST + max-heap invariants.
* `Papers.arxiv_1709_00722.Treap.length_rangeQuery_le_visits`: every range query returning `r`
  items visits at least `r` treap nodes (Section 3, line 152).
* `Papers.arxiv_1709_00722.Treap.rangeQueryVisits_le_two_mul_height_add_length`: pruned range
  query visits at most `2 * height + r` nodes (Section 4, line 160).
-/

public section

namespace Papers.arxiv_1709_00722

/-! ### Immutable Treap (Section 4, lines 159–161) -/

/-- Purely functional (immutable) treap storing key-value pairs with integer priorities
(Section 4, lines 159–161 of `arXiv:1709.00722`, citing Seidel and Aragon 1996). -/
inductive Treap (K V : Type*) where
  /-- Empty treap. -/
  | empty
  /-- Internal/leaf treap node storing `(key, val)`, heap priority `prio`, and immutable subtrees.
  -/
  | node (key : K) (val : V) (prio : ℕ) (left right : Treap K V)
  deriving DecidableEq

namespace Treap

variable {K V : Type*}

/-- Number of nodes stored in a treap. -/
def size : Treap K V → ℕ
  | .empty => 0
  | .node _ _ _ l r => 1 + l.size + r.size

@[simp] theorem size_empty : (Treap.empty : Treap K V).size = 0 := by rfl
@[simp] theorem size_node (k : K) (v : V) (p : ℕ) (l r : Treap K V) :
    (Treap.node k v p l r).size = 1 + l.size + r.size := by rfl

/-- Height of a treap. -/
def height : Treap K V → ℕ
  | .empty => 0
  | .node _ _ _ l r => 1 + max l.height r.height

@[simp] theorem height_empty : (Treap.empty : Treap K V).height = 0 := by rfl
@[simp] theorem height_node (k : K) (v : V) (p : ℕ) (l r : Treap K V) :
    (Treap.node k v p l r).height = 1 + max l.height r.height := by rfl

/-- Finite set of keys stored in a treap. -/
def keys [DecidableEq K] : Treap K V → Finset K
  | .empty => ∅
  | .node k _ _ l r => Insert.insert k (l.keys ∪ r.keys)

@[simp] theorem keys_empty [DecidableEq K] : (Treap.empty : Treap K V).keys = ∅ := by rfl
@[simp] theorem keys_node [DecidableEq K] (k : K) (v : V) (p : ℕ) (l r : Treap K V) :
    (Treap.node k v p l r).keys = Insert.insert k (l.keys ∪ r.keys) := by rfl

/-- Strict binary-search-tree invariant on keys. -/
def IsBST [LinearOrder K] : Treap K V → Prop
  | .empty => True
  | .node k _ _ l r =>
    l.IsBST ∧ r.IsBST ∧ (∀ x ∈ l.keys, x < k) ∧ (∀ x ∈ r.keys, k < x)

@[simp] theorem isBST_empty [LinearOrder K] : (Treap.empty : Treap K V).IsBST := by trivial

/-- Upper bound on all priorities occurring in a treap. -/
def AllPrioLe (p : ℕ) : Treap K V → Prop
  | .empty => True
  | .node _ _ q l r => q ≤ p ∧ l.AllPrioLe p ∧ r.AllPrioLe p

@[simp] theorem allPrioLe_empty (p : ℕ) : (Treap.empty : Treap K V).AllPrioLe p := by trivial

theorem AllPrioLe.mono {p q : ℕ} {t : Treap K V} (h : t.AllPrioLe p) (hpq : p ≤ q) :
    t.AllPrioLe q := by
  induction t with
  | empty => trivial
  | node k v r l rt ihl ihr =>
    exact ⟨h.1.trans hpq, ihl h.2.1, ihr h.2.2⟩

/-- Max-heap invariant on treap priorities. -/
def IsMaxHeap : Treap K V → Prop
  | .empty => True
  | .node _ _ p l r => l.IsMaxHeap ∧ r.IsMaxHeap ∧ l.AllPrioLe p ∧ r.AllPrioLe p

@[simp] theorem isMaxHeap_empty : (Treap.empty : Treap K V).IsMaxHeap := by trivial

/-- Combined treap invariant: strict BST on keys and max-heap on priorities. -/
def IsValid [LinearOrder K] (t : Treap K V) : Prop :=
  t.IsBST ∧ t.IsMaxHeap

theorem isValid_empty [LinearOrder K] : (Treap.empty : Treap K V).IsValid :=
  ⟨trivial, trivial⟩

/-- Logical `OrderedMap` represented by a treap. -/
def toMap [DecidableEq K] : Treap K V → OrderedMap K V
  | .empty => OrderedMap.empty
  | .node k v _ l r => (l.toMap.union (OrderedMap.empty.insert k v)).union r.toMap

@[simp]
theorem toMap_empty [DecidableEq K] : (Treap.empty : Treap K V).toMap = OrderedMap.empty := by
  rfl

@[simp]
theorem dom_toMap [DecidableEq K] (t : Treap K V) : t.toMap.dom = t.keys := by
  induction t with
  | empty => simp [toMap, keys]
  | node k v p l r ihl ihr =>
    ext x
    simp only [toMap, keys, OrderedMap.dom_union, OrderedMap.dom_insert, OrderedMap.dom_empty,
      ihl, ihr, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
    tauto

/-- Lookup key `k` along a single root-to-leaf search path in a treap. -/
def lookup [LinearOrder K] (k : K) : Treap K V → Option V
  | .empty => none
  | .node a v _ l r =>
    if k < a then l.lookup k
    else if a < k then r.lookup k
    else some v

theorem lookup_eq_none_of_notMem_keys [LinearOrder K] {t : Treap K V} {k : K}
    (h : k ∉ t.keys) : t.toMap.lookup k = none := by
  cases hlu : t.toMap.lookup k with
  | none => rfl
  | some v =>
    have hmem : k ∈ t.toMap.dom := (OrderedMap.mem_dom_iff_exists_lookup _ _).mpr ⟨v, hlu⟩
    rw [dom_toMap] at hmem
    exact False.elim (h hmem)

/-- Binary-search lookup agrees with the logical `OrderedMap` on every valid BST treap. -/
theorem lookup_eq_toMap [LinearOrder K] {t : Treap K V} (hbst : t.IsBST) (k : K) :
    t.lookup k = t.toMap.lookup k := by
  induction t with
  | empty => rfl
  | node a v p l r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := hbst
    simp only [lookup, toMap, OrderedMap.lookup_union, OrderedMap.lookup_insert,
      OrderedMap.lookup_empty]
    by_cases hka : k < a
    · have hne : k ≠ a := ne_of_lt hka
      have hnr : k ∉ r.keys := fun hm ↦ lt_asymm hka (hgt k hm)
      have hr0 : r.toMap.lookup k = none := lookup_eq_none_of_notMem_keys hnr
      simp only [hka, ↓reduceIte, hne, hr0, ihl hl]
      cases l.toMap.lookup k <;> rfl
    · by_cases hak : a < k
      · have hne : k ≠ a := ne_of_gt hak
        have hnl : k ∉ l.keys := fun hm ↦ lt_asymm hak (hlt k hm)
        have hl0 : l.toMap.lookup k = none := lookup_eq_none_of_notMem_keys hnl
        simp only [hka, hak, ↓reduceIte, hne, hl0, ihr hr]
        rfl
      · have hkeq : k = a := le_antisymm (not_lt.mp hak) (not_lt.mp hka)
        subst hkeq
        have hnl : k ∉ l.keys := fun hm ↦ lt_irrefl k (hlt k hm)
        have hl0 : l.toMap.lookup k = none := lookup_eq_none_of_notMem_keys hnl
        simp only [hka, ↓reduceIte, hl0]
        rfl

/-- Split a treap at separator key `s` into a left treap of keys `< s` and a right treap of
keys `≥ s` (Section 2, line 108; Section 4, line 161). -/
def split [LinearOrder K] (s : K) : Treap K V → Treap K V × Treap K V
  | .empty => (.empty, .empty)
  | .node k v p l r =>
    if k < s then
      let res := r.split s
      (.node k v p l res.1, res.2)
    else
      let res := l.split s
      (res.1, .node k v p res.2 r)

theorem keys_split [LinearOrder K] (s : K) {t : Treap K V} (hbst : t.IsBST) :
    (t.split s).1.keys = t.keys.filter (· < s) ∧
    (t.split s).2.keys = t.keys.filter (s ≤ ·) := by
  induction t with
  | empty => simp [split]
  | node k v p l r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := hbst
    simp only [split]
    split_ifs with hks
    · obtain ⟨hr1, hr2⟩ := ihr hr
      constructor
      · ext x
        simp only [keys_node, hr1, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (rfl | hx | ⟨hx, hxs⟩)
          · exact ⟨Or.inl rfl, hks⟩
          · exact ⟨Or.inr (Or.inl hx), (hlt x hx).trans hks⟩
          · exact ⟨Or.inr (Or.inr hx), hxs⟩
        · rintro ⟨rfl | hx | hx, hxs⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr ⟨hx, hxs⟩)
      · ext x
        simp only [hr2, keys_node, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨hx, hsx⟩
          exact ⟨Or.inr (Or.inr hx), hsx⟩
        · rintro ⟨rfl | hx | hx, hsx⟩
          · exact False.elim (not_lt.mpr hsx hks)
          · exact False.elim (not_lt.mpr hsx ((hlt x hx).trans hks))
          · exact ⟨hx, hsx⟩
    · obtain ⟨hl1, hl2⟩ := ihl hl
      have hsk : s ≤ k := not_lt.mp hks
      constructor
      · ext x
        simp only [hl1, keys_node, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨hx, hxs⟩
          exact ⟨Or.inr (Or.inl hx), hxs⟩
        · rintro ⟨rfl | hx | hx, hxs⟩
          · exact False.elim (not_le.mpr hxs hsk)
          · exact ⟨hx, hxs⟩
          · exact False.elim (not_le.mpr hxs (hsk.trans (hgt x hx).le))
      · ext x
        simp only [keys_node, hl2, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨hx, hsx⟩ | hx)
          · exact ⟨Or.inl rfl, hsk⟩
          · exact ⟨Or.inr (Or.inl hx), hsx⟩
          · exact ⟨Or.inr (Or.inr hx), hsk.trans (hgt x hx).le⟩
        · rintro ⟨rfl | hx | hx, hsx⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hx, hsx⟩)
          · exact Or.inr (Or.inr hx)

theorem allPrioLe_split [LinearOrder K] (s : K) {t : Treap K V} {q : ℕ} (h : t.AllPrioLe q) :
    (t.split s).1.AllPrioLe q ∧ (t.split s).2.AllPrioLe q := by
  induction t with
  | empty => simp [split]
  | node k v p l r ihl ihr =>
    obtain ⟨hp, hl, hr⟩ := h
    simp only [split]
    split_ifs
    · obtain ⟨hr1, hr2⟩ := ihr hr
      exact ⟨⟨hp, hl, hr1⟩, hr2⟩
    · obtain ⟨hl1, hl2⟩ := ihl hl
      exact ⟨hl1, ⟨hp, hl2, hr⟩⟩

/-- `split` preserves both the BST and max-heap invariants. -/
theorem isValid_split [LinearOrder K] (s : K) {t : Treap K V} (hv : t.IsValid) :
    (t.split s).1.IsValid ∧ (t.split s).2.IsValid := by
  obtain ⟨hbst, hheap⟩ := hv
  induction t with
  | empty => exact ⟨isValid_empty, isValid_empty⟩
  | node k v p l r ihl ihr =>
    obtain ⟨hlB, hrB, hlt, hgt⟩ := hbst
    obtain ⟨hlH, hrH, hlP, hrP⟩ := hheap
    simp only [split]
    split_ifs with hks
    · obtain ⟨⟨hr1B, hr1H⟩, ⟨hr2B, hr2H⟩⟩ := ihr hrB hrH
      have ⟨hkr1, _⟩ := keys_split s hrB
      have ⟨hpr1, _⟩ := allPrioLe_split s hrP
      refine ⟨⟨⟨hlB, hr1B, hlt, fun x hx ↦ ?_⟩, ⟨hlH, hr1H, hlP, hpr1⟩⟩, ⟨hr2B, hr2H⟩⟩
      rw [hkr1, Finset.mem_filter] at hx
      exact hgt x hx.1
    · obtain ⟨⟨hl1B, hl1H⟩, ⟨hl2B, hl2H⟩⟩ := ihl hlB hlH
      have ⟨_, hkl2⟩ := keys_split s hlB
      have ⟨_, hpl2⟩ := allPrioLe_split s hlP
      refine ⟨⟨hl1B, hl1H⟩, ⟨⟨hl2B, hrB, fun x hx ↦ ?_, hgt⟩, ⟨hl2H, hrH, hpl2, hrP⟩⟩⟩
      rw [hkl2, Finset.mem_filter] at hx
      exact hlt x hx.1

/-- `split` agrees with `OrderedMap.split` on every BST treap. -/
theorem toMap_split [LinearOrder K] (s : K) {t : Treap K V} (hbst : t.IsBST) :
    (t.split s).1.toMap = (t.toMap.split s).1 ∧
    (t.split s).2.toMap = (t.toMap.split s).2 := by
  induction t with
  | empty =>
    constructor
    · apply OrderedMap.ext_toFun; intro x
      change (Treap.empty : Treap K V).toMap.lookup x =
        ((Treap.empty : Treap K V).toMap.split s).1.lookup x
      simp [OrderedMap.lookup_split_fst]
    · apply OrderedMap.ext_toFun; intro x
      change (Treap.empty : Treap K V).toMap.lookup x =
        ((Treap.empty : Treap K V).toMap.split s).2.lookup x
      simp [OrderedMap.lookup_split_snd]
  | node k v p l r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := hbst
    simp only [split]
    split_ifs with hks
    · obtain ⟨hr1, hr2⟩ := ihr hr
      constructor
      · apply OrderedMap.ext_toFun
        intro x
        change ((l.toMap.union (OrderedMap.empty.insert k v)).union (r.split s).1.toMap).lookup x =
          ((l.toMap.union (OrderedMap.empty.insert k v)).union r.toMap |>.split s).1.lookup x
        rw [hr1]
        simp only [OrderedMap.lookup_union, OrderedMap.lookup_split_fst,
          OrderedMap.lookup_insert, OrderedMap.lookup_empty]
        by_cases hxs : x < s
        · simp [hxs]
        · have hnl : x ∉ l.keys := fun hm ↦ hxs ((hlt x hm).trans hks)
          have hne : x ≠ k := fun heq ↦ hxs (heq ▸ hks)
          simp [hxs, hne, lookup_eq_none_of_notMem_keys hnl]
      · apply OrderedMap.ext_toFun
        intro x
        change (r.split s).2.toMap.lookup x =
          ((l.toMap.union (OrderedMap.empty.insert k v)).union r.toMap |>.split s).2.lookup x
        rw [hr2]
        simp only [OrderedMap.lookup_union, OrderedMap.lookup_split_snd,
          OrderedMap.lookup_insert, OrderedMap.lookup_empty]
        by_cases hsx : s ≤ x
        · have hnl : x ∉ l.keys := fun hm ↦ not_lt.mpr hsx ((hlt x hm).trans hks)
          have hne : x ≠ k := fun heq ↦ not_lt.mpr hsx (heq ▸ hks)
          simp [hsx, hne, lookup_eq_none_of_notMem_keys hnl]
        · simp [hsx]
    · obtain ⟨hl1, hl2⟩ := ihl hl
      have hsk : s ≤ k := not_lt.mp hks
      constructor
      · apply OrderedMap.ext_toFun
        intro x
        change (l.split s).1.toMap.lookup x =
          ((l.toMap.union (OrderedMap.empty.insert k v)).union r.toMap |>.split s).1.lookup x
        rw [hl1]
        simp only [OrderedMap.lookup_union, OrderedMap.lookup_split_fst,
          OrderedMap.lookup_insert, OrderedMap.lookup_empty]
        by_cases hxs : x < s
        · have hnr : x ∉ r.keys := fun hm ↦ not_le.mpr hxs (hsk.trans (hgt x hm).le)
          have hne : x ≠ k := fun heq ↦ not_le.mpr hxs (heq ▸ hsk)
          have hr0 := lookup_eq_none_of_notMem_keys hnr
          simp only [hxs, ↓reduceIte, hne, hr0]
          cases l.toMap.lookup x <;> rfl
        · simp [hxs]
      · apply OrderedMap.ext_toFun
        intro x
        change (((l.split s).2.toMap.union (OrderedMap.empty.insert k v)).union r.toMap).lookup x =
          ((l.toMap.union (OrderedMap.empty.insert k v)).union r.toMap |>.split s).2.lookup x
        rw [hl2]
        simp only [OrderedMap.lookup_union, OrderedMap.lookup_split_snd,
          OrderedMap.lookup_insert, OrderedMap.lookup_empty]
        by_cases hsx : s ≤ x
        · simp [hsx]
        · have hnr : x ∉ r.keys := fun hm ↦ hsx (hsk.trans (hgt x hm).le)
          have hne : x ≠ k := fun heq ↦ hsx (heq ▸ hsk)
          simp [hsx, hne, lookup_eq_none_of_notMem_keys hnr]

/-- Strictly split a treap at key `s` into keys `< s` and keys `> s` (removing any existing node
at key `s`). Used to implement pure `insert` and `remove`. -/
def splitStrict [LinearOrder K] (s : K) : Treap K V → Treap K V × Treap K V
  | .empty => (.empty, .empty)
  | .node k v p l r =>
    if k < s then
      let res := r.splitStrict s
      (.node k v p l res.1, res.2)
    else if s < k then
      let res := l.splitStrict s
      (res.1, .node k v p res.2 r)
    else
      (l, r)

theorem keys_splitStrict [LinearOrder K] (s : K) {t : Treap K V} (hbst : t.IsBST) :
    (t.splitStrict s).1.keys = t.keys.filter (· < s) ∧
    (t.splitStrict s).2.keys = t.keys.filter (s < ·) := by
  induction t with
  | empty => simp [splitStrict]
  | node k v p l r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := hbst
    simp only [splitStrict]
    split_ifs with hks hsk
    · obtain ⟨hr1, hr2⟩ := ihr hr
      constructor
      · ext x
        simp only [keys_node, hr1, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (rfl | hx | ⟨hx, hxs⟩)
          · exact ⟨Or.inl rfl, hks⟩
          · exact ⟨Or.inr (Or.inl hx), (hlt x hx).trans hks⟩
          · exact ⟨Or.inr (Or.inr hx), hxs⟩
        · rintro ⟨rfl | hx | hx, hxs⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr ⟨hx, hxs⟩)
      · ext x
        simp only [hr2, keys_node, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨hx, hsx⟩; exact ⟨Or.inr (Or.inr hx), hsx⟩
        · rintro ⟨rfl | hx | hx, hsx⟩
          · exact False.elim (lt_asymm hks hsx)
          · exact False.elim (lt_asymm ((hlt x hx).trans hks) hsx)
          · exact ⟨hx, hsx⟩
    · obtain ⟨hl1, hl2⟩ := ihl hl
      constructor
      · ext x
        simp only [hl1, keys_node, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨hx, hxs⟩; exact ⟨Or.inr (Or.inl hx), hxs⟩
        · rintro ⟨rfl | hx | hx, hxs⟩
          · exact False.elim (lt_asymm hsk hxs)
          · exact ⟨hx, hxs⟩
          · exact False.elim (lt_asymm (hsk.trans (hgt x hx)) hxs)
      · ext x
        simp only [keys_node, hl2, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨hx, hsx⟩ | hx)
          · exact ⟨Or.inl rfl, hsk⟩
          · exact ⟨Or.inr (Or.inl hx), hsx⟩
          · exact ⟨Or.inr (Or.inr hx), hsk.trans (hgt x hx)⟩
        · rintro ⟨rfl | hx | hx, hsx⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hx, hsx⟩)
          · exact Or.inr (Or.inr hx)
    · have hkeq : k = s := le_antisymm (not_lt.mp hsk) (not_lt.mp hks)
      subst hkeq
      constructor
      · ext x
        simp only [keys_node, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · intro hx; exact ⟨Or.inr (Or.inl hx), hlt x hx⟩
        · rintro ⟨rfl | hx | hx, hxs⟩
          · exact False.elim (lt_irrefl x hxs)
          · exact hx
          · exact False.elim (lt_asymm (hgt x hx) hxs)
      · ext x
        simp only [keys_node, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · intro hx; exact ⟨Or.inr (Or.inr hx), hgt x hx⟩
        · rintro ⟨rfl | hx | hx, hsx⟩
          · exact False.elim (lt_irrefl x hsx)
          · exact False.elim (lt_asymm (hlt x hx) hsx)
          · exact hx

theorem allPrioLe_splitStrict [LinearOrder K] (s : K) {t : Treap K V} {q : ℕ}
    (h : t.AllPrioLe q) :
    (t.splitStrict s).1.AllPrioLe q ∧ (t.splitStrict s).2.AllPrioLe q := by
  induction t with
  | empty => simp [splitStrict]
  | node k v p l r ihl ihr =>
    obtain ⟨hp, hl, hr⟩ := h
    simp only [splitStrict]
    split_ifs
    · obtain ⟨hr1, hr2⟩ := ihr hr; exact ⟨⟨hp, hl, hr1⟩, hr2⟩
    · obtain ⟨hl1, hl2⟩ := ihl hl; exact ⟨hl1, ⟨hp, hl2, hr⟩⟩
    · exact ⟨hl, hr⟩

theorem isValid_splitStrict [LinearOrder K] (s : K) {t : Treap K V} (hv : t.IsValid) :
    (t.splitStrict s).1.IsValid ∧ (t.splitStrict s).2.IsValid := by
  obtain ⟨hbst, hheap⟩ := hv
  induction t with
  | empty => exact ⟨isValid_empty, isValid_empty⟩
  | node k v p l r ihl ihr =>
    obtain ⟨hlB, hrB, hlt, hgt⟩ := hbst
    obtain ⟨hlH, hrH, hlP, hrP⟩ := hheap
    simp only [splitStrict]
    split_ifs
    · obtain ⟨⟨hr1B, hr1H⟩, ⟨hr2B, hr2H⟩⟩ := ihr hrB hrH
      have ⟨hkr1, _⟩ := keys_splitStrict s hrB
      have ⟨hpr1, _⟩ := allPrioLe_splitStrict s hrP
      refine ⟨⟨⟨hlB, hr1B, hlt, fun x hx ↦ ?_⟩, ⟨hlH, hr1H, hlP, hpr1⟩⟩, ⟨hr2B, hr2H⟩⟩
      rw [hkr1, Finset.mem_filter] at hx
      exact hgt x hx.1
    · obtain ⟨⟨hl1B, hl1H⟩, ⟨hl2B, hl2H⟩⟩ := ihl hlB hlH
      have ⟨_, hkl2⟩ := keys_splitStrict s hlB
      have ⟨_, hpl2⟩ := allPrioLe_splitStrict s hlP
      refine ⟨⟨hl1B, hl1H⟩, ⟨⟨hl2B, hrB, fun x hx ↦ ?_, hgt⟩, ⟨hl2H, hrH, hpl2, hrP⟩⟩⟩
      rw [hkl2, Finset.mem_filter] at hx
      exact hlt x hx.1
    · exact ⟨⟨hlB, hlH⟩, ⟨hrB, hrH⟩⟩

theorem toMap_splitStrict [LinearOrder K] (s : K) {t : Treap K V} (hbst : t.IsBST) :
    (t.splitStrict s).1.toMap = t.toMap.filterKeys (· < s) ∧
    (t.splitStrict s).2.toMap = t.toMap.filterKeys (s < ·) := by
  induction t with
  | empty =>
    constructor
    · apply OrderedMap.ext_toFun; intro x
      change (Treap.empty : Treap K V).toMap.lookup x =
        ((Treap.empty : Treap K V).toMap.filterKeys (· < s)).lookup x
      simp [OrderedMap.lookup_filterKeys]
    · apply OrderedMap.ext_toFun; intro x
      change (Treap.empty : Treap K V).toMap.lookup x =
        ((Treap.empty : Treap K V).toMap.filterKeys (s < ·)).lookup x
      simp [OrderedMap.lookup_filterKeys]
  | node k v p l r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := hbst
    simp only [splitStrict]
    split_ifs with hks hsk
    · obtain ⟨hr1, hr2⟩ := ihr hr
      constructor
      · apply OrderedMap.ext_toFun; intro x
        change ((l.toMap.union (OrderedMap.empty.insert k v)).union
          (r.splitStrict s).1.toMap).lookup x =
          (((l.toMap.union (OrderedMap.empty.insert k v)).union r.toMap).filterKeys
            (· < s)).lookup x
        rw [hr1]
        simp only [OrderedMap.lookup_union, OrderedMap.lookup_filterKeys,
          OrderedMap.lookup_insert, OrderedMap.lookup_empty]
        by_cases hxs : x < s
        · simp [hxs]
        · have hnl : x ∉ l.keys := fun hm ↦ hxs ((hlt x hm).trans hks)
          have hne : x ≠ k := fun heq ↦ hxs (heq ▸ hks)
          simp [hxs, hne, lookup_eq_none_of_notMem_keys hnl]
      · apply OrderedMap.ext_toFun; intro x
        change (r.splitStrict s).2.toMap.lookup x =
          (((l.toMap.union (OrderedMap.empty.insert k v)).union r.toMap).filterKeys
            (s < ·)).lookup x
        rw [hr2]
        simp only [OrderedMap.lookup_union, OrderedMap.lookup_filterKeys,
          OrderedMap.lookup_insert, OrderedMap.lookup_empty]
        by_cases hsx : s < x
        · have hnl : x ∉ l.keys := fun hm ↦ lt_asymm hsx ((hlt x hm).trans hks)
          have hne : x ≠ k := fun heq ↦ lt_asymm hsx (heq ▸ hks)
          simp [hsx, hne, lookup_eq_none_of_notMem_keys hnl]
        · simp [hsx]
    · obtain ⟨hl1, hl2⟩ := ihl hl
      constructor
      · apply OrderedMap.ext_toFun; intro x
        change (l.splitStrict s).1.toMap.lookup x =
          (((l.toMap.union (OrderedMap.empty.insert k v)).union r.toMap).filterKeys
            (· < s)).lookup x
        rw [hl1]
        simp only [OrderedMap.lookup_union, OrderedMap.lookup_filterKeys,
          OrderedMap.lookup_insert, OrderedMap.lookup_empty]
        by_cases hxs : x < s
        · have hnr : x ∉ r.keys := fun hm ↦ lt_asymm hxs (hsk.trans (hgt x hm))
          have hne : x ≠ k := fun heq ↦ lt_asymm hxs (heq ▸ hsk)
          have hr0 := lookup_eq_none_of_notMem_keys hnr
          simp only [hxs, ↓reduceIte, hne, hr0]
          cases l.toMap.lookup x <;> rfl
        · simp [hxs]
      · apply OrderedMap.ext_toFun; intro x
        change (((l.splitStrict s).2.toMap.union (OrderedMap.empty.insert k v)).union
          r.toMap).lookup x =
          (((l.toMap.union (OrderedMap.empty.insert k v)).union r.toMap).filterKeys
            (s < ·)).lookup x
        rw [hl2]
        simp only [OrderedMap.lookup_union, OrderedMap.lookup_filterKeys,
          OrderedMap.lookup_insert, OrderedMap.lookup_empty]
        by_cases hsx : s < x
        · simp [hsx]
        · have hnr : x ∉ r.keys := fun hm ↦ hsx (hsk.trans (hgt x hm))
          have hne : x ≠ k := fun heq ↦ hsx (heq ▸ hsk)
          simp [hsx, hne, lookup_eq_none_of_notMem_keys hnr]
    · have hkeq : k = s := le_antisymm (not_lt.mp hsk) (not_lt.mp hks)
      subst hkeq
      constructor
      · apply OrderedMap.ext_toFun; intro x
        change l.toMap.lookup x =
          (((l.toMap.union (OrderedMap.empty.insert k v)).union r.toMap).filterKeys
            (· < k)).lookup x
        simp only [OrderedMap.lookup_union, OrderedMap.lookup_filterKeys,
          OrderedMap.lookup_insert, OrderedMap.lookup_empty]
        by_cases hxk : x < k
        · have hne : x ≠ k := ne_of_lt hxk
          have hnr : x ∉ r.keys := fun hm ↦ lt_asymm hxk (hgt x hm)
          have hr0 := lookup_eq_none_of_notMem_keys hnr
          simp only [hxk, ↓reduceIte, hne, hr0]
          cases l.toMap.lookup x <;> rfl
        · have hnl : x ∉ l.keys := fun hm ↦ hxk (hlt x hm)
          simp [hxk, lookup_eq_none_of_notMem_keys hnl]
      · apply OrderedMap.ext_toFun; intro x
        change r.toMap.lookup x =
          (((l.toMap.union (OrderedMap.empty.insert k v)).union r.toMap).filterKeys
            (k < ·)).lookup x
        simp only [OrderedMap.lookup_union, OrderedMap.lookup_filterKeys,
          OrderedMap.lookup_insert, OrderedMap.lookup_empty]
        by_cases hkx : k < x
        · have hne : x ≠ k := ne_of_gt hkx
          have hnl : x ∉ l.keys := fun hm ↦ lt_asymm hkx (hlt x hm)
          simp [hkx, hne, lookup_eq_none_of_notMem_keys hnl]
        · have hnr : x ∉ r.keys := fun hm ↦ hkx (hgt x hm)
          simp [hkx, lookup_eq_none_of_notMem_keys hnr]

/-- Purely functional treap join of two key-separated treaps (all keys of `l` strictly less than
all keys of `r`; Section 2, line 109; Section 4, line 161). -/
def join : Treap K V → Treap K V → Treap K V
  | .empty, r => r
  | l, .empty => l
  | .node kl vl pl ll lr, .node kr vr pr rl rr =>
    if pr ≤ pl then
      .node kl vl pl ll (join lr (.node kr vr pr rl rr))
    else
      .node kr vr pr (join (.node kl vl pl ll lr) rl) rr
termination_by l r => l.size + r.size

theorem keys_join [DecidableEq K] (l r : Treap K V) :
    (join l r).keys = l.keys ∪ r.keys := by
  fun_induction join l r with
  | case1 r => simp
  | case2 l => simp
  | case3 kl vl pl ll lr kr vr pr rl rr hle ih =>
    ext x
    simp only [keys_node, ih, Finset.mem_insert, Finset.mem_union]
    tauto
  | case4 kl vl pl ll lr kr vr pr rl rr hgt ih =>
    ext x
    simp only [keys_node, ih, Finset.mem_insert, Finset.mem_union]
    tauto

theorem allPrioLe_join {q : ℕ} {l r : Treap K V} (hl : l.AllPrioLe q) (hr : r.AllPrioLe q) :
    (join l r).AllPrioLe q := by
  fun_induction join l r with
  | case1 => exact hr
  | case2 => exact hl
  | case3 kl vl pl ll lr kr vr pr rl rr hle ih =>
    exact ⟨hl.1, hl.2.1, ih hl.2.2 hr⟩
  | case4 kl vl pl ll lr kr vr pr rl rr hgt ih =>
    exact ⟨hr.1, ih hl hr.2.1, hr.2.2⟩

/-- `join` preserves both BST and max-heap invariants when keys of `l` precede keys of `r`. -/
theorem isValid_join [LinearOrder K] {l r : Treap K V} (hl : l.IsValid) (hr : r.IsValid)
    (hsep : ∀ a ∈ l.keys, ∀ b ∈ r.keys, a < b) : (join l r).IsValid := by
  fun_induction join l r with
  | case1 => exact hr
  | case2 => exact hl
  | case3 kl vl pl ll lr kr vr pr rl rr hle ih =>
    obtain ⟨⟨hllB, hlrB, hllt, hlgt⟩, ⟨hllH, hlrH, hllP, hlrP⟩⟩ := hl
    obtain ⟨hrB, hrH⟩ := hr
    have hsep' : ∀ a ∈ lr.keys, ∀ b ∈ (Treap.node kr vr pr rl rr).keys, a < b :=
      fun a ha b hb ↦ hsep a (by simp [ha]) b hb
    obtain ⟨hjB, hjH⟩ := ih ⟨hlrB, hlrH⟩ ⟨hrB, hrH⟩ hsep'
    have hrP : (Treap.node kr vr pr rl rr).AllPrioLe pl :=
      ⟨hle, hrH.2.2.1.mono hle, hrH.2.2.2.mono hle⟩
    refine ⟨⟨hllB, hjB, hllt, fun x hx ↦ ?_⟩, ⟨hllH, hjH, hllP, allPrioLe_join hlrP hrP⟩⟩
    rw [keys_join, Finset.mem_union] at hx
    exact hx.elim (hlgt x) fun hxr ↦ hsep kl (by simp) x hxr
  | case4 kl vl pl ll lr kr vr pr rl rr hgt ih =>
    obtain ⟨hlB, hlH⟩ := hl
    obtain ⟨⟨hrlB, hrrB, hrlt, hrgt⟩, ⟨hrlH, hrrH, hrlP, hrrP⟩⟩ := hr
    have hlt_p : pl ≤ pr := le_of_not_ge hgt
    have hsep' : ∀ a ∈ (Treap.node kl vl pl ll lr).keys, ∀ b ∈ rl.keys, a < b :=
      fun a ha b hb ↦ hsep a ha b (by simp [hb])
    obtain ⟨hjB, hjH⟩ := ih ⟨hlB, hlH⟩ ⟨hrlB, hrlH⟩ hsep'
    have hlP : (Treap.node kl vl pl ll lr).AllPrioLe pr :=
      ⟨hlt_p, hlH.2.2.1.mono hlt_p, hlH.2.2.2.mono hlt_p⟩
    refine ⟨⟨hjB, hrrB, fun x hx ↦ ?_, hrgt⟩, ⟨hjH, hrrH, allPrioLe_join hlP hrlP, hrrP⟩⟩
    rw [keys_join, Finset.mem_union] at hx
    exact hx.elim (fun hxl ↦ hsep x hxl kr (by simp)) (hrlt x)

/-- `join` agrees with `OrderedMap.union` on key-separated treaps. -/
theorem toMap_join [LinearOrder K] (l r : Treap K V) :
    (join l r).toMap = l.toMap.union r.toMap := by
  fun_induction join l r with
  | case1 r => simp
  | case2 l => simp
  | case3 kl vl pl ll lr kr vr pr rl rr hle ih =>
    simp only [toMap, ih, OrderedMap.union_assoc]
  | case4 kl vl pl ll lr kr vr pr rl rr hgt ih =>
    simp only [toMap, ih, OrderedMap.union_assoc]

/-- Purely functional treap insertion (replaces existing value at key `k`, preserves BST and
max-heap invariants). -/
def insert [LinearOrder K] (k : K) (v : V) (p : ℕ) (t : Treap K V) : Treap K V :=
  let sp := t.splitStrict k
  join (join sp.1 (.node k v p .empty .empty)) sp.2

/-- Purely functional treap removal (removes key `k` if present, preserves BST and max-heap
invariants). -/
def remove [LinearOrder K] (k : K) (t : Treap K V) : Treap K V :=
  let sp := t.splitStrict k
  join sp.1 sp.2

theorem isValid_insert [LinearOrder K] (k : K) (v : V) (p : ℕ) {t : Treap K V} (hv : t.IsValid) :
    (t.insert k v p).IsValid := by
  unfold insert
  obtain ⟨hlv, hrv⟩ := isValid_splitStrict k hv
  obtain ⟨hkl, hkr⟩ := keys_splitStrict k hv.1
  have hsingle : (Treap.node k v p .empty .empty).IsValid :=
    ⟨⟨trivial, trivial, by simp, by simp⟩, ⟨trivial, trivial, trivial, trivial⟩⟩
  have h1 : (join (t.splitStrict k).1 (.node k v p .empty .empty)).IsValid := by
    refine isValid_join hlv hsingle fun a ha b hb ↦ ?_
    rw [hkl, Finset.mem_filter] at ha
    simp only [keys_node, keys_empty, Finset.union_idempotent, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hb
    subst hb
    exact ha.2
  refine isValid_join h1 hrv fun a ha b hb ↦ ?_
  rw [keys_join, Finset.mem_union, hkl, Finset.mem_filter] at ha
  rw [hkr, Finset.mem_filter] at hb
  rcases ha with ⟨_, hak⟩ | ha
  · exact hak.trans hb.2
  · simp only [keys_node, keys_empty, Finset.union_idempotent, Finset.mem_insert,
      Finset.notMem_empty, or_false] at ha
    subst ha
    exact hb.2

theorem toMap_insert [LinearOrder K] (k : K) (v : V) (p : ℕ) {t : Treap K V} (hbst : t.IsBST) :
    (t.insert k v p).toMap = t.toMap.insert k v := by
  unfold insert
  rw [toMap_join, toMap_join]
  obtain ⟨hlm, hrm⟩ := toMap_splitStrict k hbst
  rw [hlm, hrm]
  apply OrderedMap.ext_toFun
  intro x
  change (((t.toMap.filterKeys (· < k)).union
    (Treap.node k v p .empty .empty).toMap).union
    (t.toMap.filterKeys (k < ·))).lookup x = (t.toMap.insert k v).lookup x
  simp only [toMap, OrderedMap.union_empty_left, OrderedMap.union_empty_right,
    OrderedMap.lookup_union, OrderedMap.lookup_filterKeys, OrderedMap.lookup_insert,
    OrderedMap.lookup_empty]
  rcases lt_trichotomy x k with hlt | rfl | hgt
  · have hne : x ≠ k := ne_of_lt hlt
    have hngt : ¬ k < x := not_lt.mpr hlt.le
    simp only [hlt, ↓reduceIte, hne, hngt]
    cases t.toMap.lookup x <;> rfl
  · simp
  · have hne : x ≠ k := ne_of_gt hgt
    have hnlt : ¬ x < k := not_lt.mpr hgt.le
    simp [hgt, hne, hnlt]

theorem isValid_remove [LinearOrder K] (k : K) {t : Treap K V} (hv : t.IsValid) :
    (t.remove k).IsValid := by
  unfold remove
  obtain ⟨hlv, hrv⟩ := isValid_splitStrict k hv
  obtain ⟨hkl, hkr⟩ := keys_splitStrict k hv.1
  refine isValid_join hlv hrv fun a ha b hb ↦ ?_
  rw [hkl, Finset.mem_filter] at ha
  rw [hkr, Finset.mem_filter] at hb
  exact ha.2.trans hb.2

theorem toMap_remove [LinearOrder K] (k : K) {t : Treap K V} (hbst : t.IsBST) :
    (t.remove k).toMap = t.toMap.remove k := by
  unfold remove
  rw [toMap_join]
  obtain ⟨hlm, hrm⟩ := toMap_splitStrict k hbst
  rw [hlm, hrm]
  apply OrderedMap.ext_toFun
  intro x
  change ((t.toMap.filterKeys (· < k)).union (t.toMap.filterKeys (k < ·))).lookup x =
    (t.toMap.remove k).lookup x
  simp only [OrderedMap.lookup_union, OrderedMap.lookup_filterKeys, OrderedMap.lookup_remove]
  rcases lt_trichotomy x k with hlt | rfl | hgt
  · have hne : x ≠ k := ne_of_lt hlt
    have hngt : ¬ k < x := not_lt.mpr hlt.le
    simp only [hlt, ↓reduceIte, hne, hngt]
    cases t.toMap.lookup x <;> rfl
  · simp
  · have hne : x ≠ k := ne_of_gt hgt
    have hnlt : ¬ x < k := not_lt.mpr hgt.le
    simp [hgt, hne, hnlt]

/-! ### Pruned range query and node-visit complexity bounds (Section 3 L152, Section 4 L160) -/

/-- Pruned in-order range query returning all `(key, val)` items in `[lo, hi]` in strictly
increasing key order. -/
def rangeQuery [LinearOrder K] (lo hi : K) : Treap K V → List (K × V)
  | .empty => []
  | .node k v _ l r =>
    (if lo < k then l.rangeQuery lo hi else []) ++
    (if lo ≤ k ∧ k ≤ hi then [(k, v)] else []) ++
    (if k < hi then r.rangeQuery lo hi else [])

/-- Exact number of treap nodes visited during `rangeQuery lo hi`. -/
def rangeQueryVisits [LinearOrder K] (lo hi : K) : Treap K V → ℕ
  | .empty => 0
  | .node k _ _ l r =>
    1 + (if lo < k then l.rangeQueryVisits lo hi else 0) +
      (if k < hi then r.rangeQueryVisits lo hi else 0)

theorem mem_keys_of_mem_rangeQuery [LinearOrder K] {lo hi : K} {t : Treap K V} {p : K × V}
    (hp : p ∈ t.rangeQuery lo hi) : p.1 ∈ t.keys := by
  induction t with
  | empty => simp [rangeQuery] at hp
  | node k v _ l r ihl ihr =>
    simp only [rangeQuery, List.mem_append, keys_node, Finset.mem_insert, Finset.mem_union] at hp ⊢
    rcases hp with (h1 | h2) | h3
    · split_ifs at h1
      · exact Or.inr (Or.inl (ihl h1))
      · cases h1
    · split_ifs at h2
      · simp only [List.mem_singleton] at h2
        subst h2
        exact Or.inl rfl
      · cases h2
    · split_ifs at h3
      · exact Or.inr (Or.inr (ihr h3))
      · cases h3

theorem pairwise_lt_rangeQuery [LinearOrder K] (lo hi : K) {t : Treap K V} (hbst : t.IsBST) :
    (t.rangeQuery lo hi).Pairwise (fun a b ↦ a.1 < b.1) := by
  induction t with
  | empty => simp [rangeQuery]
  | node k v _ l r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := hbst
    simp only [rangeQuery]
    have hL : (if lo < k then l.rangeQuery lo hi else []).Pairwise (fun a b ↦ a.1 < b.1) := by
      split_ifs
      · exact ihl hl
      · exact List.Pairwise.nil
    have hM : (if lo ≤ k ∧ k ≤ hi then [(k, v)] else []).Pairwise (fun a b ↦ a.1 < b.1) := by
      split_ifs <;> simp
    have hR : (if k < hi then r.rangeQuery lo hi else []).Pairwise (fun a b ↦ a.1 < b.1) := by
      split_ifs
      · exact ihr hr
      · exact List.Pairwise.nil
    have hLM : ((if lo < k then l.rangeQuery lo hi else []) ++
        (if lo ≤ k ∧ k ≤ hi then [(k, v)] else [])).Pairwise (fun a b ↦ a.1 < b.1) := by
      refine List.pairwise_append.mpr ⟨hL, hM, fun a ha b hb ↦ ?_⟩
      split_ifs at ha
      · split_ifs at hb
        · simp only [List.mem_singleton] at hb
          subst hb
          exact hlt a.1 (mem_keys_of_mem_rangeQuery ha)
        · cases hb
      · cases ha
    refine List.pairwise_append.mpr ⟨hLM, hR, fun a ha b hb ↦ ?_⟩
    split_ifs at hb
    · have hbk : k < b.1 := hgt b.1 (mem_keys_of_mem_rangeQuery hb)
      rcases List.mem_append.mp ha with haL | haM
      · split_ifs at haL
        · exact (hlt a.1 (mem_keys_of_mem_rangeQuery haL)).trans hbk
        · cases haL
      · split_ifs at haM
        · simp only [List.mem_singleton] at haM
          subst haM
          exact hbk
        · cases haM
    · cases hb

theorem mem_rangeQuery_iff [LinearOrder K] {lo hi : K} {t : Treap K V} (hbst : t.IsBST)
    {k : K} {v : V} :
    (k, v) ∈ t.rangeQuery lo hi ↔ lo ≤ k ∧ k ≤ hi ∧ t.toMap.lookup k = some v := by
  induction t with
  | empty => simp [rangeQuery]
  | node a u p l r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := hbst
    have hbst' : (Treap.node a u p l r).IsBST := ⟨hl, hr, hlt, hgt⟩
    rw [← lookup_eq_toMap hbst']
    simp only [rangeQuery, List.mem_append, lookup]
    constructor
    · rintro ((hL | hM) | hR)
      · split_ifs at hL with hlo
        · obtain ⟨hlo_k, hhi_k, hlu⟩ := (ihl hl).mp hL
          have hka : k < a := hlt k (mem_keys_of_mem_rangeQuery hL)
          rw [lookup_eq_toMap hl]
          exact ⟨hlo_k, hhi_k, by simp [hka, hlu]⟩
        · cases hL
      · split_ifs at hM with hrange
        · simp only [List.mem_singleton, Prod.mk.injEq] at hM
          obtain ⟨rfl, rfl⟩ := hM
          exact ⟨hrange.1, hrange.2, by simp⟩
        · cases hM
      · split_ifs at hR with hhi
        · obtain ⟨hlo_k, hhi_k, hlu⟩ := (ihr hr).mp hR
          have hak : a < k := hgt k (mem_keys_of_mem_rangeQuery hR)
          rw [lookup_eq_toMap hr]
          exact ⟨hlo_k, hhi_k, by simp [hak, not_lt.mpr hak.le, hlu]⟩
        · cases hR
    · rintro ⟨hlo_k, hhi_k, hlu⟩
      rcases lt_trichotomy k a with hka | rfl | hak
      · have hloa : lo < a := lt_of_le_of_lt hlo_k hka
        simp only [hka, ↓reduceIte] at hlu
        rw [lookup_eq_toMap hl] at hlu
        exact Or.inl (Or.inl (by simp [hloa, (ihl hl).mpr ⟨hlo_k, hhi_k, hlu⟩]))
      · simp only [lt_irrefl, ↓reduceIte, Option.some.injEq] at hlu
        subst hlu
        exact Or.inl (Or.inr (by simp [hlo_k, hhi_k]))
      · have hahi : a < hi := lt_of_lt_of_le hak hhi_k
        simp only [not_lt.mpr hak.le, hak, ↓reduceIte] at hlu
        rw [lookup_eq_toMap hr] at hlu
        exact Or.inr (by simp [hahi, (ihr hr).mpr ⟨hlo_k, hhi_k, hlu⟩])

/-- Pruned treap range query agrees identically with `OrderedMap.rangeQuery`. -/
theorem rangeQuery_eq_toMap [LinearOrder K] (lo hi : K) {t : Treap K V} (hbst : t.IsBST) :
    t.rangeQuery lo hi = t.toMap.rangeQuery lo hi := by
  apply eq_of_pairwise_fst_lt_of_mem_iff
    (pairwise_lt_rangeQuery lo hi hbst) (OrderedMap.pairwise_lt_rangeQuery lo hi t.toMap)
  intro ⟨k, v⟩
  rw [mem_rangeQuery_iff hbst, OrderedMap.mem_rangeQuery_iff]

/-- **Sequential Range-Query Linear Lower Bound** (Section 3, line 152 of `arXiv:1709.00722`):
traversing a treap for a range query visits at least as many nodes as the number of items
returned in the range. -/
theorem length_rangeQuery_le_visits [LinearOrder K] (lo hi : K) (t : Treap K V) :
    (t.rangeQuery lo hi).length ≤ t.rangeQueryVisits lo hi := by
  induction t with
  | empty => simp [rangeQuery, rangeQueryVisits]
  | node k v _ l r ihl ihr =>
    simp only [rangeQuery, rangeQueryVisits, List.length_append]
    split_ifs <;> simp <;> omega

private theorem rangeQueryVisits_le_length_of_all_in [LinearOrder K] (lo hi : K) :
    ∀ {u : Treap K V}, u.IsBST → (∀ x ∈ u.keys, lo ≤ x ∧ x ≤ hi) →
      u.rangeQueryVisits lo hi ≤ (u.rangeQuery lo hi).length
  | .empty, _, _ => by simp [rangeQueryVisits, rangeQuery]
  | .node ku vu _ lu ru, hbu, hru => by
    have hku := hru ku (by simp)
    have h1 := rangeQueryVisits_le_length_of_all_in lo hi hbu.1 fun x hx ↦ hru x (by simp [hx])
    have h2 := rangeQueryVisits_le_length_of_all_in lo hi hbu.2.1 fun x hx ↦ hru x (by simp [hx])
    simp only [rangeQueryVisits, rangeQuery, List.length_append, hku.1, hku.2, and_self,
      ↓reduceIte, List.length_singleton]
    split_ifs <;> simp <;> omega

private theorem rangeQueryVisits_le_height_add_length_of_all_le [LinearOrder K]
    (lo hi : K) {t : Treap K V} (hbst : t.IsBST) (hle : ∀ x ∈ t.keys, x ≤ hi) :
    t.rangeQueryVisits lo hi ≤ t.height + (t.rangeQuery lo hi).length := by
  induction t with
  | empty => simp [rangeQueryVisits, height, rangeQuery]
  | node k v _ l r ihl ihr =>
    obtain ⟨hl, hr, _, hgt⟩ := hbst
    have hkle : k ≤ hi := hle k (by simp)
    have hle_l : ∀ x ∈ l.keys, x ≤ hi := fun x hx ↦ hle x (by simp [hx])
    have hle_r : ∀ x ∈ r.keys, x ≤ hi := fun x hx ↦ hle x (by simp [hx])
    have ihL := ihl hl hle_l
    have ihR := ihr hr hle_r
    simp only [rangeQueryVisits, height, rangeQuery, List.length_append]
    by_cases hlo : lo < k
    · have hlo_le : lo ≤ k := hlo.le
      have hr_in : ∀ x ∈ r.keys, lo ≤ x ∧ x ≤ hi :=
        fun x hx ↦ ⟨hlo_le.trans (hgt x hx).le, hle_r x hx⟩
      have hR_tight := rangeQueryVisits_le_length_of_all_in lo hi hr hr_in
      simp only [hlo, ↓reduceIte, hlo_le, hkle, and_self, List.length_singleton]
      split_ifs <;> simp <;> omega
    · simp only [hlo, ↓reduceIte, List.length_nil, Nat.add_zero]
      split_ifs <;> simp <;> omega

private theorem rangeQueryVisits_le_height_add_length_of_all_ge [LinearOrder K]
    (lo hi : K) {t : Treap K V} (hbst : t.IsBST) (hge : ∀ x ∈ t.keys, lo ≤ x) :
    t.rangeQueryVisits lo hi ≤ t.height + (t.rangeQuery lo hi).length := by
  induction t with
  | empty => simp [rangeQueryVisits, height, rangeQuery]
  | node k v _ l r ihl ihr =>
    obtain ⟨hl, hr, hlt, _⟩ := hbst
    have hkge : lo ≤ k := hge k (by simp)
    have hge_l : ∀ x ∈ l.keys, lo ≤ x := fun x hx ↦ hge x (by simp [hx])
    have hge_r : ∀ x ∈ r.keys, lo ≤ x := fun x hx ↦ hge x (by simp [hx])
    have ihL := ihl hl hge_l
    have ihR := ihr hr hge_r
    simp only [rangeQueryVisits, height, rangeQuery, List.length_append]
    by_cases hhi : k < hi
    · have hhi_le : k ≤ hi := hhi.le
      have hl_in : ∀ x ∈ l.keys, lo ≤ x ∧ x ≤ hi :=
        fun x hx ↦ ⟨hge_l x hx, (hlt x hx).le.trans hhi_le⟩
      have hL_tight := rangeQueryVisits_le_length_of_all_in lo hi hl hl_in
      simp only [hhi, ↓reduceIte, hkge, hhi_le, and_self, List.length_singleton]
      split_ifs <;> simp <;> omega
    · simp only [hhi, ↓reduceIte, List.length_nil, Nat.add_zero]
      split_ifs <;> simp <;> omega

/-- **Pruned Treap Range-Query Upper Bound** (Section 4, line 160 of `arXiv:1709.00722`):
on any BST treap, a pruned range query visits at most `2 * height + r` nodes (giving expected
$O(\log n + r)$ time for balanced treaps). -/
theorem rangeQueryVisits_le_two_mul_height_add_length [LinearOrder K]
    (lo hi : K) {t : Treap K V} (hbst : t.IsBST) :
    t.rangeQueryVisits lo hi ≤ 2 * t.height + (t.rangeQuery lo hi).length := by
  induction t with
  | empty => simp [rangeQueryVisits, height, rangeQuery]
  | node k v _ l r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := hbst
    simp only [rangeQueryVisits, height, rangeQuery, List.length_append]
    by_cases hlo : lo < k
    · by_cases hhi : k < hi
      · have hL := rangeQueryVisits_le_height_add_length_of_all_le lo hi hl
          fun x hx ↦ (hlt x hx).le.trans hhi.le
        have hR := rangeQueryVisits_le_height_add_length_of_all_ge lo hi hr
          fun x hx ↦ hlo.le.trans (hgt x hx).le
        simp only [hlo, hhi, ↓reduceIte, hlo.le, hhi.le, and_self, List.length_singleton]
        omega
      · have ihL := ihl hl
        simp only [hlo, hhi, ↓reduceIte, List.length_nil, Nat.add_zero]
        split_ifs <;> simp <;> omega
    · have ihR := ihr hr
      simp only [hlo, ↓reduceIte, List.length_nil, Nat.zero_add]
      split_ifs <;> simp <;> omega

end Treap

/-! ### Bundled valid immutable treap and `ImmutableOrderedSet` instance -/

/-- A valid immutable treap bundling both BST ordering and max-heap priority invariants. -/
@[ext]
structure ValidTreap (K V : Type*) [LinearOrder K] where
  /-- Underlying purely functional treap. -/
  tree : Treap K V
  /-- Proof that `tree` satisfies strict BST ordering and max-heap priorities. -/
  valid : tree.IsValid

/-- Verified `ImmutableOrderedSet` instance backed by an immutable treap parameterized by a key
priority assignment `prioOf : K → ℕ` (Section 4, lines 159–161). -/
def ValidTreap.immutableOrderedSet (K V : Type*) [LinearOrder K] (prioOf : K → ℕ) :
    ImmutableOrderedSet K V (ValidTreap K V) where
  empty := ⟨.empty, Treap.isValid_empty⟩
  toMap := fun t ↦ t.tree.toMap
  lookup := fun k t ↦ t.tree.lookup k
  insert := fun k v t ↦ ⟨t.tree.insert k v (prioOf k), Treap.isValid_insert k v (prioOf k) t.valid⟩
  remove := fun k t ↦ ⟨t.tree.remove k, Treap.isValid_remove k t.valid⟩
  rangeQuery := fun lo hi t ↦ t.tree.rangeQuery lo hi
  split := fun s t ↦
    (⟨(t.tree.split s).1, (Treap.isValid_split s t.valid).1⟩,
     ⟨(t.tree.split s).2, (Treap.isValid_split s t.valid).2⟩)
  join := fun l r ↦
    if h : ∀ a ∈ l.tree.keys, ∀ b ∈ r.tree.keys, a < b then
      ⟨l.tree.join r.tree, Treap.isValid_join l.valid r.valid h⟩
    else l
  toMap_empty := by rfl
  lookup_eq := fun k t ↦ Treap.lookup_eq_toMap t.valid.1 k
  toMap_insert := fun k v t ↦ Treap.toMap_insert k v (prioOf k) t.valid.1
  toMap_remove := fun k t ↦ Treap.toMap_remove k t.valid.1
  rangeQuery_eq := fun lo hi t ↦ Treap.rangeQuery_eq_toMap lo hi t.valid.1
  toMap_split_fst := fun s t ↦ (Treap.toMap_split s t.valid.1).1
  toMap_split_snd := fun s t ↦ (Treap.toMap_split s t.valid.1).2
  toMap_join := fun l r hsep ↦ by
    have hsep' : ∀ a ∈ l.tree.keys, ∀ b ∈ r.tree.keys, a < b := by
      simpa only [Treap.dom_toMap] using hsep
    split_ifs
    exact Treap.toMap_join l.tree r.tree

/-- Logical map of a `ValidTreap` under `ValidTreap.immutableOrderedSet`. -/
theorem ValidTreap.immutableOrderedSet_toMap {K V : Type*} [LinearOrder K] (prioOf : K → ℕ)
    (t : ValidTreap K V) :
    (ValidTreap.immutableOrderedSet K V prioOf).toMap t = t.tree.toMap := by rfl

/-- Range query of a `ValidTreap` under `ValidTreap.immutableOrderedSet`. -/
theorem ValidTreap.immutableOrderedSet_rangeQuery {K V : Type*} [LinearOrder K] (prioOf : K → ℕ)
    (lo hi : K) (t : ValidTreap K V) :
    (ValidTreap.immutableOrderedSet K V prioOf).rangeQuery lo hi t =
      t.tree.rangeQuery lo hi := by rfl

end Papers.arxiv_1709_00722
