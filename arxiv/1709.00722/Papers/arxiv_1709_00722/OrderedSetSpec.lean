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

public import Cslib.Foundations.Semantics.LTS.Basic
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
public import CslibFrontier.DataStructure.SearchTree.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Tree.Basic
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Nonblocking

/-!
# Ordered Set Specification, Immutable Data Interface, and Coarse-Grained CAS Reference

Formalizes the sequential specification of a concurrent ordered set supporting lookup, insert,
remove, and range queries (Section 1, Footnotes 1–4 of `arXiv:1709.00722`), the abstract
immutable ordered-set data structure interface with `split` and `join` (Sections 1, 3, and 4),
the immutable BST path-copying allocation bound (Section 1, line 72) on
`Cslib.DataStructure.SearchTree.insert`, and Herlihy–Wing linearizability of the coarse-grained
single-reference CAS concurrent ordered set (Section 1, lines 74–76).

## Main definitions

* `Papers.arxiv_1709_00722.OrderedMap`: finite ordered key-value map supporting `lookup`,
  `insert`, `remove`, `split`, `union`, and sorted `rangeQuery`.
* `Papers.arxiv_1709_00722.OrderedSetOp`, `Papers.arxiv_1709_00722.OrderedSetResp`,
  `Papers.arxiv_1709_00722.orderedSetSeqSpec`: `Cslib.Distributed.ConcurrentObjects.SeqSpec`
  for ordered sets with range queries.
* `Papers.arxiv_1709_00722.ImmutableOrderedSet`: algebraic specification of a persistent
  (immutable) sequential ordered set with `split` and `join`.
* `Papers.arxiv_1709_00722.coarseLTS`: labeled transition system (`Cslib.LTS`) for the
  coarse-grained single mutable reference + CAS concurrent ordered set (Section 1, lines 74–76).
* `Papers.arxiv_1709_00722.bstInsertCopies`: exact number of nodes allocated by functional
  path-copying `Cslib.DataStructure.SearchTree.insert`.

## Main results

* `Papers.arxiv_1709_00722.OrderedMap.rangeQuery_union_of_lt`: sorted concatenation of range
  queries across key-separated ordered maps.
* `Papers.arxiv_1709_00722.bstInsertCopies_le_height_add_one`: path-copying insertion on an
  immutable BST copies at most `height + 1` nodes (Section 1, line 72).
* `Papers.arxiv_1709_00722.coarseLTS_linearizable`: every reachable state of the coarse-grained
  single-reference CAS concurrent ordered set yields a Herlihy–Wing linearizable history
  (`Cslib.Distributed.ConcurrentObjects.IsLinearizable`, Section 1, lines 74–76).
-/

public section

namespace Papers.arxiv_1709_00722

open Cslib Cslib.Distributed.ConcurrentObjects Cslib.DataStructure

/-! ### Sorted key-value list uniqueness -/

/-- Two lists of key-value pairs strictly sorted by keys that contain the exact same entries are
equal. -/
theorem eq_of_pairwise_fst_lt_of_mem_iff {K V : Type*} [LinearOrder K]
    {l₁ l₂ : List (K × V)}
    (hs₁ : l₁.Pairwise (fun a b ↦ a.1 < b.1))
    (hs₂ : l₂.Pairwise (fun a b ↦ a.1 < b.1))
    (hmem : ∀ p, p ∈ l₁ ↔ p ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have hb : b ∈ ([] : List (K × V)) := (hmem b).mpr (List.mem_cons_self)
      cases hb
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have ha : a ∈ ([] : List (K × V)) := (hmem a).mp List.mem_cons_self
      cases ha
    | cons b bs =>
      have ha_mem : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
      have hb_mem : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
      have ha_lt : ∀ x ∈ as, a.1 < x.1 := (List.pairwise_cons.mp hs₁).1
      have hb_lt : ∀ x ∈ bs, b.1 < x.1 := (List.pairwise_cons.mp hs₂).1
      have hab : a = b := by
        rcases List.mem_cons.mp ha_mem with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_mem with rfl | hb_as
          · rfl
          · exact False.elim (lt_asymm (hb_lt a ha_bs) (ha_lt b hb_as))
      subst hab
      congr 1
      apply ih (List.pairwise_cons.mp hs₁).2 (List.pairwise_cons.mp hs₂).2
      intro p
      constructor
      · intro hp
        have hp_in : p ∈ a :: bs := (hmem p).mp (List.mem_cons_of_mem a hp)
        rcases List.mem_cons.mp hp_in with rfl | hp_bs
        · exact False.elim (lt_irrefl p.1 (ha_lt p hp))
        · exact hp_bs
      · intro hp
        have hp_in : p ∈ a :: as := (hmem p).mpr (List.mem_cons_of_mem a hp)
        rcases List.mem_cons.mp hp_in with rfl | hp_as
        · exact False.elim (lt_irrefl p.1 (hb_lt p hp))
        · exact hp_as

/-! ### Finite ordered maps and range queries -/

/-- A finite ordered key-value map representing an ordered set of items `(key, value)` with
unique keys (Section 1, Footnotes 1 and 4 of `arXiv:1709.00722`). -/
@[ext]
structure OrderedMap (K V : Type*) where
  /-- Partial lookup function mapping each key to its optional associated value. -/
  toFun : K → Option V
  /-- Finite set of keys currently stored in the map. -/
  dom : Finset K
  /-- Exact agreement between `dom` and the defined support of `toFun`. -/
  mem_dom_iff : ∀ k, k ∈ dom ↔ (toFun k).isSome

namespace OrderedMap

variable {K V : Type*}

/-- Two ordered maps are equal if and only if they agree on every key. -/
theorem ext_toFun {m₁ m₂ : OrderedMap K V} (h : ∀ k, m₁.toFun k = m₂.toFun k) : m₁ = m₂ := by
  have hfun : m₁.toFun = m₂.toFun := funext h
  have hdom : m₁.dom = m₂.dom := by
    ext k
    rw [m₁.mem_dom_iff, m₂.mem_dom_iff, h k]
  exact OrderedMap.ext hfun hdom

/-- The empty ordered map. -/
@[expose]
def empty : OrderedMap K V where
  toFun := fun _ ↦ none
  dom := ∅
  mem_dom_iff := fun _ ↦ by simp

/-- Look up the value associated with key `k`. -/
@[expose]
def lookup (k : K) (m : OrderedMap K V) : Option V :=
  m.toFun k

@[simp]
theorem lookup_empty (k : K) : (empty : OrderedMap K V).lookup k = none :=
  rfl

@[simp]
theorem dom_empty : (empty : OrderedMap K V).dom = ∅ :=
  rfl

/-- Membership in `m.dom` corresponds to existence of a value returned by `lookup`. -/
theorem mem_dom_iff_exists_lookup (m : OrderedMap K V) (k : K) :
    k ∈ m.dom ↔ ∃ v, m.lookup k = some v := by
  rw [m.mem_dom_iff, lookup, Option.isSome_iff_exists]

/-- Insert `(k, v)` into `m`, replacing any existing item with key `k`. -/
def insert [DecidableEq K] (k : K) (v : V) (m : OrderedMap K V) : OrderedMap K V where
  toFun := Function.update m.toFun k (some v)
  dom := Insert.insert k m.dom
  mem_dom_iff := fun x ↦ by
    by_cases hx : x = k
    · subst hx
      simp [Function.update]
    · simp [Function.update, hx, m.mem_dom_iff]

@[simp]
theorem lookup_insert_self [DecidableEq K] (k : K) (v : V) (m : OrderedMap K V) :
    (m.insert k v).lookup k = some v := by
  simp [insert, lookup]

@[simp]
theorem lookup_insert_of_ne [DecidableEq K] {k x : K} (h : x ≠ k) (v : V)
    (m : OrderedMap K V) : (m.insert k v).lookup x = m.lookup x := by
  simp [insert, lookup, Function.update, h]

theorem lookup_insert [DecidableEq K] (k x : K) (v : V) (m : OrderedMap K V) :
    (m.insert k v).lookup x = if x = k then some v else m.lookup x := by
  by_cases h : x = k
  · subst h; simp
  · simp [h]

@[simp]
theorem dom_insert [DecidableEq K] (k : K) (v : V) (m : OrderedMap K V) :
    (m.insert k v).dom = Insert.insert k m.dom := by
  rfl

/-- Remove key `k` from `m` if present. -/
def remove [DecidableEq K] (k : K) (m : OrderedMap K V) : OrderedMap K V where
  toFun := Function.update m.toFun k none
  dom := m.dom.erase k
  mem_dom_iff := fun x ↦ by
    by_cases hx : x = k
    · subst hx
      simp [Function.update]
    · simp [Function.update, hx, m.mem_dom_iff]

@[simp]
theorem lookup_remove_self [DecidableEq K] (k : K) (m : OrderedMap K V) :
    (m.remove k).lookup k = none := by
  simp [remove, lookup]

@[simp]
theorem lookup_remove_of_ne [DecidableEq K] {k x : K} (h : x ≠ k) (m : OrderedMap K V) :
    (m.remove k).lookup x = m.lookup x := by
  simp [remove, lookup, Function.update, h]

theorem lookup_remove [DecidableEq K] (k x : K) (m : OrderedMap K V) :
    (m.remove k).lookup x = if x = k then none else m.lookup x := by
  by_cases h : x = k
  · subst h; simp
  · simp [h]

@[simp]
theorem dom_remove [DecidableEq K] (k : K) (m : OrderedMap K V) :
    (m.remove k).dom = m.dom.erase k := by
  rfl

/-- Restrict an ordered map to keys satisfying predicate `p`. -/
def filterKeys (p : K → Prop) [DecidablePred p] (m : OrderedMap K V) : OrderedMap K V where
  toFun := fun k ↦ if p k then m.toFun k else none
  dom := m.dom.filter p
  mem_dom_iff := fun k ↦ by
    by_cases hp : p k
    · simp [hp, m.mem_dom_iff]
    · simp [hp]

theorem lookup_filterKeys (p : K → Prop) [DecidablePred p] (k : K) (m : OrderedMap K V) :
    (m.filterKeys p).lookup k = if p k then m.lookup k else none := by
  rfl

@[simp]
theorem dom_filterKeys (p : K → Prop) [DecidablePred p] (m : OrderedMap K V) :
    (m.filterKeys p).dom = m.dom.filter p := by
  rfl

/-- Split an ordered map at separator key `s` into keys strictly less than `s` and keys greater
than or equal to `s` (Section 2, lines 105 and 108). -/
def split [LinearOrder K] (s : K) (m : OrderedMap K V) : OrderedMap K V × OrderedMap K V :=
  (m.filterKeys (· < s), m.filterKeys (s ≤ ·))

theorem lookup_split_fst [LinearOrder K] (s k : K) (m : OrderedMap K V) :
    (m.split s).1.lookup k = if k < s then m.lookup k else none := by
  rfl

theorem lookup_split_snd [LinearOrder K] (s k : K) (m : OrderedMap K V) :
    (m.split s).2.lookup k = if s ≤ k then m.lookup k else none := by
  rfl

@[simp]
theorem dom_split_fst [LinearOrder K] (s : K) (m : OrderedMap K V) :
    (m.split s).1.dom = m.dom.filter (· < s) := by
  rfl

@[simp]
theorem dom_split_snd [LinearOrder K] (s : K) (m : OrderedMap K V) :
    (m.split s).2.dom = m.dom.filter (s ≤ ·) := by
  rfl

/-- Left-biased union of two ordered maps; symmetric whenever their domains are disjoint. -/
def union [DecidableEq K] (m₁ m₂ : OrderedMap K V) : OrderedMap K V where
  toFun := fun k ↦ (m₁.toFun k).or (m₂.toFun k)
  dom := m₁.dom ∪ m₂.dom
  mem_dom_iff := fun k ↦ by
    simp only [Finset.mem_union, m₁.mem_dom_iff, m₂.mem_dom_iff]
    cases m₁.toFun k <;> cases m₂.toFun k <;> simp

theorem lookup_union [DecidableEq K] (m₁ m₂ : OrderedMap K V) (k : K) :
    (m₁.union m₂).lookup k = (m₁.lookup k).or (m₂.lookup k) := by
  rfl

@[simp]
theorem dom_union [DecidableEq K] (m₁ m₂ : OrderedMap K V) :
    (m₁.union m₂).dom = m₁.dom ∪ m₂.dom := by
  rfl

@[simp]
theorem union_empty_left [DecidableEq K] (m : OrderedMap K V) : empty.union m = m := by
  apply ext_toFun
  intro k
  change (none : Option V).or (m.toFun k) = m.toFun k
  cases m.toFun k <;> rfl

@[simp]
theorem union_empty_right [DecidableEq K] (m : OrderedMap K V) : m.union empty = m := by
  apply ext_toFun
  intro k
  change (m.toFun k).or (none : Option V) = m.toFun k
  cases m.toFun k <;> rfl

theorem union_assoc [DecidableEq K] (m₁ m₂ m₃ : OrderedMap K V) :
    (m₁.union m₂).union m₃ = m₁.union (m₂.union m₃) := by
  apply ext_toFun
  intro k
  change ((m₁.toFun k).or (m₂.toFun k)).or (m₃.toFun k) =
    (m₁.toFun k).or ((m₂.toFun k).or (m₃.toFun k))
  cases m₁.toFun k <;> cases m₂.toFun k <;> cases m₃.toFun k <;> rfl

theorem union_split [LinearOrder K] (s : K) (m : OrderedMap K V) :
    (m.split s).1.union (m.split s).2 = m := by
  apply ext_toFun
  intro k
  change (if k < s then m.toFun k else none).or (if s ≤ k then m.toFun k else none) = m.toFun k
  by_cases h : k < s
  · have hns : ¬ s ≤ k := not_le.mpr h
    simp only [h, hns, ↓reduceIte]
    cases m.toFun k <;> rfl
  · have hs : s ≤ k := not_lt.mp h
    simp only [h, hs, ↓reduceIte]
    rfl

/-- Keys in `m` falling within the closed interval `[lo, hi]`. -/
def rangeKeys [LinearOrder K] (lo hi : K) (m : OrderedMap K V) : Finset K :=
  m.dom.filter fun k ↦ lo ≤ k ∧ k ≤ hi

/-- Range query returning all `(key, value)` items in `m` with `lo ≤ key ≤ hi` in strictly
increasing key order (Section 1, Footnote 3 of `arXiv:1709.00722`). -/
def rangeQuery [LinearOrder K] (lo hi : K) (m : OrderedMap K V) : List (K × V) :=
  ((m.rangeKeys lo hi).sort (· ≤ ·)).filterMap fun k ↦ (m.toFun k).map fun v ↦ (k, v)

@[simp]
theorem rangeQuery_empty [LinearOrder K] (lo hi : K) :
    (empty : OrderedMap K V).rangeQuery lo hi = [] := by
  simp [rangeQuery, rangeKeys]

/-- An item `(k, v)` appears in `m.rangeQuery lo hi` iff `lo ≤ k ≤ hi` and `m.lookup k = some v`.
-/
theorem mem_rangeQuery_iff [LinearOrder K] {lo hi : K} {m : OrderedMap K V} {k : K} {v : V} :
    (k, v) ∈ m.rangeQuery lo hi ↔ lo ≤ k ∧ k ≤ hi ∧ m.lookup k = some v := by
  simp only [rangeQuery, List.mem_filterMap, Finset.mem_sort, rangeKeys, Finset.mem_filter,
    Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨k', ⟨_, hlo, hhi⟩, v', hval, rfl, rfl⟩
    exact ⟨hlo, hhi, hval⟩
  · rintro ⟨hlo, hhi, hval⟩
    refine ⟨k, ⟨(m.mem_dom_iff k).mpr ?_, hlo, hhi⟩, v, hval, rfl, rfl⟩
    simp [lookup] at hval
    simp [hval]

/-- The list returned by `rangeQuery` is strictly sorted by keys. -/
theorem pairwise_lt_rangeQuery [LinearOrder K] (lo hi : K) (m : OrderedMap K V) :
    (m.rangeQuery lo hi).Pairwise (fun a b ↦ a.1 < b.1) := by
  have hsort : ((m.rangeKeys lo hi).sort (· ≤ ·)).Pairwise (· < ·) :=
    (Finset.sortedLT_sort (m.rangeKeys lo hi)).pairwise
  have haux : ∀ (ks : List K), ks.Pairwise (· < ·) →
      (ks.filterMap fun k ↦ (m.toFun k).map fun v ↦ (k, v)).Pairwise (fun a b ↦ a.1 < b.1) := by
    intro ks hks
    induction ks with
    | nil => simp
    | cons k rest ih =>
      obtain ⟨hk, hrest⟩ := List.pairwise_cons.mp hks
      simp only [List.filterMap_cons]
      cases hm : m.toFun k with
      | none =>
        simp only [Option.map_none]
        exact ih hrest
      | some v =>
        simp only [Option.map_some, List.pairwise_cons]
        refine ⟨?_, ih hrest⟩
        intro p hp
        simp only [List.mem_filterMap, Option.map_eq_some_iff] at hp
        obtain ⟨k', hk', v', _, hp'⟩ := hp
        subst hp'
        exact hk k' hk'
  exact haux _ hsort

/-- Every item in `m.rangeQuery lo hi` has its key in `m.dom`. -/
theorem mem_dom_of_mem_rangeQuery [LinearOrder K] {lo hi : K} {m : OrderedMap K V}
    {p : K × V} (hp : p ∈ m.rangeQuery lo hi) : p.1 ∈ m.dom := by
  obtain ⟨_, _, hlu⟩ := mem_rangeQuery_iff.mp hp
  exact (mem_dom_iff_exists_lookup m p.1).mpr ⟨p.2, hlu⟩

/-- The number of items returned by `m.rangeQuery lo hi` equals the cardinality of `rangeKeys`. -/
theorem length_rangeQuery [LinearOrder K] (lo hi : K) (m : OrderedMap K V) :
    (m.rangeQuery lo hi).length = (m.rangeKeys lo hi).card := by
  have haux : ∀ (ks : List K), (∀ k ∈ ks, (m.toFun k).isSome) →
      (ks.filterMap fun k ↦ (m.toFun k).map fun v ↦ (k, v)).length = ks.length := by
    intro ks hks
    induction ks with
    | nil => rfl
    | cons k rest ih =>
      have hk : (m.toFun k).isSome := hks k List.mem_cons_self
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
      simp only [List.filterMap_cons, hv, Option.map_some, List.length_cons]
      congr 1
      exact ih fun x hx ↦ hks x (List.mem_cons_of_mem k hx)
  rw [rangeQuery, haux, Finset.length_sort]
  intro k hk
  rw [Finset.mem_sort, rangeKeys, Finset.mem_filter] at hk
  exact (m.mem_dom_iff k).mp hk.1

/-- Range queries over an empty interval (`hi < lo`) return the empty list. -/
theorem rangeQuery_of_gt [LinearOrder K] {lo hi : K} (h : hi < lo) (m : OrderedMap K V) :
    m.rangeQuery lo hi = [] := by
  apply eq_of_pairwise_fst_lt_of_mem_iff (pairwise_lt_rangeQuery lo hi m) List.Pairwise.nil
  intro ⟨k, v⟩
  simp only [mem_rangeQuery_iff, List.not_mem_nil, iff_false, not_and]
  intro hlo hhi _
  exact not_lt.mpr (hlo.trans hhi) h

/-- When all keys of `m₁` are strictly smaller than all keys of `m₂`, a range query over their
union is the concatenation of the individual range queries. -/
theorem rangeQuery_union_of_lt [LinearOrder K] {m₁ m₂ : OrderedMap K V}
    (hlt : ∀ k₁ ∈ m₁.dom, ∀ k₂ ∈ m₂.dom, k₁ < k₂) (lo hi : K) :
    (m₁.union m₂).rangeQuery lo hi = m₁.rangeQuery lo hi ++ m₂.rangeQuery lo hi := by
  apply eq_of_pairwise_fst_lt_of_mem_iff
    (pairwise_lt_rangeQuery lo hi (m₁.union m₂))
  · exact List.pairwise_append.mpr
      ⟨pairwise_lt_rangeQuery lo hi m₁, pairwise_lt_rangeQuery lo hi m₂, fun a ha b hb ↦
        hlt a.1 (mem_dom_of_mem_rangeQuery ha) b.1 (mem_dom_of_mem_rangeQuery hb)⟩
  · intro ⟨k, v⟩
    simp only [mem_rangeQuery_iff, List.mem_append, lookup_union]
    constructor
    · rintro ⟨hlo, hhi, hor⟩
      cases h₁ : m₁.lookup k with
      | some v₁ =>
        rw [h₁] at hor
        change some v₁ = some v at hor
        injection hor with hv
        subst hv
        exact Or.inl ⟨hlo, hhi, rfl⟩
      | none =>
        rw [h₁] at hor
        change m₂.lookup k = some v at hor
        exact Or.inr ⟨hlo, hhi, hor⟩
    · rintro (⟨hlo, hhi, h₁⟩ | ⟨hlo, hhi, h₂⟩)
      · exact ⟨hlo, hhi, by simp [h₁]⟩
      · have hk₂ : k ∈ m₂.dom := (mem_dom_iff_exists_lookup m₂ k).mpr ⟨v, h₂⟩
        have h₁_none : m₁.lookup k = none := by
          cases h₁ : m₁.lookup k with
          | none => rfl
          | some v₁ =>
            have hk₁ : k ∈ m₁.dom := (mem_dom_iff_exists_lookup m₁ k).mpr ⟨v₁, h₁⟩
            exact False.elim (lt_irrefl k (hlt k hk₁ k hk₂))
        exact ⟨hlo, hhi, by simp [h₁_none, h₂]⟩

end OrderedMap

/-! ### Sequential specification for concurrent ordered sets with range queries -/

/-- Operations supported by a concurrent ordered set with range queries (Section 1, Footnotes
1–4 of `arXiv:1709.00722`). -/
inductive OrderedSetOp (K V : Type*) where
  /-- Look up the value associated with key `k`. -/
  | lookup (k : K)
  /-- Insert item `(k, v)`, replacing any existing item with key `k`. -/
  | insert (k : K) (v : V)
  /-- Remove the item with key `k` if present. -/
  | remove (k : K)
  /-- Return all items `(k, v)` with `lo ≤ k ≤ hi` sorted by key. -/
  | rangeQuery (lo hi : K)
  deriving DecidableEq

/-- Responses returned by an ordered set with range queries. -/
inductive OrderedSetResp (K V : Type*) where
  /-- Result of `lookup`. -/
  | lookupResp (val : Option V)
  /-- Previous value replaced by `insert` (if any). -/
  | insertResp (prev : Option V)
  /-- Value removed by `remove` (if any). -/
  | removeResp (prev : Option V)
  /-- Sorted list of items in `[lo, hi]` returned by `rangeQuery`. -/
  | rangeResp (items : List (K × V))
  deriving DecidableEq

/-- Sequential state transition function for an ordered set with range queries. -/
def orderedSetStep {K V : Type*} [LinearOrder K]
    (m : OrderedMap K V) : OrderedSetOp K V → OrderedMap K V × OrderedSetResp K V
  | .lookup k => (m, .lookupResp (m.lookup k))
  | .insert k v => (m.insert k v, .insertResp (m.lookup k))
  | .remove k => (m.remove k, .removeResp (m.lookup k))
  | .rangeQuery lo hi => (m, .rangeResp (m.rangeQuery lo hi))

@[simp]
theorem orderedSetStep_lookup {K V : Type*} [LinearOrder K] (m : OrderedMap K V) (k : K) :
    orderedSetStep m (.lookup k) = (m, .lookupResp (m.lookup k)) := by
  rfl

@[simp]
theorem orderedSetStep_insert {K V : Type*} [LinearOrder K] (m : OrderedMap K V) (k : K) (v : V) :
    orderedSetStep m (.insert k v) = (m.insert k v, .insertResp (m.lookup k)) := by
  rfl

@[simp]
theorem orderedSetStep_remove {K V : Type*} [LinearOrder K] (m : OrderedMap K V) (k : K) :
    orderedSetStep m (.remove k) = (m.remove k, .removeResp (m.lookup k)) := by
  rfl

@[simp]
theorem orderedSetStep_rangeQuery {K V : Type*} [LinearOrder K] (m : OrderedMap K V) (lo hi : K) :
    orderedSetStep m (.rangeQuery lo hi) = (m, .rangeResp (m.rangeQuery lo hi)) := by
  rfl

/-- Single-object `Cslib.Distributed.ConcurrentObjects.SeqSpec` for an ordered set with range
queries. -/
def orderedSetSeqSpec (P K V : Type*) [LinearOrder K] :
    SeqSpec P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V) () :=
  SeqSpec.ofMachine () OrderedMap.empty orderedSetStep

/-- Every ordered-set operation is total under `orderedSetSeqSpec` (Herlihy–Wing Theorem 2
applies). -/
theorem orderedSetSeqSpec_isTotal (P K V : Type*) [LinearOrder K] (op : OrderedSetOp K V) :
    (orderedSetSeqSpec P K V).IsTotalOp op := by
  exact SeqSpec.isTotalOp_ofMachine (P := P) (Obj := Unit)
    (Op := fun _ ↦ OrderedSetOp K V) (Resp := fun _ ↦ OrderedSetResp K V)
    () OrderedMap.empty orderedSetStep op

/-- Membership characterization for histories allowed by `orderedSetSeqSpec`. -/
theorem mem_orderedSetSeqSpec_allowed {P K V : Type*} [LinearOrder K]
    (S : History P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V)) :
    S ∈ (orderedSetSeqSpec P K V).allowed ↔
      SeqSpec.evalMachine () orderedSetStep OrderedMap.empty S := by
  exact SeqSpec.mem_ofMachine_allowed () OrderedMap.empty orderedSetStep S

/-! ### Abstract immutable (persistent) sequential ordered set interface -/

/-- Specification of an immutable (purely functional / persistent) sequential ordered set data
structure supporting `lookup`, `insert`, `remove`, `rangeQuery`, `split`, and `join` (Sections 1,
3, and 4 of `arXiv:1709.00722`). Because operations return a new value of type `S` without
mutating their input, any retained reference `s : S` permanently preserves its logical contents. -/
structure ImmutableOrderedSet (K V S : Type*) [LinearOrder K] where
  /-- The empty immutable ordered set. -/
  empty : S
  /-- Logical ordered map represented by an immutable state. -/
  toMap : S → OrderedMap K V
  /-- Pure lookup returning the value at `k`, if any. -/
  lookup : K → S → Option V
  /-- Pure insert returning a new version without modifying the input. -/
  insert : K → V → S → S
  /-- Pure remove returning a new version without modifying the input. -/
  remove : K → S → S
  /-- Pure range query returning all items in `[lo, hi]` in ascending key order. -/
  rangeQuery : K → K → S → List (K × V)
  /-- Pure split into items with keys `< s` and items with keys `≥ s`. -/
  split : K → S → S × S
  /-- Pure join of two key-separated immutable ordered sets (`∀ a ∈ dom l, ∀ b ∈ dom r, a < b`). -/
  join : S → S → S
  /-- `empty` represents `OrderedMap.empty`. -/
  toMap_empty : toMap empty = OrderedMap.empty
  /-- `lookup` matches logical lookup. -/
  lookup_eq : ∀ k s, lookup k s = (toMap s).lookup k
  /-- `insert` produces the updated logical map. -/
  toMap_insert : ∀ k v s, toMap (insert k v s) = (toMap s).insert k v
  /-- `remove` produces the updated logical map. -/
  toMap_remove : ∀ k s, toMap (remove k s) = (toMap s).remove k
  /-- `rangeQuery` matches logical range query. -/
  rangeQuery_eq : ∀ lo hi s, rangeQuery lo hi s = (toMap s).rangeQuery lo hi
  /-- First component of `split` contains all items with key `< k`. -/
  toMap_split_fst : ∀ k s, toMap (split k s).1 = ((toMap s).split k).1
  /-- Second component of `split` contains all items with key `≥ k`. -/
  toMap_split_snd : ∀ k s, toMap (split k s).2 = ((toMap s).split k).2
  /-- `join` yields the union whenever all keys of `l` are strictly less than all keys of `r`. -/
  toMap_join : ∀ l r, (∀ a ∈ (toMap l).dom, ∀ b ∈ (toMap r).dom, a < b) →
    toMap (join l r) = (toMap l).union (toMap r)

/-- Canonical `ImmutableOrderedSet` implementation directly on `OrderedMap K V`. -/
def OrderedMap.immutableOrderedSet (K V : Type*) [LinearOrder K] :
    ImmutableOrderedSet K V (OrderedMap K V) where
  empty := OrderedMap.empty
  toMap := id
  lookup := OrderedMap.lookup
  insert := OrderedMap.insert
  remove := OrderedMap.remove
  rangeQuery := OrderedMap.rangeQuery
  split := OrderedMap.split
  join := OrderedMap.union
  toMap_empty := rfl
  lookup_eq := fun _ _ ↦ rfl
  toMap_insert := fun _ _ _ ↦ rfl
  toMap_remove := fun _ _ ↦ rfl
  rangeQuery_eq := fun _ _ _ ↦ rfl
  toMap_split_fst := fun _ _ ↦ rfl
  toMap_split_snd := fun _ _ ↦ rfl
  toMap_join := fun _ _ _ ↦ rfl

/-! ### Immutable BST path-copying allocation bound (Section 1, line 72) -/

/-- Exact number of tree nodes allocated along the search path by functional path-copying
insertion `Cslib.DataStructure.SearchTree.insert` on `BinaryTree K` (Section 1, line 72 of
`arXiv:1709.00722`). -/
def bstInsertCopies {K : Type*} [LinearOrder K] (x : K) : BinaryTree K → ℕ
  | .nil => 1
  | .node a l r =>
    if x < a then 1 + bstInsertCopies x l
    else if a < x then 1 + bstInsertCopies x r
    else 0

/-- Path-copying insertion into an immutable binary search tree copies at most `height + 1` nodes
(Section 1, line 72 of `arXiv:1709.00722`: $O(\log n)$ nodes for a balanced BST). -/
theorem bstInsertCopies_le_height_add_one {K : Type*} [LinearOrder K] (x : K) (t : BinaryTree K) :
    bstInsertCopies x t ≤ t.height + 1 := by
  induction t with
  | nil =>
    simp [bstInsertCopies, BinaryTree.height]
  | node a l r ihl ihr =>
    simp only [bstInsertCopies, BinaryTree.height]
    split
    · omega
    · split
      · omega
      · omega

/-- When inserting `x < a` at root `a`, the right subtree is shared unchanged without copying. -/
theorem bstInsert_shares_right_of_lt {K : Type*} [LinearOrder K] {x a : K} (h : x < a)
    (l r : BinaryTree K) :
    SearchTree.insert x (.node a l r) = .node a (SearchTree.insert x l) r := by
  simp [SearchTree.insert, h]

/-- When inserting `a < x` at root `a`, the left subtree is shared unchanged without copying. -/
theorem bstInsert_shares_left_of_gt {K : Type*} [LinearOrder K] {x a : K} (h : a < x)
    (l r : BinaryTree K) :
    SearchTree.insert x (.node a l r) = .node a l (SearchTree.insert x r) := by
  simp [SearchTree.insert, h, not_lt.mpr h.le]

/-! ### Coarse-grained single-reference CAS concurrent ordered set (Section 1, lines 74–76) -/

/-- Local execution state of a thread in the coarse-grained single-reference CAS concurrent
ordered set (Section 1, lines 74–76 of `arXiv:1709.00722`, citing Herlihy's universal method). -/
inductive CoarseProcState (K V S : Type*) where
  /-- Process is idle. -/
  | idle
  /-- Process invoked a lookup and has not yet read the shared reference. -/
  | lookupPending (k : K)
  /-- Process invoked a range query and has not yet read the shared reference. -/
  | rangePending (lo hi : K)
  /-- Process invoked an insert and is ready to read the shared reference. -/
  | insertRead (k : K) (v : V)
  /-- Process read snapshot `snap` and will attempt CAS with `next` to complete `insert`. -/
  | insertCAS (k : K) (v : V) (snap : S)
  /-- Process invoked a remove and is ready to read the shared reference. -/
  | removeRead (k : K)
  /-- Process read snapshot `snap` and will attempt CAS to complete `remove`. -/
  | removeCAS (k : K) (snap : S)
  /-- Operation has linearized with response `resp` and is ready to return. -/
  | readyResp (resp : OrderedSetResp K V)

/-- Global state of the coarse-grained single-reference CAS concurrent ordered set. -/
structure CoarseState (P K V S : Type*) where
  /-- Single shared mutable reference to an immutable ordered set. -/
  sharedRef : S
  /-- Per-process local state. -/
  proc : P → CoarseProcState K V S
  /-- Observed invocation/response history. -/
  history : History P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V)

/-- Atomic step labels of the coarse-grained single-reference CAS protocol. -/
inductive CoarseAction (P K V : Type*) where
  /-- Process `p` invokes `op`. -/
  | invoke (p : P) (op : OrderedSetOp K V)
  /-- Process `p` reads `sharedRef` to linearize a pending lookup or range query. -/
  | readRef (p : P)
  /-- Process `p` reads `sharedRef` before attempting an update CAS. -/
  | readForUpdate (p : P)
  /-- Process `p` performs a successful CAS updating `sharedRef`. -/
  | casSuccess (p : P)
  /-- Process `p` observes a stale reference on CAS and retries. -/
  | casFail (p : P)
  /-- Process `p` returns its linearized response. -/
  | respond (p : P)

/-- Initial state of the coarse-grained single-reference CAS concurrent ordered set. -/
def coarseInit {P K V S : Type*} [LinearOrder K] (imm : ImmutableOrderedSet K V S) :
    CoarseState P K V S where
  sharedRef := imm.empty
  proc := fun _ ↦ .idle
  history := []

/-- Transition relation for the coarse-grained single-reference CAS concurrent ordered set
(Section 1, lines 74–76). -/
inductive CoarseStep {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) :
    CoarseState P K V S → CoarseAction P K V → CoarseState P K V S → Prop where
  | invoke_lookup (st : CoarseState P K V S) (p : P) (k : K)
      (hidle : st.proc p = .idle) :
      CoarseStep imm st (.invoke p (.lookup k))
        { st with
          proc := Function.update st.proc p (.lookupPending k)
          history := st.history ++ [.inv p () (.lookup k)] }
  | invoke_range (st : CoarseState P K V S) (p : P) (lo hi : K)
      (hidle : st.proc p = .idle) :
      CoarseStep imm st (.invoke p (.rangeQuery lo hi))
        { st with
          proc := Function.update st.proc p (.rangePending lo hi)
          history := st.history ++ [.inv p () (.rangeQuery lo hi)] }
  | invoke_insert (st : CoarseState P K V S) (p : P) (k : K) (v : V)
      (hidle : st.proc p = .idle) :
      CoarseStep imm st (.invoke p (.insert k v))
        { st with
          proc := Function.update st.proc p (.insertRead k v)
          history := st.history ++ [.inv p () (.insert k v)] }
  | invoke_remove (st : CoarseState P K V S) (p : P) (k : K)
      (hidle : st.proc p = .idle) :
      CoarseStep imm st (.invoke p (.remove k))
        { st with
          proc := Function.update st.proc p (.removeRead k)
          history := st.history ++ [.inv p () (.remove k)] }
  | read_lookup (st : CoarseState P K V S) (p : P) (k : K)
      (hloc : st.proc p = .lookupPending k) :
      CoarseStep imm st (.readRef p)
        { st with
          proc := Function.update st.proc p (.readyResp (.lookupResp (imm.lookup k st.sharedRef))) }
  | read_range (st : CoarseState P K V S) (p : P) (lo hi : K)
      (hloc : st.proc p = .rangePending lo hi) :
      CoarseStep imm st (.readRef p)
        { st with
          proc := Function.update st.proc p
            (.readyResp (.rangeResp (imm.rangeQuery lo hi st.sharedRef))) }
  | read_for_insert (st : CoarseState P K V S) (p : P) (k : K) (v : V)
      (hloc : st.proc p = .insertRead k v) :
      CoarseStep imm st (.readForUpdate p)
        { st with proc := Function.update st.proc p (.insertCAS k v st.sharedRef) }
  | read_for_remove (st : CoarseState P K V S) (p : P) (k : K)
      (hloc : st.proc p = .removeRead k) :
      CoarseStep imm st (.readForUpdate p)
        { st with proc := Function.update st.proc p (.removeCAS k st.sharedRef) }
  | cas_insert_success (st : CoarseState P K V S) (p : P) (k : K) (v : V) (snap : S)
      (hloc : st.proc p = .insertCAS k v snap)
      (heq : st.sharedRef = snap) :
      CoarseStep imm st (.casSuccess p)
        { st with
          sharedRef := imm.insert k v snap
          proc := Function.update st.proc p (.readyResp (.insertResp (imm.lookup k snap))) }
  | cas_insert_fail (st : CoarseState P K V S) (p : P) (k : K) (v : V) (snap : S)
      (hloc : st.proc p = .insertCAS k v snap)
      (hne : st.sharedRef ≠ snap) :
      CoarseStep imm st (.casFail p)
        { st with proc := Function.update st.proc p (.insertRead k v) }
  | cas_remove_success (st : CoarseState P K V S) (p : P) (k : K) (snap : S)
      (hloc : st.proc p = .removeCAS k snap)
      (heq : st.sharedRef = snap) :
      CoarseStep imm st (.casSuccess p)
        { st with
          sharedRef := imm.remove k snap
          proc := Function.update st.proc p (.readyResp (.removeResp (imm.lookup k snap))) }
  | cas_remove_fail (st : CoarseState P K V S) (p : P) (k : K) (snap : S)
      (hloc : st.proc p = .removeCAS k snap)
      (hne : st.sharedRef ≠ snap) :
      CoarseStep imm st (.casFail p)
        { st with proc := Function.update st.proc p (.removeRead k) }
  | respond (st : CoarseState P K V S) (p : P) (resp : OrderedSetResp K V)
      (hloc : st.proc p = .readyResp resp) :
      CoarseStep imm st (.respond p)
        { st with
          proc := Function.update st.proc p .idle
          history := st.history ++ [.resp p () resp] }

/-- Labeled transition system (`Cslib.LTS`) for the coarse-grained single-reference CAS concurrent
ordered set (Section 1, lines 74–76). -/
def coarseLTS {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) :
    LTS (CoarseState P K V S) (CoarseAction P K V) where
  Tr := CoarseStep imm

private def coarsePendingOp {K V S : Type*} :
    CoarseProcState K V S → Option (OrderedSetOp K V)
  | .lookupPending k => some (.lookup k)
  | .rangePending lo hi => some (.rangeQuery lo hi)
  | .insertRead k v => some (.insert k v)
  | .insertCAS k v _ => some (.insert k v)
  | .removeRead k => some (.remove k)
  | .removeCAS k _ => some (.remove k)
  | .idle | .readyResp _ => none

private theorem evalMachine_append_pair_state {P K V : Type*} [LinearOrder K]
    (m₁ : OrderedMap K V) (p : P) (op : OrderedSetOp K V) (res : OrderedSetResp K V) :
    ∀ (m₀ : OrderedMap K V)
      (S : History P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V)),
      SeqSpec.evalMachine (P := P) (Obj := Unit) (Op := fun _ ↦ OrderedSetOp K V)
        (Resp := fun _ ↦ OrderedSetResp K V) () orderedSetStep m₀ S →
      (S.foldl (fun m e ↦ match e with
        | .inv _ () op' => (orderedSetStep m op').1
        | .resp _ () _ => m) m₀) = m₁ →
      (orderedSetStep m₁ op).2 = res →
      S.length % 2 = 0 →
      SeqSpec.evalMachine (P := P) (Obj := Unit) (Op := fun _ ↦ OrderedSetOp K V)
        (Resp := fun _ ↦ OrderedSetResp K V) () orderedSetStep m₀
        (S ++ [.inv p () op, .resp p () res])
  | m₀, [], _, hend, hstep, _ => by
    simp only [List.foldl_nil] at hend
    subst hend
    exact ⟨rfl, rfl, rfl, hstep, trivial⟩
  | _, [.inv _ _ _], _, _, _, heven => by
    simp only [List.length_singleton] at heven; omega
  | _, [.resp _ _ _], heval, _, _, _
  | _, .inv _ _ _ :: .inv _ _ _ :: _, heval, _, _, _
  | _, .resp _ _ _ :: _ :: _, heval, _, _, _ => False.elim heval
  | m₀, .inv _ () op₁ :: .resp _ () _ :: tail, heval, hend, hstep, heven => by
    obtain ⟨_, _, hp, hres₁, htail⟩ := heval
    simp only [List.foldl_cons] at hend
    simp only [List.length_cons] at heven
    exact ⟨rfl, rfl, hp, hres₁,
      evalMachine_append_pair_state m₁ p op res (orderedSetStep m₀ op₁).1 tail htail hend hstep
        (by omega)⟩

private def evalSeqState {P K V : Type*} [LinearOrder K]
    (S : History P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V)) :
    OrderedMap K V :=
  S.foldl (fun m e ↦ match e with
    | .inv _ () op => (orderedSetStep m op).1
    | .resp _ () _ => m) OrderedMap.empty

private theorem evalSeqState_append_pair {P K V : Type*} [LinearOrder K]
    (S : History P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V))
    (p : P) (op : OrderedSetOp K V) (res : OrderedSetResp K V) :
    evalSeqState (S ++ [.inv p () op, .resp p () res]) =
      (orderedSetStep (evalSeqState S) op).1 := by
  simp [evalSeqState]

private structure CoarseWitness {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) (st : CoarseState P K V S) where
  R : History P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V)
  Seq : History P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V)
  hR_resp : History.IsRespList R
  hwf : History.WellFormed (st.history ++ R)
  hseq : History.IsSequential Seq
  heval : SeqSpec.evalMachine () orderedSetStep OrderedMap.empty Seq
  hstate : evalSeqState Seq = imm.toMap st.sharedRef
  heq : History.Equivalent (History.complete (st.history ++ R)) Seq
  hprec : ∀ e₀ e₁, History.IsCompletedOp (st.history ++ R) e₀ →
    History.IsCompletedOp (st.history ++ R) e₁ →
    History.prec st.history e₀ e₁ → History.prec Seq e₀ e₁
  hproc : ∀ p, match st.proc p with
    | .idle =>
      (∃ cs : List (OpCall P (fun _ : Unit ↦ OrderedSetOp K V) (fun _ : Unit ↦ OrderedSetResp K V)),
        History.procSubhistory st.history p = cs.flatMap OpCall.toEvents) ∧
      History.procSubhistory R p = []
    | .readyResp resp =>
      History.procSubhistory R p = [.resp p () resp]
    | loc =>
      ∃ op, coarsePendingOp loc = some op ∧
        (∃ cs : List (OpCall P (fun _ : Unit ↦ OrderedSetOp K V)
            (fun _ : Unit ↦ OrderedSetResp K V)),
          History.procSubhistory st.history p =
            cs.flatMap OpCall.toEvents ++ [.inv p () op]) ∧
        History.procSubhistory R p = []

private def CoarseInv {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) (st : CoarseState P K V S) : Prop :=
  Nonempty (CoarseWitness imm st)

private theorem coarseInv_init {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) : CoarseInv imm (coarseInit imm (P := P)) :=
  ⟨{
    R := []
    Seq := []
    hR_resp := fun _ hm ↦ False.elim (List.not_mem_nil hm)
    hwf := fun _ ↦ trivial
    hseq := trivial
    heval := trivial
    hstate := imm.toMap_empty.symm
    heq := fun _ ↦ rfl
    hprec := fun _ _ _ _ ⟨_, _, _, hi, _⟩ ↦ by
      simp [coarseInit, History.invPos, History.nthProcPos] at hi
    hproc := fun _ ↦ ⟨⟨[], rfl⟩, rfl⟩
  }⟩

private theorem coarseInv_invoke {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {st : CoarseState P K V S} (hinv : CoarseInv imm st)
    {p : P} {op : OrderedSetOp K V} {loc : CoarseProcState K V S}
    (hidle : st.proc p = .idle) (hloc_not_idle : loc ≠ .idle)
    (hloc_not_resp : ∀ r, loc ≠ .readyResp r) (hpend : coarsePendingOp loc = some op) :
    CoarseInv imm { st with
      proc := Function.update st.proc p loc
      history := st.history ++ [.inv p () op] } := by
  obtain ⟨w⟩ := hinv
  have hp_idle := w.hproc p
  rw [hidle] at hp_idle
  obtain ⟨⟨cs_p, hHp⟩, hRp⟩ := hp_idle
  obtain ⟨hwf', heq', hprec'⟩ :=
    History.append_pending_inv_extension (Obj := Unit) (x := ()) op w.hwf w.heq w.hprec hHp hRp
  refine ⟨⟨w.R, w.Seq, w.hR_resp, hwf', w.hseq, w.heval, w.hstate,
    heq', hprec', fun q ↦ ?_⟩⟩
  by_cases hqp : q = p
  · subst hqp
    simp only [Function.update_self]
    cases loc with
    | idle => exact False.elim (hloc_not_idle rfl)
    | readyResp r => exact False.elim (hloc_not_resp r rfl)
    | lookupPending _ | rangePending _ _ | insertRead _ _ | insertCAS _ _ _
    | removeRead _ | removeCAS _ _ =>
      refine ⟨op, hpend, ⟨cs_p, ?_⟩, hRp⟩
      simp [History.procSubhistory_append, hHp]
  · simp only [Function.update_of_ne hqp]
    have hq_hist : History.procSubhistory (st.history ++ [.inv p () op]) q =
        History.procSubhistory st.history q := by
      simp [History.procSubhistory_append, Ne.symm hqp]
    have hq_old := w.hproc q
    cases hlocq : st.proc q <;> rw [hlocq] at hq_old
    · simpa only [hq_hist] using hq_old
    · simpa only [hq_hist] using hq_old
    · simpa only [hq_hist] using hq_old
    · simpa only [hq_hist] using hq_old
    · simpa only [hq_hist] using hq_old
    · simpa only [hq_hist] using hq_old
    · simpa only [hq_hist] using hq_old
    · exact hq_old

private theorem coarseInv_linearize {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {st : CoarseState P K V S} (w : CoarseWitness imm st)
    {p : P} {op : OrderedSetOp K V} {res : OrderedSetResp K V} {nextRef : S}
    (hpend_p : ∃ cs : List (OpCall P (fun _ : Unit ↦ OrderedSetOp K V)
        (fun _ : Unit ↦ OrderedSetResp K V)),
      History.procSubhistory st.history p = cs.flatMap OpCall.toEvents ++ [.inv p () op])
    (hRp : History.procSubhistory w.R p = [])
    (hstep_res : (orderedSetStep (imm.toMap st.sharedRef) op).2 = res)
    (hstep_st : (orderedSetStep (imm.toMap st.sharedRef) op).1 = imm.toMap nextRef) :
    CoarseInv imm { st with
      sharedRef := nextRef
      proc := Function.update st.proc p (.readyResp res) } := by
  obtain ⟨cs_p, hHp⟩ := hpend_p
  obtain ⟨hR₁_resp, hwf', hseq', heq', hprec'⟩ :=
    History.linearize_pending_in_extension (Obj := Unit) (x := ()) res w.hR_resp w.hwf w.hseq
      w.heq w.hprec hHp hRp
  have heven := History.even_length_of_equivalent_complete w.hwf w.hseq w.heq
  have heval' := evalMachine_append_pair_state (imm.toMap st.sharedRef) p op res
    OrderedMap.empty w.Seq w.heval w.hstate hstep_res heven
  have hstate' : evalSeqState (w.Seq ++ [.inv p () op, .resp p () res]) = imm.toMap nextRef := by
    rw [evalSeqState_append_pair, w.hstate, hstep_st]
  refine ⟨⟨w.R ++ [.resp p () res], w.Seq ++ [.inv p () op, .resp p () res],
    hR₁_resp, hwf', hseq', heval', hstate', heq', hprec', fun q ↦ ?_⟩⟩
  by_cases hqp : q = p
  · subst hqp
    simp [hRp]
  · simp only [Function.update_of_ne hqp]
    have hqR : History.procSubhistory (w.R ++ [.resp p () res]) q =
        History.procSubhistory w.R q := by
      simp [History.procSubhistory_append, Ne.symm hqp]
    have hq_old := w.hproc q
    cases hlocq : st.proc q <;> rw [hlocq] at hq_old <;> simpa only [hqR] using hq_old

private theorem coarseInv_step {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    {imm : ImmutableOrderedSet K V S} {st st' : CoarseState P K V S} {a : CoarseAction P K V}
    (hinv : CoarseInv imm st) (hstep : CoarseStep imm st a st') : CoarseInv imm st' := by
  cases hstep with
  | invoke_lookup p k hidle =>
    exact coarseInv_invoke hinv hidle (by simp) (by simp) rfl
  | invoke_range p lo hi hidle =>
    exact coarseInv_invoke hinv hidle (by simp) (by simp) rfl
  | invoke_insert p k v hidle =>
    exact coarseInv_invoke hinv hidle (by simp) (by simp) rfl
  | invoke_remove p k hidle =>
    exact coarseInv_invoke hinv hidle (by simp) (by simp) rfl
  | read_lookup p k hloc =>
    obtain ⟨w⟩ := hinv
    have hp := w.hproc p; rw [hloc] at hp
    obtain ⟨_, hopt, hpend, hRp⟩ := hp
    injection hopt with hop; subst hop
    exact coarseInv_linearize w hpend hRp (by simp [imm.lookup_eq]) rfl
  | read_range p lo hi hloc =>
    obtain ⟨w⟩ := hinv
    have hp := w.hproc p; rw [hloc] at hp
    obtain ⟨_, hopt, hpend, hRp⟩ := hp
    injection hopt with hop; subst hop
    exact coarseInv_linearize w hpend hRp (by simp [imm.rangeQuery_eq]) rfl
  | read_for_insert p k v hloc =>
    obtain ⟨w⟩ := hinv
    refine ⟨⟨w.R, w.Seq, w.hR_resp, w.hwf, w.hseq, w.heval, w.hstate,
      w.heq, w.hprec, fun q ↦ ?_⟩⟩
    by_cases hqp : q = p
    · subst hqp
      have hp := w.hproc q; rw [hloc] at hp
      obtain ⟨_, hopt, hpend, hRp⟩ := hp
      injection hopt with hop; subst hop
      simpa [coarsePendingOp] using ⟨hpend, hRp⟩
    · simp only [Function.update_of_ne hqp]; exact w.hproc q
  | read_for_remove p k hloc =>
    obtain ⟨w⟩ := hinv
    refine ⟨⟨w.R, w.Seq, w.hR_resp, w.hwf, w.hseq, w.heval, w.hstate,
      w.heq, w.hprec, fun q ↦ ?_⟩⟩
    by_cases hqp : q = p
    · subst hqp
      have hp := w.hproc q; rw [hloc] at hp
      obtain ⟨_, hopt, hpend, hRp⟩ := hp
      injection hopt with hop; subst hop
      simpa [coarsePendingOp] using ⟨hpend, hRp⟩
    · simp only [Function.update_of_ne hqp]; exact w.hproc q
  | cas_insert_success p k v snap hloc heq =>
    subst heq
    obtain ⟨w⟩ := hinv
    have hp := w.hproc p; rw [hloc] at hp
    obtain ⟨_, hopt, hpend, hRp⟩ := hp
    injection hopt with hop; subst hop
    exact coarseInv_linearize w hpend hRp (by simp [imm.lookup_eq])
      (by simp [imm.toMap_insert])
  | cas_insert_fail p k v snap hloc _ =>
    obtain ⟨w⟩ := hinv
    refine ⟨⟨w.R, w.Seq, w.hR_resp, w.hwf, w.hseq, w.heval, w.hstate,
      w.heq, w.hprec, fun q ↦ ?_⟩⟩
    by_cases hqp : q = p
    · subst hqp
      have hp := w.hproc q; rw [hloc] at hp
      obtain ⟨_, hopt, hpend, hRp⟩ := hp
      injection hopt with hop; subst hop
      simpa [coarsePendingOp] using ⟨hpend, hRp⟩
    · simp only [Function.update_of_ne hqp]; exact w.hproc q
  | cas_remove_success p k snap hloc heq =>
    subst heq
    obtain ⟨w⟩ := hinv
    have hp := w.hproc p; rw [hloc] at hp
    obtain ⟨_, hopt, hpend, hRp⟩ := hp
    injection hopt with hop; subst hop
    exact coarseInv_linearize w hpend hRp (by simp [imm.lookup_eq])
      (by simp [imm.toMap_remove])
  | cas_remove_fail p k snap hloc _ =>
    obtain ⟨w⟩ := hinv
    refine ⟨⟨w.R, w.Seq, w.hR_resp, w.hwf, w.hseq, w.heval, w.hstate,
      w.heq, w.hprec, fun q ↦ ?_⟩⟩
    by_cases hqp : q = p
    · subst hqp
      have hp := w.hproc q; rw [hloc] at hp
      obtain ⟨_, hopt, hpend, hRp⟩ := hp
      injection hopt with hop; subst hop
      simpa [coarsePendingOp] using ⟨hpend, hRp⟩
    · simp only [Function.update_of_ne hqp]; exact w.hproc q
  | respond p resp hloc =>
    obtain ⟨w⟩ := hinv
    have hp := w.hproc p; rw [hloc] at hp
    obtain ⟨hR'_resp, _, hwf', heq', hprec'⟩ :=
      History.flush_resp_from_extension w.hR_resp w.hwf w.heq w.hprec hp
    let R' := w.R.filter fun e ↦ decide (e.proc ≠ p)
    have hR'p : History.procSubhistory R' p = [] := by
      simp [R', History.procSubhistory, List.filter_filter]
    have hH₁p_seq :
        History.IsSequential (History.procSubhistory (st.history ++ [.resp p () resp]) p) := by
      have hwf'p := hwf' p
      rw [History.procSubhistory_append, hR'p, List.append_nil] at hwf'p
      exact hwf'p
    have hH₁p_even :
        (History.procSubhistory (st.history ++ [.resp p () resp]) p).length % 2 = 0 := by
      have hlast : (History.procSubhistory (st.history ++ [.resp p () resp]) p).getLast? =
          some (.resp p () resp) := by
        simp [History.procSubhistory_append]
      have hne_nil : History.procSubhistory (st.history ++ [.resp p () resp]) p ≠ [] := by
        intro hnil; simp [hnil] at hlast
      have hlen_pos : 0 < (History.procSubhistory (st.history ++ [.resp p () resp]) p).length :=
        List.length_pos_of_ne_nil hne_nil
      by_contra hodd
      have hev_last :
          (History.procSubhistory (st.history ++ [.resp p () resp]) p)[
            (History.procSubhistory (st.history ++ [.resp p () resp]) p).length - 1]? =
          some (.resp p () resp) := by
        rw [← List.getLast?_eq_getElem?]
        exact hlast
      have hk : (History.procSubhistory (st.history ++ [.resp p () resp]) p).length - 1 =
          2 * ((History.procSubhistory (st.history ++ [.resp p () resp]) p).length / 2) := by
        omega
      rw [hk] at hev_last
      have hfalse := isSequential_getElem?_even_isResp_false hH₁p_seq hev_last
      exact Bool.noConfusion hfalse
    obtain ⟨cs_p, hcs_p⟩ := History.exists_calls_of_isSequential_even hH₁p_seq hH₁p_even
    refine ⟨⟨R', w.Seq, hR'_resp, hwf', w.hseq, w.heval, w.hstate, heq', hprec',
      fun q ↦ ?_⟩⟩
    by_cases hqp : q = p
    · subst hqp
      simp only [Function.update_self]
      exact ⟨⟨cs_p, hcs_p⟩, hR'p⟩
    · simp only [Function.update_of_ne hqp]
      have hq_hist : History.procSubhistory (st.history ++ [.resp p () resp]) q =
          History.procSubhistory st.history q := by
        simp [History.procSubhistory_append, Ne.symm hqp]
      have hq_R' : History.procSubhistory R' q = History.procSubhistory w.R q := by
        simp only [R', History.procSubhistory, List.filter_filter]
        exact List.filter_congr fun e _ ↦ by
          by_cases h : e.proc = q
          · simp [h, hqp]
          · simp [h]
      have hq_old := w.hproc q
      cases hlocq : st.proc q <;> rw [hlocq] at hq_old <;>
        simpa only [hq_hist, hq_R'] using hq_old

/-- **Coarse-grained single-reference CAS linearizability** (Section 1, lines 74–76 of
`arXiv:1709.00722`): every reachable state of the coarse-grained single mutable reference to an
immutable ordered set produces a Herlihy–Wing linearizable history (`IsLinearizable`). -/
theorem coarseLTS_linearizable {P K V S : Type*} [DecidableEq P] [LinearOrder K]
    (imm : ImmutableOrderedSet K V S) {st : CoarseState P K V S} {tr : List (CoarseAction P K V)}
    (hreach : (coarseLTS imm).MTr (coarseInit imm) tr st) :
    IsLinearizable (fun _ : Unit ↦ orderedSetSeqSpec P K V) st.history := by
  have hinv : CoarseInv imm st := by
    have htrInv : (coarseLTS (P := P) imm).TrInv (CoarseInv imm) :=
      fun _ _ _ hstep hinv ↦ coarseInv_step hinv hstep
    exact LTS.mtrInv_of_trInv htrInv (coarseInit imm) tr st hreach (coarseInv_init imm)
  obtain ⟨w⟩ := hinv
  refine ⟨st.history ++ w.R, ⟨w.R, w.hR_resp, rfl, w.hwf⟩,
    w.Seq, w.hseq, ?_, w.heq, w.hprec⟩
  intro x
  cases x
  have hobj : History.objSubhistory (Obj := Unit) w.Seq () = w.Seq :=
    History.objSubhistory_eq_self_of_forall_obj fun e _ ↦ by cases e <;> rfl
  rw [hobj]
  exact (SeqSpec.mem_ofMachine_allowed () OrderedMap.empty orderedSetStep w.Seq).mpr w.heval

/-- Non-degenerate multi-threaded execution witness for `coarseLTS_linearizable`: two threads
interleave an insert and a concurrent range query plus a failed-and-retried CAS insert. -/
theorem coarseLTS_nondegenerate_witness :
    ∃ (tr : List (CoarseAction Bool ℕ String))
      (st : CoarseState Bool ℕ String (OrderedMap ℕ String)),
      (coarseLTS (OrderedMap.immutableOrderedSet ℕ String)).MTr
        (coarseInit (OrderedMap.immutableOrderedSet ℕ String)) tr st ∧
      st.history =
        [Event.inv false () (OrderedSetOp.insert 2 "b"),
         Event.inv true () (OrderedSetOp.rangeQuery 1 5),
         Event.resp true () (OrderedSetResp.rangeResp [(2, "b")]),
         Event.resp false () (OrderedSetResp.insertResp none)] ∧
      IsLinearizable (fun _ : Unit ↦ orderedSetSeqSpec Bool ℕ String) st.history := by
  let imm := OrderedMap.immutableOrderedSet ℕ String
  let s0 : CoarseState Bool ℕ String (OrderedMap ℕ String) := coarseInit imm
  let s1 : CoarseState Bool ℕ String (OrderedMap ℕ String) := { s0 with
    proc := Function.update s0.proc false (.insertRead 2 "b")
    history := s0.history ++ [Event.inv false () (OrderedSetOp.insert 2 "b")] }
  let s2 : CoarseState Bool ℕ String (OrderedMap ℕ String) :=
    { s1 with proc := Function.update s1.proc false (.insertCAS 2 "b" s1.sharedRef) }
  let s3 : CoarseState Bool ℕ String (OrderedMap ℕ String) := { s2 with
    proc := Function.update s2.proc true (.rangePending 1 5)
    history := s2.history ++ [Event.inv true () (OrderedSetOp.rangeQuery 1 5)] }
  let s4 : CoarseState Bool ℕ String (OrderedMap ℕ String) := { s3 with
    sharedRef := imm.insert 2 "b" s3.sharedRef
    proc := Function.update s3.proc false (.readyResp (.insertResp (imm.lookup 2 s3.sharedRef))) }
  let s5 : CoarseState Bool ℕ String (OrderedMap ℕ String) := { s4 with
    proc := Function.update s4.proc true
      (.readyResp (.rangeResp (imm.rangeQuery 1 5 s4.sharedRef))) }
  let s6 : CoarseState Bool ℕ String (OrderedMap ℕ String) := { s5 with
    proc := Function.update s5.proc true .idle
    history := s5.history ++
      [Event.resp true () (OrderedSetResp.rangeResp (imm.rangeQuery 1 5 s4.sharedRef))] }
  let s7 : CoarseState Bool ℕ String (OrderedMap ℕ String) := { s6 with
    proc := Function.update s6.proc false .idle
    history := s6.history ++
      [Event.resp false () (OrderedSetResp.insertResp (imm.lookup 2 s3.sharedRef))] }
  have h01 : CoarseStep imm s0 (.invoke false (.insert 2 "b")) s1 :=
    CoarseStep.invoke_insert s0 false 2 "b" rfl
  have h12 : CoarseStep imm s1 (.readForUpdate false) s2 :=
    CoarseStep.read_for_insert s1 false 2 "b" (by simp [s1])
  have h23 : CoarseStep imm s2 (.invoke true (.rangeQuery 1 5)) s3 :=
    CoarseStep.invoke_range s2 true 1 5 (by simp [s2, s1, s0, coarseInit])
  have h34 : CoarseStep imm s3 (.casSuccess false) s4 :=
    CoarseStep.cas_insert_success s3 false 2 "b" s1.sharedRef (by simp [s3, s2]) rfl
  have h45 : CoarseStep imm s4 (.readRef true) s5 :=
    CoarseStep.read_range s4 true 1 5 (by simp [s4, s3])
  have h56 : CoarseStep imm s5 (.respond true) s6 :=
    CoarseStep.respond s5 true _ (by simp [s5])
  have h67 : CoarseStep imm s6 (.respond false) s7 :=
    CoarseStep.respond s6 false _ (by simp [s6, s5, s4])
  have hreach : (coarseLTS imm).MTr s0
      [.invoke false (.insert 2 "b"), .readForUpdate false,
       .invoke true (.rangeQuery 1 5), .casSuccess false,
       .readRef true, .respond true, .respond false] s7 :=
    .stepL h01 (.stepL h12 (.stepL h23 (.stepL h34
      (.stepL h45 (.stepL h56 (.stepL h67 .refl))))))
  have hrq : imm.rangeQuery 1 5 s4.sharedRef = [(2, "b")] := by
    apply eq_of_pairwise_fst_lt_of_mem_iff
      (OrderedMap.pairwise_lt_rangeQuery 1 5 s4.sharedRef) (by simp)
    intro ⟨k, v⟩
    simp only [OrderedMap.mem_rangeQuery_iff, List.mem_singleton, Prod.mk.injEq, s4, s3, s2, s1,
      s0, coarseInit, imm, OrderedMap.immutableOrderedSet, OrderedMap.lookup_insert,
      OrderedMap.lookup_empty]
    constructor
    · rintro ⟨_, _, h⟩
      split_ifs at h with hk
      subst hk
      exact ⟨rfl, (Option.some.inj h).symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by decide, by decide, by simp⟩
  have hlu : imm.lookup 2 s3.sharedRef = none := by rfl
  refine ⟨_, s7, hreach, ?_, coarseLTS_linearizable imm hreach⟩
  have hhist : s7.history =
      [Event.inv false () (OrderedSetOp.insert 2 "b"),
       Event.inv true () (OrderedSetOp.rangeQuery 1 5),
       Event.resp true () (OrderedSetResp.rangeResp (imm.rangeQuery 1 5 s4.sharedRef)),
       Event.resp false () (OrderedSetResp.insertResp (imm.lookup 2 s3.sharedRef))] := by
    simp [s7, s6, s5, s4, s3, s2, s1, s0, coarseInit]
  rw [hhist, hrq, hlu]

end Papers.arxiv_1709_00722
