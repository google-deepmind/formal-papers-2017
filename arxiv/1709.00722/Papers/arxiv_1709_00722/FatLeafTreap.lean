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
# Fat-Leaf Immutable Treap with Bounded Leaf Capacity

Formalizes the cache-friendly fat-leaf immutable treap variant used in the `Im-Tr-CA`
implementation (Section 4, line 162 and Section 6, line 203 of `arXiv:1709.00722`), where all
items reside in sorted fat leaf arrays storing up to `B` items (`fatLeafCapacity = 64`), routed by
priority-ordered internal nodes supporting pure `lookup`, `rangeQuery`, `split`, `join`, `insert`,
and `remove`.

## Main definitions

* `Papers.arxiv_1709_00722.fatLeafCapacity`: default fat leaf array capacity (`64`).
* `Papers.arxiv_1709_00722.FatTreap`, `Papers.arxiv_1709_00722.ValidFatTreap`: external
  fat-leaf immutable treap and its validity bundle.
* `Papers.arxiv_1709_00722.ValidFatTreap.immutableOrderedSet`,
  `Papers.arxiv_1709_00722.imTrCAFatTreap`: verified `ImmutableOrderedSet` instances.

## Main results

* `Papers.arxiv_1709_00722.FatTreap.isValid_split`,
  `Papers.arxiv_1709_00722.FatTreap.isValid_join`,
  `Papers.arxiv_1709_00722.FatTreap.isValid_insert`,
  `Papers.arxiv_1709_00722.FatTreap.isValid_remove`: preservation of sorted leaf arrays,
  capacity bound `≤ B`, BST routing, and max-heap priorities.
-/

public section

namespace Papers.arxiv_1709_00722

/-! ### Fat-leaf immutable treap with bounded leaf arrays (Section 4 L162, Section 6 L203) -/

/-- Default maximum number of items stored in each fat leaf node array (`k = 64`, Section 4,
line 162 and Section 6, line 203 of `arXiv:1709.00722`). -/
@[expose]
def fatLeafCapacity : ℕ := 64

/-- External fat-leaf immutable treap storing all `(key, val)` items in sorted leaf arrays of
length at most `B` (default `B = 64`), routed by priority-ordered internal nodes (Section 4,
line 162 of `arXiv:1709.00722`). -/
inductive FatTreap (K V : Type*) where
  /-- Fat leaf storing a sorted list of `(key, val)` items. -/
  | leaf (items : List (K × V))
  /-- Internal routing node with separator key `sep` (left `< sep`, right `≥ sep`) and heap
  priority `prio`. -/
  | branch (sep : K) (prio : ℕ) (left right : FatTreap K V)
  deriving DecidableEq

namespace FatTreap

variable {K V : Type*}

/-- Number of nodes (leaves plus internal routing nodes) in a fat-leaf treap. -/
def nodeCount : FatTreap K V → ℕ
  | .leaf _ => 1
  | .branch _ _ l r => 1 + l.nodeCount + r.nodeCount

@[simp] theorem nodeCount_leaf (xs : List (K × V)) : (FatTreap.leaf xs).nodeCount = 1 := by rfl

@[simp] theorem nodeCount_branch (sep : K) (p : ℕ) (l r : FatTreap K V) :
    (FatTreap.branch sep p l r).nodeCount = 1 + l.nodeCount + r.nodeCount := by rfl

/-- Total number of items stored across all fat leaves. -/
def itemCount : FatTreap K V → ℕ
  | .leaf xs => xs.length
  | .branch _ _ l r => l.itemCount + r.itemCount

/-- In-order concatenation of all `(key, val)` items stored in the fat leaves. -/
def toList : FatTreap K V → List (K × V)
  | .leaf xs => xs
  | .branch _ _ l r => l.toList ++ r.toList

/-- Finite set of keys stored across all fat leaves. -/
def keys [DecidableEq K] (t : FatTreap K V) : Finset K :=
  (t.toList.map Prod.fst).toFinset

theorem mem_keys_iff [DecidableEq K] (t : FatTreap K V) (k : K) :
    k ∈ t.keys ↔ ∃ v, (k, v) ∈ t.toList := by
  simp [keys]

/-- Upper bound on internal routing priorities of a fat-leaf treap. -/
def AllPrioLe (p : ℕ) : FatTreap K V → Prop
  | .leaf _ => True
  | .branch _ q l r => q ≤ p ∧ l.AllPrioLe p ∧ r.AllPrioLe p

theorem AllPrioLe.mono {p q : ℕ} {t : FatTreap K V} (h : t.AllPrioLe p) (hpq : p ≤ q) :
    t.AllPrioLe q := by
  induction t with
  | leaf _ => trivial
  | branch _ _ _ _ ihl ihr => exact ⟨h.1.trans hpq, ihl h.2.1, ihr h.2.2⟩

/-- Non-empty structural invariant on a fat-leaf treap with leaf capacity `B`:
1. Every leaf is strictly sorted by keys, nonempty, and has length `≤ B`;
2. Every internal node routes `< sep` to `left` and `≥ sep` to `right` and satisfies max-heap
   priorities. -/
def IsNonEmptyValid [LinearOrder K] (B : ℕ) : FatTreap K V → Prop
  | .leaf xs => xs.Pairwise (fun a b ↦ a.1 < b.1) ∧ xs ≠ [] ∧ xs.length ≤ B
  | .branch sep p l r =>
    l.IsNonEmptyValid B ∧ r.IsNonEmptyValid B ∧
    (∀ x ∈ l.toList, x.1 < sep) ∧ (∀ x ∈ r.toList, sep ≤ x.1) ∧
    l.AllPrioLe p ∧ r.AllPrioLe p

/-- Full validity invariant for a fat-leaf immutable treap with maximum leaf capacity `B`: either
the empty tree `.leaf []` or a non-empty valid fat-leaf treap (Section 4, line 162: `B = 64`). -/
def IsValid [LinearOrder K] (B : ℕ) (t : FatTreap K V) : Prop :=
  t = .leaf [] ∨ t.IsNonEmptyValid B

theorem isValid_empty [LinearOrder K] (B : ℕ) : (FatTreap.leaf [] : FatTreap K V).IsValid B :=
  Or.inl rfl

theorem toList_ne_nil_of_nonEmptyValid [LinearOrder K] {B : ℕ} {t : FatTreap K V}
    (hv : t.IsNonEmptyValid B) : t.toList ≠ [] := by
  induction t with
  | leaf xs => exact hv.2.1
  | branch _ _ l _ ihl _ =>
    simp only [toList, ne_eq, List.append_eq_nil_iff, not_and]
    intro h
    exact False.elim (ihl hv.1 h)

/-- On any non-empty valid fat-leaf treap, the in-order item list is strictly sorted by keys. -/
theorem pairwise_lt_toList_of_nonEmpty [LinearOrder K] {B : ℕ} {t : FatTreap K V}
    (hv : t.IsNonEmptyValid B) : t.toList.Pairwise (fun a b ↦ a.1 < b.1) := by
  induction t with
  | leaf xs => exact hv.1
  | branch sep p l r ihl ihr =>
    obtain ⟨hl, hr, hlt, hge, _, _⟩ := hv
    exact List.pairwise_append.mpr
      ⟨ihl hl, ihr hr, fun a ha b hb ↦ lt_of_lt_of_le (hlt a ha) (hge b hb)⟩

/-- On any valid fat-leaf treap, the in-order item list is strictly sorted by keys. -/
theorem pairwise_lt_toList [LinearOrder K] {B : ℕ} {t : FatTreap K V} (hv : t.IsValid B) :
    t.toList.Pairwise (fun a b ↦ a.1 < b.1) := by
  rcases hv with rfl | hne
  · exact List.Pairwise.nil
  · exact pairwise_lt_toList_of_nonEmpty hne

/-- Logical `OrderedMap` represented by a sorted key-value list. -/
def listToMap [DecidableEq K] : List (K × V) → OrderedMap K V
  | [] => OrderedMap.empty
  | (k, v) :: rest => (listToMap rest).insert k v

theorem lookup_listToMap_of_pairwise [LinearOrder K] {xs : List (K × V)}
    (hs : xs.Pairwise (fun a b ↦ a.1 < b.1)) (k : K) (v : V) :
    (listToMap xs).lookup k = some v ↔ (k, v) ∈ xs := by
  induction xs with
  | nil => simp [listToMap]
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hs
    simp only [listToMap, OrderedMap.lookup_insert, List.mem_cons]
    by_cases hka : k = a.1
    · subst hka
      simp only [↓reduceIte, Option.some.injEq]
      constructor
      · intro hv
        exact Or.inl (Prod.ext rfl hv.symm)
      · rintro (heq | hmem)
        · exact (congrArg Prod.snd heq).symm
        · exact False.elim (lt_irrefl a.1 (ha (a.1, v) hmem))
    · simp only [hka, ↓reduceIte, ih hrest]
      constructor
      · intro hm; exact Or.inr hm
      · rintro (heq | hm)
        · exact False.elim (hka (congrArg Prod.fst heq))
        · exact hm

theorem lookup_listToMap_eq_none_of_notMem [LinearOrder K] {xs : List (K × V)}
    (hs : xs.Pairwise (fun a b ↦ a.1 < b.1)) {k : K} (h : ∀ v, (k, v) ∉ xs) :
    (listToMap xs).lookup k = none := by
  cases hlu : (listToMap xs).lookup k with
  | none => rfl
  | some v => exact False.elim (h v ((lookup_listToMap_of_pairwise hs k v).mp hlu))

/-- Logical `OrderedMap` represented by a fat-leaf treap. -/
def toMap [DecidableEq K] (t : FatTreap K V) : OrderedMap K V :=
  listToMap t.toList

theorem lookup_toMap_iff [LinearOrder K] {B : ℕ} {t : FatTreap K V} (hv : t.IsValid B)
    (k : K) (v : V) : t.toMap.lookup k = some v ↔ (k, v) ∈ t.toList :=
  lookup_listToMap_of_pairwise (pairwise_lt_toList hv) k v

theorem dom_toMap_eq_keys [LinearOrder K] {B : ℕ} {t : FatTreap K V} (hv : t.IsValid B) :
    t.toMap.dom = t.keys := by
  ext k
  rw [OrderedMap.mem_dom_iff_exists_lookup, mem_keys_iff]
  exact exists_congr fun v ↦ lookup_toMap_iff hv k v

/-- Lookup key `k` by descending to the unique fat leaf covering `k` and scanning its sorted
array. -/
def lookup [LinearOrder K] (k : K) : FatTreap K V → Option V
  | .leaf xs => (xs.find? fun p ↦ decide (p.1 = k)).map Prod.snd
  | .branch sep _ l r => if k < sep then l.lookup k else r.lookup k

private theorem find?_sorted_eq [LinearOrder K] {xs : List (K × V)}
    (hs : xs.Pairwise (fun a b ↦ a.1 < b.1)) (k : K) :
    ((xs.find? fun p ↦ decide (p.1 = k)).map Prod.snd) = (listToMap xs).lookup k := by
  induction xs with
  | nil => simp [listToMap]
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hs
    simp only [List.find?_cons, listToMap, OrderedMap.lookup_insert]
    by_cases hka : k = a.1
    · subst hka
      simp
    · have hak : a.1 ≠ k := Ne.symm hka
      simp only [hak, decide_false, hka, ↓reduceIte]
      exact ih hrest

private theorem lookup_eq_toMap_of_nonEmpty [LinearOrder K] {B : ℕ} {t : FatTreap K V}
    (hv : t.IsNonEmptyValid B) (k : K) : t.lookup k = t.toMap.lookup k := by
  induction t with
  | leaf xs => exact find?_sorted_eq hv.1 k
  | branch sep p l r ihl ihr =>
    obtain ⟨hl, hr, hlt, hge, hlP, hrP⟩ := hv
    have hne' : (FatTreap.branch sep p l r).IsNonEmptyValid B :=
      ⟨hl, hr, hlt, hge, hlP, hrP⟩
    have hpair := pairwise_lt_toList_of_nonEmpty hne'
    have hmap_eq : (FatTreap.branch sep p l r).toMap.lookup k =
        if k < sep then l.toMap.lookup k else r.toMap.lookup k := by
      by_cases hks : k < sep
      · simp only [hks, ↓reduceIte]
        cases hlu : l.toMap.lookup k with
        | some v =>
          have hm : (k, v) ∈ l.toList := (lookup_toMap_iff (Or.inr hl) k v).mp hlu
          exact (lookup_listToMap_of_pairwise hpair k v).mpr (List.mem_append_left _ hm)
        | none =>
          apply lookup_listToMap_eq_none_of_notMem hpair
          intro v hm
          rcases List.mem_append.mp hm with hmL | hmR
          · have := (lookup_toMap_iff (Or.inr hl) k v).mpr hmL; simp [hlu] at this
          · exact not_le.mpr hks (hge (k, v) hmR)
      · simp only [hks, ↓reduceIte]
        cases hlu : r.toMap.lookup k with
        | some v =>
          have hm : (k, v) ∈ r.toList := (lookup_toMap_iff (Or.inr hr) k v).mp hlu
          exact (lookup_listToMap_of_pairwise hpair k v).mpr (List.mem_append_right _ hm)
        | none =>
          apply lookup_listToMap_eq_none_of_notMem hpair
          intro v hm
          rcases List.mem_append.mp hm with hmL | hmR
          · exact hks (hlt (k, v) hmL)
          · have := (lookup_toMap_iff (Or.inr hr) k v).mpr hmR; simp [hlu] at this
    simp only [lookup, hmap_eq]
    split_ifs
    · exact ihl hl
    · exact ihr hr

theorem lookup_eq_toMap [LinearOrder K] {B : ℕ} {t : FatTreap K V} (hv : t.IsValid B) (k : K) :
    t.lookup k = t.toMap.lookup k := by
  rcases hv with rfl | hne
  · rfl
  · exact lookup_eq_toMap_of_nonEmpty hne k

/-- Pruned range query over a fat-leaf treap. -/
def rangeQuery [LinearOrder K] (lo hi : K) : FatTreap K V → List (K × V)
  | .leaf xs => xs.filter fun p ↦ decide (lo ≤ p.1 ∧ p.1 ≤ hi)
  | .branch sep _ l r =>
    (if lo < sep then l.rangeQuery lo hi else []) ++
    (if sep ≤ hi then r.rangeQuery lo hi else [])

private theorem rangeQuery_eq_filter_toList_of_nonEmpty [LinearOrder K] (lo hi : K) {B : ℕ}
    {t : FatTreap K V} (hv : t.IsNonEmptyValid B) :
    t.rangeQuery lo hi = t.toList.filter fun p ↦ decide (lo ≤ p.1 ∧ p.1 ≤ hi) := by
  induction t with
  | leaf xs => rfl
  | branch sep _ l r ihl ihr =>
    obtain ⟨hl, hr, hlt, hge, _, _⟩ := hv
    simp only [rangeQuery, toList, List.filter_append, ihl hl, ihr hr]
    congr 1
    · split_ifs with hlo
      · rfl
      · symm
        rw [List.filter_eq_nil_iff]
        intro p hp
        simp only [decide_eq_true_eq, not_and]
        intro hlop _
        exact hlo (lt_of_le_of_lt hlop (hlt p hp))
    · split_ifs with hhi
      · rfl
      · symm
        rw [List.filter_eq_nil_iff]
        intro p hp
        simp only [decide_eq_true_eq, not_and]
        intro _ hphi
        exact hhi ((hge p hp).trans hphi)

theorem rangeQuery_eq_toMap [LinearOrder K] (lo hi : K) {B : ℕ} {t : FatTreap K V}
    (hv : t.IsValid B) : t.rangeQuery lo hi = t.toMap.rangeQuery lo hi := by
  have hflt : t.rangeQuery lo hi = t.toList.filter fun p ↦ decide (lo ≤ p.1 ∧ p.1 ≤ hi) := by
    rcases hv with rfl | hne
    · rfl
    · exact rangeQuery_eq_filter_toList_of_nonEmpty lo hi hne
  rw [hflt]
  apply eq_of_pairwise_fst_lt_of_mem_iff
    ((pairwise_lt_toList hv).filter _) (OrderedMap.pairwise_lt_rangeQuery lo hi t.toMap)
  intro ⟨k, v⟩
  rw [List.mem_filter, decide_eq_true_eq, OrderedMap.mem_rangeQuery_iff, lookup_toMap_iff hv]
  tauto

/-- Smart constructor that eliminates empty branches when building fat-leaf treaps. -/
def mkBranch (sep : K) (p : ℕ) (l r : FatTreap K V) : FatTreap K V :=
  match l, r with
  | .leaf [], r => r
  | l, .leaf [] => l
  | l, r => .branch sep p l r

private theorem toList_mkBranch (sep : K) (p : ℕ) (l r : FatTreap K V) :
    (mkBranch sep p l r).toList = l.toList ++ r.toList := by
  cases l with
  | leaf xs =>
    cases xs with
    | nil => simp [mkBranch, toList]
    | cons _ _ =>
      cases r with
      | leaf ys => cases ys <;> simp [mkBranch, toList]
      | branch _ _ _ _ => simp [mkBranch, toList]
  | branch _ _ _ _ =>
    cases r with
    | leaf ys => cases ys <;> simp [mkBranch, toList]
    | branch _ _ _ _ => simp [mkBranch, toList]

private theorem allPrioLe_mkBranch (sep : K) (p q : ℕ) (l r : FatTreap K V)
    (hp : p ≤ q) (hl : l.AllPrioLe q) (hr : r.AllPrioLe q) :
    (mkBranch sep p l r).AllPrioLe q := by
  cases l with
  | leaf xs =>
    cases xs with
    | nil => simpa [mkBranch] using hr
    | cons _ _ =>
      cases r with
      | leaf ys =>
        cases ys with
        | nil => simpa [mkBranch] using hl
        | cons _ _ => exact ⟨hp, hl, hr⟩
      | branch _ _ _ _ => exact ⟨hp, hl, hr⟩
  | branch _ _ _ _ =>
    cases r with
    | leaf ys =>
      cases ys with
      | nil => simpa [mkBranch] using hl
      | cons _ _ => exact ⟨hp, hl, hr⟩
    | branch _ _ _ _ => exact ⟨hp, hl, hr⟩

private theorem isValid_mkBranch [LinearOrder K] {B : ℕ} {sep : K} {p : ℕ}
    {l r : FatTreap K V} (hl : l.IsValid B) (hr : r.IsValid B)
    (hlt : ∀ x ∈ l.toList, x.1 < sep) (hge : ∀ x ∈ r.toList, sep ≤ x.1)
    (hlP : l.AllPrioLe p) (hrP : r.AllPrioLe p) : (mkBranch sep p l r).IsValid B := by
  rcases hl with rfl | hlne
  · simpa [mkBranch] using hr
  · rcases hr with rfl | hrne
    · cases l with
      | leaf xs =>
        cases xs with
        | nil => exact False.elim (hlne.2.1 rfl)
        | cons _ _ => exact Or.inr hlne
      | branch _ _ _ _ => exact Or.inr hlne
    · cases l with
      | leaf xs =>
        cases xs with
        | nil => exact False.elim (hlne.2.1 rfl)
        | cons _ _ =>
          cases r with
          | leaf ys =>
            cases ys with
            | nil => exact False.elim (hrne.2.1 rfl)
            | cons _ _ => exact Or.inr ⟨hlne, hrne, hlt, hge, hlP, hrP⟩
          | branch _ _ _ _ => exact Or.inr ⟨hlne, hrne, hlt, hge, hlP, hrP⟩
      | branch _ _ _ _ =>
        cases r with
        | leaf ys =>
          cases ys with
          | nil => exact False.elim (hrne.2.1 rfl)
          | cons _ _ => exact Or.inr ⟨hlne, hrne, hlt, hge, hlP, hrP⟩
        | branch _ _ _ _ => exact Or.inr ⟨hlne, hrne, hlt, hge, hlP, hrP⟩

/-- Split a fat-leaf treap at key `s` into keys `< s` and keys `≥ s`. -/
def split [LinearOrder K] (s : K) : FatTreap K V → FatTreap K V × FatTreap K V
  | .leaf xs =>
    (.leaf (xs.filter fun p ↦ decide (p.1 < s)),
     .leaf (xs.filter fun p ↦ decide (s ≤ p.1)))
  | .branch sep p l r =>
    if sep < s then
      let res := r.split s
      (mkBranch sep p l res.1, res.2)
    else if s < sep then
      let res := l.split s
      (res.1, mkBranch sep p res.2 r)
    else
      (l, r)

theorem toList_split [LinearOrder K] (s : K) {B : ℕ} {t : FatTreap K V} (hv : t.IsValid B) :
    (t.split s).1.toList = (t.toList.filter fun p ↦ decide (p.1 < s)) ∧
    (t.split s).2.toList = (t.toList.filter fun p ↦ decide (s ≤ p.1)) := by
  rcases hv with rfl | hne
  · simp [split, toList]
  · induction t with
    | leaf xs => simp [split, toList]
    | branch sep p l r ihl ihr =>
      obtain ⟨hl, hr, hlt, hge, _, _⟩ := hne
      simp only [split]
      split_ifs with hlt_s hgt_s
      · obtain ⟨hr1, hr2⟩ := ihr hr
        have hl_all : l.toList.filter (fun p ↦ decide (p.1 < s)) = l.toList :=
          List.filter_eq_self.mpr fun x hx ↦ decide_eq_true ((hlt x hx).trans hlt_s)
        have hl_nil : l.toList.filter (fun p ↦ decide (s ≤ p.1)) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx ↦ by
            simp [not_le.mpr ((hlt x hx).trans hlt_s)]
        simp [toList_mkBranch, toList, List.filter_append, hr1, hr2, hl_all, hl_nil]
      · obtain ⟨hl1, hl2⟩ := ihl hl
        have hr_nil : r.toList.filter (fun p ↦ decide (p.1 < s)) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx ↦ by
            simp [not_lt.mpr (hgt_s.le.trans (hge x hx))]
        have hr_all : r.toList.filter (fun p ↦ decide (s ≤ p.1)) = r.toList :=
          List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hgt_s.le.trans (hge x hx))
        simp [toList_mkBranch, toList, List.filter_append, hl1, hl2, hr_nil, hr_all]
      · have hseq : sep = s := le_antisymm (not_lt.mp hgt_s) (not_lt.mp hlt_s)
        subst hseq
        have hl_all : l.toList.filter (fun p ↦ decide (p.1 < sep)) = l.toList :=
          List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hlt x hx)
        have hl_nil : l.toList.filter (fun p ↦ decide (sep ≤ p.1)) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [not_le.mpr (hlt x hx)]
        have hr_nil : r.toList.filter (fun p ↦ decide (p.1 < sep)) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [not_lt.mpr (hge x hx)]
        have hr_all : r.toList.filter (fun p ↦ decide (sep ≤ p.1)) = r.toList :=
          List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hge x hx)
        simp [toList, List.filter_append, hl_all, hl_nil, hr_nil, hr_all]

theorem allPrioLe_split [LinearOrder K] (s : K) {t : FatTreap K V} {q : ℕ} (h : t.AllPrioLe q) :
    (t.split s).1.AllPrioLe q ∧ (t.split s).2.AllPrioLe q := by
  induction t with
  | leaf xs => exact ⟨trivial, trivial⟩
  | branch sep p l r ihl ihr =>
    obtain ⟨hp, hl, hr⟩ := h
    simp only [split]
    split_ifs
    · obtain ⟨hr1, hr2⟩ := ihr hr
      exact ⟨allPrioLe_mkBranch sep p q l _ hp hl hr1, hr2⟩
    · obtain ⟨hl1, hl2⟩ := ihl hl
      exact ⟨hl1, allPrioLe_mkBranch sep p q _ r hp hl2 hr⟩
    · exact ⟨hl, hr⟩

private theorem isValid_leaf_filter [LinearOrder K] {B : ℕ} {xs : List (K × V)}
    (hs : xs.Pairwise (fun a b ↦ a.1 < b.1)) (hlen : xs.length ≤ B) (p : K × V → Bool) :
    (FatTreap.leaf (xs.filter p)).IsValid B := by
  cases h : xs.filter p with
  | nil => exact Or.inl rfl
  | cons a as =>
    refine Or.inr ⟨?_, List.cons_ne_nil a as, ?_⟩
    · rw [← h]; exact hs.filter _
    · rw [← h]; exact (List.length_filter_le _ _).trans hlen

theorem isValid_split [LinearOrder K] (s : K) {B : ℕ} {t : FatTreap K V} (hv : t.IsValid B) :
    (t.split s).1.IsValid B ∧ (t.split s).2.IsValid B := by
  rcases hv with rfl | hne
  · exact ⟨Or.inl rfl, Or.inl rfl⟩
  · induction t with
    | leaf xs =>
      exact ⟨isValid_leaf_filter hne.1 hne.2.2 _, isValid_leaf_filter hne.1 hne.2.2 _⟩
    | branch sep p l r ihl ihr =>
      obtain ⟨hl, hr, hlt, hge, hlP, hrP⟩ := hne
      simp only [split]
      split_ifs
      · obtain ⟨hr1, hr2⟩ := ihr hr
        obtain ⟨hlist1, _⟩ := toList_split s (Or.inr hr)
        obtain ⟨hpr1, _⟩ := allPrioLe_split s hrP
        refine ⟨isValid_mkBranch (Or.inr hl) hr1 hlt (fun x hx ↦ ?_) hlP hpr1, hr2⟩
        rw [hlist1, List.mem_filter] at hx
        exact hge x hx.1
      · obtain ⟨hl1, hl2⟩ := ihl hl
        obtain ⟨_, hlist2⟩ := toList_split s (Or.inr hl)
        obtain ⟨_, hpl2⟩ := allPrioLe_split s hlP
        refine ⟨hl1, isValid_mkBranch hl2 (Or.inr hr) (fun x hx ↦ ?_) hge hpl2 hrP⟩
        rw [hlist2, List.mem_filter] at hx
        exact hlt x hx.1
      · exact ⟨Or.inr hl, Or.inr hr⟩

/-- Strictly split a fat-leaf treap at key `s` into keys `< s` and keys `> s`. -/
def splitStrict [LinearOrder K] (s : K) : FatTreap K V → FatTreap K V × FatTreap K V
  | .leaf xs =>
    (.leaf (xs.filter fun p ↦ decide (p.1 < s)),
     .leaf (xs.filter fun p ↦ decide (s < p.1)))
  | .branch sep p l r =>
    if sep ≤ s then
      let res := r.splitStrict s
      (mkBranch sep p l res.1, res.2)
    else
      let res := l.splitStrict s
      (res.1, mkBranch sep p res.2 r)

theorem toList_splitStrict [LinearOrder K] (s : K) {B : ℕ} {t : FatTreap K V} (hv : t.IsValid B) :
    (t.splitStrict s).1.toList = (t.toList.filter fun p ↦ decide (p.1 < s)) ∧
    (t.splitStrict s).2.toList = (t.toList.filter fun p ↦ decide (s < p.1)) := by
  rcases hv with rfl | hne
  · simp [splitStrict, toList]
  · induction t with
    | leaf xs => simp [splitStrict, toList]
    | branch sep p l r ihl ihr =>
      obtain ⟨hl, hr, hlt, hge, _, _⟩ := hne
      simp only [splitStrict]
      split_ifs with hle_s
      · obtain ⟨hr1, hr2⟩ := ihr hr
        have hl_all : l.toList.filter (fun p ↦ decide (p.1 < s)) = l.toList :=
          List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (lt_of_lt_of_le (hlt x hx) hle_s)
        have hl_nil : l.toList.filter (fun p ↦ decide (s < p.1)) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx ↦ by
            simp [not_lt.mpr (lt_of_lt_of_le (hlt x hx) hle_s).le]
        simp [toList_mkBranch, toList, List.filter_append, hr1, hr2, hl_all, hl_nil]
      · obtain ⟨hl1, hl2⟩ := ihl hl
        have hgt_s : s < sep := not_le.mp hle_s
        have hr_nil : r.toList.filter (fun p ↦ decide (p.1 < s)) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx ↦ by
            simp [not_lt.mpr (hgt_s.le.trans (hge x hx))]
        have hr_all : r.toList.filter (fun p ↦ decide (s < p.1)) = r.toList :=
          List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (lt_of_lt_of_le hgt_s (hge x hx))
        simp [toList_mkBranch, toList, List.filter_append, hl1, hl2, hr_nil, hr_all]

theorem allPrioLe_splitStrict [LinearOrder K] (s : K) {t : FatTreap K V} {q : ℕ}
    (h : t.AllPrioLe q) :
    (t.splitStrict s).1.AllPrioLe q ∧ (t.splitStrict s).2.AllPrioLe q := by
  induction t with
  | leaf _ => exact ⟨trivial, trivial⟩
  | branch sep p l r ihl ihr =>
    obtain ⟨hp, hl, hr⟩ := h
    simp only [splitStrict]
    split_ifs
    · obtain ⟨hr1, hr2⟩ := ihr hr
      exact ⟨allPrioLe_mkBranch sep p q l _ hp hl hr1, hr2⟩
    · obtain ⟨hl1, hl2⟩ := ihl hl
      exact ⟨hl1, allPrioLe_mkBranch sep p q _ r hp hl2 hr⟩

theorem isValid_splitStrict [LinearOrder K] (s : K) {B : ℕ} {t : FatTreap K V}
    (hv : t.IsValid B) :
    (t.splitStrict s).1.IsValid B ∧ (t.splitStrict s).2.IsValid B := by
  rcases hv with rfl | hne
  · exact ⟨Or.inl rfl, Or.inl rfl⟩
  · induction t with
    | leaf xs =>
      exact ⟨isValid_leaf_filter hne.1 hne.2.2 _, isValid_leaf_filter hne.1 hne.2.2 _⟩
    | branch sep p l r ihl ihr =>
      obtain ⟨hl, hr, hlt, hge, hlP, hrP⟩ := hne
      simp only [splitStrict]
      split_ifs
      · obtain ⟨hr1, hr2⟩ := ihr hr
        obtain ⟨hlist1, _⟩ := toList_splitStrict s (Or.inr hr)
        obtain ⟨hpr1, _⟩ := allPrioLe_splitStrict s hrP
        refine ⟨isValid_mkBranch (Or.inr hl) hr1 hlt (fun x hx ↦ ?_) hlP hpr1, hr2⟩
        rw [hlist1, List.mem_filter] at hx
        exact hge x hx.1
      · obtain ⟨hl1, hl2⟩ := ihl hl
        obtain ⟨_, hlist2⟩ := toList_splitStrict s (Or.inr hl)
        obtain ⟨_, hpl2⟩ := allPrioLe_splitStrict s hlP
        refine ⟨hl1, isValid_mkBranch hl2 (Or.inr hr) (fun x hx ↦ ?_) hge hpl2 hrP⟩
        rw [hlist2, List.mem_filter] at hx
        exact hlt x hx.1

/-- Push a new routing node `(sep, p)` down between two nonempty key-separated fat-leaf treaps
`l` and `r` to restore the max-heap priority invariant while preserving in-order items and leaf
capacities. -/
def pushDown (sep : K) (p : ℕ) : FatTreap K V → FatTreap K V → FatTreap K V
  | .leaf xs, .leaf ys => .branch sep p (.leaf xs) (.leaf ys)
  | .branch sepl pl ll lr, .leaf ys =>
    if pl ≤ p then .branch sep p (.branch sepl pl ll lr) (.leaf ys)
    else .branch sepl pl ll (pushDown sep p lr (.leaf ys))
  | .leaf xs, .branch sepr pr rl rr =>
    if pr ≤ p then .branch sep p (.leaf xs) (.branch sepr pr rl rr)
    else .branch sepr pr (pushDown sep p (.leaf xs) rl) rr
  | .branch sepl pl ll lr, .branch sepr pr rl rr =>
    if pl ≤ p ∧ pr ≤ p then
      .branch sep p (.branch sepl pl ll lr) (.branch sepr pr rl rr)
    else if pr ≤ pl then
      .branch sepl pl ll (pushDown sep p lr (.branch sepr pr rl rr))
    else
      .branch sepr pr (pushDown sep p (.branch sepl pl ll lr) rl) rr
termination_by l r => l.nodeCount + r.nodeCount
decreasing_by all_goals simp [nodeCount]; omega

theorem toList_pushDown (sep : K) (p : ℕ) (l r : FatTreap K V) :
    (pushDown sep p l r).toList = l.toList ++ r.toList := by
  fun_induction pushDown sep p l r with
  | case1 => simp [toList]
  | case2 => simp [toList]
  | case3 _ _ _ _ _ _ ih => simp [toList, ih, List.append_assoc]
  | case4 => simp [toList]
  | case5 _ _ _ _ _ _ ih => simp [toList, ih, List.append_assoc]
  | case6 => simp [toList]
  | case7 _ _ _ _ _ _ _ _ _ _ ih => simp [toList, ih, List.append_assoc]
  | case8 _ _ _ _ _ _ _ _ _ _ ih => simp [toList, ih, List.append_assoc]

theorem allPrioLe_pushDown (sep : K) (p q : ℕ) {l r : FatTreap K V}
    (hp : p ≤ q) (hl : l.AllPrioLe q) (hr : r.AllPrioLe q) :
    (pushDown sep p l r).AllPrioLe q := by
  fun_induction pushDown sep p l r with
  | case1 => exact ⟨hp, trivial, trivial⟩
  | case2 => exact ⟨hp, hl, trivial⟩
  | case3 _ _ _ _ _ _ ih => exact ⟨hl.1, hl.2.1, ih hl.2.2 trivial⟩
  | case4 => exact ⟨hp, trivial, hr⟩
  | case5 _ _ _ _ _ _ ih => exact ⟨hr.1, ih trivial hr.2.1, hr.2.2⟩
  | case6 => exact ⟨hp, hl, hr⟩
  | case7 _ _ _ _ _ _ _ _ _ _ ih => exact ⟨hl.1, hl.2.1, ih hl.2.2 hr⟩
  | case8 _ _ _ _ _ _ _ _ _ _ ih => exact ⟨hr.1, ih hl hr.2.1, hr.2.2⟩

theorem isNonEmptyValid_pushDown [LinearOrder K] {B : ℕ} (sep : K) (p : ℕ) {l r : FatTreap K V}
    (hl : l.IsNonEmptyValid B) (hr : r.IsNonEmptyValid B)
    (hlt : ∀ x ∈ l.toList, x.1 < sep) (hge : ∀ x ∈ r.toList, sep ≤ x.1) :
    (pushDown sep p l r).IsNonEmptyValid B := by
  fun_induction pushDown sep p l r with
  | case1 => exact ⟨hl, hr, hlt, hge, trivial, trivial⟩
  | case2 sepl pl ll lr ys hle =>
    exact ⟨hl, hr, hlt, hge, ⟨hle, hl.2.2.2.2.1.mono hle, hl.2.2.2.2.2.mono hle⟩, trivial⟩
  | case3 sepl pl ll lr ys hgt ih =>
    obtain ⟨hll, hlr, hllt, hlge, hllP, hlrP⟩ := hl
    have hj := ih hlr hr (fun x hx ↦ hlt x (List.mem_append_right _ hx)) hge
    have hlr_ne : lr.toList ≠ [] := toList_ne_nil_of_nonEmptyValid hlr
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hlr_ne
    have hsepl_lt_sep : sepl < sep :=
      lt_of_le_of_lt (hlge c hc) (hlt c (List.mem_append_right _ hc))
    refine ⟨hll, hj, hllt, fun x hx ↦ ?_, hllP,
      allPrioLe_pushDown sep p pl (le_of_not_ge hgt) hlrP trivial⟩
    rw [toList_pushDown, List.mem_append] at hx
    exact hx.elim (hlge x) fun hxr ↦ hsepl_lt_sep.le.trans (hge x hxr)
  | case4 xs sepr pr rl rr hle =>
    exact ⟨hl, hr, hlt, hge, trivial, ⟨hle, hr.2.2.2.2.1.mono hle, hr.2.2.2.2.2.mono hle⟩⟩
  | case5 xs sepr pr rl rr hgt ih =>
    obtain ⟨hrl, hrr, hrlt, hrge, hrlP, hrrP⟩ := hr
    have hj := ih hl hrl hlt (fun x hx ↦ hge x (List.mem_append_left _ hx))
    have hrl_ne : rl.toList ≠ [] := toList_ne_nil_of_nonEmptyValid hrl
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hrl_ne
    have hsep_lt_sepr : sep < sepr :=
      lt_of_le_of_lt (hge c (List.mem_append_left _ hc)) (hrlt c hc)
    refine ⟨hj, hrr, fun x hx ↦ ?_, hrge,
      allPrioLe_pushDown sep p pr (le_of_not_ge hgt) trivial hrlP, hrrP⟩
    rw [toList_pushDown, List.mem_append] at hx
    exact hx.elim (fun hxl ↦ (hlt x hxl).trans hsep_lt_sepr) (hrlt x)
  | case6 sepl pl ll lr sepr pr rl rr hboth =>
    exact ⟨hl, hr, hlt, hge,
      ⟨hboth.1, hl.2.2.2.2.1.mono hboth.1, hl.2.2.2.2.2.mono hboth.1⟩,
      ⟨hboth.2, hr.2.2.2.2.1.mono hboth.2, hr.2.2.2.2.2.mono hboth.2⟩⟩
  | case7 sepl pl ll lr sepr pr rl rr hnot hprl ih =>
    obtain ⟨hll, hlr, hllt, hlge, hllP, hlrP⟩ := hl
    have hp_le_pl : p ≤ pl := by
      by_cases hpl : pl ≤ p
      · exact False.elim (hnot ⟨hpl, hprl.trans hpl⟩)
      · exact le_of_not_ge hpl
    have hj := ih hlr hr (fun x hx ↦ hlt x (List.mem_append_right _ hx)) hge
    have hlr_ne : lr.toList ≠ [] := toList_ne_nil_of_nonEmptyValid hlr
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hlr_ne
    have hsepl_lt_sep : sepl < sep :=
      lt_of_le_of_lt (hlge c hc) (hlt c (List.mem_append_right _ hc))
    have hrP_pl : (FatTreap.branch sepr pr rl rr).AllPrioLe pl :=
      ⟨hprl, hr.2.2.2.2.1.mono hprl, hr.2.2.2.2.2.mono hprl⟩
    refine ⟨hll, hj, hllt, fun x hx ↦ ?_, hllP,
      allPrioLe_pushDown sep p pl hp_le_pl hlrP hrP_pl⟩
    rw [toList_pushDown, List.mem_append] at hx
    exact hx.elim (hlge x) fun hxr ↦ hsepl_lt_sep.le.trans (hge x hxr)
  | case8 sepl pl ll lr sepr pr rl rr hnot hpl_lt ih =>
    obtain ⟨hrl, hrr, hrlt, hrge, hrlP, hrrP⟩ := hr
    have hpl_le_pr : pl ≤ pr := le_of_not_ge hpl_lt
    have hp_le_pr : p ≤ pr := by
      by_cases hpr : pr ≤ p
      · exact False.elim (hnot ⟨hpl_le_pr.trans hpr, hpr⟩)
      · exact le_of_not_ge hpr
    have hj := ih hl hrl hlt (fun x hx ↦ hge x (List.mem_append_left _ hx))
    have hrl_ne : rl.toList ≠ [] := toList_ne_nil_of_nonEmptyValid hrl
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hrl_ne
    have hsep_lt_sepr : sep < sepr :=
      lt_of_le_of_lt (hge c (List.mem_append_left _ hc)) (hrlt c hc)
    have hlP_pr : (FatTreap.branch sepl pl ll lr).AllPrioLe pr :=
      ⟨hpl_le_pr, hl.2.2.2.2.1.mono hpl_le_pr, hl.2.2.2.2.2.mono hpl_le_pr⟩
    refine ⟨hj, hrr, fun x hx ↦ ?_, hrge,
      allPrioLe_pushDown sep p pr hp_le_pr hlP_pr hrlP, hrrP⟩
    rw [toList_pushDown, List.mem_append] at hx
    exact hx.elim (fun hxl ↦ (hlt x hxl).trans hsep_lt_sepr) (hrlt x)

/-- Join two key-separated fat-leaf treaps while preserving capacity `B` on every fat leaf and
max-heap priorities on every internal routing node, packing adjacent small leaves when
`xs.length + ys.length ≤ B`. -/
def join (B : ℕ) (prioOf : K → ℕ) (l r : FatTreap K V) : FatTreap K V :=
  match l, r with
  | .leaf [], r => r
  | l, .leaf [] => l
  | .leaf xs, .leaf ys =>
    if xs.length + ys.length ≤ B then
      .leaf (xs ++ ys)
    else
      match ys with
      | [] => .leaf xs
      | (k, _) :: _ => pushDown k (prioOf k) (.leaf xs) (.leaf ys)
  | l, r =>
    match r.toList with
    | [] => l
    | (k, _) :: _ => pushDown k (prioOf k) l r

theorem toList_join (B : ℕ) (prioOf : K → ℕ) (l r : FatTreap K V) :
    (join B prioOf l r).toList = l.toList ++ r.toList := by
  cases l with
  | leaf xs =>
    cases xs with
    | nil => simp [join, toList]
    | cons a as =>
      cases r with
      | leaf ys =>
        cases ys with
        | nil => simp [join, toList]
        | cons b bs =>
          simp only [join]
          split_ifs
          · simp [toList]
          · simp [toList_pushDown, toList]
      | branch sep pr rl rr =>
        simp only [join]
        cases hr : (FatTreap.branch sep pr rl rr).toList with
        | nil => simp [toList]
        | cons b bs => simp [toList_pushDown, toList, ← hr]
  | branch sepl pl ll lr =>
    cases r with
    | leaf ys =>
      cases ys with
      | nil => simp [join, toList]
      | cons b bs => simp [join, toList_pushDown, toList]
    | branch sepr pr rl rr =>
      simp only [join]
      cases hr : (FatTreap.branch sepr pr rl rr).toList with
      | nil => simp [toList]
      | cons b bs => simp [toList_pushDown, toList, ← hr]

theorem isValid_join [LinearOrder K] {B : ℕ} (prioOf : K → ℕ) {l r : FatTreap K V}
    (hl : l.IsValid B) (hr : r.IsValid B)
    (hsep : ∀ a ∈ l.toList, ∀ b ∈ r.toList, a.1 < b.1) :
    (join B prioOf l r).IsValid B := by
  rcases hl with rfl | hlne
  · simpa [join] using hr
  · rcases hr with rfl | hrne
    · cases l with
      | leaf xs =>
        cases xs with
        | nil => exact False.elim (hlne.2.1 rfl)
        | cons _ _ => exact Or.inr hlne
      | branch _ _ _ _ => exact Or.inr hlne
    · have hr_sort := pairwise_lt_toList_of_nonEmpty hrne
      have hr_ne := toList_ne_nil_of_nonEmptyValid hrne
      have hpush : ∀ k v rest, r.toList = (k, v) :: rest →
          (pushDown k (prioOf k) l r).IsValid B := fun k v rest hreq ↦ by
        refine Or.inr (isNonEmptyValid_pushDown k (prioOf k) hlne hrne ?_ ?_)
        · intro x hx
          exact hsep x hx (k, v) (by rw [hreq]; exact List.mem_cons_self)
        · intro x hx
          rw [hreq] at hx hr_sort
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hr_sort).1 x hx').le
      cases l with
      | leaf xs =>
        cases xs with
        | nil => exact False.elim (hlne.2.1 rfl)
        | cons a as =>
          cases r with
          | leaf ys =>
            cases ys with
            | nil => exact False.elim (hrne.2.1 rfl)
            | cons b bs =>
              simp only [join]
              split_ifs with hlen
              · exact Or.inr ⟨List.pairwise_append.mpr ⟨hlne.1, hrne.1, hsep⟩,
                  List.cons_ne_nil _ _, by
                    simp only [List.length_cons, List.length_append] at hlen ⊢
                    omega⟩
              · exact hpush b.1 b.2 bs rfl
          | branch sepr pr rl rr =>
            simp only [join]
            cases hreq : (FatTreap.branch sepr pr rl rr).toList with
            | nil => exact False.elim (hr_ne hreq)
            | cons b bs => exact hpush b.1 b.2 bs hreq
      | branch sepl pl ll lr =>
        cases r with
        | leaf ys =>
          cases ys with
          | nil => exact False.elim (hrne.2.1 rfl)
          | cons b bs => exact hpush b.1 b.2 bs rfl
        | branch sepr pr rl rr =>
          simp only [join]
          cases hreq : (FatTreap.branch sepr pr rl rr).toList with
          | nil => exact False.elim (hr_ne hreq)
          | cons b bs => exact hpush b.1 b.2 bs hreq

/-- Purely functional insertion into a fat-leaf treap of capacity `B ≥ 1`. -/
def insert [LinearOrder K] (B : ℕ) (prioOf : K → ℕ) (k : K) (v : V) (t : FatTreap K V) :
    FatTreap K V :=
  let sp := t.splitStrict k
  join B prioOf (join B prioOf sp.1 (.leaf [(k, v)])) sp.2

/-- Purely functional removal from a fat-leaf treap of capacity `B`. -/
def remove [LinearOrder K] (B : ℕ) (prioOf : K → ℕ) (k : K) (t : FatTreap K V) : FatTreap K V :=
  let sp := t.splitStrict k
  join B prioOf sp.1 sp.2

theorem isValid_insert [LinearOrder K] {B : ℕ} (hB : 1 ≤ B) (prioOf : K → ℕ) (k : K) (v : V)
    {t : FatTreap K V} (hv : t.IsValid B) : (t.insert B prioOf k v).IsValid B := by
  unfold insert
  obtain ⟨hlv, hrv⟩ := isValid_splitStrict k hv
  obtain ⟨hll, hrl⟩ := toList_splitStrict k hv
  have hsingle : (FatTreap.leaf [(k, v)]).IsValid B :=
    Or.inr ⟨List.pairwise_singleton _ _, List.cons_ne_nil _ _, hB⟩
  have h1 : (join B prioOf (t.splitStrict k).1 (.leaf [(k, v)])).IsValid B := by
    refine isValid_join prioOf hlv hsingle fun a ha b hb ↦ ?_
    rw [hll, List.mem_filter, decide_eq_true_eq] at ha
    simp only [toList, List.mem_singleton] at hb
    subst hb
    exact ha.2
  refine isValid_join prioOf h1 hrv fun a ha b hb ↦ ?_
  rw [toList_join, List.mem_append, hll, List.mem_filter, decide_eq_true_eq] at ha
  rw [hrl, List.mem_filter, decide_eq_true_eq] at hb
  rcases ha with ⟨_, hak⟩ | ha
  · exact hak.trans hb.2
  · simp only [toList, List.mem_singleton] at ha
    subst ha
    exact hb.2

theorem toMap_insert [LinearOrder K] {B : ℕ} (hB : 1 ≤ B) (prioOf : K → ℕ) (k : K) (v : V)
    {t : FatTreap K V} (hv : t.IsValid B) :
    (t.insert B prioOf k v).toMap = t.toMap.insert k v := by
  have hv' := isValid_insert hB prioOf k v hv
  obtain ⟨hll, hrl⟩ := toList_splitStrict k hv
  apply OrderedMap.ext_toFun
  intro x
  change (t.insert B prioOf k v).toMap.lookup x = (t.toMap.insert k v).lookup x
  cases hres : (t.toMap.insert k v).lookup x with
  | some w =>
    apply (lookup_toMap_iff hv' x w).mpr
    simp only [insert, toList_join, hll, hrl, List.mem_append, List.mem_filter,
      decide_eq_true_eq, toList, List.mem_singleton, Prod.mk.injEq]
    rw [OrderedMap.lookup_insert] at hres
    rcases lt_trichotomy x k with hlt | rfl | hgt
    · have hne : x ≠ k := ne_of_lt hlt
      simp only [hne, ↓reduceIte] at hres
      exact Or.inl (Or.inl ⟨(lookup_toMap_iff hv x w).mp hres, hlt⟩)
    · simp only [↓reduceIte, Option.some.injEq] at hres
      exact Or.inl (Or.inr ⟨rfl, hres.symm⟩)
    · have hne : x ≠ k := ne_of_gt hgt
      simp only [hne, ↓reduceIte] at hres
      exact Or.inr ⟨(lookup_toMap_iff hv x w).mp hres, hgt⟩
  | none =>
    cases hlu : (t.insert B prioOf k v).toMap.lookup x with
    | none => rfl
    | some w =>
      have hm := (lookup_toMap_iff hv' x w).mp hlu
      simp only [insert, toList_join, hll, hrl, List.mem_append, List.mem_filter,
        decide_eq_true_eq, toList, List.mem_singleton, Prod.mk.injEq] at hm
      rw [OrderedMap.lookup_insert] at hres
      rcases hm with (⟨hmt, hlt⟩ | ⟨rfl, rfl⟩) | ⟨hmt, hgt⟩
      · have hne : x ≠ k := ne_of_lt hlt
        simp only [hne, ↓reduceIte] at hres
        have := (lookup_toMap_iff hv x w).mpr hmt
        simp [hres] at this
      · simp at hres
      · have hne : x ≠ k := ne_of_gt hgt
        simp only [hne, ↓reduceIte] at hres
        have := (lookup_toMap_iff hv x w).mpr hmt
        simp [hres] at this

theorem isValid_remove [LinearOrder K] {B : ℕ} (prioOf : K → ℕ) (k : K)
    {t : FatTreap K V} (hv : t.IsValid B) : (t.remove B prioOf k).IsValid B := by
  unfold remove
  obtain ⟨hlv, hrv⟩ := isValid_splitStrict k hv
  obtain ⟨hll, hrl⟩ := toList_splitStrict k hv
  refine isValid_join prioOf hlv hrv fun a ha b hb ↦ ?_
  rw [hll, List.mem_filter, decide_eq_true_eq] at ha
  rw [hrl, List.mem_filter, decide_eq_true_eq] at hb
  exact ha.2.trans hb.2

theorem toMap_remove [LinearOrder K] {B : ℕ} (prioOf : K → ℕ) (k : K)
    {t : FatTreap K V} (hv : t.IsValid B) :
    (t.remove B prioOf k).toMap = t.toMap.remove k := by
  have hv' := isValid_remove prioOf k hv
  obtain ⟨hll, hrl⟩ := toList_splitStrict k hv
  apply OrderedMap.ext_toFun
  intro x
  change (t.remove B prioOf k).toMap.lookup x = (t.toMap.remove k).lookup x
  cases hres : (t.toMap.remove k).lookup x with
  | some w =>
    apply (lookup_toMap_iff hv' x w).mpr
    simp only [remove, toList_join, hll, hrl, List.mem_append, List.mem_filter, decide_eq_true_eq]
    rw [OrderedMap.lookup_remove] at hres
    rcases lt_trichotomy x k with hlt | rfl | hgt
    · have hne : x ≠ k := ne_of_lt hlt
      simp only [hne, ↓reduceIte] at hres
      exact Or.inl ⟨(lookup_toMap_iff hv x w).mp hres, hlt⟩
    · simp at hres
    · have hne : x ≠ k := ne_of_gt hgt
      simp only [hne, ↓reduceIte] at hres
      exact Or.inr ⟨(lookup_toMap_iff hv x w).mp hres, hgt⟩
  | none =>
    cases hlu : (t.remove B prioOf k).toMap.lookup x with
    | none => rfl
    | some w =>
      have hm := (lookup_toMap_iff hv' x w).mp hlu
      simp only [remove, toList_join, hll, hrl, List.mem_append, List.mem_filter,
        decide_eq_true_eq] at hm
      rw [OrderedMap.lookup_remove] at hres
      rcases hm with ⟨hmt, hlt⟩ | ⟨hmt, hgt⟩
      · have hne : x ≠ k := ne_of_lt hlt
        simp only [hne, ↓reduceIte] at hres
        have := (lookup_toMap_iff hv x w).mpr hmt
        simp [hres] at this
      · have hne : x ≠ k := ne_of_gt hgt
        simp only [hne, ↓reduceIte] at hres
        have := (lookup_toMap_iff hv x w).mpr hmt
        simp [hres] at this

theorem toMap_split [LinearOrder K] {B : ℕ} (s : K) {t : FatTreap K V} (hv : t.IsValid B) :
    (t.split s).1.toMap = (t.toMap.split s).1 ∧
    (t.split s).2.toMap = (t.toMap.split s).2 := by
  obtain ⟨hv1, hv2⟩ := isValid_split s hv
  obtain ⟨hl1, hl2⟩ := toList_split s hv
  constructor
  · apply OrderedMap.ext_toFun; intro x
    change (t.split s).1.toMap.lookup x = (t.toMap.split s).1.lookup x
    cases hres : ((t.toMap.split s).1).lookup x with
    | some w =>
      apply (lookup_toMap_iff hv1 x w).mpr
      rw [hl1, List.mem_filter, decide_eq_true_eq]
      rw [OrderedMap.lookup_split_fst] at hres
      split_ifs at hres with hxs
      exact ⟨(lookup_toMap_iff hv x w).mp hres, hxs⟩
    | none =>
      cases hlu : (t.split s).1.toMap.lookup x with
      | none => rfl
      | some w =>
        have hm := (lookup_toMap_iff hv1 x w).mp hlu
        rw [hl1, List.mem_filter, decide_eq_true_eq] at hm
        rw [OrderedMap.lookup_split_fst] at hres
        simp only [hm.2, ↓reduceIte] at hres
        have := (lookup_toMap_iff hv x w).mpr hm.1
        simp [hres] at this
  · apply OrderedMap.ext_toFun; intro x
    change (t.split s).2.toMap.lookup x = (t.toMap.split s).2.lookup x
    cases hres : ((t.toMap.split s).2).lookup x with
    | some w =>
      apply (lookup_toMap_iff hv2 x w).mpr
      rw [hl2, List.mem_filter, decide_eq_true_eq]
      rw [OrderedMap.lookup_split_snd] at hres
      split_ifs at hres with hsx
      exact ⟨(lookup_toMap_iff hv x w).mp hres, hsx⟩
    | none =>
      cases hlu : (t.split s).2.toMap.lookup x with
      | none => rfl
      | some w =>
        have hm := (lookup_toMap_iff hv2 x w).mp hlu
        rw [hl2, List.mem_filter, decide_eq_true_eq] at hm
        rw [OrderedMap.lookup_split_snd] at hres
        simp only [hm.2, ↓reduceIte] at hres
        have := (lookup_toMap_iff hv x w).mpr hm.1
        simp [hres] at this

theorem toMap_join [LinearOrder K] {B : ℕ} (prioOf : K → ℕ) {l r : FatTreap K V}
    (hl : l.IsValid B) (hr : r.IsValid B)
    (hsep : ∀ a ∈ l.toList, ∀ b ∈ r.toList, a.1 < b.1) :
    (join B prioOf l r).toMap = l.toMap.union r.toMap := by
  have hv := isValid_join prioOf hl hr hsep
  apply OrderedMap.ext_toFun
  intro x
  change (join B prioOf l r).toMap.lookup x = (l.toMap.union r.toMap).lookup x
  cases hres : (l.toMap.union r.toMap).lookup x with
  | some w =>
    apply (lookup_toMap_iff hv x w).mpr
    rw [toList_join, List.mem_append]
    rw [OrderedMap.lookup_union] at hres
    cases hlu1 : l.toMap.lookup x with
    | some w₁ =>
      rw [hlu1] at hres
      change some w₁ = some w at hres
      injection hres with hw
      subst hw
      exact Or.inl ((lookup_toMap_iff hl x w₁).mp hlu1)
    | none =>
      rw [hlu1] at hres
      change r.toMap.lookup x = some w at hres
      exact Or.inr ((lookup_toMap_iff hr x w).mp hres)
  | none =>
    cases hlu : (join B prioOf l r).toMap.lookup x with
    | none => rfl
    | some w =>
      have hm := (lookup_toMap_iff hv x w).mp hlu
      rw [toList_join, List.mem_append] at hm
      rw [OrderedMap.lookup_union] at hres
      rcases hm with hmL | hmR
      · have h1 := (lookup_toMap_iff hl x w).mpr hmL
        rw [h1] at hres; cases hres
      · have h2 := (lookup_toMap_iff hr x w).mpr hmR
        cases hlu1 : l.toMap.lookup x with
        | some _ => rw [hlu1] at hres; cases hres
        | none => rw [hlu1, h2] at hres; cases hres

end FatTreap

/-- Bundled valid fat-leaf immutable treap with bounded leaf capacity `B` (default `B = 64`,
Section 4, line 162 of `arXiv:1709.00722`). -/
@[ext]
structure ValidFatTreap (K V : Type*) [LinearOrder K] (B : ℕ) where
  /-- Underlying purely functional fat-leaf treap. -/
  tree : FatTreap K V
  /-- Validity proof (sorted leaves of length `≤ B`, BST routing, max-heap priorities). -/
  valid : tree.IsValid B

/-- Verified `ImmutableOrderedSet` instance backed by a fat-leaf immutable treap of capacity `B`
(`B ≥ 1`, instantiated at `B = fatLeafCapacity = 64` for `Im-Tr-CA`, Section 4, lines 159–162). -/
def ValidFatTreap.immutableOrderedSet (K V : Type*) [LinearOrder K] {B : ℕ} (hB : 1 ≤ B)
    (prioOf : K → ℕ) : ImmutableOrderedSet K V (ValidFatTreap K V B) where
  empty := ⟨.leaf [], FatTreap.isValid_empty B⟩
  toMap := fun t ↦ t.tree.toMap
  lookup := fun k t ↦ t.tree.lookup k
  insert := fun k v t ↦
    ⟨t.tree.insert B prioOf k v, FatTreap.isValid_insert hB prioOf k v t.valid⟩
  remove := fun k t ↦
    ⟨t.tree.remove B prioOf k, FatTreap.isValid_remove prioOf k t.valid⟩
  rangeQuery := fun lo hi t ↦ t.tree.rangeQuery lo hi
  split := fun s t ↦
    (⟨(t.tree.split s).1, (FatTreap.isValid_split s t.valid).1⟩,
     ⟨(t.tree.split s).2, (FatTreap.isValid_split s t.valid).2⟩)
  join := fun l r ↦
    if h : ∀ a ∈ l.tree.toList, ∀ b ∈ r.tree.toList, a.1 < b.1 then
      ⟨FatTreap.join B prioOf l.tree r.tree, FatTreap.isValid_join prioOf l.valid r.valid h⟩
    else l
  toMap_empty := by rfl
  lookup_eq := fun k t ↦ FatTreap.lookup_eq_toMap t.valid k
  toMap_insert := fun k v t ↦ FatTreap.toMap_insert hB prioOf k v t.valid
  toMap_remove := fun k t ↦ FatTreap.toMap_remove prioOf k t.valid
  rangeQuery_eq := fun lo hi t ↦ FatTreap.rangeQuery_eq_toMap lo hi t.valid
  toMap_split_fst := fun s t ↦ (FatTreap.toMap_split s t.valid).1
  toMap_split_snd := fun s t ↦ (FatTreap.toMap_split s t.valid).2
  toMap_join := fun l r hsep ↦ by
    have hsep' : ∀ a ∈ l.tree.toList, ∀ b ∈ r.tree.toList, a.1 < b.1 := fun a ha b hb ↦ by
      have ha' : a.1 ∈ l.tree.toMap.dom := by
        rw [FatTreap.dom_toMap_eq_keys l.valid, FatTreap.mem_keys_iff]
        exact ⟨a.2, ha⟩
      have hb' : b.1 ∈ r.tree.toMap.dom := by
        rw [FatTreap.dom_toMap_eq_keys r.valid, FatTreap.mem_keys_iff]
        exact ⟨b.2, hb⟩
      exact hsep a.1 ha' b.1 hb'
    split_ifs
    exact FatTreap.toMap_join prioOf l.valid r.valid hsep'

/-- Concrete `ImmutableOrderedSet` instance for the `k = 64` fat-leaf treap used in `Im-Tr-CA`
(Section 4, line 162; Section 6, line 203). -/
def imTrCAFatTreap (K V : Type*) [LinearOrder K] (prioOf : K → ℕ) :
    ImmutableOrderedSet K V (ValidFatTreap K V fatLeafCapacity) :=
  ValidFatTreap.immutableOrderedSet K V (by decide : 1 ≤ fatLeafCapacity) prioOf

end Papers.arxiv_1709_00722
