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
# Contention Adapting Search Tree Routing, Contiguous Range Coverage, Split, Join, and Heuristics

Formalizes the routing-tree layer and structural adaptation operations of contention adapting
search trees (Section 2, lines 95–114, Figures 1–2, and Section 4, lines 164–169 of
`arXiv:1709.00722`):

1. **Key intervals and routing invariant (Section 2, line 105)**: every routing node with key `r`
   routes keys `< r` to the left branch and keys `≥ r` to the right branch, partitioning `K` into
   pairwise disjoint contiguous base-node intervals;
2. **Point search and contiguous range-query coverage (Section 2, lines 104 and 113)**: routing
   a key `k` reaches the unique base node whose interval contains `k`, and any contiguous chain
   of valid base-node intervals covering `[lo, hi]` computes the exact global range query via
   concatenation;
3. **High-contention split (Section 2, line 108, Figure 2b)** and **general binary-tree
   low-contention join (Section 2, lines 109 and 112, Figure 2c)**: both preserve routing
   well-orderedness, per-base-node interval invariants, and the exact global `logicalMap`;
4. **Contention statistics counter and range-query adaptation heuristic (Section 2, lines 107–109;
   Section 4, lines 164–169)**: exact step-count comparison between decrementing by `1` (original
   CA tree) and by `100` (optimized immutable-data CA tree).

## Main definitions

* `Papers.arxiv_1709_00722.KeyInterval`: half-open key interval `[lo, hi)` assigned to each
  routing subtree and base node.
* `Papers.arxiv_1709_00722.RoutingTree`: binary routing tree with base-node leaves.
* `Papers.arxiv_1709_00722.RoutingTree.logicalMap`: global ordered map represented by the union
  of all base-node sequential ordered maps.
* `Papers.arxiv_1709_00722.RoutingTree.splitBase`,
  `Papers.arxiv_1709_00722.RoutingTree.RoutingJoin`: high-contention split and general
  binary-tree low-contention join.
* `Papers.arxiv_1709_00722.ContentionParams`,
  `Papers.arxiv_1709_00722.originalCATreeParams`,
  `Papers.arxiv_1709_00722.optimizedCATreeParams`: contention adaptation thresholds and
  range-query decrement heuristic (`1` vs. `100`).

## Main results

* `Papers.arxiv_1709_00722.RoutingTree.adjacent_of_hi_contains`: in any well-ordered routing
  tree, if base node `b₁` has right endpoint `some u` and base node `b₂` contains `u`, then `b₂`
  has left endpoint `some u` (key invariant enabling optimistic sequence-lock range queries).
* `Papers.arxiv_1709_00722.RoutingTree.contiguousCover_rangeQuery_eq`: concatenating local
  range queries across any valid contiguous chain of base nodes covering `[lo, hi]` equals the
  exact global `OrderedMap.rangeQuery` on `logicalMap`.
* `Papers.arxiv_1709_00722.RoutingTree.logicalMap_splitBase`,
  `Papers.arxiv_1709_00722.RoutingTree.logicalMap_joinAdjacent`: structural split and join
  preserve the represented logical ordered set identically.
* `Papers.arxiv_1709_00722.rangeQueriesToJoinThreshold_spec`,
  `Papers.arxiv_1709_00722.optimized_rangeQuery_faster_join_adaptation`: decrementing by `100`
  reaches the low-contention join threshold in `⌈d / 100⌉` multi-base-node range queries vs. `d`.
-/

public section

namespace Papers.arxiv_1709_00722

/-! ### Half-open key intervals `[lo, hi)` (Section 2, line 105) -/

/-- Half-open key interval `[lo, hi)` assigned to a subtree or base node in a CA tree:
`lo = none` represents `-∞`, `hi = none` represents `+∞`, and `k ∈ [lo, hi)` iff
`∀ l, lo = some l → l ≤ k` and `∀ u, hi = some u → k < u`. -/
@[ext]
structure KeyInterval (K : Type*) where
  /-- Inclusive lower key bound (`none` for `-∞`). -/
  lo : Option K
  /-- Exclusive upper key bound (`none` for `+∞`). -/
  hi : Option K
  deriving DecidableEq

namespace KeyInterval

variable {K : Type*}

/-- The unbounded interval `(-∞, +∞)` at the root of a CA tree. -/
@[expose]
def univ : KeyInterval K :=
  ⟨none, none⟩

@[simp] theorem univ_lo : (univ : KeyInterval K).lo = none := rfl
@[simp] theorem univ_hi : (univ : KeyInterval K).hi = none := rfl

/-- Membership `k ∈ [I.lo, I.hi)` (matching Section 2, line 105: left `< r`, right `≥ r`). -/
def contains [LinearOrder K] (I : KeyInterval K) (k : K) : Prop :=
  (∀ l, I.lo = some l → l ≤ k) ∧ (∀ u, I.hi = some u → k < u)

/-- Strict interior membership `I.lo < k < I.hi`, required for a routing split key `k`. -/
def strictContains [LinearOrder K] (I : KeyInterval K) (k : K) : Prop :=
  (∀ l, I.lo = some l → l < k) ∧ (∀ u, I.hi = some u → k < u)

/-- A key interval is well-formed if its lower bound is strictly less than its upper bound
whenever both are finite. -/
def WellFormed [LinearOrder K] (I : KeyInterval K) : Prop :=
  ∀ l u, I.lo = some l → I.hi = some u → l < u

/-- Left half `[I.lo, s)` created by a routing node with key `s`. -/
@[expose]
def leftHalf (I : KeyInterval K) (s : K) : KeyInterval K :=
  ⟨I.lo, some s⟩

@[simp] theorem leftHalf_lo (I : KeyInterval K) (s : K) : (I.leftHalf s).lo = I.lo := rfl
@[simp] theorem leftHalf_hi (I : KeyInterval K) (s : K) : (I.leftHalf s).hi = some s := rfl

/-- Right half `[s, I.hi)` created by a routing node with key `s`. -/
@[expose]
def rightHalf (I : KeyInterval K) (s : K) : KeyInterval K :=
  ⟨some s, I.hi⟩

@[simp] theorem rightHalf_lo (I : KeyInterval K) (s : K) : (I.rightHalf s).lo = some s := rfl
@[simp] theorem rightHalf_hi (I : KeyInterval K) (s : K) : (I.rightHalf s).hi = I.hi := rfl

/-- Interval `I` strictly precedes interval `J` if `I.hi = some u`, `J.lo = some l`, and `u ≤ l`. -/
def Precedes [LinearOrder K] (I J : KeyInterval K) : Prop :=
  ∃ u l, I.hi = some u ∧ J.lo = some l ∧ u ≤ l

theorem contains_univ [LinearOrder K] (k : K) : (univ : KeyInterval K).contains k := by
  constructor <;> intro _ h <;> cases h

theorem strictContains_univ [LinearOrder K] (k : K) : (univ : KeyInterval K).strictContains k := by
  constructor <;> intro _ h <;> cases h

theorem contains_iff [LinearOrder K] {I : KeyInterval K} {k : K} :
    I.contains k ↔ (∀ l, I.lo = some l → l ≤ k) ∧ (∀ u, I.hi = some u → k < u) :=
  Iff.rfl

theorem strictContains_iff [LinearOrder K] {I : KeyInterval K} {k : K} :
    I.strictContains k ↔ (∀ l, I.lo = some l → l < k) ∧ (∀ u, I.hi = some u → k < u) :=
  Iff.rfl

theorem wellFormed_iff [LinearOrder K] {I : KeyInterval K} :
    I.WellFormed ↔ ∀ l u, I.lo = some l → I.hi = some u → l < u :=
  Iff.rfl

theorem precedes_iff [LinearOrder K] {I J : KeyInterval K} :
    I.Precedes J ↔ ∃ u l, I.hi = some u ∧ J.lo = some l ∧ u ≤ l :=
  Iff.rfl

theorem wellFormed_univ [LinearOrder K] : (univ : KeyInterval K).WellFormed := by
  intro _ _ h _
  cases h

theorem strictContains_imp_contains [LinearOrder K] {I : KeyInterval K} {k : K}
    (h : I.strictContains k) : I.contains k :=
  ⟨fun l hl ↦ (h.1 l hl).le, h.2⟩

theorem wellFormed_leftHalf [LinearOrder K] {I : KeyInterval K} {s : K}
    (h : I.strictContains s) : (I.leftHalf s).WellFormed := by
  intro l u hl hu
  injection hu with hsu
  subst hsu
  exact h.1 l hl

theorem wellFormed_rightHalf [LinearOrder K] {I : KeyInterval K} {s : K}
    (h : I.strictContains s) : (I.rightHalf s).WellFormed := by
  intro l u hl hu
  injection hl with hsl
  subst hsl
  exact h.2 u hu

theorem lt_of_precedes [LinearOrder K] {I J : KeyInterval K} (hp : I.Precedes J)
    {a b : K} (ha : I.contains a) (hb : J.contains b) : a < b := by
  obtain ⟨u, l, hhi, hlo, hul⟩ := hp
  exact lt_of_lt_of_le (ha.2 u hhi) (hul.trans (hb.1 l hlo))

theorem not_contains_both_of_precedes [LinearOrder K] {I J : KeyInterval K} (hp : I.Precedes J)
    {k : K} (hI : I.contains k) (hJ : J.contains k) : False :=
  lt_irrefl k (lt_of_precedes hp hI hJ)

theorem precedes_of_leftHalf_rightHalf [LinearOrder K] {I : KeyInterval K} {s : K} :
    (I.leftHalf s).Precedes (I.rightHalf s) :=
  ⟨s, s, rfl, rfl, le_rfl⟩

theorem contains_leftHalf_of_lt [LinearOrder K] {I : KeyInterval K} {s k : K}
    (hI : I.contains k) (hks : k < s) : (I.leftHalf s).contains k :=
  ⟨hI.1, fun u hu ↦ by injection hu with h; subst h; exact hks⟩

theorem contains_rightHalf_of_ge [LinearOrder K] {I : KeyInterval K} {s k : K}
    (hI : I.contains k) (hsk : s ≤ k) : (I.rightHalf s).contains k :=
  ⟨fun l hl ↦ by injection hl with h; subst h; exact hsk, hI.2⟩

theorem contains_of_leftHalf [LinearOrder K] {I : KeyInterval K} {s k : K}
    (hs : I.strictContains s) (h : (I.leftHalf s).contains k) : I.contains k :=
  ⟨h.1, fun u hu ↦ (h.2 s rfl).trans (hs.2 u hu)⟩

theorem contains_of_rightHalf [LinearOrder K] {I : KeyInterval K} {s k : K}
    (hs : I.strictContains s) (h : (I.rightHalf s).contains k) : I.contains k :=
  ⟨fun l hl ↦ (hs.1 l hl).le.trans (h.1 s rfl), h.2⟩

end KeyInterval

/-! ### Binary routing tree and base-node interval partition (Section 2, Figure 1) -/

/-- Routing tree of a contention adapting search tree (Section 2, Figure 1 of `arXiv:1709.00722`):
internal routing nodes hold routing keys `key : K`, and leaves identify base nodes `id : B`. -/
inductive RoutingTree (K B : Type*) where
  /-- Leaf pointing to base node `id`. -/
  | base (id : B)
  /-- Internal routing node directing `< key` to `left` and `≥ key` to `right`. -/
  | route (key : K) (left right : RoutingTree K B)
  deriving DecidableEq

namespace RoutingTree

variable {K B V : Type*}

/-- Number of base nodes (leaves) in a routing tree. -/
def baseCount : RoutingTree K B → ℕ
  | .base _ => 1
  | .route _ l r => l.baseCount + r.baseCount

@[simp] theorem baseCount_base (b : B) : (RoutingTree.base b : RoutingTree K B).baseCount = 1 := by
  rfl

@[simp] theorem baseCount_route (r : K) (l rt : RoutingTree K B) :
    (RoutingTree.route r l rt).baseCount = l.baseCount + rt.baseCount := by rfl

/-- Route key `k` from the root to its base node (Section 2, lines 104–105). -/
def search [LinearOrder K] (k : K) : RoutingTree K B → B
  | .base b => b
  | .route r l rt => if k < r then l.search k else rt.search k

@[simp] theorem search_base [LinearOrder K] (k : K) (b : B) :
    (RoutingTree.base b : RoutingTree K B).search k = b := by rfl

@[simp] theorem search_route [LinearOrder K] (k r : K) (l rt : RoutingTree K B) :
    (RoutingTree.route r l rt).search k = if k < r then l.search k else rt.search k := by rfl

/-- In-order list of `(baseNodeId, interval)` pairs for all base nodes under `t` within enclosing
interval `I`. -/
def baseIntervals (I : KeyInterval K) : RoutingTree K B → List (B × KeyInterval K)
  | .base b => [(b, I)]
  | .route r l rt => l.baseIntervals (I.leftHalf r) ++ rt.baseIntervals (I.rightHalf r)

/-- Well-ordered routing-tree invariant within enclosing interval `I`: every routing key lies
strictly inside its enclosing interval and every leaf interval is well-formed. -/
def WellOrdered [LinearOrder K] (I : KeyInterval K) : RoutingTree K B → Prop
  | .base _ => I.WellFormed
  | .route r l rt =>
    I.strictContains r ∧ l.WellOrdered (I.leftHalf r) ∧ rt.WellOrdered (I.rightHalf r)

@[simp] theorem baseIntervals_base (I : KeyInterval K) (b : B) :
    (RoutingTree.base b : RoutingTree K B).baseIntervals I = [(b, I)] := by rfl

@[simp] theorem baseIntervals_route (I : KeyInterval K) (r : K) (l rt : RoutingTree K B) :
    (RoutingTree.route r l rt).baseIntervals I =
      l.baseIntervals (I.leftHalf r) ++ rt.baseIntervals (I.rightHalf r) := by rfl

/-- A single-leaf routing tree is well-ordered whenever its enclosing interval is well-formed. -/
theorem wellOrdered_base [LinearOrder K] {I : KeyInterval K} (b : B) (hI : I.WellFormed) :
    (RoutingTree.base b : RoutingTree K B).WellOrdered I :=
  hI

theorem length_baseIntervals (I : KeyInterval K) (t : RoutingTree K B) :
    (t.baseIntervals I).length = t.baseCount := by
  induction t generalizing I with
  | base _ => rfl
  | route r l rt ihl ihr =>
    simp [baseIntervals, baseCount, ihl, ihr]

theorem baseCount_pos (t : RoutingTree K B) : 0 < t.baseCount := by
  induction t with
  | base _ => simp
  | route _ _ _ ihl _ => simp; omega

theorem baseIntervals_ne_nil (I : KeyInterval K) (t : RoutingTree K B) :
    t.baseIntervals I ≠ [] := by
  intro h
  have hlen := length_baseIntervals I t
  rw [h, List.length_nil] at hlen
  have hpos := baseCount_pos t
  omega

theorem head_lo_baseIntervals (I : KeyInterval K) (t : RoutingTree K B) :
    ((t.baseIntervals I).head (baseIntervals_ne_nil I t)).2.lo = I.lo := by
  induction t generalizing I with
  | base _ => rfl
  | route r l rt ihl _ =>
    simp only [baseIntervals]
    rw [List.head_append_of_ne_nil (baseIntervals_ne_nil (I.leftHalf r) l)]
    exact ihl (I.leftHalf r)

theorem getLast_hi_baseIntervals (I : KeyInterval K) (t : RoutingTree K B) :
    ((t.baseIntervals I).getLast (baseIntervals_ne_nil I t)).2.hi = I.hi := by
  induction t generalizing I with
  | base _ => rfl
  | route r l rt _ ihr =>
    simp only [baseIntervals]
    rw [List.getLast_append_of_ne_nil _ (baseIntervals_ne_nil (I.rightHalf r) rt)]
    exact ihr (I.rightHalf r)

/-- Every leaf interval in a well-ordered routing tree is well-formed and contained inside `I`. -/
theorem mem_baseIntervals_bounds [LinearOrder K] {I : KeyInterval K} {t : RoutingTree K B}
    (hwo : t.WellOrdered I) {b : B} {J : KeyInterval K} (hm : (b, J) ∈ t.baseIntervals I) :
    J.WellFormed ∧
    (∀ l, I.lo = some l → ∃ l', J.lo = some l' ∧ l ≤ l') ∧
    (∀ u, I.hi = some u → ∃ u', J.hi = some u' ∧ u' ≤ u) := by
  induction t generalizing I with
  | base b' =>
    simp only [baseIntervals, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨_, rfl⟩ := hm
    exact ⟨hwo, fun l hl ↦ ⟨l, hl, le_rfl⟩, fun u hu ↦ ⟨u, hu, le_rfl⟩⟩
  | route r l rt ihl ihr =>
    obtain ⟨hr, hl, hrt⟩ := hwo
    simp only [baseIntervals, List.mem_append] at hm
    rcases hm with hmL | hmR
    · obtain ⟨hwf, hlo, hhi⟩ := ihl hl hmL
      refine ⟨hwf, hlo, fun u hu ↦ ?_⟩
      obtain ⟨u', hu', hle⟩ := hhi r rfl
      exact ⟨u', hu', hle.trans (hr.2 u hu).le⟩
    · obtain ⟨hwf, hlo, hhi⟩ := ihr hrt hmR
      refine ⟨hwf, fun lo hloI ↦ ?_, hhi⟩
      obtain ⟨l', hl', hle⟩ := hlo r rfl
      exact ⟨l', hl', (hr.1 lo hloI).le.trans hle⟩

/-- Any leaf interval in a well-ordered subtree lies within the enclosing interval `I`. -/
theorem contains_of_mem_baseIntervals [LinearOrder K] {I : KeyInterval K} {t : RoutingTree K B}
    (hwo : t.WellOrdered I) {b : B} {J : KeyInterval K} (hm : (b, J) ∈ t.baseIntervals I)
    {k : K} (hk : J.contains k) : I.contains k := by
  obtain ⟨_, hlo, hhi⟩ := mem_baseIntervals_bounds hwo hm
  exact ⟨fun l hl ↦ by obtain ⟨l', hl', hle⟩ := hlo l hl; exact hle.trans (hk.1 l' hl'),
    fun u hu ↦ by obtain ⟨u', hu', hle⟩ := hhi u hu; exact lt_of_lt_of_le (hk.2 u' hu') hle⟩

/-- In-order base-node intervals of a well-ordered routing tree are strictly ordered by
`KeyInterval.Precedes` (hence pairwise disjoint). -/
theorem pairwise_precedes_baseIntervals [LinearOrder K] {I : KeyInterval K} {t : RoutingTree K B}
    (hwo : t.WellOrdered I) :
    (t.baseIntervals I).Pairwise (fun x y ↦ x.2.Precedes y.2) := by
  induction t generalizing I with
  | base _ => simp [baseIntervals]
  | route r l rt ihl ihr =>
    obtain ⟨_, hl, hrt⟩ := hwo
    simp only [baseIntervals]
    refine List.pairwise_append.mpr ⟨ihl hl, ihr hrt, fun x hx y hy ↦ ?_⟩
    obtain ⟨_, _, hhi_x⟩ := mem_baseIntervals_bounds hl hx
    obtain ⟨_, hlo_y, _⟩ := mem_baseIntervals_bounds hrt hy
    obtain ⟨u', hu', hle_u⟩ := hhi_x r rfl
    obtain ⟨l', hl', hle_l⟩ := hlo_y r rfl
    exact ⟨u', l', hu', hl', hle_u.trans hle_l⟩

/-- A list of `(baseId, interval)` pairs forms a contiguous chain if every adjacent pair shares
its boundary key `xs[i].2.hi = xs[i + 1].2.lo` (with a finite separator key). -/
def IsContiguousChain (xs : List (B × KeyInterval K)) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < xs.length),
    ∃ s, xs[i].2.hi = some s ∧ xs[i + 1].2.lo = some s

theorem isContiguousChain_iff {xs : List (B × KeyInterval K)} :
    IsContiguousChain xs ↔
      ∀ (i : ℕ) (h : i + 1 < xs.length),
        ∃ s, xs[i].2.hi = some s ∧ xs[i + 1].2.lo = some s :=
  Iff.rfl

/-- The in-order base-node intervals of any routing tree form a contiguous chain. -/
theorem isContiguousChain_baseIntervals (I : KeyInterval K) (t : RoutingTree K B) :
    IsContiguousChain (t.baseIntervals I) := by
  induction t generalizing I with
  | base _ =>
    intro i h
    simp [baseIntervals] at h
  | route r l rt ihl ihr =>
    intro i h
    simp only [baseIntervals] at h ⊢
    set L := l.baseIntervals (I.leftHalf r) with hL
    set R := rt.baseIntervals (I.rightHalf r) with hR
    rw [List.length_append] at h
    have hLne : L ≠ [] := baseIntervals_ne_nil _ _
    have hRne : R ≠ [] := baseIntervals_ne_nil _ _
    by_cases h1 : i + 1 < L.length
    · have hiL : i < L.length := by omega
      rw [List.getElem_append_left hiL, List.getElem_append_left h1]
      exact ihl (I.leftHalf r) i h1
    · by_cases h2 : i + 1 = L.length
      · have hiL : i < L.length := by omega
        have hi_last : L[i] = L.getLast hLne := by
          rw [List.getLast_eq_getElem]
          congr 1; omega
        have hR0 : R[0]'(List.length_pos_of_ne_nil hRne) = R.head hRne :=
          (List.head_eq_getElem_zero hRne).symm
        have hRge : L.length ≤ i + 1 := by omega
        rw [List.getElem_append_left hiL, List.getElem_append_right hRge]
        have hRidx : R[i + 1 - L.length]'(by omega) = R.head hRne := by
          have h0 : i + 1 - L.length = 0 := by omega
          simpa only [h0] using hR0
        rw [hi_last, hRidx]
        exact ⟨r, getLast_hi_baseIntervals (I.leftHalf r) l,
          head_lo_baseIntervals (I.rightHalf r) rt⟩
      · have hiR : L.length ≤ i := by omega
        have hiR1 : L.length ≤ i + 1 := by omega
        rw [List.getElem_append_right hiR, List.getElem_append_right hiR1]
        have hidx : i + 1 - L.length = (i - L.length) + 1 := by omega
        simp only [hidx]
        exact ihr (I.rightHalf r) (i - L.length) (by rw [← hR]; omega)

/-- Routing search for key `k` reaches a leaf `(t.search k, J) ∈ t.baseIntervals I` whose interval
`J` contains `k` (Section 2, lines 104–105). -/
theorem search_spec [LinearOrder K] {I : KeyInterval K} {t : RoutingTree K B}
    {k : K} (hk : I.contains k) :
    ∃ J, (t.search k, J) ∈ t.baseIntervals I ∧ J.contains k := by
  induction t generalizing I with
  | base b => exact ⟨I, by simp [search, baseIntervals], hk⟩
  | route r l rt ihl ihr =>
    simp only [search, baseIntervals]
    split_ifs with hkr
    · obtain ⟨J, hm, hc⟩ := ihl (KeyInterval.contains_leftHalf_of_lt hk hkr)
      exact ⟨J, List.mem_append_left _ hm, hc⟩
    · obtain ⟨J, hm, hc⟩ := ihr (KeyInterval.contains_rightHalf_of_ge hk (not_lt.mp hkr))
      exact ⟨J, List.mem_append_right _ hm, hc⟩

/-- Key uniqueness: in a well-ordered routing tree with distinct base IDs, any key `k` belongs to
at most one leaf interval (which must be `t.search k`). -/
theorem unique_mem_baseIntervals_of_contains [LinearOrder K] {I : KeyInterval K}
    {t : RoutingTree K B} (hwo : t.WellOrdered I)
    {b₁ b₂ : B} {J₁ J₂ : KeyInterval K}
    (hm₁ : (b₁, J₁) ∈ t.baseIntervals I) (hm₂ : (b₂, J₂) ∈ t.baseIntervals I)
    {k : K} (hc₁ : J₁.contains k) (hc₂ : J₂.contains k) :
    b₁ = b₂ ∧ J₁ = J₂ := by
  have hp := pairwise_precedes_baseIntervals hwo
  obtain ⟨i, hi, heq₁⟩ := List.getElem_of_mem hm₁
  obtain ⟨j, hj, heq₂⟩ := List.getElem_of_mem hm₂
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hprec := (List.pairwise_iff_getElem.mp hp) i j hi hj hij
    rw [heq₁, heq₂] at hprec
    exact False.elim (KeyInterval.not_contains_both_of_precedes hprec hc₁ hc₂)
  · rw [heq₁] at heq₂
    exact Prod.mk.inj heq₂
  · have hprec := (List.pairwise_iff_getElem.mp hp) j i hj hi hji
    rw [heq₁, heq₂] at hprec
    exact False.elim (KeyInterval.not_contains_both_of_precedes hprec hc₂ hc₁)

/-- **Adjacency Alignment Lemma** (key geometric fact for optimistic sequence-lock range queries):
in any well-ordered routing tree, if leaf `(b₁, I₁)` has upper bound `I₁.hi = some u` and leaf
`(b₂, I₂)` contains `u`, then `I₂` MUST begin at `u` (`I₂.lo = some u`). -/
theorem adjacent_of_hi_contains [LinearOrder K] {I : KeyInterval K} {t : RoutingTree K B}
    (hwo : t.WellOrdered I) {b₁ b₂ : B} {I₁ I₂ : KeyInterval K}
    (hm₁ : (b₁, I₁) ∈ t.baseIntervals I) (hm₂ : (b₂, I₂) ∈ t.baseIntervals I)
    {u : K} (hhi₁ : I₁.hi = some u) (hc₂ : I₂.contains u) :
    I₂.lo = some u := by
  have hp := pairwise_precedes_baseIntervals hwo
  have hch := isContiguousChain_baseIntervals I t
  obtain ⟨i, hi, heq₁⟩ := List.getElem_of_mem hm₁
  obtain ⟨j, hj, heq₂⟩ := List.getElem_of_mem hm₂
  have hij : i < j := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact h
    · rw [heq₁] at heq₂
      have hIeq : I₁ = I₂ := (Prod.mk.inj heq₂).2
      subst hIeq
      exact False.elim (lt_irrefl u (hc₂.2 u hhi₁))
    · have hprec := (List.pairwise_iff_getElem.mp hp) j i hj hi h
      rw [heq₁, heq₂] at hprec
      obtain ⟨u₂, l₁, hhi₂, hlo₁, hle⟩ := hprec
      have hwf₁ : I₁.WellFormed := (mem_baseIntervals_bounds hwo hm₁).1
      have hlt₁ : l₁ < u := hwf₁ l₁ u hlo₁ hhi₁
      have hlt₂ : u < u₂ := hc₂.2 u₂ hhi₂
      exact False.elim (lt_asymm hlt₂ (hle.trans_lt hlt₁))
  have hi1_lt : i + 1 < (t.baseIntervals I).length := by omega
  obtain ⟨s, hs1, hs2⟩ := hch i hi1_lt
  rw [heq₁] at hs1
  rw [hhi₁] at hs1
  injection hs1 with hus
  subst hus
  by_cases hsucc : i + 1 = j
  · subst hsucc
    rw [heq₂] at hs2
    exact hs2
  · have hlt_j : i + 1 < j := by omega
    have hprec := (List.pairwise_iff_getElem.mp hp) (i + 1) j hi1_lt hj hlt_j
    rw [heq₂] at hprec
    obtain ⟨u_mid, l₂, hhi_mid, hlo₂, hle⟩ := hprec
    have hwf_mid : (t.baseIntervals I)[i + 1].2.WellFormed :=
      (mem_baseIntervals_bounds hwo (List.getElem_mem hi1_lt)).1
    have hu_lt : u < u_mid := hwf_mid u u_mid hs2 hhi_mid
    have hl₂_le : l₂ ≤ u := hc₂.1 l₂ hlo₂
    exact False.elim (not_le.mpr hu_lt (hle.trans hl₂_le))

/-! ### Logical ordered map and contiguous range-query coverage (Section 2, line 113) -/

/-- Fold the disjoint union of base-node ordered maps across a list of `(baseId, interval)` pairs.
-/
def foldBaseMaps [DecidableEq K] (baseMap : B → OrderedMap K V) :
    List (B × KeyInterval K) → OrderedMap K V
  | [] => OrderedMap.empty
  | (b, _) :: rest => (baseMap b).union (foldBaseMaps baseMap rest)

/-- Logical ordered map represented by a CA tree `t` and base-node map assignment `baseMap`. -/
def logicalMap [DecidableEq K] (t : RoutingTree K B) (baseMap : B → OrderedMap K V) :
    OrderedMap K V :=
  foldBaseMaps baseMap (t.baseIntervals KeyInterval.univ)

/-- Per-base-node interval invariant: every key stored in base node `b` lies inside `b`'s assigned
interval `J`. -/
def AllItemsInInterval [LinearOrder K] (I : KeyInterval K) (t : RoutingTree K B)
    (baseMap : B → OrderedMap K V) : Prop :=
  ∀ b J, (b, J) ∈ t.baseIntervals I → ∀ k ∈ (baseMap b).dom, J.contains k

/-- Characterization of `AllItemsInInterval` for cross-module callers. -/
theorem allItemsInInterval_iff [LinearOrder K] {I : KeyInterval K} {t : RoutingTree K B}
    {baseMap : B → OrderedMap K V} :
    t.AllItemsInInterval I baseMap ↔
      ∀ b J, (b, J) ∈ t.baseIntervals I → ∀ k ∈ (baseMap b).dom, J.contains k :=
  Iff.rfl

theorem foldBaseMaps_append [DecidableEq K] (baseMap : B → OrderedMap K V)
    (xs ys : List (B × KeyInterval K)) :
    foldBaseMaps baseMap (xs ++ ys) =
      (foldBaseMaps baseMap xs).union (foldBaseMaps baseMap ys) := by
  induction xs with
  | nil => simp [foldBaseMaps]
  | cons a rest ih =>
    simp [foldBaseMaps, ih, OrderedMap.union_assoc]

theorem dom_foldBaseMaps [DecidableEq K] (baseMap : B → OrderedMap K V)
    (xs : List (B × KeyInterval K)) (k : K) :
    k ∈ (foldBaseMaps baseMap xs).dom ↔ ∃ p ∈ xs, k ∈ (baseMap p.1).dom := by
  induction xs with
  | nil => simp [foldBaseMaps]
  | cons a rest ih =>
    simp only [foldBaseMaps, OrderedMap.dom_union, Finset.mem_union, ih, List.mem_cons,
      exists_eq_or_imp]

theorem lookup_foldBaseMaps_eq_of_mem [LinearOrder K] (baseMap : B → OrderedMap K V)
    {xs : List (B × KeyInterval K)}
    (hp : xs.Pairwise (fun x y ↦ x.2.Precedes y.2))
    (hitems : ∀ p ∈ xs, ∀ k ∈ (baseMap p.1).dom, p.2.contains k)
    {b : B} {J : KeyInterval K} (hm : (b, J) ∈ xs) {k : K} (hk : J.contains k) :
    (foldBaseMaps baseMap xs).lookup k = (baseMap b).lookup k := by
  induction xs with
  | nil => cases hm
  | cons a rest ih =>
    obtain ⟨ha_prec, hrest_prec⟩ := List.pairwise_cons.mp hp
    have ha_items : ∀ k ∈ (baseMap a.1).dom, a.2.contains k := hitems a List.mem_cons_self
    have hrest_items : ∀ p ∈ rest, ∀ k ∈ (baseMap p.1).dom, p.2.contains k :=
      fun p hp' ↦ hitems p (List.mem_cons_of_mem a hp')
    simp only [foldBaseMaps, OrderedMap.lookup_union]
    rcases List.mem_cons.mp hm with rfl | hm_rest
    · have hrest_none : (foldBaseMaps baseMap rest).lookup k = none := by
        cases hlu : (foldBaseMaps baseMap rest).lookup k with
        | none => rfl
        | some v =>
          have hdom : k ∈ (foldBaseMaps baseMap rest).dom :=
            (OrderedMap.mem_dom_iff_exists_lookup _ _).mpr ⟨v, hlu⟩
          obtain ⟨p, hp_mem, hk_p⟩ := (dom_foldBaseMaps baseMap rest k).mp hdom
          exact False.elim (KeyInterval.not_contains_both_of_precedes
            (ha_prec p hp_mem) hk (hrest_items p hp_mem k hk_p))
      rw [hrest_none]
      cases (baseMap b).lookup k <;> rfl
    · have ha_none : (baseMap a.1).lookup k = none := by
        cases hlu : (baseMap a.1).lookup k with
        | none => rfl
        | some v =>
          have hdom : k ∈ (baseMap a.1).dom :=
            (OrderedMap.mem_dom_iff_exists_lookup _ _).mpr ⟨v, hlu⟩
          exact False.elim (KeyInterval.not_contains_both_of_precedes
            (ha_prec (b, J) hm_rest) (ha_items k hdom) hk)
      rw [ha_none]
      exact ih hrest_prec hrest_items hm_rest

/-- Lookup in `logicalMap` agrees identically with lookup in the single base node reached by
`t.search k` (Section 2, lines 104–105). -/
theorem lookup_logicalMap_eq_search [LinearOrder K] {t : RoutingTree K B}
    {baseMap : B → OrderedMap K V}
    (hwo : t.WellOrdered KeyInterval.univ)
    (hitems : t.AllItemsInInterval KeyInterval.univ baseMap) (k : K) :
    (t.logicalMap baseMap).lookup k = (baseMap (t.search k)).lookup k := by
  obtain ⟨J, hm, hc⟩ := search_spec (t := t) (KeyInterval.contains_univ k)
  exact lookup_foldBaseMaps_eq_of_mem baseMap (pairwise_precedes_baseIntervals hwo)
    (fun p hp ↦ hitems p.1 p.2 hp) hm hc

/-- Point update (`insert` or `remove`) on the unique base node reached by `t.search k` updates
`logicalMap` identically. -/
theorem logicalMap_update_base [LinearOrder K] [DecidableEq B] {t : RoutingTree K B}
    {baseMap : B → OrderedMap K V}
    (hwo : t.WellOrdered KeyInterval.univ)
    (hitems : t.AllItemsInInterval KeyInterval.univ baseMap)
    {k : K} {m' : OrderedMap K V}
    (hdom' : ∀ x ∈ m'.dom, ∀ J, (t.search k, J) ∈ t.baseIntervals KeyInterval.univ → J.contains x)
    (hagree : ∀ x, x ≠ k → m'.lookup x = (baseMap (t.search k)).lookup x) :
    ∀ x, (t.logicalMap (Function.update baseMap (t.search k) m')).lookup x =
      if x = k then m'.lookup k else (t.logicalMap baseMap).lookup x := by
  have hitems' : t.AllItemsInInterval KeyInterval.univ
      (Function.update baseMap (t.search k) m') := by
    intro b J hm x hx
    by_cases hb : b = t.search k
    · subst hb
      simp only [Function.update_self] at hx
      exact hdom' x hx J hm
    · simp only [Function.update_of_ne hb] at hx
      exact hitems b J hm x hx
  intro x
  rw [lookup_logicalMap_eq_search hwo hitems' x, lookup_logicalMap_eq_search hwo hitems x]
  by_cases hxk : x = k
  · subst hxk
    simp
  · simp only [hxk, ↓reduceIte]
    by_cases hsb : t.search x = t.search k
    · rw [hsb, Function.update_self]
      exact hagree x hxk
    · simp [Function.update_of_ne hsb]

private theorem exists_mem_chain_contains_aux [LinearOrder K] {bs : List (B × KeyInterval K)}
    (hne : bs ≠ []) (hch : IsContiguousChain bs) {k : K}
    (hlo : ∀ l, (bs.head hne).2.lo = some l → l ≤ k)
    (hhi : ∀ u, (bs.getLast hne).2.hi = some u → k < u) :
    ∃ p ∈ bs, p.2.contains k := by
  induction bs with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, List.mem_cons_self, hlo, hhi⟩
    | cons b tail =>
      obtain ⟨s, hs_hi, hs_lo⟩ := hch 0 (by simp)
      simp only [List.getElem_cons_zero] at hs_hi
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hs_lo
      by_cases hks : k < s
      · refine ⟨a, List.mem_cons_self, hlo, fun u hu ↦ ?_⟩
        rw [hs_hi] at hu
        injection hu with hsu
        subst hsu
        exact hks
      · have hch_rest : IsContiguousChain (b :: tail) :=
          fun i hi' ↦ hch (i + 1) (by simpa using hi')
        have hlo_b : ∀ l, ((b :: tail).head (List.cons_ne_nil b tail)).2.lo = some l → l ≤ k := by
          intro l hl
          simp only [List.head_cons] at hl
          rw [hs_lo] at hl
          injection hl with hsl
          subst hsl
          exact not_lt.mp hks
        have hhi_b :
            ∀ u, ((b :: tail).getLast (List.cons_ne_nil b tail)).2.hi = some u → k < u := by
          simpa only [List.getLast_cons (List.cons_ne_nil b tail)] using hhi
        obtain ⟨p, hp, hc⟩ := ih (List.cons_ne_nil b tail) hch_rest hlo_b hhi_b
        exact ⟨p, List.mem_cons_of_mem a hp, hc⟩

/-- Every key `k ∈ [lo, hi]` lies in one of the intervals of a contiguous chain covering `[lo, hi]`.
-/
theorem exists_mem_chain_contains [LinearOrder K] {bs : List (B × KeyInterval K)}
    (hne : bs ≠ []) (hch : IsContiguousChain bs)
    {lo hi k : K}
    (hlo : (bs.head hne).2.contains lo) (hhi : (bs.getLast hne).2.contains hi)
    (hk_lo : lo ≤ k) (hk_hi : k ≤ hi) :
    ∃ p ∈ bs, p.2.contains k :=
  exists_mem_chain_contains_aux hne hch
    (fun l hl ↦ (hlo.1 l hl).trans hk_lo)
    (fun u hu ↦ lt_of_le_of_lt hk_hi (hhi.2 u hu))

/-- Every contiguous chain of well-formed intervals is strictly ordered by `KeyInterval.Precedes`.
-/
theorem pairwise_precedes_of_contiguousChain [LinearOrder K] {bs : List (B × KeyInterval K)}
    (hch : IsContiguousChain bs) (hwf : ∀ p ∈ bs, p.2.WellFormed) :
    bs.Pairwise (fun x y ↦ x.2.Precedes y.2) := by
  induction bs with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.pairwise_singleton _ _
    | cons b tail =>
      have hch_rest : IsContiguousChain (b :: tail) :=
        fun i hi' ↦ hch (i + 1) (by simpa using hi')
      have hwf_rest : ∀ p ∈ b :: tail, p.2.WellFormed :=
        fun p hp ↦ hwf p (List.mem_cons_of_mem a hp)
      have hp_rest := ih hch_rest hwf_rest
      obtain ⟨s, hs_hi, hs_lo⟩ := hch 0 (by simp)
      simp only [List.getElem_cons_zero] at hs_hi
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hs_lo
      refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hp_rest⟩
      rcases List.mem_cons.mp hx with rfl | hx_tail
      · exact ⟨s, s, hs_hi, hs_lo, le_rfl⟩
      · obtain ⟨u, l, hbu, hxl, hul⟩ := (List.pairwise_cons.mp hp_rest).1 x hx_tail
        have hsu : s < u := hwf b (List.mem_cons_of_mem a List.mem_cons_self) s u hs_lo hbu
        exact ⟨s, l, hs_hi, hxl, hsu.le.trans hul⟩

/-- **Contiguous Range-Query Coverage Theorem** (Section 2, line 113; Section 3, lines 149–155):
for any well-ordered CA tree `t` and any nonempty contiguous chain `bs` of valid base nodes of `t`
covering `[lo, hi]`, concatenating the local range queries of the base nodes in `bs` equals the
exact global `OrderedMap.rangeQuery lo hi (t.logicalMap baseMap)`. -/
theorem contiguousCover_rangeQuery_eq [LinearOrder K] {t : RoutingTree K B}
    {baseMap : B → OrderedMap K V}
    (hwo : t.WellOrdered KeyInterval.univ)
    (hitems : t.AllItemsInInterval KeyInterval.univ baseMap)
    {bs : List (B × KeyInterval K)} (hne : bs ≠ [])
    (hsub : ∀ p ∈ bs, p ∈ t.baseIntervals KeyInterval.univ)
    (hch : IsContiguousChain bs)
    {lo hi : K}
    (hlo : (bs.head hne).2.contains lo) (hhi : (bs.getLast hne).2.contains hi) :
    (bs.flatMap fun p ↦ (baseMap p.1).rangeQuery lo hi) =
      (t.logicalMap baseMap).rangeQuery lo hi := by
  have hwf_bs : ∀ p ∈ bs, p.2.WellFormed :=
    fun p hp ↦ (mem_baseIntervals_bounds hwo (hsub p hp)).1
  have hp_bs : bs.Pairwise (fun x y ↦ x.2.Precedes y.2) :=
    pairwise_precedes_of_contiguousChain hch hwf_bs
  have hsorted_lhs :
      (bs.flatMap fun p ↦ (baseMap p.1).rangeQuery lo hi).Pairwise (fun a b ↦ a.1 < b.1) := by
    have haux : ∀ (xs : List (B × KeyInterval K)),
        xs.Pairwise (fun x y ↦ x.2.Precedes y.2) →
        (∀ p ∈ xs, ∀ k ∈ (baseMap p.1).dom, p.2.contains k) →
        (xs.flatMap fun p ↦ (baseMap p.1).rangeQuery lo hi).Pairwise (fun a b ↦ a.1 < b.1) := by
      intro xs hpxs hixs
      induction xs with
      | nil => simp
      | cons a rest ih =>
        obtain ⟨ha_prec, hrest_prec⟩ := List.pairwise_cons.mp hpxs
        simp only [List.flatMap_cons]
        refine List.pairwise_append.mpr
          ⟨OrderedMap.pairwise_lt_rangeQuery lo hi (baseMap a.1),
           ih hrest_prec fun p hp ↦ hixs p (List.mem_cons_of_mem a hp),
           fun x hx y hy ↦ ?_⟩
        rw [List.mem_flatMap] at hy
        obtain ⟨p, hp_mem, hy_p⟩ := hy
        have hx_in : a.2.contains x.1 :=
          hixs a List.mem_cons_self x.1 (OrderedMap.mem_dom_of_mem_rangeQuery hx)
        have hy_in : p.2.contains y.1 :=
          hixs p (List.mem_cons_of_mem a hp_mem) y.1 (OrderedMap.mem_dom_of_mem_rangeQuery hy_p)
        exact KeyInterval.lt_of_precedes (ha_prec p hp_mem) hx_in hy_in
    exact haux bs hp_bs fun p hp ↦ hitems p.1 p.2 (hsub p hp)
  apply eq_of_pairwise_fst_lt_of_mem_iff hsorted_lhs
    (OrderedMap.pairwise_lt_rangeQuery lo hi (t.logicalMap baseMap))
  intro ⟨k, v⟩
  rw [List.mem_flatMap, OrderedMap.mem_rangeQuery_iff]
  constructor
  · rintro ⟨p, hp_mem, hkv⟩
    obtain ⟨hk_lo, hk_hi, hlu⟩ := OrderedMap.mem_rangeQuery_iff.mp hkv
    have hk_dom : k ∈ (baseMap p.1).dom :=
      (OrderedMap.mem_dom_iff_exists_lookup _ _).mpr ⟨v, hlu⟩
    have hk_in : p.2.contains k := hitems p.1 p.2 (hsub p hp_mem) k hk_dom
    have hlog : (t.logicalMap baseMap).lookup k = (baseMap p.1).lookup k :=
      lookup_foldBaseMaps_eq_of_mem baseMap (pairwise_precedes_baseIntervals hwo)
        (fun q hq ↦ hitems q.1 q.2 hq) (hsub p hp_mem) hk_in
    exact ⟨hk_lo, hk_hi, hlog.trans hlu⟩
  · rintro ⟨hk_lo, hk_hi, hlu⟩
    obtain ⟨p, hp_mem, hk_in⟩ := exists_mem_chain_contains hne hch hlo hhi hk_lo hk_hi
    have hlog : (t.logicalMap baseMap).lookup k = (baseMap p.1).lookup k :=
      lookup_foldBaseMaps_eq_of_mem baseMap (pairwise_precedes_baseIntervals hwo)
        (fun q hq ↦ hitems q.1 q.2 hq) (hsub p hp_mem) hk_in
    refine ⟨p, hp_mem, OrderedMap.mem_rangeQuery_iff.mpr ⟨hk_lo, hk_hi, hlog.symm.trans hlu⟩⟩

/-! ### High-contention split (Section 2, line 108, Figure 2a → 2b) -/

/-- Replace leaf `.base b` with `.route s (.base bL) (.base bR)` (Section 2, line 108, Fig. 2b). -/
def splitBase [DecidableEq B] (b bL bR : B) (s : K) : RoutingTree K B → RoutingTree K B
  | .base x => if x = b then .route s (.base bL) (.base bR) else .base x
  | .route r l rt => .route r (l.splitBase b bL bR s) (rt.splitBase b bL bR s)

@[simp] theorem splitBase_base [DecidableEq B] (b bL bR : B) (s : K) (x : B) :
    (RoutingTree.base x).splitBase b bL bR s =
      if x = b then .route s (.base bL) (.base bR) else .base x := by rfl

@[simp] theorem splitBase_route [DecidableEq B] (b bL bR : B) (s r : K) (l rt : RoutingTree K B) :
    (RoutingTree.route r l rt).splitBase b bL bR s =
      .route r (l.splitBase b bL bR s) (rt.splitBase b bL bR s) := by rfl

/-- Splitting a leaf `b` replaces `(b, J)` in `baseIntervals` with `[(bL, J.leftHalf s),
(bR, J.rightHalf s)]`. -/
theorem baseIntervals_splitBase [DecidableEq B] (b bL bR : B) (s : K) (I : KeyInterval K)
    (t : RoutingTree K B) :
    (t.splitBase b bL bR s).baseIntervals I =
      (t.baseIntervals I).flatMap fun p ↦
        if p.1 = b then [(bL, p.2.leftHalf s), (bR, p.2.rightHalf s)] else [p] := by
  induction t generalizing I with
  | base x =>
    simp only [splitBase, baseIntervals]
    split_ifs with h <;> simp [baseIntervals, h]
  | route r l rt ihl ihr =>
    simp [splitBase, baseIntervals, List.flatMap_append, ihl, ihr]

/-- Splitting a unique leaf `b` increases `baseCount` by exactly `1`. -/
theorem baseCount_splitBase [DecidableEq B] {b bL bR : B} {s : K} {I : KeyInterval K}
    {t : RoutingTree K B} (hnodup : ((t.baseIntervals I).map Prod.fst).Nodup)
    (hmem : ∃ J, (b, J) ∈ t.baseIntervals I) :
    (t.splitBase b bL bR s).baseCount = t.baseCount + 1 := by
  have hlen : ∀ (xs : List (B × KeyInterval K)), (xs.map Prod.fst).Nodup →
      (∃ J, (b, J) ∈ xs) →
      (xs.flatMap fun p ↦ if p.1 = b then [(bL, p.2.leftHalf s), (bR, p.2.rightHalf s)]
        else [p]).length = xs.length + 1 := by
    intro xs hnd hm
    induction xs with
    | nil => obtain ⟨_, h⟩ := hm; cases h
    | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨ha_not, hnd_rest⟩ := hnd
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      by_cases hab : a.1 = b
      · subst hab
        have hnone : ∀ p ∈ rest, p.1 ≠ a.1 := fun p hp heq ↦
          ha_not (List.mem_map.mpr ⟨p, hp, heq⟩)
        have hrest_len : (rest.flatMap fun p ↦
            if p.1 = a.1 then [(bL, p.2.leftHalf s), (bR, p.2.rightHalf s)] else [p]).length =
            rest.length := by
          clear ih hm ha_not hnd_rest
          induction rest with
          | nil => rfl
          | cons c cs ihc =>
            have hne : c.1 ≠ a.1 := hnone c List.mem_cons_self
            simp only [List.flatMap_cons, hne, ↓reduceIte, List.length_append, List.length_cons,
              List.length_nil]
            have := ihc fun p hp ↦ hnone p (List.mem_cons_of_mem c hp)
            omega
        simp only [↓reduceIte, List.length_cons, List.length_nil, hrest_len]
        omega
      · obtain ⟨J, hJ⟩ := hm
        have hJ_rest : ∃ J', (b, J') ∈ rest := by
          rcases List.mem_cons.mp hJ with heq | hr
          · exact False.elim (hab (congrArg Prod.fst heq).symm)
          · exact ⟨J, hr⟩
        simp only [hab, ↓reduceIte, List.length_singleton, ih hnd_rest hJ_rest]
        omega
  rw [← length_baseIntervals I, ← length_baseIntervals I, baseIntervals_splitBase]
  exact hlen (t.baseIntervals I) hnodup hmem

/-- High-contention `splitBase` preserves `WellOrdered` when `s` lies strictly inside `b`'s
interval. -/
theorem wellOrdered_splitBase [LinearOrder K] [DecidableEq B] {b bL bR : B} {s : K}
    {I : KeyInterval K} {t : RoutingTree K B}
    (hwo : t.WellOrdered I)
    (hs : ∀ J, (b, J) ∈ t.baseIntervals I → J.strictContains s) :
    (t.splitBase b bL bR s).WellOrdered I := by
  induction t generalizing I with
  | base x =>
    simp only [splitBase]
    split_ifs with hxb
    · subst hxb
      have hsI : I.strictContains s := hs I (by simp [baseIntervals])
      exact ⟨hsI, KeyInterval.wellFormed_leftHalf hsI, KeyInterval.wellFormed_rightHalf hsI⟩
    · exact hwo
  | route r l rt ihl ihr =>
    obtain ⟨hr, hl, hrt⟩ := hwo
    exact ⟨hr,
      ihl hl fun J hJ ↦ hs J (List.mem_append_left _ hJ),
      ihr hrt fun J hJ ↦ hs J (List.mem_append_right _ hJ)⟩

/-- High-contention `splitBase` preserves `logicalMap` identically (Section 2, line 108). -/
theorem logicalMap_splitBase [LinearOrder K] [DecidableEq B] {b bL bR : B} {s : K}
    {t : RoutingTree K B} {baseMap baseMap' : B → OrderedMap K V}
    (hL : baseMap' bL = ((baseMap b).split s).1)
    (hR : baseMap' bR = ((baseMap b).split s).2)
    (hother : ∀ x J, (x, J) ∈ t.baseIntervals KeyInterval.univ → x ≠ b → baseMap' x = baseMap x) :
    (t.splitBase b bL bR s).logicalMap baseMap' = t.logicalMap baseMap := by
  unfold logicalMap
  rw [baseIntervals_splitBase]
  have haux : ∀ (xs : List (B × KeyInterval K)),
      (∀ x J, (x, J) ∈ xs → x ≠ b → baseMap' x = baseMap x) →
      foldBaseMaps baseMap' (xs.flatMap fun p ↦
        if p.1 = b then [(bL, p.2.leftHalf s), (bR, p.2.rightHalf s)] else [p]) =
      foldBaseMaps baseMap xs := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.flatMap_cons, foldBaseMaps_append, foldBaseMaps]
      rw [ih fun x J hJ ↦ hxs x J (List.mem_cons_of_mem a hJ)]
      by_cases hab : a.1 = b
      · subst hab
        simp only [↓reduceIte, foldBaseMaps, OrderedMap.union_empty_right, hL, hR,
          OrderedMap.union_split]
      · simp only [hab, ↓reduceIte, foldBaseMaps, OrderedMap.union_empty_right,
          hxs a.1 a.2 List.mem_cons_self hab]
  exact haux (t.baseIntervals KeyInterval.univ) hother

/-! ### General binary-tree low-contention join (Section 2, lines 109 & 112, Figure 2a → 2c) -/

/-- Peel the leftmost base node `b` together with its parent routing key `r'` and remaining
right subtree from a non-leaf routing tree (used for non-sibling joins as in Fig. 2c). -/
def extractLeftmost : RoutingTree K B → Option (B × K × RoutingTree K B)
  | .base _ => none
  | .route r (.base b) rt => some (b, r, rt)
  | .route r (.route rl ll lr) rt =>
    (extractLeftmost (.route rl ll lr)).map fun res ↦ (res.1, res.2.1, .route r res.2.2 rt)

/-- Peel the rightmost base node `b` together with its parent routing key `r'` and remaining
left subtree from a non-leaf routing tree. -/
def extractRightmost : RoutingTree K B → Option (B × K × RoutingTree K B)
  | .base _ => none
  | .route r l (.base b) => some (b, r, l)
  | .route r l (.route rr rl rt) =>
    (extractRightmost (.route rr rl rt)).map fun res ↦ (res.1, res.2.1, .route r l res.2.2)

theorem extractLeftmost_spec [LinearOrder K] {I : KeyInterval K} {t t' : RoutingTree K B}
    {b : B} {r' : K} (hwo : t.WellOrdered I) (hext : extractLeftmost t = some (b, r', t')) :
    I.strictContains r' ∧
    t'.WellOrdered ⟨some r', I.hi⟩ ∧
    t.baseIntervals I = (b, ⟨I.lo, some r'⟩) :: t'.baseIntervals ⟨some r', I.hi⟩ ∧
    t'.baseCount + 1 = t.baseCount := by
  induction t generalizing I t' with
  | base _ => simp [extractLeftmost] at hext
  | route r l rt ihl _ =>
    obtain ⟨hr, hl, hrt⟩ := hwo
    cases l with
    | base b₀ =>
      simp only [extractLeftmost, Option.some.injEq, Prod.mk.injEq] at hext
      obtain ⟨rfl, rfl, rfl⟩ := hext
      refine ⟨hr, hrt, rfl, by simp; omega⟩
    | route rl ll lr =>
      simp only [extractLeftmost, Option.map_eq_some_iff] at hext
      obtain ⟨⟨b₀, r₀, l'⟩, hl_ext, hmk⟩ := hext
      simp only [Prod.mk.injEq] at hmk
      obtain ⟨rfl, rfl, rfl⟩ := hmk
      obtain ⟨hr'_in, hl'_wo, hl_int, hl'_cnt⟩ := ihl hl hl_ext
      have hr'_I : I.strictContains r₀ :=
        ⟨hr'_in.1, fun u hu ↦ (hr'_in.2 r rfl).trans (hr.2 u hu)⟩
      have hr_in' : (KeyInterval.mk (some r₀) I.hi).strictContains r :=
        ⟨fun l hl_eq ↦ by injection hl_eq with h; subst h; exact hr'_in.2 r rfl, hr.2⟩
      refine ⟨hr'_I, ⟨hr_in', hl'_wo, hrt⟩, ?_, ?_⟩
      · change (RoutingTree.route rl ll lr).baseIntervals (I.leftHalf r) ++
          rt.baseIntervals (I.rightHalf r) =
          (b₀, ⟨I.lo, some r₀⟩) ::
            (l'.baseIntervals ⟨some r₀, some r⟩ ++ rt.baseIntervals ⟨some r, I.hi⟩)
        rw [hl_int]
        rfl
      · simp only [baseCount_route] at hl'_cnt ⊢
        omega

theorem extractRightmost_spec [LinearOrder K] {I : KeyInterval K} {t t' : RoutingTree K B}
    {b : B} {r' : K} (hwo : t.WellOrdered I) (hext : extractRightmost t = some (b, r', t')) :
    I.strictContains r' ∧
    t'.WellOrdered ⟨I.lo, some r'⟩ ∧
    t.baseIntervals I = t'.baseIntervals ⟨I.lo, some r'⟩ ++ [(b, ⟨some r', I.hi⟩)] ∧
    t'.baseCount + 1 = t.baseCount := by
  induction t generalizing I t' with
  | base _ => simp [extractRightmost] at hext
  | route r l rt _ ihr =>
    obtain ⟨hr, hl, hrt⟩ := hwo
    cases rt with
    | base b₀ =>
      simp only [extractRightmost, Option.some.injEq, Prod.mk.injEq] at hext
      obtain ⟨rfl, rfl, rfl⟩ := hext
      refine ⟨hr, hl, rfl, by simp⟩
    | route rr rl rrt =>
      simp only [extractRightmost, Option.map_eq_some_iff] at hext
      obtain ⟨⟨b₀, r₀, rt'⟩, hrt_ext, hmk⟩ := hext
      simp only [Prod.mk.injEq] at hmk
      obtain ⟨rfl, rfl, rfl⟩ := hmk
      obtain ⟨hr'_in, hrt'_wo, hrt_int, hrt'_cnt⟩ := ihr hrt hrt_ext
      have hr'_I : I.strictContains r₀ :=
        ⟨fun lo hlo ↦ (hr.1 lo hlo).trans (hr'_in.1 r rfl), hr'_in.2⟩
      have hr_in' : (KeyInterval.mk I.lo (some r₀)).strictContains r :=
        ⟨hr.1, fun u hu ↦ by injection hu with h; subst h; exact hr'_in.1 r rfl⟩
      refine ⟨hr'_I, ⟨hr_in', hl, hrt'_wo⟩, ?_, ?_⟩
      · change l.baseIntervals (I.leftHalf r) ++
          (RoutingTree.route rr rl rrt).baseIntervals (I.rightHalf r) =
          (l.baseIntervals ⟨I.lo, some r⟩ ++ rt'.baseIntervals ⟨some r, some r₀⟩) ++
            [(b₀, ⟨some r₀, I.hi⟩)]
        rw [hrt_int, List.append_assoc]
        rfl
      · simp only [baseCount_route] at hrt'_cnt ⊢
        omega

/-- General binary-tree low-contention join relation (Section 2, lines 109 and 112, Fig. 2c):
merges adjacent base nodes `b₁` and `b₂` (whether direct siblings or leaf + neighbor leaf of the
sibling routing subtree) into a single fresh base node `bNew`, updating the parent routing node. -/
inductive RoutingJoin (b₁ b₂ bNew : B) : RoutingTree K B → RoutingTree K B → Prop where
  /-- Direct sibling join: `.route r (.base b₁) (.base b₂) ↦ .base bNew`. -/
  | sibling (r : K) :
      RoutingJoin b₁ b₂ bNew (.route r (.base b₁) (.base b₂)) (.base bNew)
  /-- Left-child leaf `b₁` joined with leftmost base node `b₂` of right subtree `R` (Fig. 2c). -/
  | leftLeaf (r r' : K) (R R' : RoutingTree K B)
      (hext : extractLeftmost R = some (b₂, r', R')) :
      RoutingJoin b₁ b₂ bNew (.route r (.base b₁) R) (.route r' (.base bNew) R')
  /-- Right-child leaf `b₂` joined with rightmost base node `b₁` of left subtree `L`. -/
  | rightLeaf (r r' : K) (L L' : RoutingTree K B)
      (hext : extractRightmost L = some (b₁, r', L')) :
      RoutingJoin b₁ b₂ bNew (.route r L (.base b₂)) (.route r' L' (.base bNew))
  /-- Join inside the left subtree of a routing node. -/
  | goLeft (r : K) {L L' : RoutingTree K B} (R : RoutingTree K B)
      (h : RoutingJoin b₁ b₂ bNew L L') :
      RoutingJoin b₁ b₂ bNew (.route r L R) (.route r L' R)
  /-- Join inside the right subtree of a routing node. -/
  | goRight (r : K) (L : RoutingTree K B) {R R' : RoutingTree K B}
      (h : RoutingJoin b₁ b₂ bNew R R') :
      RoutingJoin b₁ b₂ bNew (.route r L R) (.route r L R')

/-- Structural specification of low-contention `RoutingJoin`: preserves `WellOrdered`, replaces
the adjacent pair `[(b₁, I₁), (b₂, I₂)]` in `baseIntervals` with `[(bNew, ⟨I₁.lo, I₂.hi⟩)]`
without changing any other base node's interval, and decreases `baseCount` by `1`. -/
theorem RoutingJoin.spec [LinearOrder K] {b₁ b₂ bNew : B} {I : KeyInterval K}
    {t t' : RoutingTree K B} (hwo : t.WellOrdered I) (hj : RoutingJoin b₁ b₂ bNew t t') :
    t'.WellOrdered I ∧
    t'.baseCount + 1 = t.baseCount ∧
    ∃ (pre suf : List (B × KeyInterval K)) (I₁ I₂ : KeyInterval K) (s : K),
      I₁.hi = some s ∧ I₂.lo = some s ∧
      t.baseIntervals I = pre ++ [(b₁, I₁), (b₂, I₂)] ++ suf ∧
      t'.baseIntervals I = pre ++ [(bNew, ⟨I₁.lo, I₂.hi⟩)] ++ suf := by
  induction hj generalizing I with
  | sibling r =>
    obtain ⟨hr, hl, hrt⟩ := hwo
    have hwfI : I.WellFormed := fun l u hlI huI ↦ (hr.1 l hlI).trans (hr.2 u huI)
    refine ⟨hwfI, rfl, [], [], I.leftHalf r, I.rightHalf r, r, rfl, rfl, ?_, ?_⟩
    · simp [baseIntervals]
    · simp [baseIntervals, KeyInterval.leftHalf, KeyInterval.rightHalf]
  | leftLeaf r r' R R' hext =>
    obtain ⟨hr, _, hR⟩ := hwo
    obtain ⟨hr'_R, hR'_wo, hR_int, hR'_cnt⟩ := extractLeftmost_spec hR hext
    have hr'_I : I.strictContains r' :=
      ⟨fun l hl ↦ (hr.1 l hl).trans (hr'_R.1 r rfl), hr'_R.2⟩
    refine ⟨⟨hr'_I, KeyInterval.wellFormed_leftHalf hr'_I, hR'_wo⟩, by simp; omega,
      [], R'.baseIntervals ⟨some r', I.hi⟩, I.leftHalf r, ⟨some r, some r'⟩, r, rfl, rfl, ?_, ?_⟩
    · simp only [baseIntervals]
      rw [hR_int]
      rfl
    · simp [baseIntervals, KeyInterval.leftHalf, KeyInterval.rightHalf]
  | rightLeaf r r' L L' hext =>
    obtain ⟨hr, hL, _⟩ := hwo
    obtain ⟨hr'_L, hL'_wo, hL_int, hL'_cnt⟩ := extractRightmost_spec hL hext
    have hr'_I : I.strictContains r' :=
      ⟨hr'_L.1, fun u hu ↦ (hr'_L.2 r rfl).trans (hr.2 u hu)⟩
    refine ⟨⟨hr'_I, hL'_wo, KeyInterval.wellFormed_rightHalf hr'_I⟩, by simp; omega,
      L'.baseIntervals ⟨I.lo, some r'⟩, [], ⟨some r', some r⟩, I.rightHalf r, r, rfl, rfl, ?_, ?_⟩
    · simp only [baseIntervals]
      rw [hL_int, List.append_assoc, List.append_nil]
      rfl
    · simp [baseIntervals, KeyInterval.leftHalf, KeyInterval.rightHalf]
  | goLeft r R _ ih =>
    obtain ⟨hr, hL, hR⟩ := hwo
    obtain ⟨hL'_wo, hcnt, pre, suf, I₁, I₂, s, h1, h2, hL_eq, hL'_eq⟩ := ih hL
    refine ⟨⟨hr, hL'_wo, hR⟩, by simp; omega,
      pre, suf ++ R.baseIntervals (I.rightHalf r), I₁, I₂, s, h1, h2, ?_, ?_⟩
    · simp [baseIntervals, hL_eq, List.append_assoc]
    · simp [baseIntervals, hL'_eq, List.append_assoc]
  | goRight r L _ ih =>
    obtain ⟨hr, hL, hR⟩ := hwo
    obtain ⟨hR'_wo, hcnt, pre, suf, I₁, I₂, s, h1, h2, hR_eq, hR'_eq⟩ := ih hR
    refine ⟨⟨hr, hL, hR'_wo⟩, by simp; omega,
      L.baseIntervals (I.leftHalf r) ++ pre, suf, I₁, I₂, s, h1, h2, ?_, ?_⟩
    · simp [baseIntervals, hR_eq, List.append_assoc]
    · simp [baseIntervals, hR'_eq, List.append_assoc]

/-- Low-contention `RoutingJoin` preserves `logicalMap` identically (Section 2, line 109). -/
theorem logicalMap_joinAdjacent [LinearOrder K] {b₁ b₂ bNew : B} {t t' : RoutingTree K B}
    {baseMap baseMap' : B → OrderedMap K V}
    (hwo : t.WellOrdered KeyInterval.univ) (hj : RoutingJoin b₁ b₂ bNew t t')
    (hnew : baseMap' bNew = (baseMap b₁).union (baseMap b₂))
    (hother : ∀ x J, (x, J) ∈ t.baseIntervals KeyInterval.univ → x ≠ b₁ → x ≠ b₂ →
      baseMap' x = baseMap x)
    (hnodup : ((t.baseIntervals KeyInterval.univ).map Prod.fst).Nodup) :
    t'.logicalMap baseMap' = t.logicalMap baseMap := by
  obtain ⟨_, _, pre, suf, I₁, I₂, _, _, _, ht, ht'⟩ := hj.spec hwo
  have hpre_ne : ∀ p ∈ pre, p.1 ≠ b₁ ∧ p.1 ≠ b₂ := fun p hp ↦ by
    rw [ht, List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_nil] at hnodup
    have hdisj := (List.nodup_append.mp (List.nodup_append.mp hnodup).1).2.2
    exact ⟨fun h1 ↦ hdisj p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) b₁ (by simp) h1,
      fun h2 ↦ hdisj p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) b₂ (by simp) h2⟩
  have hsuf_ne : ∀ p ∈ suf, p.1 ≠ b₁ ∧ p.1 ≠ b₂ := fun p hp ↦ by
    rw [ht, List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_nil] at hnodup
    have hdisj := (List.nodup_append.mp hnodup).2.2
    exact ⟨fun h1 ↦ hdisj b₁ (by simp) p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) h1.symm,
      fun h2 ↦ hdisj b₂ (by simp) p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) h2.symm⟩
  have hfold_eq : ∀ (xs : List (B × KeyInterval K)),
      (∀ p ∈ xs, baseMap' p.1 = baseMap p.1) →
      foldBaseMaps baseMap' xs = foldBaseMaps baseMap xs := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      simp [foldBaseMaps, hxs a List.mem_cons_self, ih fun p hp ↦ hxs p (List.mem_cons_of_mem a hp)]
  have hpre_eq : foldBaseMaps baseMap' pre = foldBaseMaps baseMap pre :=
    hfold_eq pre fun p hp ↦
      hother p.1 p.2 (by rw [ht]; exact List.mem_append_left _ (List.mem_append_left _ hp))
        (hpre_ne p hp).1 (hpre_ne p hp).2
  have hsuf_eq : foldBaseMaps baseMap' suf = foldBaseMaps baseMap suf :=
    hfold_eq suf fun p hp ↦
      hother p.1 p.2 (by rw [ht]; exact List.mem_append_right _ hp)
        (hsuf_ne p hp).1 (hsuf_ne p hp).2
  unfold logicalMap
  rw [ht, ht', foldBaseMaps_append, foldBaseMaps_append, foldBaseMaps_append, foldBaseMaps_append,
    hpre_eq, hsuf_eq]
  simp [foldBaseMaps, hnew, OrderedMap.union_assoc]

end RoutingTree

/-! ### Contention statistics counter & range-query heuristic (Section 2 L107, Section 4 L164) -/

/-- Contention adaptation parameters for a CA tree (Section 2, lines 107–109; Section 4,
lines 164–169 of `arXiv:1709.00722`). -/
structure ContentionParams where
  /-- Threshold triggering high-contention base-node split. -/
  highThreshold : ℤ
  /-- Threshold triggering low-contention base-node join (`lowThreshold < highThreshold`). -/
  lowThreshold : ℤ
  /-- Value subtracted from each accessed base node's statistics counter when a range query spans
  more than one base node (`1` in original CA tree, `100` in Section 4 optimized CA tree). -/
  rangeQueryDecrement : ℕ
  /-- Positivity of the range-query decrement step. -/
  rangeQueryDecrement_pos : 0 < rangeQueryDecrement

/-- Range-query heuristic decrement in original CA trees (`Δ = 1`, Section 4, line 168). -/
def originalCATreeParams (lo hi : ℤ) : ContentionParams where
  highThreshold := hi
  lowThreshold := lo
  rangeQueryDecrement := 1
  rangeQueryDecrement_pos := by decide

/-- Range-query heuristic decrement in the optimized immutable-data CA tree (`Δ = 100`,
Section 4, line 168 of `arXiv:1709.00722`). -/
def optimizedCATreeParams (lo hi : ℤ) : ContentionParams where
  highThreshold := hi
  lowThreshold := lo
  rangeQueryDecrement := 100
  rangeQueryDecrement_pos := by decide

/-- Update a base node's contention statistics counter upon acquiring a lock (increment on wait,
decrement when no waiting was required; Section 2, line 107). -/
def updateStatsOnLock (stats : ℤ) (waited : Bool) : ℤ :=
  if waited then stats + 1 else stats - 1

/-- Update a base node's contention statistics counter upon a range query spanning `numBaseNodes`
base nodes: decrement by `params.rangeQueryDecrement` if `numBaseNodes > 1` (Section 4,
lines 164–169). -/
def updateStatsOnRangeQuery (params : ContentionParams) (stats : ℤ) (numBaseNodes : ℕ) : ℤ :=
  if 1 < numBaseNodes then stats - (params.rangeQueryDecrement : ℤ) else stats

/-- Number of multi-base-node range queries needed to reduce a base node's contention counter from
`stats` down to at most `params.lowThreshold` (assuming no intervening contended updates). -/
def rangeQueriesToJoinThreshold (params : ContentionParams) (stats : ℤ) : ℕ :=
  if stats ≤ params.lowThreshold then 0
  else ((stats - params.lowThreshold).toNat + params.rangeQueryDecrement - 1) /
    params.rangeQueryDecrement

/-- Applying `k = rangeQueriesToJoinThreshold params stats` multi-base-node range queries reduces
the contention counter to `≤ params.lowThreshold` (and no fewer queries suffice). -/
theorem rangeQueriesToJoinThreshold_spec (params : ContentionParams) (stats : ℤ) :
    let k := rangeQueriesToJoinThreshold params stats
    stats - (k : ℤ) * (params.rangeQueryDecrement : ℤ) ≤ params.lowThreshold ∧
    ∀ m : ℕ, m < k → params.lowThreshold < stats - (m : ℤ) * (params.rangeQueryDecrement : ℤ) := by
  intro k
  dsimp only [k, rangeQueriesToJoinThreshold]
  have hpos : 0 < params.rangeQueryDecrement := params.rangeQueryDecrement_pos
  split_ifs with hle
  · exact ⟨by simpa using hle, fun m hm ↦ by omega⟩
  · set d : ℕ := (stats - params.lowThreshold).toNat
    have hd_pos : 0 < d := by omega
    have hd_eq : (d : ℤ) = stats - params.lowThreshold := by omega
    have hq_ge : d ≤ ((d + params.rangeQueryDecrement - 1) / params.rangeQueryDecrement) *
        params.rangeQueryDecrement := by
      have hdiv := Nat.div_add_mod (d + params.rangeQueryDecrement - 1) params.rangeQueryDecrement
      have hmod := Nat.mod_lt (d + params.rangeQueryDecrement - 1) hpos
      have hmul : params.rangeQueryDecrement *
          ((d + params.rangeQueryDecrement - 1) / params.rangeQueryDecrement) =
          ((d + params.rangeQueryDecrement - 1) / params.rangeQueryDecrement) *
          params.rangeQueryDecrement := Nat.mul_comm _ _
      omega
    constructor
    · have : (d : ℤ) ≤
          (((d + params.rangeQueryDecrement - 1) / params.rangeQueryDecrement : ℕ) : ℤ) *
            (params.rangeQueryDecrement : ℤ) := by exact_mod_cast hq_ge
      omega
    · intro m hm
      have hlt_q : m + 1 ≤ (d + params.rangeQueryDecrement - 1) / params.rangeQueryDecrement := hm
      have hmul_le : m * params.rangeQueryDecrement < d := by
        have h1 : (m + 1) * params.rangeQueryDecrement ≤ d + params.rangeQueryDecrement - 1 := by
          calc (m + 1) * params.rangeQueryDecrement
              ≤ ((d + params.rangeQueryDecrement - 1) / params.rangeQueryDecrement) *
                  params.rangeQueryDecrement := Nat.mul_le_mul_right _ hlt_q
            _ ≤ d + params.rangeQueryDecrement - 1 := Nat.div_mul_le_self _ _
        have h2 : (m + 1) * params.rangeQueryDecrement =
            m * params.rangeQueryDecrement + params.rangeQueryDecrement := Nat.succ_mul _ _
        omega
      have hmul_int : (m : ℤ) * (params.rangeQueryDecrement : ℤ) < (d : ℤ) := by
        exact_mod_cast hmul_le
      omega

/-- **Faster Join Adaptation with Decrement 100 vs. 1** (Section 4, lines 167–168 of
`arXiv:1709.00722`): whenever a base node's statistics counter exceeds `lowThreshold` by at least
`2`, the optimized CA tree heuristic (`Δ = 100`) reaches the low-contention join threshold in
strictly fewer multi-base-node range queries than the original CA tree heuristic (`Δ = 1`). -/
theorem optimized_rangeQuery_faster_join_adaptation (lo hi stats : ℤ)
    (hgap : lo + 2 ≤ stats) :
    rangeQueriesToJoinThreshold (optimizedCATreeParams lo hi) stats <
      rangeQueriesToJoinThreshold (originalCATreeParams lo hi) stats := by
  simp only [rangeQueriesToJoinThreshold, optimizedCATreeParams, originalCATreeParams]
  have hnot : ¬ stats ≤ lo := by omega
  simp only [hnot, ↓reduceIte]
  have hd : 2 ≤ (stats - lo).toNat := by omega
  omega

end Papers.arxiv_1709_00722
