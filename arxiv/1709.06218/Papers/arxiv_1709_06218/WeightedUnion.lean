module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delfosse, Naomi H. Nickerson,
   "Almost-linear time decoding algorithm for topological codes", arXiv:1709.06218,
   https://arxiv.org/abs/1709.06218, DOI: https://doi.org/10.22331/q-2021-12-02-595. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.DisjointSet.Tarjan
public import Papers.arxiv_1709_06218.Theorem1

import Mathlib.Data.Nat.Log

/-!
# Section 4 Data-Structure Primitives: Weighted Union, Support Table, Boundary Lists, and Tarjan UF

This module formalizes the Section 4 (`main.tex:502-643`) data-structure building blocks of
Nicolas Delfosse and Naomi H. Nickerson, *"Almost-linear time decoding algorithm for topological
codes"* (`arXiv:1709.06218`):

## Main definitions

* `Papers.arxiv_1709_06218.WeightedUnionTable`: flat look-up table with Weighted Union
  (`main.tex:502-511`) tracking exact per-vertex relabeling counts.
* `Papers.arxiv_1709_06218.SupportState` / `growSupportEdge` / `supportToHalfEdges`:
  the three-valued edge support table (`unoccupied`, `halfGrown origin`, `grown`,
  `main.tex:562-571`).
* `Papers.arxiv_1709_06218.BList`: boundary-list representation supporting `O(1)` splice
  (`BList.append`) and linear flattening (`BList.toList`).
* `Papers.arxiv_1709_06218.ufFind` / `ufUnion`: root-returning `Find` and `Union` wrappers over
  `Cslib.DataStructure.DisjointSet.UnionFind.step` (`Batteries.UnionFind` with path compression
  and union-by-rank).

## Main results

* `WeightedUnionTable.relabels_le_log`, `WeightedUnionTable.totalRelabels_le`: every vertex is
  relabeled at most `Nat.log 2 n` times, giving `O(n log n)` total relabeling work.
* `GraphCSSCode.supportToHalfEdges_growVerticesSupport_eq_syncGrowStep`: under
  `BipartiteFrontier`, growing incident edges of all odd-cluster vertices matches `syncGrowStep`
  exactly.
* `ufFind_spec`, `ufUnion_spec`: exact `Rep`, `rootD`, and single-step Tarjan potential bounds
  inherited directly from `Cslib.DataStructure.DisjointSet.UnionFind.tarjanUniformAmortized`.
-/

public section

namespace Papers.arxiv_1709_06218

open Cslib.DataStructure Cslib.DataStructure.DisjointSet

/-! ### Section 4.1: Weighted Union `O(n log n)` Relabeling Bound (`main.tex:502-511`) -/

/-- Flat look-up table state for Weighted Union (`main.tex:502-511`), recording each vertex's
current cluster label, component sizes, and exact relabeling count. -/
@[ext]
structure WeightedUnionTable (n : ℕ) where
  /-- Current cluster label `Find(v)` of each vertex `v`. -/
  label : Fin n → Fin n
  /-- Stored size of the cluster indexed by each label. -/
  compSize : Fin n → ℕ
  /-- Cumulative number of times vertex `v`'s label has been updated. -/
  relabels : Fin n → ℕ

namespace WeightedUnionTable

/-- Invariant for `WeightedUnionTable`: `compSize (label v)` equals the cardinality of `v`'s
cluster, and each relabeling at least doubles the cluster size (`2 ^ relabels v ≤ compSize`). -/
structure Valid {n : ℕ} (t : WeightedUnionTable n) : Prop where
  /-- Stored size matches actual fiber cardinality for every active label. -/
  size_eq : ∀ v : Fin n,
    t.compSize (t.label v) = (Finset.univ.filter fun w ↦ t.label w = t.label v).card
  /-- Each time `v` is relabeled, its component size at least doubles. -/
  two_pow_le : ∀ v : Fin n, 2 ^ t.relabels v ≤ t.compSize (t.label v)

/-- Initial singleton table: each vertex has its own label, size `1`, and `0` relabels. -/
def init (n : ℕ) : WeightedUnionTable n where
  label := id
  compSize := fun _ => 1
  relabels := fun _ => 0

/-- The initial singleton table is valid. -/
theorem valid_init (n : ℕ) : (init n).Valid where
  size_eq v := by
    have hfilt : (Finset.univ.filter fun w : Fin n ↦ w = v) = {v} := by
      ext w; simp
    change 1 = (Finset.univ.filter fun w : Fin n ↦ w = v).card
    rw [hfilt, Finset.card_singleton]
  two_pow_le v := by simp [init]

/-- One Weighted Union merge of `x` and `y`: if `label x ≠ label y`, relabels all vertices of the
smaller component to the label of the larger component and increments their relabel counters. -/
def merge {n : ℕ} (t : WeightedUnionTable n) (x y : Fin n) : WeightedUnionTable n :=
  let lx := t.label x
  let ly := t.label y
  if lx = ly then
    t
  else
    let (small, large) := if t.compSize lx ≤ t.compSize ly then (lx, ly) else (ly, lx)
    { label := fun v => if t.label v = small then large else t.label v
      compSize := fun l => if l = large then t.compSize lx + t.compSize ly else t.compSize l
      relabels := fun v => if t.label v = small then t.relabels v + 1 else t.relabels v }

/-- Weighted Union preserves validity (each moved vertex's component size at least doubles). -/
theorem Valid.merge {n : ℕ} {t : WeightedUnionTable n} (ht : t.Valid) (x y : Fin n) :
    (t.merge x y).Valid := by
  unfold WeightedUnionTable.merge
  dsimp only
  split_ifs with hxy hle
  · exact ht
  · have hne : t.label x ≠ t.label y := hxy
    have hdisj : Disjoint (Finset.univ.filter fun w ↦ t.label w = t.label x)
        (Finset.univ.filter fun w ↦ t.label w = t.label y) := by
      refine Finset.disjoint_left.mpr fun w h1 h2 => hne ?_
      exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
    have hmerged_card : (Finset.univ.filter fun w : Fin n ↦
        (if t.label w = t.label x then t.label y else t.label w) = t.label y).card =
        t.compSize (t.label x) + t.compSize (t.label y) := by
      have hunion : (Finset.univ.filter fun w : Fin n ↦
          (if t.label w = t.label x then t.label y else t.label w) = t.label y) =
          (Finset.univ.filter fun w ↦ t.label w = t.label x) ∪
          (Finset.univ.filter fun w ↦ t.label w = t.label y) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        split_ifs with hwx
        · simp [hwx]
        · simp [hwx]
      rw [hunion, Finset.card_union_of_disjoint hdisj, ← ht.size_eq x, ← ht.size_eq y]
    refine ⟨fun v => ?_, fun v => ?_⟩
    · by_cases hvx : t.label v = t.label x
      · simp only [hvx, ↓reduceIte, hmerged_card]
      · by_cases hvy : t.label v = t.label y
        · simp only [hvy, hne.symm, ↓reduceIte, hmerged_card]
        · simp only [hvx, hvy, ↓reduceIte]
          have hfilt_eq : (Finset.univ.filter fun w : Fin n ↦
              (if t.label w = t.label x then t.label y else t.label w) = t.label v) =
              Finset.univ.filter fun w ↦ t.label w = t.label v := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hwx
            · exact iff_of_false (Ne.symm hvy) (fun h => hvx (hwx.symm.trans h).symm)
            · rfl
          rw [hfilt_eq]
          exact ht.size_eq v
    · by_cases hvx : t.label v = t.label x
      · simp only [hvx, ↓reduceIte, pow_succ]
        have h1 : 2 ^ t.relabels v ≤ t.compSize (t.label x) := hvx ▸ ht.two_pow_le v
        omega
      · by_cases hvy : t.label v = t.label y
        · simp only [hvy, hne.symm, ↓reduceIte]
          have h1 : 2 ^ t.relabels v ≤ t.compSize (t.label y) := hvy ▸ ht.two_pow_le v
          omega
        · simp only [hvx, hvy, ↓reduceIte]
          exact ht.two_pow_le v
  · have hne : t.label x ≠ t.label y := hxy
    have hlt : t.compSize (t.label y) < t.compSize (t.label x) := Nat.lt_of_not_ge hle
    have hdisj : Disjoint (Finset.univ.filter fun w ↦ t.label w = t.label y)
        (Finset.univ.filter fun w ↦ t.label w = t.label x) := by
      refine Finset.disjoint_left.mpr fun w h1 h2 => hne ?_
      exact (Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h1).2
    have hmerged_card : (Finset.univ.filter fun w : Fin n ↦
        (if t.label w = t.label y then t.label x else t.label w) = t.label x).card =
        t.compSize (t.label x) + t.compSize (t.label y) := by
      have hunion : (Finset.univ.filter fun w : Fin n ↦
          (if t.label w = t.label y then t.label x else t.label w) = t.label x) =
          (Finset.univ.filter fun w ↦ t.label w = t.label y) ∪
          (Finset.univ.filter fun w ↦ t.label w = t.label x) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        split_ifs with hwy
        · simp [hwy]
        · simp [hwy]
      rw [hunion, Finset.card_union_of_disjoint hdisj, ← ht.size_eq x, ← ht.size_eq y, Nat.add_comm]
    refine ⟨fun v => ?_, fun v => ?_⟩
    · by_cases hvy : t.label v = t.label y
      · simp only [hvy, ↓reduceIte, hmerged_card]
      · by_cases hvx : t.label v = t.label x
        · simp only [hvx, hne, ↓reduceIte, hmerged_card]
        · simp only [hvy, hvx, ↓reduceIte]
          have hfilt_eq : (Finset.univ.filter fun w : Fin n ↦
              (if t.label w = t.label y then t.label x else t.label w) = t.label v) =
              Finset.univ.filter fun w ↦ t.label w = t.label v := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hwy
            · exact iff_of_false (Ne.symm hvx) (fun h => hvy (hwy.symm.trans h).symm)
            · rfl
          rw [hfilt_eq]
          exact ht.size_eq v
    · by_cases hvy : t.label v = t.label y
      · simp only [hvy, ↓reduceIte, pow_succ]
        have h1 : 2 ^ t.relabels v ≤ t.compSize (t.label y) := hvy ▸ ht.two_pow_le v
        omega
      · by_cases hvx : t.label v = t.label x
        · simp only [hvx, hne, ↓reduceIte]
          have h1 : 2 ^ t.relabels v ≤ t.compSize (t.label x) := hvx ▸ ht.two_pow_le v
          omega
        · simp only [hvy, hvx, ↓reduceIte]
          exact ht.two_pow_le v

/-- Applying any sequence of Weighted Union merges preserves validity. -/
theorem valid_foldl_merge (n : ℕ) (ops : List (Fin n × Fin n)) :
    (ops.foldl (fun t p => t.merge p.1 p.2) (init n)).Valid := by
  suffices ∀ (t : WeightedUnionTable n), t.Valid →
      (ops.foldl (fun s p => s.merge p.1 p.2) t).Valid from
    this (init n) (valid_init n)
  induction ops with
  | nil => exact fun _ ht => ht
  | cons p ops ih => exact fun t ht => ih (t.merge p.1 p.2) (ht.merge p.1 p.2)

/-- Every vertex is relabeled at most `Nat.log 2 n` times under Weighted Union
(`main.tex:506-508`). -/
theorem Valid.relabels_le_log {n : ℕ} {t : WeightedUnionTable n} (ht : t.Valid) (v : Fin n) :
    t.relabels v ≤ Nat.log 2 n := by
  have hle_n : 2 ^ t.relabels v ≤ n := by
    calc 2 ^ t.relabels v ≤ t.compSize (t.label v) := ht.two_pow_le v
      _ = (Finset.univ.filter fun w ↦ t.label w = t.label v).card := ht.size_eq v
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := by simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (Fin.pos v).ne'
  exact (Nat.le_log_iff_pow_le (by decide) hn_pos.ne').mpr hle_n

/-- Total relabeling cost across any sequence of Weighted Union operations is at most
`n * Nat.log 2 n` (`O(n log n)`, `main.tex:508`). -/
theorem totalRelabels_le (n : ℕ) (ops : List (Fin n × Fin n)) :
    let t := ops.foldl (fun s p => s.merge p.1 p.2) (init n)
    ∑ v : Fin n, t.relabels v ≤ n * Nat.log 2 n := by
  dsimp only
  have hv := valid_foldl_merge n ops
  calc ∑ v : Fin n, (ops.foldl (fun s p => s.merge p.1 p.2) (init n)).relabels v
      ≤ ∑ _v : Fin n, Nat.log 2 n := Finset.sum_le_sum fun v _ => hv.relabels_le_log v
    _ = n * Nat.log 2 n := by simp

end WeightedUnionTable

/-! ### Edge Support Table (`main.tex:562-571`) and Exact Equivalence with `syncGrowStep` -/

/-- Three-valued edge support state (`main.tex:565-568`): each edge is `unoccupied`, `halfGrown`
from a stored vertex `origin`, or fully `grown`. -/
inductive SupportState (V : Type*)
  /-- Neither half-edge has been grown. -/
  | unoccupied
  /-- One half-edge (starting at `origin`) has been grown. -/
  | halfGrown (origin : V)
  /-- Both half-edges have been grown (edge is in the erasure). -/
  | grown
deriving DecidableEq

/-- Monotone growth progress of a `SupportState` (`0`, `1`, or `2` grown half-edges). -/
def SupportState.progress {V : Type*} : SupportState V → ℕ
  | .unoccupied => 0
  | .halfGrown _ => 1
  | .grown => 2

@[simp] theorem SupportState.progress_unoccupied {V : Type*} :
    (SupportState.unoccupied : SupportState V).progress = 0 := by rfl

@[simp] theorem SupportState.progress_halfGrown {V : Type*} (u : V) :
    (SupportState.halfGrown u).progress = 1 := by rfl

@[simp] theorem SupportState.progress_grown {V : Type*} :
    (SupportState.grown : SupportState V).progress = 2 := by rfl

theorem SupportState.progress_le_two {V : Type*} (st : SupportState V) :
    st.progress ≤ 2 := by
  cases st <;> simp

/-- Advance an edge's `SupportState` by one half-edge from vertex `u`, returning the updated state
and a `Bool` indicating whether the edge just became newly `.grown` (a fusion edge). -/
def growSupportEdge {V : Type*} (st : SupportState V) (u : V) : SupportState V × Bool :=
  match st with
  | .unoccupied => (.halfGrown u, false)
  | .halfGrown _ => (.grown, true)
  | .grown => (.grown, false)

theorem growSupportEdge_progress_le {V : Type*} (st : SupportState V) (u : V) :
    st.progress ≤ (growSupportEdge st u).1.progress := by
  cases st <;> simp [growSupportEdge, SupportState.progress]

theorem growSupportEdge_ne_unoccupied {V : Type*} (st : SupportState V) (u : V) :
    (growSupportEdge st u).1 ≠ .unoccupied := by
  cases st <;> simp [growSupportEdge]

theorem growSupportEdge_grown_of_ne_unoccupied {V : Type*} {st : SupportState V}
    (hne : st ≠ .unoccupied) (u : V) :
    (growSupportEdge st u).1 = .grown := by
  cases st with
  | unoccupied => exact False.elim (hne rfl)
  | halfGrown _ => rfl
  | grown => rfl

theorem growSupportEdge_snd_iff {V : Type*} (st : SupportState V) (u : V) :
    (growSupportEdge st u).2 = true ↔ st ≠ .grown ∧ (growSupportEdge st u).1 = .grown := by
  cases st <;> simp [growSupportEdge]

theorem SupportState.eq_grown_of_progress_ge_two {V : Type*} {st : SupportState V}
    (h : 2 ≤ st.progress) : st = .grown := by
  cases st with
  | unoccupied => simp [SupportState.progress] at h
  | halfGrown _ => simp [SupportState.progress] at h
  | grown => rfl

namespace GraphCSSCode

variable {V E F : Type*}

/-- Half-edge subset represented by a support table `sup : E → SupportState V`:
an edge in state `.grown` contributes both half-edges; `.halfGrown v` contributes the half-edge
at vertex `v`; `.unoccupied` contributes neither. -/
def supportToHalfEdges [Fintype V] [Fintype E] [DecidableEq V]
    (G : GraphCSSCode V E F) (sup : E → SupportState V) : Finset (HalfEdge G) :=
  Finset.univ.filter fun h : HalfEdge G ↦
    sup h.edge = .grown ∨ sup h.edge = .halfGrown h.vertex

theorem mem_supportToHalfEdges_iff [Fintype V] [Fintype E] [DecidableEq V]
    (G : GraphCSSCode V E F) (sup : E → SupportState V) (h : HalfEdge G) :
    h ∈ G.supportToHalfEdges sup ↔ sup h.edge = .grown ∨ sup h.edge = .halfGrown h.vertex := by
  change (h ∈ Finset.univ.filter fun h' : G.HalfEdge ↦
    sup h'.edge = .grown ∨ sup h'.edge = .halfGrown h'.vertex) ↔ _
  simp

/-- A support table `sup` is valid if whenever `sup e = .halfGrown v`, we have `v ∈ G.ends e`. -/
def ValidSupport (G : GraphCSSCode V E F) (sup : E → SupportState V) : Prop :=
  ∀ e v, sup e = .halfGrown v → v ∈ G.ends e

theorem ValidSupport.mem_ends {G : GraphCSSCode V E F} {sup : E → SupportState V}
    (hvalid : G.ValidSupport sup) {e : E} {v : V} (h : sup e = .halfGrown v) :
    v ∈ G.ends e :=
  hvalid e v h

theorem fullEdges_supportToHalfEdges [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (sup : E → SupportState V) :
    G.fullEdges (G.supportToHalfEdges sup) = Finset.univ.filter fun e : E ↦ sup e = .grown := by
  ext e
  rw [mem_fullEdges_iff, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, mem_supportToHalfEdges_iff]
  constructor
  · intro hall
    obtain ⟨u, v, huv, hend⟩ := G.exists_distinct_ends e
    have hu := hall u (hend ▸ Sym2.mem_mk_left u v)
    have hv := hall v (hend ▸ Sym2.mem_mk_right u v)
    rcases hu with hg | hgu
    · exact hg
    · rcases hv with hg | hgv
      · exact hg
      · rw [hgu] at hgv
        exact False.elim (huv (SupportState.halfGrown.inj hgv))
  · intro hg _ _
    exact Or.inl hg

/-- Initial support table for erasure `ε₀`: `.grown` on `ε₀`, `.unoccupied` elsewhere. -/
def initSupport [DecidableEq E] (ε₀ : Finset E) : E → SupportState V :=
  fun e => if e ∈ ε₀ then .grown else .unoccupied

theorem initSupport_eq_grown_iff [DecidableEq E] (ε₀ : Finset E) (e : E) :
    (initSupport (V := V) ε₀ e = .grown) ↔ e ∈ ε₀ := by
  simp only [initSupport]
  split_ifs with he <;> simp [he]

theorem validSupport_initSupport [DecidableEq E] (G : GraphCSSCode V E F) (ε₀ : Finset E) :
    G.ValidSupport (initSupport (V := V) ε₀) := by
  change ∀ e v, initSupport (V := V) ε₀ e = .halfGrown v → v ∈ G.ends e
  intro e v h
  simp only [initSupport] at h
  split_ifs at h

theorem supportToHalfEdges_initSupport [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (ε₀ : Finset E) :
    G.supportToHalfEdges (initSupport ε₀) = G.fullHalfEdges ε₀ := by
  ext h
  rw [G.mem_supportToHalfEdges_iff, G.mem_fullHalfEdges_iff]
  simp only [initSupport]
  split_ifs with he
  · simp [he]
  · simp [he]

/-- A vertex `v` is a boundary vertex with respect to `sup` (`main.tex:579-580`) iff at least one
incident edge `e` is not yet `.grown`. -/
def isBoundaryVertex [Fintype E] [DecidableEq V] (G : GraphCSSCode V E F)
    (sup : E → SupportState V) (v : V) : Bool :=
  (Finset.univ.filter fun e : E ↦ v ∈ G.ends e ∧ sup e ≠ .grown).Nonempty

theorem isBoundaryVertex_eq_true_iff [Fintype E] [DecidableEq V] (G : GraphCSSCode V E F)
    (sup : E → SupportState V) (v : V) :
    G.isBoundaryVertex sup v = true ↔ ∃ e : E, v ∈ G.ends e ∧ sup e ≠ .grown := by
  change decide (Finset.univ.filter fun e : E ↦ v ∈ G.ends e ∧ sup e ≠ .grown).Nonempty = true ↔ _
  simp [Finset.Nonempty]

/-- Under `G.supportToHalfEdges sup`, `clusterBoundarySize` counts the vertices in `x`'s cluster
satisfying `G.isBoundaryVertex sup v = true`. -/
theorem clusterBoundarySize_supportToHalfEdges [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (sup : E → SupportState V) (x : V ⊕ E)
    [DecidablePred fun v : V ↦
      (G.halfEdgeGraph (G.supportToHalfEdges sup)).Reachable x (.inl v) ∧
        G.isBoundaryVertex sup v = true] :
    G.clusterBoundarySize (G.supportToHalfEdges sup) x =
      (Finset.univ.filter fun v : V ↦
        (G.halfEdgeGraph (G.supportToHalfEdges sup)).Reachable x (.inl v) ∧
          G.isBoundaryVertex sup v = true).card := by
  refine G.clusterBoundarySize_eq_card_of_iff _ x _ fun v => ?_
  simp [fullEdges_supportToHalfEdges, isBoundaryVertex_eq_true_iff]

/-- Update a support table along a list of active vertices `vs`, returning the new support table
and the list of newly `.grown` fusion edges. -/
def growVerticesSupport [DecidableEq E]
    (incEdges : V → List E) (sup : E → SupportState V) (vs : List V) :
    (E → SupportState V) × List E :=
  vs.foldl (fun acc u =>
    (incEdges u).foldl (fun (supCur, fus) e =>
      let (st', becameGrown) := growSupportEdge (supCur e) u
      let supNext := Function.update supCur e st'
      (supNext, if becameGrown then e :: fus else fus)) acc) (sup, [])

/-- Exact characterization of one inner vertex-growth fold over `es : List E`:
if `es` is `Nodup`, `e` is advanced once iff `e ∈ es`, and enters `fus` iff `e ∈ es` and
`sup e = .halfGrown _`. -/
private lemma foldl_growEdges_spec [DecidableEq E]
    (u : V) (es : List E) (hnd : es.Nodup) (sup : E → SupportState V) (fus : List E) :
    let res := es.foldl (fun (acc : (E → SupportState V) × List E) e =>
      let (st', becameGrown) := growSupportEdge (acc.1 e) u
      (Function.update acc.1 e st', if becameGrown then e :: acc.2 else acc.2)) (sup, fus)
    (∀ e : E, res.1 e = if e ∈ es then (growSupportEdge (sup e) u).1 else sup e) ∧
    (∀ e : E, e ∈ res.2 ↔ e ∈ fus ∨ (e ∈ es ∧ (growSupportEdge (sup e) u).2 = true)) := by
  induction es generalizing sup fus with
  | nil =>
    simp
  | cons a es ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    let st' := (growSupportEdge (sup a) u).1
    let bg := (growSupportEdge (sup a) u).2
    let sup1 := Function.update sup a st'
    let fus1 := if bg then a :: fus else fus
    obtain ⟨ih_sup, ih_fus⟩ := ih hnd.2 sup1 fus1
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [ih_sup e]
      by_cases hea : e = a
      · subst hea
        simp [hnd.1, sup1, st']
      · simp [hea, sup1]
    · rw [ih_fus e]
      by_cases hea : e = a
      · subst hea
        simp only [List.mem_cons, true_and, hnd.1, false_and, or_false, fus1, bg]
        split_ifs with hb <;> simp [hb]
      · simp only [List.mem_cons, hea, false_or, sup1, Function.update_of_ne hea, fus1]
        cases bg <;> simp [hea]

/-- Exact characterization of `growVerticesSupport`: when `vs` is `Nodup` and each `incEdges u` is
a `Nodup` list of all edges incident to `u`, every edge `e` with endpoints `u₁, u₂` is advanced by
`u₁` if `u₁ ∈ vs` and by `u₂` if `u₂ ∈ vs` (in list order), and enters the fusion list iff it
transitions from non-`.grown` to `.grown`. -/
theorem growVerticesSupport_spec [DecidableEq E]
    (G : GraphCSSCode V E F) (incEdges : V → List E)
    (hinc_nd : ∀ u, (incEdges u).Nodup)
    (hinc_mem : ∀ u e, e ∈ incEdges u ↔ u ∈ G.ends e)
    (sup : E → SupportState V) (hvalid : G.ValidSupport sup)
    (vs : List V) (hvs_nd : vs.Nodup) :
    let res := growVerticesSupport incEdges sup vs
    G.ValidSupport res.1 ∧
    (∀ e : E, (sup e).progress ≤ (res.1 e).progress) ∧
    (∀ e : E, ∀ u ∈ vs, u ∈ G.ends e → res.1 e ≠ .unoccupied) ∧
    (∀ e : E, sup e ≠ .unoccupied → (∃ u ∈ vs, u ∈ G.ends e) → res.1 e = .grown) ∧
    (∀ e : E, (∀ u ∈ vs, u ∉ G.ends e) → res.1 e = sup e) ∧
    (∀ e : E, (∃ u ∈ vs, u ∈ G.ends e) → sup e = .unoccupied →
      (∃ u₁ ∈ vs, ∃ u₂ ∈ vs, u₁ ≠ u₂ ∧ G.ends e = s(u₁, u₂)) → res.1 e = .grown) ∧
    (∀ e : E, ∀ u ∈ vs, u ∈ G.ends e → (∀ w ∈ vs, w ∈ G.ends e → w = u) →
      sup e = .unoccupied → res.1 e = .halfGrown u) ∧
    (∀ e : E, e ∈ res.2 ↔ sup e ≠ .grown ∧ res.1 e = .grown) ∧
    res.2.Nodup := by
  classical
  suffices hgen : ∀ (sup₀ : E → SupportState V) (fus₀ : List E),
      G.ValidSupport sup₀ →
      fus₀.Nodup →
      (∀ e ∈ fus₀, sup₀ e = .grown) →
      let res := vs.foldl (fun acc u =>
        (incEdges u).foldl (fun (supCur, fus) e =>
          let (st', becameGrown) := growSupportEdge (supCur e) u
          (Function.update supCur e st', if becameGrown then e :: fus else fus)) acc) (sup₀, fus₀)
      G.ValidSupport res.1 ∧
      (∀ e : E, (sup₀ e).progress ≤ (res.1 e).progress) ∧
      (∀ e : E, ∀ u ∈ vs, u ∈ G.ends e → res.1 e ≠ .unoccupied) ∧
      (∀ e : E, sup₀ e ≠ .unoccupied → (∃ u ∈ vs, u ∈ G.ends e) → res.1 e = .grown) ∧
      (∀ e : E, (∀ u ∈ vs, u ∉ G.ends e) → res.1 e = sup₀ e) ∧
      (∀ e : E, (∃ u ∈ vs, u ∈ G.ends e) → sup₀ e = .unoccupied →
        (∃ u₁ ∈ vs, ∃ u₂ ∈ vs, u₁ ≠ u₂ ∧ G.ends e = s(u₁, u₂)) → res.1 e = .grown) ∧
      (∀ e : E, ∀ u ∈ vs, u ∈ G.ends e → (∀ w ∈ vs, w ∈ G.ends e → w = u) →
        sup₀ e = .unoccupied → res.1 e = .halfGrown u) ∧
      (∀ e : E, e ∈ res.2 ↔ e ∈ fus₀ ∨ (sup₀ e ≠ .grown ∧ res.1 e = .grown)) ∧
      res.2.Nodup by
    simpa [growVerticesSupport] using hgen sup [] hvalid List.nodup_nil (fun _ h => by simp at h)
  induction vs with
  | nil =>
    intro sup₀ fus₀ hval hnd _
    refine ⟨hval, fun _ => le_rfl, fun _ _ h => by simp at h,
      fun _ _ ⟨_, h, _⟩ => by simp at h, fun _ _ => rfl,
      fun _ ⟨_, h, _⟩ _ _ => by simp at h, fun _ _ h => by simp at h,
      fun _ => by simp, hnd⟩
  | cons a vs ih =>
    intro sup₀ fus₀ hval hnd hfus_grown
    rw [List.nodup_cons] at hvs_nd
    simp only [List.foldl_cons]
    let step1 := (incEdges a).foldl (fun (acc : (E → SupportState V) × List E) e =>
      let (st', becameGrown) := growSupportEdge (acc.1 e) a
      (Function.update acc.1 e st', if becameGrown then e :: acc.2 else acc.2)) (sup₀, fus₀)
    obtain ⟨h1_sup, h1_fus⟩ := foldl_growEdges_spec a (incEdges a) (hinc_nd a) sup₀ fus₀
    have h1_val : G.ValidSupport step1.1 := by
      intro e v hv
      rw [h1_sup e] at hv
      split_ifs at hv with hmem
      · cases hse : sup₀ e with
        | unoccupied =>
          simp only [hse, growSupportEdge, SupportState.halfGrown.injEq] at hv
          subst hv
          exact (hinc_mem a e).mp hmem
        | halfGrown _ => simp [hse, growSupportEdge] at hv
        | grown => simp [hse, growSupportEdge] at hv
      · exact hval e v hv
    have h1_fus_grown : ∀ e ∈ step1.2, step1.1 e = .grown := by
      intro e he
      rcases (h1_fus e).mp he with h0 | ⟨hmem, hbg⟩
      · have hg := hfus_grown e h0
        rw [h1_sup e]; split_ifs <;> simp [hg, growSupportEdge]
      · rw [h1_sup e]
        simp only [hmem, ↓reduceIte]
        exact ((growSupportEdge_snd_iff (sup₀ e) a).mp hbg).2
    have h1_nd : step1.2.Nodup := by
      suffices ∀ (es : List E), es.Nodup → ∀ (s : E → SupportState V) (f : List E),
          f.Nodup → (∀ e ∈ f, s e = .grown) →
          (es.foldl (fun (acc : (E → SupportState V) × List E) e =>
            let (st', bg) := growSupportEdge (acc.1 e) a
            (Function.update acc.1 e st', if bg then e :: acc.2 else acc.2)) (s, f)).2.Nodup from
        this (incEdges a) (hinc_nd a) sup₀ fus₀ hnd hfus_grown
      intro es
      induction es with
      | nil => intro _ _ _ hf _; exact hf
      | cons e₀ es ih_es =>
        intro hes s f hf hfg
        rw [List.nodup_cons] at hes
        simp only [List.foldl_cons]
        apply ih_es hes.2
        · split_ifs with hbg
          · refine List.nodup_cons.mpr ⟨fun hm => ?_, hf⟩
            have hg := hfg e₀ hm
            rw [hg] at hbg
            simp [growSupportEdge] at hbg
          · exact hf
        · intro e he
          split_ifs at he with hbg
          · rcases List.mem_cons.mp he with rfl | htail
            · simp [((growSupportEdge_snd_iff (s e) a).mp hbg).2]
            · by_cases heq : e = e₀
              · subst heq; simp [((growSupportEdge_snd_iff (s e) a).mp hbg).2]
              · simp [heq, hfg e htail]
          · by_cases heq : e = e₀
            · subst heq; rw [hfg e he]; simp [growSupportEdge]
            · simp [heq, hfg e he]
    obtain ⟨hval', hprog', hne_unocc', hgrown_ne', huntouched', hboth', hsingle', hfus', hnd'⟩ :=
      ih hvs_nd.2 step1.1 step1.2 h1_val h1_nd h1_fus_grown
    have hprog1 : ∀ e, (sup₀ e).progress ≤ (step1.1 e).progress := by
      intro e
      rw [h1_sup e]
      split_ifs
      · exact growSupportEdge_progress_le _ _
      · exact le_rfl
    refine ⟨hval', fun e => (hprog1 e).trans (hprog' e), ?_, ?_, ?_, ?_, ?_, ?_, hnd'⟩
    · intro e u hu hue
      rcases List.mem_cons.mp hu with rfl | htail
      · have hne1 : step1.1 e ≠ .unoccupied := by
          have hmem : e ∈ incEdges u := (hinc_mem u e).mpr hue
          rw [h1_sup e]
          simp only [hmem, ↓reduceIte]
          exact growSupportEdge_ne_unoccupied _ _
        intro hun
        have hp := hprog' e
        rw [hun] at hp
        cases h1e : step1.1 e with
        | unoccupied => exact hne1 h1e
        | halfGrown _ => simp [h1e, SupportState.progress] at hp
        | grown => simp [h1e, SupportState.progress] at hp
      · exact hne_unocc' e u htail hue
    · intro e hne ⟨u, hu, hue⟩
      rcases List.mem_cons.mp hu with rfl | htail
      · have hg1 : step1.1 e = .grown := by
          have hmem : e ∈ incEdges u := (hinc_mem u e).mpr hue
          rw [h1_sup e]
          simp only [hmem, ↓reduceIte]
          exact growSupportEdge_grown_of_ne_unoccupied hne u
        exact SupportState.eq_grown_of_progress_ge_two
          (by simpa [hg1, SupportState.progress] using hprog' e)
      · have hne1 : step1.1 e ≠ .unoccupied := by
          intro hun
          have hp := hprog1 e
          rw [hun] at hp
          cases h0 : sup₀ e with
          | unoccupied => exact hne h0
          | halfGrown _ => simp [h0, SupportState.progress] at hp
          | grown => simp [h0, SupportState.progress] at hp
        exact hgrown_ne' e hne1 ⟨u, htail, hue⟩
    · intro e hno
      have ha_not : e ∉ incEdges a := fun hm => hno a List.mem_cons_self ((hinc_mem a e).mp hm)
      have h1_eq : step1.1 e = sup₀ e := by
        rw [h1_sup e]
        simp only [ha_not, ↓reduceIte]
      rw [huntouched' e (fun u hu => hno u (List.mem_cons_of_mem a hu)), h1_eq]
    · intro e _ hun ⟨u₁, hu₁, u₂, hu₂, hne12, hend⟩
      rcases List.mem_cons.mp hu₁ with rfl | hu₁'
      · have hu₂' : u₂ ∈ vs := (List.mem_cons.mp hu₂).resolve_left hne12.symm
        have hmem : e ∈ incEdges u₁ := (hinc_mem u₁ e).mpr (hend ▸ Sym2.mem_mk_left u₁ u₂)
        have hne1 : step1.1 e ≠ .unoccupied := by
          rw [h1_sup e]
          simp only [hmem, ↓reduceIte]
          exact growSupportEdge_ne_unoccupied _ _
        exact hgrown_ne' e hne1 ⟨u₂, hu₂', hend ▸ Sym2.mem_mk_right u₁ u₂⟩
      · rcases List.mem_cons.mp hu₂ with rfl | hu₂'
        · have hmem : e ∈ incEdges u₂ := (hinc_mem u₂ e).mpr (hend ▸ Sym2.mem_mk_right u₁ u₂)
          have hne1 : step1.1 e ≠ .unoccupied := by
            rw [h1_sup e]
            simp only [hmem, ↓reduceIte]
            exact growSupportEdge_ne_unoccupied _ _
          exact hgrown_ne' e hne1 ⟨u₁, hu₁', hend ▸ Sym2.mem_mk_left u₁ u₂⟩
        · have ha_not : e ∉ incEdges a := by
            intro hm
            have ha_in : a ∈ G.ends e := (hinc_mem a e).mp hm
            rw [hend, Sym2.mem_iff] at ha_in
            rcases ha_in with rfl | rfl
            · exact hvs_nd.1 hu₁'
            · exact hvs_nd.1 hu₂'
          have h1_un : step1.1 e = .unoccupied := by
            rw [h1_sup e]
            simp only [ha_not, ↓reduceIte, hun]
          exact hboth' e ⟨u₁, hu₁', hend ▸ Sym2.mem_mk_left u₁ u₂⟩ h1_un
            ⟨u₁, hu₁', u₂, hu₂', hne12, hend⟩
    · intro e u hu hue huniq hun
      rcases List.mem_cons.mp hu with rfl | hu'
      · have hno_vs : ∀ w ∈ vs, w ∉ G.ends e := fun w hw hwe =>
          hvs_nd.1 (huniq w (List.mem_cons_of_mem u hw) hwe ▸ hw)
        have hmem : e ∈ incEdges u := (hinc_mem u e).mpr hue
        rw [huntouched' e hno_vs, h1_sup e]
        simp only [hmem, ↓reduceIte, hun]
        rfl
      · have ha_not : e ∉ incEdges a := fun hm =>
          hvs_nd.1 (huniq a List.mem_cons_self ((hinc_mem a e).mp hm) ▸ hu')
        have h1_un : step1.1 e = .unoccupied := by
          rw [h1_sup e]
          simp only [ha_not, ↓reduceIte, hun]
        exact hsingle' e u hu' hue (fun w hw hwe => huniq w (List.mem_cons_of_mem a hw) hwe) h1_un
    · intro e
      rw [hfus' e, h1_fus e]
      constructor
      · rintro ((h0 | ⟨hmem, hbg⟩) | ⟨hne1, hg2⟩)
        · exact Or.inl h0
        · obtain ⟨hne0, hg1⟩ := (growSupportEdge_snd_iff (sup₀ e) a).mp hbg
          have hs1 : step1.1 e = .grown := by
            rw [h1_sup e]; simp only [hmem, ↓reduceIte, hg1]
          exact Or.inr ⟨hne0, SupportState.eq_grown_of_progress_ge_two
            (by simpa [hs1, SupportState.progress] using hprog' e)⟩
        · have hne0 : sup₀ e ≠ .grown := by
            intro hg0
            apply hne1
            rw [h1_sup e]; split_ifs <;> simp [hg0, growSupportEdge]
          exact Or.inr ⟨hne0, hg2⟩
      · rintro (h0 | ⟨hne0, hg2⟩)
        · exact Or.inl (Or.inl h0)
        · by_cases hg1 : step1.1 e = .grown
          · rw [h1_sup e] at hg1
            split_ifs at hg1 with hmem
            · exact Or.inl (Or.inr ⟨hmem, (growSupportEdge_snd_iff (sup₀ e) a).mpr ⟨hne0, hg1⟩⟩)
            · exact False.elim (hne0 hg1)
          · exact Or.inr ⟨hg1, hg2⟩

/-- **Exact Round-by-Round Equivalence (`Algorithm 2 ↔ Algorithm 1`)**: for any valid support
table `sup`, applying `growVerticesSupport` to a `Nodup` list `vs` of all boundary vertices of
odd clusters yields `G.syncGrowStep (G.supportToHalfEdges sup) σ` exactly! -/
theorem supportToHalfEdges_growVerticesSupport_eq_syncGrowStep [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    {G : GraphCSSCode V E F} (incEdges : V → List E)
    (hinc_nd : ∀ u, (incEdges u).Nodup)
    (hinc_mem : ∀ u e, e ∈ incEdges u ↔ u ∈ G.ends e)
    {sup : E → SupportState V} {σ : Finset V}
    (hvalid : G.ValidSupport sup)
    {vs : List V} (hvs_nd : vs.Nodup)
    (hvs_iff : ∀ u : V, u ∈ vs ↔
      Odd (G.clusterSyndrome (G.supportToHalfEdges sup) σ (.inl u)).card ∧
        G.isBoundaryVertex sup u = true) :
    G.supportToHalfEdges (growVerticesSupport incEdges sup vs).1 =
      G.syncGrowStep (G.supportToHalfEdges sup) σ := by
  let H := G.supportToHalfEdges sup
  let res := growVerticesSupport incEdges sup vs
  obtain ⟨_, _, _, hgrown_ne, huntouched, hboth, hsingle, _, _⟩ :=
    G.growVerticesSupport_spec incEdges hinc_nd hinc_mem sup hvalid vs hvs_nd
  ext h
  rw [mem_supportToHalfEdges_iff, syncGrowStep_eq,
    mem_growHalfEdges_iff, mem_supportToHalfEdges_iff, mem_oddClusterNodes_iff,
    mem_oddClusterNodes_iff]
  obtain ⟨u, v, _, hend⟩ := G.exists_distinct_ends h.edge
  cases hst : sup h.edge with
  | grown =>
    have hg' : res.1 h.edge = .grown := by
      by_cases hex : ∃ w ∈ vs, w ∈ G.ends h.edge
      · exact hgrown_ne h.edge (by simp [hst]) hex
      · push Not at hex
        rw [huntouched h.edge hex, hst]
    rw [hg']
    simp
  | unoccupied =>
    -- Neither half-edge is in `H`, so `.inr h.edge` is isolated in `G.halfEdgeGraph H` (even!).
    have hnot_odd_e : ¬ Odd (G.clusterSyndrome H σ (.inr h.edge)).card := by
      have hemp : G.clusterSyndrome H σ (.inr h.edge) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨_, hr⟩ := (mem_clusterSyndrome_iff G H σ (.inr h.edge) w).mp hw
        obtain ⟨p⟩ := hr
        cases p with
        | @cons _ y _ hadj _ =>
          cases y with
          | inr _ => exact False.elim ((G.halfEdgeGraph_adj_inr_inr H _ _).mp hadj)
          | inl z =>
            obtain ⟨hz, hmemH⟩ := (G.halfEdgeGraph_adj_inr_inl H _ _).mp hadj
            rw [mem_supportToHalfEdges_iff] at hmemH
            simp [hst] at hmemH
      rw [hemp, Finset.card_empty]
      exact Nat.not_odd_iff_even.mpr ⟨0, rfl⟩
    have hbnd : ∀ w : V, w ∈ G.ends h.edge → G.isBoundaryVertex sup w = true := fun w hw =>
      (G.isBoundaryVertex_eq_true_iff sup w).mpr ⟨h.edge, hw, by simp [hst]⟩
    have hvs_end : ∀ w : V, w ∈ G.ends h.edge →
        (w ∈ vs ↔ Odd (G.clusterSyndrome H σ (.inl w)).card) := fun w hw => by
      rw [hvs_iff w, hbnd w hw]
      simp [H]
    constructor
    · rintro (hg' | hhg')
      · -- `res.1 h.edge = .grown` from `.unoccupied` means BOTH endpoints were in `vs`!
        by_cases hhv : h.vertex ∈ vs
        · exact Or.inr (Or.inl ((hvs_end h.vertex h.mem_ends).mp hhv))
        · exfalso
          by_cases hother : ∃ w ∈ vs, w ∈ G.ends h.edge
          · obtain ⟨w, hw_vs, hw_e⟩ := hother
            have huniq : ∀ z ∈ vs, z ∈ G.ends h.edge → z = w := by
              intro z hz hze
              have h1 := h.mem_ends
              rw [hend, Sym2.mem_iff] at h1 hw_e hze
              rcases h1 with rfl | rfl <;> rcases hw_e with rfl | rfl <;>
                rcases hze with rfl | rfl <;>
                first | rfl | exact absurd hz hhv | exact absurd hw_vs hhv
            have hhalf := hsingle h.edge w hw_vs hw_e huniq hst
            rw [hg'] at hhalf
            cases hhalf
          · push Not at hother
            rw [huntouched h.edge hother, hst] at hg'
            cases hg'
      · -- `res.1 h.edge = .halfGrown h.vertex` means `h.vertex ∈ vs`!
        by_cases hhv : h.vertex ∈ vs
        · exact Or.inr (Or.inl ((hvs_end h.vertex h.mem_ends).mp hhv))
        · exfalso
          by_cases hother : ∃ w ∈ vs, w ∈ G.ends h.edge
          · obtain ⟨w, hw_vs, hw_e⟩ := hother
            have huniq : ∀ z ∈ vs, z ∈ G.ends h.edge → z = w := by
              intro z hz hze
              have h1 := h.mem_ends
              rw [hend, Sym2.mem_iff] at h1 hw_e hze
              rcases h1 with rfl | rfl <;> rcases hw_e with rfl | rfl <;>
                rcases hze with rfl | rfl <;>
                first | rfl | exact absurd hz hhv | exact absurd hw_vs hhv
            have hhalf := hsingle h.edge w hw_vs hw_e huniq hst
            rw [hhg'] at hhalf
            exact hhv (SupportState.halfGrown.inj hhalf ▸ hw_vs)
          · push Not at hother
            rw [huntouched h.edge hother, hst] at hhg'
            cases hhg'
    · rintro ((h0 | h0) | hodd_v | hodd_e)
      · simp at h0
      · simp at h0
      · have hhv : h.vertex ∈ vs := (hvs_end h.vertex h.mem_ends).mpr hodd_v
        by_cases hboth_vs : ∃ w ∈ vs, w ∈ G.ends h.edge ∧ w ≠ h.vertex
        · obtain ⟨w, hw_vs, hw_e, hne⟩ := hboth_vs
          have hend' : G.ends h.edge = s(h.vertex, w) := by
            have h1 := h.mem_ends
            rw [hend, Sym2.mem_iff] at h1 hw_e
            rw [hend]
            rcases h1 with rfl | rfl <;> rcases hw_e with rfl | rfl
            · exact absurd rfl hne
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hne
          exact Or.inl (hboth h.edge ⟨h.vertex, hhv, h.mem_ends⟩ hst
            ⟨h.vertex, hhv, w, hw_vs, hne.symm, hend'⟩)
        · push Not at hboth_vs
          exact Or.inr (hsingle h.edge h.vertex hhv h.mem_ends
            (fun w hw hwe => hboth_vs w hw hwe) hst)
      · exact False.elim (hnot_odd_e hodd_e)
  | halfGrown origin =>
    have horig_mem : origin ∈ G.ends h.edge := hvalid h.edge origin hst
    have hbnd_orig : G.isBoundaryVertex sup origin = true :=
      (G.isBoundaryVertex_eq_true_iff sup origin).mpr ⟨h.edge, horig_mem, by simp [hst]⟩
    have hbnd_h : G.isBoundaryVertex sup h.vertex = true :=
      (G.isBoundaryVertex_eq_true_iff sup h.vertex).mpr ⟨h.edge, h.mem_ends, by simp [hst]⟩
    have hreach_oe : (G.halfEdgeGraph H).Reachable (.inl origin) (.inr h.edge) :=
      SimpleGraph.Adj.reachable ((G.halfEdgeGraph_adj_inl_inr H origin h.edge).mpr
        ⟨horig_mem, (G.mem_supportToHalfEdges_iff sup _).mpr (Or.inr hst)⟩)
    by_cases hsame : h.vertex = origin
    · -- `h` is ALREADY in `H`!
      subst hsame
      have hres_ne : res.1 h.edge ≠ .unoccupied := by
        have hp : 1 ≤ (res.1 h.edge).progress := by
          have := (G.growVerticesSupport_spec incEdges hinc_nd hinc_mem sup hvalid vs hvs_nd).2.1
            h.edge
          simpa [hst, SupportState.progress] using this
        intro hun
        rw [hun] at hp
        simp [SupportState.progress] at hp
      have hres_eq : res.1 h.edge = .grown ∨ res.1 h.edge = .halfGrown h.vertex := by
        by_cases hex : ∃ w ∈ vs, w ∈ G.ends h.edge
        · exact Or.inl (hgrown_ne h.edge (by simp [hst]) hex)
        · push Not at hex
          exact Or.inr (by rw [huntouched h.edge hex, hst])
      exact iff_of_true hres_eq (Or.inl (Or.inr rfl))
    · -- `h` is the UNCOVERED half-edge opposite `origin`!
      have hend' : G.ends h.edge = s(origin, h.vertex) := by
        have h1 := h.mem_ends
        rw [hend, Sym2.mem_iff] at h1 horig_mem
        rw [hend]
        rcases h1 with rfl | rfl <;> rcases horig_mem with rfl | rfl
        · exact absurd rfl hsame
        · exact Sym2.eq_swap
        · rfl
        · exact absurd rfl hsame
      have hex_iff : (∃ w ∈ vs, w ∈ G.ends h.edge) ↔ origin ∈ vs ∨ h.vertex ∈ vs := by
        constructor
        · rintro ⟨w, hw, hwe⟩
          rw [hend', Sym2.mem_iff] at hwe
          rcases hwe with rfl | rfl
          · exact Or.inl hw
          · exact Or.inr hw
        · rintro (ho | hv)
          · exact ⟨origin, ho, horig_mem⟩
          · exact ⟨h.vertex, hv, h.mem_ends⟩
      have hsyn_e : G.clusterSyndrome H σ (.inr h.edge) = G.clusterSyndrome H σ (.inl origin) :=
        clusterSyndrome_eq_of_reachable hreach_oe.symm
      have hrhs_iff : ((SupportState.halfGrown origin = .grown ∨
            SupportState.halfGrown origin = .halfGrown h.vertex) ∨
          (Odd (G.clusterSyndrome H σ (.inl h.vertex)).card ∨
            Odd (G.clusterSyndrome H σ (.inr h.edge)).card)) ↔
          origin ∈ vs ∨ h.vertex ∈ vs := by
        simp only [reduceCtorEq, false_or, SupportState.halfGrown.injEq, Ne.symm hsame, hsyn_e,
          hvs_iff, hbnd_orig, hbnd_h, and_true, or_comm]
        rfl
      change _ ↔ ((SupportState.halfGrown origin = .grown ∨
          SupportState.halfGrown origin = .halfGrown h.vertex) ∨
        (Odd (G.clusterSyndrome H σ (.inl h.vertex)).card ∨
          Odd (G.clusterSyndrome H σ (.inr h.edge)).card))
      rw [hrhs_iff]
      constructor
      · intro hlhs
        by_cases hex : ∃ w ∈ vs, w ∈ G.ends h.edge
        · exact hex_iff.mp hex
        · push Not at hex
          rw [huntouched h.edge hex, hst] at hlhs
          rcases hlhs with h0 | h0
          · cases h0
          · exact False.elim (hsame (SupportState.halfGrown.inj h0).symm)
      · intro hor
        exact Or.inl (hgrown_ne h.edge (by simp [hst]) (hex_iff.mpr hor))

end GraphCSSCode

/-! ### `O(1)`-Splice Boundary Lists (`BList`) -/

/-- Boundary-list rope supporting `O(1)` append (`BList.append`, modeling doubly-linked list splice
in `main.tex:608-610`) and linear flattening (`BList.toList`). -/
inductive BList (α : Type*)
  /-- Flat list chunk (contributes `0` splice nodes). -/
  | chunk (xs : List α)
  /-- `O(1)` concatenation node created during cluster fusion. -/
  | append (l r : BList α)

namespace BList

/-- Empty boundary list. -/
def empty {α : Type*} : BList α := .chunk []

/-- Flatten a `BList` to a `List` of its elements. -/
def toList {α : Type*} : BList α → List α
  | .chunk xs => xs
  | .append l r => l.toList ++ r.toList

/-- Number of internal `append` splice nodes in a `BList`. -/
def numAppends {α : Type*} : BList α → ℕ
  | .chunk _ => 0
  | .append l r => 1 + l.numAppends + r.numAppends

@[simp] theorem toList_empty {α : Type*} : (empty : BList α).toList = [] := by rfl
@[simp] theorem toList_chunk {α : Type*} (xs : List α) : (chunk xs).toList = xs := by rfl
@[simp] theorem toList_append {α : Type*} (l r : BList α) :
    (append l r).toList = l.toList ++ r.toList := by rfl

@[simp] theorem numAppends_empty {α : Type*} : (empty : BList α).numAppends = 0 := by rfl
@[simp] theorem numAppends_chunk {α : Type*} (xs : List α) : (chunk xs).numAppends = 0 := by rfl
@[simp] theorem numAppends_append {α : Type*} (l r : BList α) :
    (append l r).numAppends = 1 + l.numAppends + r.numAppends := by rfl

/-- Cost of flattening `b`: visits each internal `append` node and each leaf element once. -/
def flattenCost {α : Type*} (b : BList α) : ℕ :=
  b.numAppends + b.toList.length

end BList

/-! ### Tarjan-Accounted Root-Returning `Find` and `Union` Wrappers (`CslibFrontier`) -/

section TarjanUFWrappers

/-- Root of `x : Fin n` inside a `Cslib.DataStructure.DisjointSet.UnionFind.State n`. -/
def ufRoot {n : ℕ} (s : UnionFind.State n) (x : Fin n) : Fin n :=
  ⟨s.uf.rootD x.1,
    Nat.lt_of_lt_of_eq (Batteries.UnionFind.rootD_lt.mpr (Nat.lt_of_lt_of_eq x.2 s.size_eq.symm))
      s.size_eq⟩

theorem ufRoot_val {n : ℕ} (s : UnionFind.State n) (x : Fin n) :
    (ufRoot s x).1 = s.uf.rootD x.1 := by
  rfl

@[simp] theorem ufRoot_init {n : ℕ} (x : Fin n) :
    ufRoot (UnionFind.init n) x = x := by
  apply Fin.ext
  rw [ufRoot_val]
  exact UnionFind.rootD_ofSize n x.1

theorem ufRoot_idempotent {n : ℕ} (s : UnionFind.State n) (x : Fin n) :
    ufRoot s (ufRoot s x) = ufRoot s x := by
  apply Fin.ext
  exact Batteries.UnionFind.rootD_rootD

theorem ufRoot_eq_iff_rel {n : ℕ} {p : Partition n} {s : UnionFind.State n}
    (hr : UnionFind.Rep p s) (x y : Fin n) :
    ufRoot s x = ufRoot s y ↔ p.rel x y = true := by
  rw [Fin.ext_iff, ufRoot_val, ufRoot_val, hr.rel_iff_equiv x y]
  rfl

/-- Result of a root-returning `Find` operation on `UnionFind.State n`. -/
structure UFFindResult (n : ℕ) where
  /-- Updated compressed union-find state. -/
  state : UnionFind.State n
  /-- Root representative of the queried vertex. -/
  root : Fin n
  /-- Exact concrete `Batteries.UnionFind` step count incurred. -/
  steps : ℕ

/-- Concrete `Find(x)` executing `UnionFind.step s (.same x x)` (path compression via
`Batteries.UnionFind`), returning the compressed state, root `r : Fin n`, and exact step count. -/
def ufFind {n : ℕ} (s : UnionFind.State n) (x : Fin n) : UFFindResult n :=
  let res := UnionFind.step s (.same x x)
  let c := UnionFind.compressWithSteps s.uf ⟨x.1, Nat.lt_of_lt_of_eq x.2 s.size_eq.symm⟩
  ⟨res.state, ⟨c.2.1.1, Nat.lt_of_lt_of_eq c.2.1.2 s.size_eq⟩, res.trace⟩

/-- Specification and Tarjan potential bound for `ufFind`. -/
theorem ufFind_spec {n : ℕ} {p : Partition n} {s : UnionFind.State n}
    (hr : UnionFind.Rep p s) (x : Fin n) :
    let res := ufFind s x
    UnionFind.Rep p res.state ∧
    res.root = ufRoot s x ∧
    (∀ i : Fin n, ufRoot res.state i = ufRoot s i) ∧
    res.steps + UnionFind.tarjanPotential n p res.state ≤
      (5 * Nat.inverseAckermann n + 2) + UnionFind.tarjanPotential n p s := by
  dsimp only [ufFind]
  have hr_impl : (UnionFind.impl n).rep p s := by rw [UnionFind.impl_rep]; exact hr
  have hex : UnionFind.Exec n s (.same x x) (UnionFind.step s (.same x x)).answer
      (UnionFind.step s (.same x x)).state (UnionFind.step s (.same x x)).trace := rfl
  obtain ⟨p', hstep, hr', hpot⟩ := (UnionFind.tarjanUniformAmortized n).step hr_impl trivial hex
  have hp' : p' = p := by
    have hfn := ((spec n).step_iff_stepFn p (.same x x) p' _).mp hstep
    exact (Prod.mk.inj hfn).1
  subst hp'
  rw [UnionFind.impl_rep] at hr'
  have hr_eq :
      (⟨(UnionFind.compressWithSteps s.uf ⟨x.1, Nat.lt_of_lt_of_eq x.2 s.size_eq.symm⟩).2.1.1,
        Nat.lt_of_lt_of_eq
          (UnionFind.compressWithSteps s.uf ⟨x.1, Nat.lt_of_lt_of_eq x.2 s.size_eq.symm⟩).2.1.2
          s.size_eq⟩ : Fin n) = ufRoot s x := by
    apply Fin.ext
    change (UnionFind.compressWithSteps s.uf _).2.1.1 = s.uf.rootD x.1
    rw [UnionFind.compressWithSteps_eq]
  have hroot_pres : ∀ i : Fin n, ufRoot (UnionFind.step s (.same x x)).state i = ufRoot s i := by
    intro i
    apply Fin.ext
    change (UnionFind.step s (.same x x)).state.uf.rootD i.1 = s.uf.rootD i.1
    simp only [UnionFind.step, UnionFind.rootD_compressWithSteps]
  exact ⟨hr', hr_eq, hroot_pres, hpot⟩

private lemma step_union_rootD {n : ℕ} (s : UnionFind.State n) (x y : Fin n) :
    ∃ r : Fin n, (r = ufRoot s x ∨ r = ufRoot s y) ∧
      ∀ i : Fin n, ufRoot (UnionFind.step s (.union x y)).state i =
        if ufRoot s i = ufRoot s x ∨ ufRoot s i = ufRoot s y then r else ufRoot s i := by
  let x' : Fin s.uf.size := ⟨x.1, Nat.lt_of_lt_of_eq x.2 s.size_eq.symm⟩
  let c₁ := UnionFind.compressWithSteps s.uf x'
  have hsz₁ : c₁.1.size = n := (UnionFind.compressWithSteps_size s.uf x').trans s.size_eq
  let y' : Fin c₁.1.size := ⟨y.1, Nat.lt_of_lt_of_eq y.2 hsz₁.symm⟩
  let c₂ := UnionFind.compressWithSteps c₁.1 y'
  have hsz₂ : c₂.1.size = n := (UnionFind.compressWithSteps_size c₁.1 y').trans hsz₁
  have hc₂_root : ∀ i : ℕ, c₂.1.rootD i = s.uf.rootD i := fun i => by
    rw [UnionFind.rootD_compressWithSteps, UnionFind.rootD_compressWithSteps]
  have hr1_c1 : c₁.2.1.1 = s.uf.rootD x.1 :=
    congrArg (fun t => t.2.1.1) (UnionFind.compressWithSteps_eq s.uf x')
  have hr2_c2 : c₂.2.1.1 = s.uf.rootD y.1 :=
    (congrArg (fun t => t.2.1.1) (UnionFind.compressWithSteps_eq c₁.1 y')).trans
      (UnionFind.rootD_compressWithSteps s.uf x' y.1)
  let rx : Fin c₂.1.size := ⟨c₁.2.1.1, by
    rw [UnionFind.compressWithSteps_size c₁.1 y', UnionFind.compressWithSteps_size s.uf x']
    exact c₁.2.1.2⟩
  let ry : Fin c₂.1.size := ⟨c₂.2.1.1, by
    rw [UnionFind.compressWithSteps_size c₁.1 y']
    exact c₂.2.1.2⟩
  have hxroot : c₂.1.parent rx.1 = rx.1 := by
    rw [← Batteries.UnionFind.rootD_eq_self, hc₂_root, hr1_c1, Batteries.UnionFind.rootD_rootD]
  have hyroot : c₂.1.parent ry.1 = ry.1 := by
    rw [← Batteries.UnionFind.rootD_eq_self, hc₂_root, hr2_c2, Batteries.UnionFind.rootD_rootD]
  obtain ⟨r, hr_or, hr_all⟩ := Batteries.UnionFind.root_link hxroot hyroot
  have hr_lt : r.1 < n := Nat.lt_of_lt_of_eq r.2 hsz₂
  refine ⟨⟨r.1, hr_lt⟩, ?_, fun i => ?_⟩
  · rcases hr_or with rfl | rfl
    · left; exact Fin.ext hr1_c1
    · right; exact Fin.ext hr2_c2
  · apply Fin.ext
    have huf_eq : (UnionFind.step s (.union x y)).state.uf = c₂.1.link rx ry hyroot := rfl
    change (UnionFind.step s (.union x y)).state.uf.rootD i.1 = _
    rw [huf_eq, hr_all i.1, hc₂_root i.1]
    have hrx_eq : rx.1 = (ufRoot s x).1 := hr1_c1
    have hry_eq : ry.1 = (ufRoot s y).1 := hr2_c2
    rw [hrx_eq, hry_eq]
    by_cases hcond : ufRoot s i = ufRoot s x ∨ ufRoot s i = ufRoot s y
    · have hc' : s.uf.rootD i.1 = (ufRoot s x).1 ∨ s.uf.rootD i.1 = (ufRoot s y).1 := by
        rcases hcond with h | h <;>
          [exact Or.inl (congrArg Fin.val h); exact Or.inr (congrArg Fin.val h)]
      simp [hcond, hc']
    · have hc' : ¬ (s.uf.rootD i.1 = s.uf.rootD x.1 ∨ s.uf.rootD i.1 = s.uf.rootD y.1) := by
        rintro (h | h) <;> apply hcond
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      simp only [hcond, ↓reduceIte, ufRoot_val]
      simp only [hc', ↓reduceIte]

/-- Result of a root-returning `Union` operation on `UnionFind.State n`. -/
structure UFUnionResult (n : ℕ) where
  /-- Updated union-find state after merging `x` and `y`. -/
  state : UnionFind.State n
  /-- `true` iff `x` and `y` belonged to distinct components before merging. -/
  merged : Bool
  /-- Root of `x` before merging. -/
  root₁ : Fin n
  /-- Root of `y` before merging. -/
  root₂ : Fin n
  /-- Surviving post-merge root (always equals `root₁` or `root₂`). -/
  rootNew : Fin n
  /-- Exact concrete `Batteries.UnionFind` step count incurred across all sub-operations. -/
  steps : ℕ

private def ufUnionOf {n : ℕ} (f1 f2 : UFFindResult n)
    (u3 : StepResult (UnionFind.State n) ℕ Bool) (f4 : UFFindResult n) : UFUnionResult n :=
  ⟨f4.state, u3.answer, f1.root, f2.root, f4.root, f1.steps + f2.steps + u3.trace + f4.steps⟩

/-- Concrete `Union(x, y)` executing `ufFind x`, `ufFind y`, `UnionFind.step (.union x y)`, and
`ufFind x`, returning `UFUnionResult n`. -/
def ufUnion {n : ℕ} (s : UnionFind.State n) (x y : Fin n) : UFUnionResult n :=
  let f1 := ufFind s x
  let f2 := ufFind f1.state y
  let u3 := UnionFind.step f2.state (.union x y)
  let f4 := ufFind u3.state x
  ufUnionOf f1 f2 u3 f4

private lemma step_union_spec {n : ℕ} {p : Partition n} {s : UnionFind.State n}
    (hr : UnionFind.Rep p s) (x y : Fin n) :
    let res := UnionFind.step s (.union x y)
    UnionFind.Rep (p.merge x y) res.state ∧
    res.answer = !p.rel x y ∧
    res.trace + UnionFind.tarjanPotential n (p.merge x y) res.state ≤
      (5 * Nat.inverseAckermann n + 2) + UnionFind.tarjanPotential n p s := by
  dsimp only
  have hr_impl : (UnionFind.impl n).rep p s := by rw [UnionFind.impl_rep]; exact hr
  have hex : UnionFind.Exec n s (.union x y) (UnionFind.step s (.union x y)).answer
      (UnionFind.step s (.union x y)).state (UnionFind.step s (.union x y)).trace := rfl
  obtain ⟨p', hstep, hr', hpot⟩ := (UnionFind.tarjanUniformAmortized n).step hr_impl trivial hex
  have hfn := ((spec n).step_iff_stepFn p (.union x y) p' _).mp hstep
  have hp' : p' = p.merge x y := (Prod.mk.inj hfn).1
  have hans : (UnionFind.step s (.union x y)).answer = !p.rel x y := (Prod.mk.inj hfn).2
  subst hp'
  rw [UnionFind.impl_rep] at hr'
  exact ⟨hr', hans, hpot⟩

private lemma ufUnionOf_spec {n : ℕ} {p : Partition n} {s : UnionFind.State n}
    (hr : UnionFind.Rep p s) (x y : Fin n)
    (f1 : UFFindResult n)
    (h1 : UnionFind.Rep p f1.state ∧ f1.root = ufRoot s x ∧
      (∀ i : Fin n, ufRoot f1.state i = ufRoot s i) ∧
      f1.steps + UnionFind.tarjanPotential n p f1.state ≤
        (5 * Nat.inverseAckermann n + 2) + UnionFind.tarjanPotential n p s)
    (f2 : UFFindResult n)
    (h2 : UnionFind.Rep p f2.state ∧ f2.root = ufRoot f1.state y ∧
      (∀ i : Fin n, ufRoot f2.state i = ufRoot f1.state i) ∧
      f2.steps + UnionFind.tarjanPotential n p f2.state ≤
        (5 * Nat.inverseAckermann n + 2) + UnionFind.tarjanPotential n p f1.state)
    (u3 : StepResult (UnionFind.State n) ℕ Bool)
    (h3 : UnionFind.Rep (p.merge x y) u3.state ∧ u3.answer = !p.rel x y ∧
      u3.trace + UnionFind.tarjanPotential n (p.merge x y) u3.state ≤
        (5 * Nat.inverseAckermann n + 2) + UnionFind.tarjanPotential n p f2.state)
    (h3r : ∃ r : Fin n, (r = ufRoot f2.state x ∨ r = ufRoot f2.state y) ∧
      ∀ i : Fin n, ufRoot u3.state i =
        if ufRoot f2.state i = ufRoot f2.state x ∨ ufRoot f2.state i = ufRoot f2.state y then r
        else ufRoot f2.state i)
    (f4 : UFFindResult n)
    (h4 : UnionFind.Rep (p.merge x y) f4.state ∧ f4.root = ufRoot u3.state x ∧
      (∀ i : Fin n, ufRoot f4.state i = ufRoot u3.state i) ∧
      f4.steps + UnionFind.tarjanPotential n (p.merge x y) f4.state ≤
        (5 * Nat.inverseAckermann n + 2) + UnionFind.tarjanPotential n (p.merge x y) u3.state) :
    let res := ufUnionOf f1 f2 u3 f4
    UnionFind.Rep (p.merge x y) res.state ∧
    res.root₁ = ufRoot s x ∧
    res.root₂ = ufRoot s y ∧
    (res.merged = true ↔ res.root₁ ≠ res.root₂) ∧
    (res.rootNew = res.root₁ ∨ res.rootNew = res.root₂) ∧
    (∀ i : Fin n, ufRoot res.state i =
      if ufRoot s i = res.root₁ ∨ ufRoot s i = res.root₂ then res.rootNew else ufRoot s i) ∧
    res.steps + UnionFind.tarjanPotential n (p.merge x y) res.state ≤
      4 * (5 * Nat.inverseAckermann n + 2) + UnionFind.tarjanPotential n p s := by
  dsimp only [ufUnionOf]
  obtain ⟨_, hr1_eq, hroot₁, hpot₁⟩ := h1
  obtain ⟨_, hr2_eq, hroot₂, hpot₂⟩ := h2
  obtain ⟨_, hmerged_eq, hpot₃⟩ := h3
  obtain ⟨r, hr_or, hr_all⟩ := h3r
  obtain ⟨hr₄, hr4_eq, hroot₄, hpot₄⟩ := h4
  have hroot_f2 : ∀ i : Fin n, ufRoot f2.state i = ufRoot s i := fun i =>
    (hroot₂ i).trans (hroot₁ i)
  have hr2_orig : f2.root = ufRoot s y := hr2_eq.trans (hroot₁ y)
  rw [hroot_f2 x, hroot_f2 y] at hr_or
  have hr_all' : ∀ i : Fin n, ufRoot u3.state i =
      if ufRoot s i = ufRoot s x ∨ ufRoot s i = ufRoot s y then r else ufRoot s i := fun i => by
    simpa only [hroot_f2] using hr_all i
  have hr4_r : f4.root = r := by rw [hr4_eq, hr_all' x]; simp
  have hmerged_iff : u3.answer = true ↔ f1.root ≠ f2.root := by
    rw [hmerged_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ← ufRoot_eq_iff_rel hr x y,
      ← hr1_eq, ← hr2_orig]
  refine ⟨hr₄, hr1_eq, hr2_orig, hmerged_iff, ?_, fun i => ?_, ?_⟩
  · rw [hr4_r, hr1_eq, hr2_orig]; exact hr_or
  · rw [hroot₄ i, hr_all' i, hr4_r, hr1_eq, hr2_orig]
  · omega

/-- Specification, exact `rootD` transition, and Tarjan potential bound for `ufUnion`. -/
theorem ufUnion_spec {n : ℕ} {p : Partition n} {s : UnionFind.State n}
    (hr : UnionFind.Rep p s) (x y : Fin n) :
    let res := ufUnion s x y
    UnionFind.Rep (p.merge x y) res.state ∧
    res.root₁ = ufRoot s x ∧
    res.root₂ = ufRoot s y ∧
    (res.merged = true ↔ res.root₁ ≠ res.root₂) ∧
    (res.rootNew = res.root₁ ∨ res.rootNew = res.root₂) ∧
    (∀ i : Fin n, ufRoot res.state i =
      if ufRoot s i = res.root₁ ∨ ufRoot s i = res.root₂ then res.rootNew else ufRoot s i) ∧
    res.steps + UnionFind.tarjanPotential n (p.merge x y) res.state ≤
      4 * (5 * Nat.inverseAckermann n + 2) + UnionFind.tarjanPotential n p s := by
  rw [ufUnion]
  have h1 := ufFind_spec hr x
  have h2 := ufFind_spec h1.1 y
  have h3 := step_union_spec h2.1 x y
  have h3r := step_union_rootD (ufFind (ufFind s x).state y).state x y
  have h4 := ufFind_spec h3.1 x
  exact ufUnionOf_spec hr x y _ h1 _ h2 _ h3 h3r _ h4

end TarjanUFWrappers

end Papers.arxiv_1709_06218
