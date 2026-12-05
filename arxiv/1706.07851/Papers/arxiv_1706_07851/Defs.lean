module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Philipp Kuinke, Michael P.
   O'Brien, Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan, Andrew van der Poel, "A
   practical fpt algorithm for Flow Decomposition and transcript assembly", arXiv:1706.07851,
   https://arxiv.org/abs/1706.07851. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Flow Decomposition on s-t-DAGs

This module defines the abstract directed-acyclic-multigraph and flow-decomposition structures
studied in Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly* (`arXiv:1706.07851`).

## Main definitions

* `StDAG`: finite directed acyclic multigraph with unique source `s` and unique sink `t` (`s ≠ t`).
* `StDAG.TopOrder`, `prefixSet`, `topCut`: topological orderings, prefix sets `S_i`, and top-cuts
  `A^+(S_i)`.
* `StPath`, `StFlow`, `IsFlowDecomp`, `HasExactFlowDecomp`, `HasFlowDecompLe`: `s`-`t`-paths,
  positive integral flows, and integral flow decompositions.
* `Routing`, `IsExtension`: routings out of `S_i` and extensions (Definition 2).

## Main results

* `StDAG.exists_topOrder`: every `s`-`t`-DAG admits a topological ordering with `s` first and `t`
  last.
* `StPath.existsUnique_mem_topCut`: every `s`-`t`-path crosses each proper top-cut in a unique arc.
* `StFlow.sum_topCut_eq_totalFlow`: flow across every proper top-cut equals total flow `F`.
* `exists_nonnegFlow_decomp`, `StFlow.exists_flowDecomp_card_arcs`,
  `exists_nonnegFlow_unit_decomp`: exact path decomposition of nonnegative conserved DAG flows.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset

/-! ### Abstract s-t-DAGs, topological orderings, paths, and flows -/

/-- A finite directed acyclic multigraph with a unique source `s` and a unique sink `t` (`s ≠ t`).
Parallel arcs are modeled natively by indexing arcs with an arbitrary finite type `A`. -/
@[ext]
structure StDAG (V A : Type*) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] where
  /-- Source (tail) vertex of an arc. -/
  src : A → V
  /-- Target (head) vertex of an arc. -/
  tgt : A → V
  /-- Unique source vertex. -/
  s : V
  /-- Unique sink vertex. -/
  t : V
  /-- Source and sink are distinct. -/
  s_ne_t : s ≠ t
  /-- Acyclicity: no vertex reaches itself along a nonempty directed walk. -/
  acyclic : ∀ v : V, ¬ Relation.TransGen (fun u w => ∃ a : A, src a = u ∧ tgt a = w) v v
  /-- `s` is the unique vertex with no incoming arcs. -/
  inArcs_empty_iff : ∀ v : V, (∀ a : A, tgt a ≠ v) ↔ v = s
  /-- `t` is the unique vertex with no outgoing arcs. -/
  outArcs_empty_iff : ∀ v : V, (∀ a : A, src a ≠ v) ↔ v = t

namespace StDAG

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

/-- Directed adjacency relation on vertices of `G`. -/
@[expose] def Adj (G : StDAG V A) (u w : V) : Prop :=
  ∃ a : A, G.src a = u ∧ G.tgt a = w

/-- Outgoing arcs `A^+(v)` of vertex `v`. -/
def outArcs (G : StDAG V A) (v : V) : Finset A :=
  univ.filter fun a => G.src a = v

/-- Incoming arcs `A^-(v)` of vertex `v`. -/
def inArcs (G : StDAG V A) (v : V) : Finset A :=
  univ.filter fun a => G.tgt a = v

/-- Cut arcs `A^+(S) = {a | src a ∈ S ∧ tgt a ∉ S}` leaving vertex set `S`. -/
def cutArcs (G : StDAG V A) (S : Finset V) : Finset A :=
  univ.filter fun a => G.src a ∈ S ∧ G.tgt a ∉ S

@[simp]
theorem mem_outArcs {G : StDAG V A} {v : V} {a : A} :
    a ∈ G.outArcs v ↔ G.src a = v := by
  simp [outArcs]

@[simp]
theorem mem_inArcs {G : StDAG V A} {v : V} {a : A} :
    a ∈ G.inArcs v ↔ G.tgt a = v := by
  simp [inArcs]

@[simp]
theorem mem_cutArcs {G : StDAG V A} {S : Finset V} {a : A} :
    a ∈ G.cutArcs S ↔ G.src a ∈ S ∧ G.tgt a ∉ S := by
  simp [cutArcs]

theorem src_ne_tgt (G : StDAG V A) (a : A) : G.src a ≠ G.tgt a := by
  intro h
  exact G.acyclic (G.src a) (Relation.TransGen.single ⟨a, rfl, h.symm⟩)

theorem inArcs_s (G : StDAG V A) : G.inArcs G.s = ∅ := by
  ext a
  simp only [mem_inArcs, notMem_empty, iff_false]
  exact (G.inArcs_empty_iff G.s).2 rfl a

theorem outArcs_t (G : StDAG V A) : G.outArcs G.t = ∅ := by
  ext a
  simp only [mem_outArcs, notMem_empty, iff_false]
  exact (G.outArcs_empty_iff G.t).2 rfl a

theorem outArcs_nonempty_of_ne_t (G : StDAG V A) {v : V} (hv : v ≠ G.t) :
    (G.outArcs v).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hall : ∀ a : A, G.src a ≠ v := fun a ha => by
    have : a ∈ G.outArcs v := mem_outArcs.2 ha
    simp [h] at this
  exact hv ((G.outArcs_empty_iff v).1 hall)

theorem inArcs_nonempty_of_ne_s (G : StDAG V A) {v : V} (hv : v ≠ G.s) :
    (G.inArcs v).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hall : ∀ a : A, G.tgt a ≠ v := fun a ha => by
    have : a ∈ G.inArcs v := mem_inArcs.2 ha
    simp [h] at this
  exact hv ((G.inArcs_empty_iff v).1 hall)

theorem two_le_card_verts (G : StDAG V A) : 2 ≤ Fintype.card V := by
  have hsub : ({G.s, G.t} : Finset V) ⊆ univ := subset_univ _
  have hcard : ({G.s, G.t} : Finset V).card = 2 := card_pair G.s_ne_t
  exact hcard ▸ card_le_card hsub

/-- Every nonempty subset of vertices in a DAG has a vertex with no incoming arcs from within the
subset. -/
private theorem exists_minimal_in_finset (G : StDAG V A) {S : Finset V} (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ u ∈ S, ¬ G.Adj u v := by
  classical
  have hrel : ∀ (n : ℕ) (T : Finset V), T.card = n → T.Nonempty →
      ∃ v ∈ T, ∀ u ∈ T, ¬ Relation.TransGen G.Adj u v := by
    intro n
    induction n with
    | zero =>
      intro T hcard hne
      exact absurd (card_eq_zero.1 hcard) hne.ne_empty
    | succ n ih =>
      intro T hcard hne
      obtain ⟨x, hx⟩ := hne
      by_cases hx_min : ∀ u ∈ T, ¬ Relation.TransGen G.Adj u x
      · exact ⟨x, hx, hx_min⟩
      · push Not at hx_min
        obtain ⟨y, hy, hyx⟩ := hx_min
        have hT' : (T.erase x).card = n := by rw [card_erase_of_mem hx, hcard]; omega
        have hy_ne : y ≠ x := fun h => G.acyclic x (h ▸ hyx)
        have hne' : (T.erase x).Nonempty := ⟨y, mem_erase.2 ⟨hy_ne, hy⟩⟩
        obtain ⟨v, hv, hvmin⟩ := ih (T.erase x) hT' hne'
        refine ⟨v, mem_of_mem_erase hv, fun u hu huv => ?_⟩
        by_cases hux : u = x
        · subst hux
          have hvy : Relation.TransGen G.Adj y v := hyx.trans huv
          exact hvmin y (mem_erase.2 ⟨hy_ne, hy⟩) hvy
        · exact hvmin u (mem_erase.2 ⟨hux, hu⟩) huv
  obtain ⟨v, hv, hmin⟩ := hrel S.card S rfl hS
  exact ⟨v, hv, fun u hu hadj => hmin u hu (Relation.TransGen.single hadj)⟩

/-- A topological ordering of `G`: a bijection `V ≃ Fin |V|` strictly increasing along every arc. -/
@[ext]
structure TopOrder (G : StDAG V A) where
  /-- Vertex numbering `V ≃ Fin |V|`. -/
  ord : V ≃ Fin (Fintype.card V)
  /-- Every arc goes from a smaller-indexed vertex to a larger-indexed vertex. -/
  lt_of_arc : ∀ a : A, ord (G.src a) < ord (G.tgt a)

/-- Existence of a topological ordering for any `s`-`t`-DAG. -/
theorem exists_topOrder (G : StDAG V A) : Nonempty (TopOrder G) := by
  classical
  have hbuild : ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ L : List V, L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ S) ∧
        ∀ i j (hi : i < L.length) (hj : j < L.length), G.Adj L[i] L[j] → i < j := by
    intro n
    induction n with
    | zero =>
      intro S hcard
      refine ⟨[], List.nodup_nil, fun v => by simp [card_eq_zero.1 hcard],
        fun _ _ hi => by simp at hi⟩
    | succ n ih =>
      intro S hcard
      have hne : S.Nonempty := card_pos.1 (by omega)
      obtain ⟨v, hv, hvmin⟩ := G.exists_minimal_in_finset hne
      have hcard' : (S.erase v).card = n := by rw [card_erase_of_mem hv, hcard]; omega
      obtain ⟨L, hnd, hmem, hord⟩ := ih (S.erase v) hcard'
      refine ⟨v :: L, List.nodup_cons.2 ⟨fun hvL => (mem_erase.1 ((hmem v).1 hvL)).1 rfl, hnd⟩,
        fun u => ?_, fun i j hi hj hadj => ?_⟩
      · simp only [List.mem_cons, hmem, mem_erase]
        constructor
        · rintro (rfl | ⟨_, hu⟩)
          · exact hv
          · exact hu
        · intro hu
          by_cases huv : u = v
          · exact Or.inl huv
          · exact Or.inr ⟨huv, hu⟩
      · rcases i with _ | i <;> rcases j with _ | j
        · exact absurd (Relation.TransGen.single hadj) (G.acyclic v)
        · exact Nat.zero_lt_succ j
        · have hi' : i < L.length := Nat.lt_of_succ_lt_succ hi
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hadj
          have hmem_i : L[i]'hi' ∈ S := mem_of_mem_erase ((hmem _).1 (List.getElem_mem hi'))
          exact absurd hadj (hvmin (L[i]'hi') hmem_i)
        · simp only [List.getElem_cons_succ] at hadj
          exact Nat.succ_lt_succ
            (hord i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hadj)
  obtain ⟨L, hnd, hmem, hord⟩ := hbuild (Fintype.card V) univ card_univ
  have hlen : L.length = Fintype.card V := by
    have : L.toFinset = univ := by ext v; simp [hmem]
    rw [← card_univ, ← this, List.toFinset_card_of_nodup hnd]
  let eFin : Fin L.length ≃ V :=
    Equiv.ofBijective (fun i => L[i.val])
      ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij),
       fun v => by
         obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmem v).2 (mem_univ v))
         exact ⟨⟨i, hi⟩, rfl⟩⟩
  let ord : V ≃ Fin (Fintype.card V) := eFin.symm.trans (finCongr hlen)
  refine ⟨⟨ord, fun a => ?_⟩⟩
  have hget : ∀ v : V, L[(ord v).val]'(hlen.symm ▸ (ord v).isLt) = v := fun v => by
    exact eFin.apply_symm_apply v
  have hadj : G.Adj (L[(ord (G.src a)).val]'(hlen.symm ▸ (ord (G.src a)).isLt))
      (L[(ord (G.tgt a)).val]'(hlen.symm ▸ (ord (G.tgt a)).isLt)) := by
    rw [hget (G.src a), hget (G.tgt a)]
    exact ⟨a, rfl, rfl⟩
  exact hord _ _ _ _ hadj

namespace TopOrder

variable {G : StDAG V A}

theorem ord_s_val (ord : TopOrder G) : (ord.ord G.s).val = 0 := by
  have hpos : 0 < Fintype.card V := by linarith [G.two_le_card_verts]
  let v0 := ord.ord.symm ⟨0, hpos⟩
  have hno : ∀ a : A, G.tgt a ≠ v0 := by
    intro a ha
    have hlt := ord.lt_of_arc a
    rw [ha] at hlt
    have hv0 : ord.ord v0 = ⟨0, hpos⟩ := ord.ord.apply_symm_apply _
    rw [hv0] at hlt
    exact Nat.not_lt_zero _ hlt
  have hvs : v0 = G.s := (G.inArcs_empty_iff v0).1 hno
  rw [← hvs]
  simp [v0]

theorem ord_t_val (ord : TopOrder G) : (ord.ord G.t).val = Fintype.card V - 1 := by
  have hpos : 0 < Fintype.card V := by linarith [G.two_le_card_verts]
  let vn := ord.ord.symm ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩
  have hno : ∀ a : A, G.src a ≠ vn := by
    intro a ha
    have hlt := ord.lt_of_arc a
    rw [ha] at hlt
    have hvn : ord.ord vn = ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
      ord.ord.apply_symm_apply _
    rw [hvn] at hlt
    have hlt_val : Fintype.card V - 1 < (ord.ord (G.tgt a)).val := hlt
    have hbd := (ord.ord (G.tgt a)).isLt
    omega
  have hvt : vn = G.t := (G.outArcs_empty_iff vn).1 hno
  rw [← hvt]
  simp [vn]

/-- The vertex at 0-based position `i` in the topological ordering. -/
@[expose] def vertex (ord : TopOrder G) (i : Fin (Fintype.card V)) : V :=
  ord.ord.symm i

@[simp]
theorem ord_vertex (ord : TopOrder G) (i : Fin (Fintype.card V)) :
    ord.ord (ord.vertex i) = i :=
  ord.ord.apply_symm_apply i

@[simp]
theorem vertex_ord (ord : TopOrder G) (v : V) :
    ord.vertex (ord.ord v) = v :=
  ord.ord.symm_apply_apply v

/-- The prefix set `S_i = {v | ord v < i}` consisting of the first `i` vertices. -/
def prefixSet (ord : TopOrder G) (i : ℕ) : Finset V :=
  univ.filter fun v => (ord.ord v).val < i

/-- The topological ordering cut (`top-cut`) `A^+(S_i)`. -/
def topCut (ord : TopOrder G) (i : ℕ) : Finset A :=
  G.cutArcs (ord.prefixSet i)

@[simp]
theorem mem_prefixSet (ord : TopOrder G) {i : ℕ} {v : V} :
    v ∈ ord.prefixSet i ↔ (ord.ord v).val < i := by
  simp [prefixSet]

@[simp]
theorem mem_topCut (ord : TopOrder G) {i : ℕ} {a : A} :
    a ∈ ord.topCut i ↔ (ord.ord (G.src a)).val < i ∧ i ≤ (ord.ord (G.tgt a)).val := by
  simp [topCut, mem_cutArcs, mem_prefixSet]

theorem s_mem_prefixSet (ord : TopOrder G) {i : ℕ} (hi : 1 ≤ i) :
    G.s ∈ ord.prefixSet i := by
  rw [mem_prefixSet, ord.ord_s_val]
  omega

theorem t_notMem_prefixSet (ord : TopOrder G) {i : ℕ} (hi : i < Fintype.card V) :
    G.t ∉ ord.prefixSet i := by
  rw [mem_prefixSet, ord.ord_t_val]
  omega

theorem topCut_zero (ord : TopOrder G) : ord.topCut 0 = ∅ := by
  ext a
  simp

theorem topCut_card_verts (ord : TopOrder G) : ord.topCut (Fintype.card V) = ∅ := by
  ext a
  simp only [mem_topCut, notMem_empty, iff_false, not_and, not_le]
  intro _
  exact (ord.ord (G.tgt a)).isLt

theorem topCut_one (ord : TopOrder G) : ord.topCut 1 = G.outArcs G.s := by
  ext a
  rw [mem_topCut, mem_outArcs]
  constructor
  · intro ⟨hsrc, _⟩
    have h0 : (ord.ord (G.src a)).val = 0 := by omega
    have hs : ord.ord (G.src a) = ord.ord G.s := Fin.ext (h0.trans ord.ord_s_val.symm)
    exact ord.ord.injective hs
  · intro hsrc
    refine ⟨by rw [hsrc, ord.ord_s_val]; omega, ?_⟩
    have hlt := ord.lt_of_arc a
    rw [hsrc] at hlt
    have : (ord.ord G.s).val < (ord.ord (G.tgt a)).val := hlt
    rw [ord.ord_s_val] at this
    omega

/-- No arc enters `prefixSet i` from outside `prefixSet i`. -/
theorem no_backward_arc (ord : TopOrder G) {i : ℕ} {a : A}
    (hsrc : G.src a ∉ ord.prefixSet i) : G.tgt a ∉ ord.prefixSet i := by
  rw [mem_prefixSet, not_lt] at hsrc ⊢
  exact hsrc.trans (le_of_lt (ord.lt_of_arc a))

end TopOrder

end StDAG

/-- A directed `s`-`t`-path in an `s`-`t`-DAG `G`, represented by its nonempty chained list of arcs.
Because `G` is acyclic, every directed walk is automatically simple. -/
@[ext]
structure StPath {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (G : StDAG V A) where
  /-- Sequence of arcs traversed from `s` to `t`. -/
  arcs : List A
  /-- An `s`-`t`-path is nonempty (since `s ≠ t`). -/
  ne_nil : arcs ≠ []
  /-- First arc starts at `s`. -/
  head_src : G.src (arcs.head ne_nil) = G.s
  /-- Last arc ends at `t`. -/
  last_tgt : G.tgt (arcs.getLast ne_nil) = G.t
  /-- Consecutive arcs match head-to-tail. -/
  chained : arcs.IsChain (fun a b => G.tgt a = G.src b)

namespace StPath

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {G : StDAG V A}

/-- Helper: topological index strictly increases along a chained list of arcs. -/
private theorem ord_src_lt_of_isChain (ord : G.TopOrder) :
    ∀ {L : List A}, L.IsChain (fun a b => G.tgt a = G.src b) →
      ∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
        (ord.ord (G.src L[i])).val < (ord.ord (G.src L[j])).val := by
  intro L hch
  induction L with
  | nil => intro _ _ hi; simp at hi
  | cons a L ih =>
    intro i j hi hj hij
    cases L with
    | nil => simp at hi hj; omega
    | cons b L' =>
      rw [List.isChain_cons_cons] at hch
      rcases i with _ | i <;> rcases j with _ | j
      · omega
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hab : (ord.ord (G.src a)).val < (ord.ord (G.src b)).val := by
          rw [← hch.1]
          exact ord.lt_of_arc a
        rcases j with _ | j
        · exact hab
        · exact hab.trans (ih hch.2 0 (j + 1) (by simp)
            (Nat.lt_of_succ_lt_succ hj) (Nat.zero_lt_succ j))
      · omega
      · exact ih hch.2 i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (Nat.lt_of_succ_lt_succ hij)

theorem nodup (p : StPath G) : p.arcs.Nodup := by
  obtain ⟨ord⟩ := G.exists_topOrder
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  dsimp only at heq
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt | heq' | hgt
  · have h := ord_src_lt_of_isChain ord p.chained i.val j.val i.isLt j.isLt hlt
    rw [heq] at h
    exact absurd h (lt_irrefl _)
  · exact heq'
  · have h := ord_src_lt_of_isChain ord p.chained j.val i.val j.isLt i.isLt hgt
    rw [heq] at h
    exact absurd h (lt_irrefl _)

/-- Every `s`-`t`-path crosses each proper top-cut `A^+(S_i)` (`1 ≤ i < |V|`) in a unique arc. -/
theorem existsUnique_mem_topCut (p : StPath G) (ord : G.TopOrder)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < Fintype.card V) :
    ∃! a : A, a ∈ p.arcs ∧ a ∈ ord.topCut i := by
  have hex : ∀ (L : List A) (hne : L ≠ []), L.IsChain (fun a b => G.tgt a = G.src b) →
      (ord.ord (G.src (L.head hne))).val < i → i ≤ (ord.ord (G.tgt (L.getLast hne))).val →
      ∃ a ∈ L, a ∈ ord.topCut i := by
    intro L
    induction L with
    | nil => intro hne; exact absurd rfl hne
    | cons a rest ih =>
      intro hne hch hsrc htgt
      by_cases ha : i ≤ (ord.ord (G.tgt a)).val
      · exact ⟨a, List.mem_cons_self, (ord.mem_topCut).2 ⟨by simpa using hsrc, ha⟩⟩
      · push Not at ha
        cases rest with
        | nil =>
          simp only [List.getLast_singleton] at htgt
          omega
        | cons b rest' =>
          rw [List.isChain_cons_cons] at hch
          have hsrc' : (ord.ord (G.src ((b :: rest').head (List.cons_ne_nil _ _)))).val < i := by
            simpa [← hch.1] using ha
          have htgt' :
              i ≤ (ord.ord (G.tgt ((b :: rest').getLast (List.cons_ne_nil _ _)))).val := by
            simpa using htgt
          obtain ⟨c, hc, hcut⟩ := ih (List.cons_ne_nil _ _) hch.2 hsrc' htgt'
          exact ⟨c, List.mem_cons_of_mem _ hc, hcut⟩
  have hsrc0 : (ord.ord (G.src (p.arcs.head p.ne_nil))).val < i := by
    rw [p.head_src, ord.ord_s_val]; omega
  have htgt0 : i ≤ (ord.ord (G.tgt (p.arcs.getLast p.ne_nil))).val := by
    rw [p.last_tgt, ord.ord_t_val]; omega
  obtain ⟨a, ha_mem, ha_cut⟩ := hex p.arcs p.ne_nil p.chained hsrc0 htgt0
  refine ⟨a, ⟨ha_mem, ha_cut⟩, fun b ⟨hb_mem, hb_cut⟩ => ?_⟩
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha_mem
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb_mem
  have hstep : ∀ (L : List A), L.IsChain (fun u w => G.tgt u = G.src w) →
      ∀ x y (hx : x < L.length) (hy : y < L.length), x < y →
        (ord.ord (G.tgt L[x])).val ≤ (ord.ord (G.src L[y])).val := by
    intro L hch
    induction L with
    | nil => intro _ _ hx; simp at hx
    | cons u rest ih =>
      intro x y hx hy hxy
      cases rest with
      | nil => simp at hx hy; omega
      | cons w rest' =>
        rw [List.isChain_cons_cons] at hch
        rcases x with _ | x <;> rcases y with _ | y
        · omega
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hch.1]
          rcases y with _ | y
          · exact le_rfl
          · exact le_of_lt (ord_src_lt_of_isChain ord hch.2 0 (y + 1) (by simp)
              (Nat.lt_of_succ_lt_succ hy) (Nat.zero_lt_succ y))
        · omega
        · exact ih hch.2 x y (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
            (Nat.lt_of_succ_lt_succ hxy)
  rcases lt_trichotomy ia ib with hlt | heq | hgt
  · have h1 := hstep p.arcs p.chained ia ib hia hib hlt
    have ha' := (ord.mem_topCut).1 ha_cut
    have hb' := (ord.mem_topCut).1 hb_cut
    omega
  · subst heq; rfl
  · have h1 := hstep p.arcs p.chained ib ia hib hia hgt
    have ha' := (ord.mem_topCut).1 ha_cut
    have hb' := (ord.mem_topCut).1 hb_cut
    omega

/-- The unique arc of `p` crossing the proper top-cut `topCut ord i` (`1 ≤ i < |V|`). -/
noncomputable def crossArc (p : StPath G) (ord : G.TopOrder)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < Fintype.card V) : ord.topCut i :=
  ⟨(p.existsUnique_mem_topCut ord hi1 hi2).choose,
   (p.existsUnique_mem_topCut ord hi1 hi2).choose_spec.1.2⟩

theorem crossArc_mem (p : StPath G) (ord : G.TopOrder)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < Fintype.card V) :
    (p.crossArc ord hi1 hi2).val ∈ p.arcs :=
  (p.existsUnique_mem_topCut ord hi1 hi2).choose_spec.1.1

theorem eq_crossArc_of_mem (p : StPath G) (ord : G.TopOrder)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < Fintype.card V)
    {a : A} (ha_p : a ∈ p.arcs) (ha_c : a ∈ ord.topCut i) :
    a = (p.crossArc ord hi1 hi2).val :=
  (p.existsUnique_mem_topCut ord hi1 hi2).choose_spec.2 a ⟨ha_p, ha_c⟩

end StPath

/-- A positive integral `s`-`t`-flow on an `s`-`t`-DAG `G`. -/
@[ext]
structure StFlow {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (G : StDAG V A) where
  /-- Flow value on each arc. -/
  val : A → ℕ
  /-- Every arc carries strictly positive flow. -/
  pos : ∀ a : A, 0 < val a
  /-- Flow conservation at every interior vertex `v ∉ {s, t}`. -/
  conserve : ∀ v : V, v ≠ G.s → v ≠ G.t →
    ∑ a ∈ G.inArcs v, val a = ∑ a ∈ G.outArcs v, val a

namespace StFlow

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {G : StDAG V A}

/-- Total flow `F = ∑_{a ∈ A^+(s)} f(a)`. -/
def totalFlow (f : StFlow G) : ℕ :=
  ∑ a ∈ G.outArcs G.s, f.val a

theorem totalFlow_eq_sum (f : StFlow G) : f.totalFlow = ∑ a ∈ G.outArcs G.s, f.val a := by rfl

/-- Maximum flow value across all arcs of `G`. -/
def maxVal (f : StFlow G) : ℕ :=
  univ.sup f.val

theorem totalFlow_pos (f : StFlow G) : 0 < f.totalFlow := by
  obtain ⟨a, ha⟩ := G.outArcs_nonempty_of_ne_t G.s_ne_t
  exact lt_of_lt_of_le (f.pos a) (single_le_sum (fun _ _ => Nat.zero_le _) ha)

/-- For any vertex subset `S` with `s ∈ S`, `t ∉ S`, and no backward arcs from `Sᶜ` into `S`,
the total flow across `A^+(S)` equals `f.totalFlow`. -/
theorem sum_cutArcs_eq_totalFlow (f : StFlow G) {S : Finset V}
    (hs : G.s ∈ S) (ht : G.t ∉ S)
    (hback : ∀ a : A, G.src a ∉ S → G.tgt a ∉ S) :
    ∑ a ∈ G.cutArcs S, f.val a = f.totalFlow := by
  have h1 : ∑ v ∈ S, ∑ a ∈ G.outArcs v, f.val a =
      ∑ a ∈ univ.filter (fun a => G.src a ∈ S), f.val a := by
    rw [← sum_biUnion]
    · congr 1; ext a; simp
    · intro u _ w _ huw
      exact Finset.disjoint_left.2 fun a hau haw => by
        simp only [StDAG.mem_outArcs] at hau haw
        exact huw (hau.symm.trans haw)
  have h2 : ∑ v ∈ S, ∑ a ∈ G.inArcs v, f.val a =
      ∑ a ∈ univ.filter (fun a => G.tgt a ∈ S), f.val a := by
    rw [← sum_biUnion]
    · congr 1; ext a; simp
    · intro u _ w _ huw
      exact Finset.disjoint_left.2 fun a hau haw => by
        simp only [StDAG.mem_inArcs] at hau haw
        exact huw (hau.symm.trans haw)
  have hpart : univ.filter (fun a => G.src a ∈ S) =
      G.cutArcs S ∪ univ.filter (fun a => G.tgt a ∈ S) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_union, StDAG.mem_cutArcs]
    constructor
    · intro ha
      by_cases h : G.tgt a ∈ S
      · exact Or.inr h
      · exact Or.inl ⟨ha, h⟩
    · rintro (⟨ha, _⟩ | ha)
      · exact ha
      · by_contra hns
        exact hback a hns ha
  have hdisj : Disjoint (G.cutArcs S) (univ.filter (fun a => G.tgt a ∈ S)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [StDAG.mem_cutArcs, mem_filter, mem_univ, true_and] at ha1 ha2
    exact ha1.2 ha2
  have hsum_split : ∑ v ∈ S, ∑ a ∈ G.outArcs v, f.val a =
      (∑ a ∈ G.cutArcs S, f.val a) + ∑ v ∈ S, ∑ a ∈ G.inArcs v, f.val a := by
    rw [h1, h2, hpart, sum_union hdisj]
  have hdiff : ∑ v ∈ S, ∑ a ∈ G.outArcs v, f.val a =
      f.totalFlow + ∑ v ∈ S, ∑ a ∈ G.inArcs v, f.val a := by
    rw [← add_sum_erase _ _ hs, ← add_sum_erase _ _ hs]
    have hin_s : ∑ a ∈ G.inArcs G.s, f.val a = 0 := by rw [G.inArcs_s, sum_empty]
    have hrest : ∑ v ∈ S.erase G.s, ∑ a ∈ G.outArcs v, f.val a =
        ∑ v ∈ S.erase G.s, ∑ a ∈ G.inArcs v, f.val a := by
      refine sum_congr rfl fun v hv => ?_
      have hvs : v ≠ G.s := ne_of_mem_erase hv
      have hvt : v ≠ G.t := fun h => ht (h ▸ mem_of_mem_erase hv)
      exact (f.conserve v hvs hvt).symm
    rw [hin_s, zero_add, hrest]
    rfl
  omega

/-- The flow across every proper top-cut `A^+(S_i)` (`1 ≤ i < |V|`) equals `f.totalFlow`. -/
theorem sum_topCut_eq_totalFlow (f : StFlow G) (ord : G.TopOrder)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < Fintype.card V) :
    ∑ a ∈ ord.topCut i, f.val a = f.totalFlow :=
  f.sum_cutArcs_eq_totalFlow (ord.s_mem_prefixSet hi1) (ord.t_notMem_prefixSet hi2)
    (fun _ h => ord.no_backward_arc h)

theorem sum_inArcs_t_eq_totalFlow (f : StFlow G) :
    ∑ a ∈ G.inArcs G.t, f.val a = f.totalFlow := by
  obtain ⟨ord⟩ := G.exists_topOrder
  have h1 : 1 ≤ Fintype.card V - 1 := by have := G.two_le_card_verts; omega
  have h2 : Fintype.card V - 1 < Fintype.card V := by have := G.two_le_card_verts; omega
  have hcut : ord.topCut (Fintype.card V - 1) = G.inArcs G.t := by
    ext a
    rw [ord.mem_topCut, StDAG.mem_inArcs]
    constructor
    · intro ⟨_, htgt⟩
      have hlt := (ord.ord (G.tgt a)).isLt
      have heq : ord.ord (G.tgt a) = ord.ord G.t := Fin.ext (by rw [ord.ord_t_val]; omega)
      exact ord.ord.injective heq
    · intro htgt
      refine ⟨?_, by rw [htgt, ord.ord_t_val]⟩
      have hlt : (ord.ord (G.src a)).val < (ord.ord (G.tgt a)).val := ord.lt_of_arc a
      rw [htgt, ord.ord_t_val] at hlt
      exact hlt
  rw [← hcut]
  exact f.sum_topCut_eq_totalFlow ord h1 h2

end StFlow

/-! ### Flow decompositions, coinciding paths, saturation, and routings -/

/-- `(P, w)` is an integral flow decomposition of `(G, f)` of size `k` if every path has positive
integer weight and the weights of paths traversing each arc `a` sum to `f(a)`. -/
@[expose] def IsFlowDecomp {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (G : StDAG V A) (f : StFlow G) (k : ℕ) (P : Fin k → StPath G) (w : Fin k → ℕ) : Prop :=
  (∀ j : Fin k, 0 < w j) ∧
    ∀ a : A, f.val a = ∑ j : Fin k, if a ∈ (P j).arcs then w j else 0

/-- `(G, f)` admits a flow decomposition of exact size `k`. -/
@[expose] def HasExactFlowDecomp {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (G : StDAG V A) (f : StFlow G) (k : ℕ) : Prop :=
  ∃ (P : Fin k → StPath G) (w : Fin k → ℕ), IsFlowDecomp G f k P w

/-- `(G, f)` admits a flow decomposition using at most `k` paths (`k`-FD). -/
@[expose] def HasFlowDecompLe {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (G : StDAG V A) (f : StFlow G) (k : ℕ) : Prop :=
  ∃ k' ≤ k, HasExactFlowDecomp G f k'

/-- `(G, f)` admits a flow decomposition of size `k` with all weights in `U` (`U`-`k`FD). -/
@[expose] def HasWeightRestrictedFlowDecomp {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A]
    (G : StDAG V A) (f : StFlow G) (U : Set ℕ) (k : ℕ) : Prop :=
  ∃ (P : Fin k → StPath G) (w : Fin k → ℕ), IsFlowDecomp G f k P w ∧ ∀ j : Fin k, w j ∈ U

/-- `(G, f)` admits a flow decomposition with prescribed weights `w` (`k`FR). -/
@[expose] def HasPrescribedWeightFlowDecomp {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A]
    (G : StDAG V A) (f : StFlow G) (k : ℕ) (w : Fin k → ℕ) : Prop :=
  ∃ P : Fin k → StPath G, IsFlowDecomp G f k P w

/-- Two `s`-`t`-paths coincide on arc `a` when both contain `a`. -/
@[expose] def CoincideOn {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {G : StDAG V A} (p₁ p₂ : StPath G) (a : A) : Prop :=
  a ∈ p₁.arcs ∧ a ∈ p₂.arcs

/-- Path `P j` saturates arc `a` if it is the unique path in `P` containing `a`. -/
@[expose] def Saturates {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {G : StDAG V A} {k : ℕ} (P : Fin k → StPath G) (j : Fin k) (a : A) : Prop :=
  a ∈ (P j).arcs ∧ ∀ j' : Fin k, a ∈ (P j').arcs → j' = j

theorem IsFlowDecomp.sum_weights_eq_totalFlow {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {G : StDAG V A} {f : StFlow G} {k : ℕ}
    {P : Fin k → StPath G} {w : Fin k → ℕ} (h : IsFlowDecomp G f k P w) :
    ∑ j : Fin k, w j = f.totalFlow := by
  obtain ⟨ord⟩ := G.exists_topOrder
  have h1 : 1 ≤ 1 := le_rfl
  have h2 : 1 < Fintype.card V := by linarith [G.two_le_card_verts]
  rw [← f.sum_topCut_eq_totalFlow ord h1 h2]
  calc ∑ j : Fin k, w j
      = ∑ j : Fin k, ∑ a ∈ ord.topCut 1, if a ∈ (P j).arcs then w j else 0 := by
        refine sum_congr rfl fun j _ => ?_
        have huniq := (P j).existsUnique_mem_topCut ord h1 h2
        obtain ⟨a0, ⟨ha0p, ha0c⟩, ha0u⟩ := huniq
        rw [sum_eq_single a0]
        · simp [ha0p]
        · intro b hb hne
          have hnot : b ∉ (P j).arcs := fun hbp => hne (ha0u b ⟨hbp, hb⟩)
          simp [hnot]
        · intro hnot; exact absurd ha0c hnot
    _ = ∑ a ∈ ord.topCut 1, ∑ j : Fin k, if a ∈ (P j).arcs then w j else 0 := sum_comm
    _ = ∑ a ∈ ord.topCut 1, f.val a := sum_congr rfl fun a _ => (h.2 a).symm

theorem IsFlowDecomp.card_topCut_le {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {G : StDAG V A} {f : StFlow G} {k : ℕ}
    {P : Fin k → StPath G} {w : Fin k → ℕ} (h : IsFlowDecomp G f k P w)
    (ord : G.TopOrder) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < Fintype.card V) :
    (ord.topCut i).card ≤ k := by
  have hsurj : Function.Surjective (fun j : Fin k => (P j).crossArc ord hi1 hi2) := by
    intro ⟨a, ha⟩
    have hpos : 0 < ∑ j : Fin k, if a ∈ (P j).arcs then w j else 0 := by
      rw [← h.2 a]; exact f.pos a
    by_contra hnone
    push Not at hnone
    have hzero : ∑ j : Fin k, (if a ∈ (P j).arcs then w j else 0) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      have hnot : a ∉ (P j).arcs := fun hmem =>
        hnone j (Subtype.ext ((P j).eq_crossArc_of_mem ord hi1 hi2 hmem ha).symm)
      simp [hnot]
    omega
  have hle := Fintype.card_le_of_surjective _ hsurj
  rwa [Fintype.card_coe, Fintype.card_fin] at hle

/-! ### Nonnegative flow decomposition on s-t-DAGs -/

/-- Decomposing any nonnegative conserved flow `g : A → ℕ` on an `s`-`t`-DAG into weighted
`s`-`t`-paths (at most `|{a | 0 < g a}|` paths). -/
theorem exists_nonnegFlow_decomp {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (G : StDAG V A) (g : A → ℕ)
    (hcons : ∀ v : V, v ≠ G.s → v ≠ G.t →
      ∑ a ∈ G.inArcs v, g a = ∑ a ∈ G.outArcs v, g a) :
    ∃ (k : ℕ) (P : Fin k → StPath G) (w : Fin k → ℕ),
      k ≤ (univ.filter fun a => 0 < g a).card ∧
      (∀ j : Fin k, 0 < w j) ∧
      ∀ a : A, g a = ∑ j : Fin k, if a ∈ (P j).arcs then w j else 0 := by
  classical
  have hmain : ∀ (m : ℕ) (g : A → ℕ),
      (univ.filter fun a => 0 < g a).card ≤ m →
      (∀ v : V, v ≠ G.s → v ≠ G.t → ∑ a ∈ G.inArcs v, g a = ∑ a ∈ G.outArcs v, g a) →
      ∃ (k : ℕ) (P : Fin k → StPath G) (w : Fin k → ℕ),
        k ≤ (univ.filter fun a => 0 < g a).card ∧
        (∀ j : Fin k, 0 < w j) ∧
        ∀ a : A, g a = ∑ j : Fin k, if a ∈ (P j).arcs then w j else 0 := by
    intro m
    induction m with
    | zero =>
      intro g hm _
      have h0 : ∀ a : A, g a = 0 := by
        intro a
        by_contra hne
        have : a ∈ univ.filter fun a => 0 < g a :=
          mem_filter.2 ⟨mem_univ _, Nat.pos_of_ne_zero hne⟩
        have := card_pos.2 ⟨a, this⟩
        omega
      exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun j => Fin.elim0 j,
        fun a => by simp [h0 a]⟩
    | succ m ih =>
      intro g hm hcons
      by_cases hzero : ∀ a : A, g a = 0
      · exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun j => Fin.elim0 j,
          fun a => by simp [hzero a]⟩
      · obtain ⟨ord⟩ := G.exists_topOrder
        push Not at hzero
        obtain ⟨a0, ha0⟩ := hzero
        have hex_pos_s : ∃ a ∈ G.outArcs G.s, 0 < g a := by
          have hback : ∀ (d : ℕ) (v : V), (ord.ord v).val ≤ d →
              (∃ a ∈ G.outArcs v, 0 < g a) → ∃ a ∈ G.outArcs G.s, 0 < g a := by
            intro d
            induction d with
            | zero =>
              intro v hv hpos
              have hvs : v = G.s := ord.ord.injective (Fin.ext (by rw [ord.ord_s_val]; omega))
              rwa [← hvs]
            | succ d ihd =>
              intro v hv hpos
              by_cases hvs : v = G.s
              · rwa [← hvs]
              · have hvt : v ≠ G.t := by
                  obtain ⟨a, ha, _⟩ := hpos
                  intro h; rw [h, G.outArcs_t] at ha; simp at ha
                have hsum_pos : 0 < ∑ a ∈ G.outArcs v, g a := by
                  obtain ⟨a, ha, hga⟩ := hpos
                  exact lt_of_lt_of_le hga (single_le_sum (fun _ _ => Nat.zero_le _) ha)
                rw [← hcons v hvs hvt] at hsum_pos
                obtain ⟨b, hb, hgb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum_pos)
                have hlt : (ord.ord (G.src b)).val < (ord.ord v).val := by
                  rw [← (StDAG.mem_inArcs.1 hb)]; exact ord.lt_of_arc b
                exact ihd (G.src b) (by omega)
                  ⟨b, StDAG.mem_outArcs.2 rfl, Nat.pos_of_ne_zero hgb⟩
          exact hback (Fintype.card V) (G.src a0) (le_of_lt (ord.ord (G.src a0)).isLt)
            ⟨a0, StDAG.mem_outArcs.2 rfl, Nat.pos_of_ne_zero ha0⟩
        have hfwd : ∀ (d : ℕ) (v : V), Fintype.card V - (ord.ord v).val ≤ d →
            (∃ a ∈ G.outArcs v, 0 < g a) →
            ∃ (L : List A) (hne : L ≠ []), G.src (L.head hne) = v ∧ G.tgt (L.getLast hne) = G.t ∧
              L.IsChain (fun a b => G.tgt a = G.src b) ∧ ∀ a ∈ L, 0 < g a := by
          intro d
          induction d with
          | zero =>
            intro v hv _
            have := (ord.ord v).isLt; omega
          | succ d ihd =>
            intro v hv ⟨a, ha, hga⟩
            have hsrc_a : G.src a = v := StDAG.mem_outArcs.1 ha
            by_cases ht : G.tgt a = G.t
            · exact ⟨[a], List.cons_ne_nil _ _, by simpa using hsrc_a, by simpa using ht,
                List.isChain_singleton a,
                fun x hx => by simp only [List.mem_singleton] at hx; rwa [hx]⟩
            · have hs_ne : G.tgt a ≠ G.s := by
                intro h
                have : a ∈ G.inArcs G.s := StDAG.mem_inArcs.2 h
                rw [G.inArcs_s] at this; simp at this
              have hin_pos : 0 < ∑ b ∈ G.inArcs (G.tgt a), g b :=
                lt_of_lt_of_le hga (single_le_sum (fun _ _ => Nat.zero_le _)
                  (StDAG.mem_inArcs.2 rfl))
              rw [hcons (G.tgt a) hs_ne ht] at hin_pos
              obtain ⟨b, hb, hgb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hin_pos)
              have hlt : (ord.ord v).val < (ord.ord (G.tgt a)).val := by
                rw [← hsrc_a]; exact ord.lt_of_arc a
              have hlt2 := (ord.ord (G.tgt a)).isLt
              obtain ⟨L, hne, hhead, hlast, hch, hall⟩ :=
                ihd (G.tgt a) (by omega) ⟨b, hb, Nat.pos_of_ne_zero hgb⟩
              refine ⟨a :: L, List.cons_ne_nil _ _, by simpa using hsrc_a, ?_, ?_, ?_⟩
              · rw [List.getLast_cons hne]; exact hlast
              · cases L with
                | nil => exact absurd rfl hne
                | cons c L' =>
                  rw [List.isChain_cons_cons]
                  exact ⟨by simpa using hhead.symm, hch⟩
              · intro x hx
                rcases List.mem_cons.1 hx with rfl | hx'
                · exact hga
                · exact hall x hx'
        obtain ⟨L, hne, hhead, hlast, hch, hall⟩ :=
          hfwd (Fintype.card V) G.s (Nat.sub_le _ _) hex_pos_s
        let p : StPath G := ⟨L, hne, hhead, hlast, hch⟩
        have hS_ne : p.arcs.toFinset.Nonempty := by
          obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil p.arcs p.ne_nil
          exact ⟨a, List.mem_toFinset.2 ha⟩
        set δ : ℕ := p.arcs.toFinset.inf' hS_ne g
        have hδ_pos : 0 < δ := by
          obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_inf' hS_ne g
          rw [show δ = g a from heq]; exact hall a (List.mem_toFinset.1 ha)
        have hδ_le : ∀ a ∈ p.arcs, δ ≤ g a := fun a ha =>
          Finset.inf'_le g (List.mem_toFinset.2 ha)
        obtain ⟨a_min, ha_min_mem, ha_min_eq⟩ := Finset.exists_mem_eq_inf' hS_ne g
        let g' : A → ℕ := fun a => if a ∈ p.arcs then g a - δ else g a
        have hp_bal : ∀ v : V, v ≠ G.s → v ≠ G.t →
            (G.inArcs v ∩ p.arcs.toFinset).card = (G.outArcs v ∩ p.arcs.toFinset).card := by
          intro v hvs hvt
          have hin_le : (G.inArcs v ∩ p.arcs.toFinset).card ≤ 1 := by
            rw [card_le_one]
            intro a ha b hb
            simp only [mem_inter, StDAG.mem_inArcs, List.mem_toFinset] at ha hb
            obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha.2
            obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb.2
            have hstep : ∀ (K : List A), K.IsChain (fun u w => G.tgt u = G.src w) →
                ∀ r s (hr : r < K.length) (hs : s < K.length), r < s →
                  (ord.ord (G.tgt K[r])).val < (ord.ord (G.tgt K[s])).val := by
              intro K hK
              induction K with
              | nil => intro _ _ hr; simp at hr
              | cons u rest ihK =>
                intro r s hr hs hrs
                cases rest with
                | nil => simp at hr hs; omega
                | cons w rest' =>
                  rw [List.isChain_cons_cons] at hK
                  rcases r with _ | r <;> rcases s with _ | s
                  · omega
                  · simp only [List.getElem_cons_zero, List.getElem_cons_succ, hK.1]
                    have hw : (ord.ord (G.src w)).val < (ord.ord (G.tgt w)).val := ord.lt_of_arc w
                    rcases s with _ | s
                    · exact hw
                    · exact hw.trans (ihK hK.2 0 (s + 1) (by simp)
                        (Nat.lt_of_succ_lt_succ hs) (Nat.zero_lt_succ s))
                  · omega
                  · exact ihK hK.2 r s (Nat.lt_of_succ_lt_succ hr) (Nat.lt_of_succ_lt_succ hs)
                      (Nat.lt_of_succ_lt_succ hrs)
            rcases lt_trichotomy ia ib with hlt | heq | hgt
            · have := hstep p.arcs p.chained ia ib hia hib hlt
              rw [ha.1, hb.1] at this; exact absurd this (lt_irrefl _)
            · subst heq; rfl
            · have := hstep p.arcs p.chained ib ia hib hia hgt
              rw [ha.1, hb.1] at this; exact absurd this (lt_irrefl _)
          have hout_le : (G.outArcs v ∩ p.arcs.toFinset).card ≤ 1 := by
            rw [card_le_one]
            intro a ha b hb
            simp only [mem_inter, StDAG.mem_outArcs, List.mem_toFinset] at ha hb
            obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha.2
            obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb.2
            rcases lt_trichotomy ia ib with hlt | heq | hgt
            · have := StPath.ord_src_lt_of_isChain ord p.chained ia ib hia hib hlt
              rw [ha.1, hb.1] at this; exact absurd this (lt_irrefl _)
            · subst heq; rfl
            · have := StPath.ord_src_lt_of_isChain ord p.chained ib ia hib hia hgt
              rw [ha.1, hb.1] at this; exact absurd this (lt_irrefl _)
          have hiff : (G.inArcs v ∩ p.arcs.toFinset).Nonempty ↔
              (G.outArcs v ∩ p.arcs.toFinset).Nonempty := by
            constructor
            · rintro ⟨a, ha⟩
              simp only [mem_inter, StDAG.mem_inArcs, List.mem_toFinset] at ha
              obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha.2
              have hlt : ia + 1 < p.arcs.length := by
                by_contra hge
                have hlast_idx : ia = p.arcs.length - 1 := by omega
                have : p.arcs[ia] = p.arcs.getLast p.ne_nil := by
                  rw [List.getLast_eq_getElem]; congr 1
                rw [this, p.last_tgt] at ha
                exact hvt ha.1.symm
              have hlink : G.tgt p.arcs[ia] = G.src p.arcs[ia + 1] :=
                List.isChain_iff_getElem.1 p.chained ia hlt
              exact ⟨p.arcs[ia + 1], mem_inter.2 ⟨StDAG.mem_outArcs.2 (hlink.symm.trans ha.1),
                List.mem_toFinset.2 (List.getElem_mem hlt)⟩⟩
            · rintro ⟨a, ha⟩
              simp only [mem_inter, StDAG.mem_outArcs, List.mem_toFinset] at ha
              obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha.2
              have hpos : 0 < ia := by
                by_contra h0
                have hzero_idx : ia = 0 := by omega
                have : p.arcs[ia] = p.arcs.head p.ne_nil := by
                  rw [List.head_eq_getElem_zero]; congr 1
                rw [this, p.head_src] at ha
                exact hvs ha.1.symm
              have hlink : G.tgt p.arcs[ia - 1] = G.src p.arcs[ia] := by
                have h := List.isChain_iff_getElem.1 p.chained (ia - 1) (by omega)
                simpa [Nat.sub_add_cancel hpos] using h
              exact ⟨p.arcs[ia - 1], mem_inter.2 ⟨StDAG.mem_inArcs.2 (hlink.trans ha.1),
                List.mem_toFinset.2 (List.getElem_mem (by omega))⟩⟩
          by_cases hne : (G.inArcs v ∩ p.arcs.toFinset).Nonempty
          · have hne' := hiff.1 hne
            have h1 := card_pos.2 hne
            have h2 := card_pos.2 hne'
            omega
          · have hne' : ¬ (G.outArcs v ∩ p.arcs.toFinset).Nonempty := fun h => hne (hiff.2 h)
            rw [Finset.not_nonempty_iff_eq_empty] at hne hne'
            simp [hne, hne']
        have hcons' : ∀ v : V, v ≠ G.s → v ≠ G.t →
            ∑ a ∈ G.inArcs v, g' a = ∑ a ∈ G.outArcs v, g' a := by
          intro v hvs hvt
          have hsub (S : Finset A) :
              (∑ a ∈ S, g' a) + (S ∩ p.arcs.toFinset).card * δ = ∑ a ∈ S, g a := by
            have hstep : ∀ a ∈ S, g' a + (if a ∈ p.arcs then δ else 0) = g a := by
              intro a _
              by_cases ha : a ∈ p.arcs
              · simp only [g', ha, ↓reduceIte]
                exact Nat.sub_add_cancel (hδ_le a ha)
              · simp [g', ha]
            calc (∑ a ∈ S, g' a) + (S ∩ p.arcs.toFinset).card * δ
                = (∑ a ∈ S, g' a) + ∑ a ∈ S, (if a ∈ p.arcs then δ else 0) := by
                  congr 1
                  rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
                  congr 2; ext a; simp
              _ = ∑ a ∈ S, (g' a + if a ∈ p.arcs then δ else 0) := (sum_add_distrib).symm
              _ = ∑ a ∈ S, g a := sum_congr rfl hstep
          have h1 := hsub (G.inArcs v)
          have h2 := hsub (G.outArcs v)
          rw [hp_bal v hvs hvt, hcons v hvs hvt] at h1
          omega
        have hssub : (univ.filter fun a => 0 < g' a) ⊂ (univ.filter fun a => 0 < g a) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun a ha => ?_, fun heq => ?_⟩
          · simp only [mem_filter, mem_univ, true_and, g'] at ha ⊢
            split_ifs at ha with hap
            · omega
            · exact ha
          · have hmem_min : a_min ∈ univ.filter fun a => 0 < g a :=
              mem_filter.2 ⟨mem_univ _, hall a_min (List.mem_toFinset.1 ha_min_mem)⟩
            rw [← heq] at hmem_min
            simp only [mem_filter, mem_univ, true_and, g',
              List.mem_toFinset.1 ha_min_mem, ↓reduceIte,
              show δ = g a_min from ha_min_eq, Nat.sub_self] at hmem_min
            exact lt_irrefl 0 hmem_min
        have hcard_lt :
            (univ.filter fun a => 0 < g' a).card < (univ.filter fun a => 0 < g a).card :=
          card_lt_card hssub
        obtain ⟨k', P', w', hk', hw', hdec'⟩ := ih g' (by omega) hcons'
        refine ⟨k' + 1, Fin.cons p P', Fin.cons δ w', by omega, fun j => ?_, fun a => ?_⟩
        · refine Fin.cases hδ_pos hw' j
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, ← hdec' a, g']
          by_cases ha : a ∈ p.arcs
          · simp only [ha, ↓reduceIte]
            exact (Nat.add_sub_of_le (hδ_le a ha)).symm
          · simp [ha]
  exact hmain (Fintype.card A) g (card_filter_le _ _ |>.trans (by simp)) hcons

/-- Every positive integral flow on an `s`-`t`-DAG admits a flow decomposition of size at most
`|A|`. -/
theorem StFlow.exists_flowDecomp_card_arcs {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (G : StDAG V A) (f : StFlow G) :
    ∃ k ≤ Fintype.card A, HasExactFlowDecomp G f k := by
  obtain ⟨k, P, w, hk, hw, hdec⟩ := exists_nonnegFlow_decomp G f.val f.conserve
  exact ⟨k, hk.trans ((card_filter_le _ _).trans (by simp)), P, w, hw, hdec⟩

/-- Every nonnegative conserved flow `g` on an `s`-`t`-DAG decomposes into `∑_{a ∈ A^+(s)} g a`
unit-weight `s`-`t`-paths. -/
theorem exists_nonnegFlow_unit_decomp {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (G : StDAG V A) (g : A → ℕ)
    (hcons : ∀ v : V, v ≠ G.s → v ≠ G.t →
      ∑ a ∈ G.inArcs v, g a = ∑ a ∈ G.outArcs v, g a) :
    ∃ P : Fin (∑ a ∈ G.outArcs G.s, g a) → StPath G,
      ∀ a : A, g a =
        ∑ j : Fin (∑ a ∈ G.outArcs G.s, g a), if a ∈ (P j).arcs then 1 else 0 := by
  classical
  obtain ⟨k, P, w, _, _, hdec⟩ := exists_nonnegFlow_decomp G g hcons
  have htot : ∑ j : Fin k, w j = ∑ a ∈ G.outArcs G.s, g a := by
    obtain ⟨ord⟩ := G.exists_topOrder
    have h1 : 1 ≤ 1 := le_rfl
    have h2 : 1 < Fintype.card V := by linarith [G.two_le_card_verts]
    rw [← ord.topCut_one]
    calc ∑ j : Fin k, w j
        = ∑ j : Fin k, ∑ a ∈ ord.topCut 1, if a ∈ (P j).arcs then w j else 0 := by
          refine sum_congr rfl fun j _ => ?_
          obtain ⟨a0, ⟨ha0p, ha0c⟩, ha0u⟩ := (P j).existsUnique_mem_topCut ord h1 h2
          rw [sum_eq_single a0]
          · simp [ha0p]
          · intro b hb hne
            have hnot : b ∉ (P j).arcs := fun hbp => hne (ha0u b ⟨hbp, hb⟩)
            simp [hnot]
          · intro hnot; exact absurd ha0c hnot
      _ = ∑ a ∈ ord.topCut 1, ∑ j : Fin k, if a ∈ (P j).arcs then w j else 0 := sum_comm
      _ = ∑ a ∈ ord.topCut 1, g a := sum_congr rfl fun a _ => (hdec a).symm
  let e : (Σ j : Fin k, Fin (w j)) ≃ Fin (∑ a ∈ G.outArcs G.s, g a) :=
    (Fintype.equivFin (Σ j : Fin k, Fin (w j))).trans
      (finCongr (by simp [Fintype.card_sigma, htot]))
  refine ⟨fun idx => P (e.symm idx).1, fun a => ?_⟩
  rw [hdec a]
  calc ∑ j : Fin k, (if a ∈ (P j).arcs then w j else 0)
      = ∑ j : Fin k, ∑ _ : Fin (w j), (if a ∈ (P j).arcs then 1 else 0) := by
        refine sum_congr rfl fun j _ => ?_
        by_cases h : a ∈ (P j).arcs <;> simp [h]
    _ = ∑ x : (Σ j : Fin k, Fin (w j)), (if a ∈ (P x.1).arcs then 1 else 0) :=
        (Fintype.sum_sigma (fun x : Σ j : Fin k, Fin (w j) =>
          if a ∈ (P x.1).arcs then 1 else 0)).symm
    _ = ∑ idx : Fin (∑ a ∈ G.outArcs G.s, g a),
          (if a ∈ (P (e.symm idx).1).arcs then 1 else 0) :=
        Fintype.sum_equiv e _ _ (fun x => by simp)

/-! ### Definition 2: Routings and extensions -/

/-- **Definition 2 (Routings)**: a routing of `k` paths out of `S_i` is a surjective function
`g : Fin k → A^+(S_i)`. -/
@[ext]
structure Routing {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (G : StDAG V A) (ord : G.TopOrder) (i k : ℕ) where
  /-- Assignment of each path index `j ∈ Fin k` to an arc in `A^+(S_i)`. -/
  toFun : Fin k → ord.topCut i
  /-- Surjectivity: every arc of `A^+(S_i)` carries at least one path. -/
  surjective : Function.Surjective toFun

instance {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (G : StDAG V A) (ord : G.TopOrder) (i k : ℕ) : Fintype (Routing G ord i k) :=
  let _ : DecidablePred (Function.Surjective (α := Fin k) (β := ord.topCut i)) :=
    fun _ => Fintype.decidableForallFintype
  Fintype.ofEquiv { f : Fin k → ord.topCut i // Function.Surjective f }
    { toFun := fun f => ⟨f.1, f.2⟩
      invFun := fun r => ⟨r.toFun, r.surjective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Definition 2 (Extensions)**: `g' : Fin k → A^+(S_{i+1})` is an extension of
`g : Fin k → A^+(S_i)` across vertex `v = ord.vertex ⟨i, hi⟩` if for every `j ∈ Fin k`:
* whenever `src (g' j) ≠ v`, we have `g' j = g j`;
* whenever `src (g' j) = v`, we have `tgt (g j) = v`. -/
@[expose] def IsExtension {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {G : StDAG V A} (ord : G.TopOrder) {i k : ℕ} (hi : i < Fintype.card V)
    (g : Routing G ord i k) (g' : Routing G ord (i + 1) k) : Prop :=
  let v := ord.vertex ⟨i, hi⟩
  ∀ j : Fin k,
    (G.src (g'.toFun j).val ≠ v → (g'.toFun j).val = (g.toFun j).val) ∧
    (G.src (g'.toFun j).val = v → G.tgt (g.toFun j).val = v)

end Papers.arxiv_1706_07851
