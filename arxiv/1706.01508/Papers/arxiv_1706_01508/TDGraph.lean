module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glencora Borradaile, Morgan Shirley,
   "Time-dependent shortest paths in bounded treewidth graphs", arXiv:1706.01508,
   https://arxiv.org/abs/1706.01508. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_1706_01508.ArrivalFunction

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Time-Dependent Graphs, Multigraphs, and Star-Mesh Transformations

This module formalizes time-dependent graphs and multigraphs (`arXiv:1706.01508`, Section 2.2,
Section 2.3, and Section 4.1), their end-to-end arrival functions, path-length doubling
(`walkMinPow`), Lemma `lem:transformations_work` (`main.tex:266-268`) for parallel reductions
(Equation (2)) and star-mesh transformations (Equation (3)), and the induced-subgraph edge
invariant used in Theorem `thm:bounds_on_algorithm` (`main.tex:346`).

## Main definitions

* `Papers.arxiv_1706_01508.TDGraph`: simple undirected graph equipped with directed FIFO
  edge arrival functions.
* `Papers.arxiv_1706_01508.TDGraph.walkArrival`, `TDGraph.endToEndArrival`: path and
  end-to-end arrival functions.
* `Papers.arxiv_1706_01508.TDGraph.walkMinPow`: repeated-squaring arrival functions over walks
  of length at most `2^k`.
* `Papers.arxiv_1706_01508.TDMultigraph`, `TDMultigraph.parallelReduce`,
  `TDMultigraph.deleteSelfLoop`: multigraphs and Equations (2)–(3).
* `Papers.arxiv_1706_01508.starMeshSimpleGraph`, `TDGraph.starMeshSimple`,
  `TDGraph.starMeshMultigraph`: star-mesh transformations.

## Main results

* `Papers.arxiv_1706_01508.TDGraph.walkArrival_bypass_le`: bypassing cycles never increases
  arrival time.
* `Papers.arxiv_1706_01508.TDGraph.endToEndArrival_eq_walkMinPow`: end-to-end arrival equals
  `walkMinPow` for `Fintype.card V ≤ 2 ^ k + 1`.
* `Papers.arxiv_1706_01508.TDMultigraph.lem_transformations_work_parallel`,
  `Papers.arxiv_1706_01508.lem_transformations_work_starMeshSimple`,
  `Papers.arxiv_1706_01508.lem_transformations_work_starMesh`: Lemma `lem:transformations_work`
  (`main.tex:266-268`).
* `Papers.arxiv_1706_01508.TDGraph.starMeshSimple_edge_eq_induced`: every intermediate edge
  during star-mesh reduction represents the exact end-to-end arrival function of an induced
  subgraph of the original graph.
-/

public section

namespace Papers.arxiv_1706_01508

open scoped ENNReal

/-! ### Time-Dependent Simple Graphs -/

/-- A time-dependent simple graph (`arXiv:1706.01508`, Section 2.2): an undirected simple graph
`graph` together with directed FIFO arrival functions `arrival u v` (set to `ArrivalFn.infty`
whenever `u` and `v` are not adjacent). -/
@[ext]
structure TDGraph (V : Type*) where
  /-- The underlying simple undirected graph. -/
  graph : SimpleGraph V
  /-- Directed arrival function for traversing from `u` to `v`. -/
  arrival : V → V → ArrivalFn
  /-- Non-edges have infinite arrival function. -/
  arrival_eq_infty_of_not_adj : ∀ ⦃u v : V⦄, ¬ graph.Adj u v → arrival u v = ArrivalFn.infty

namespace TDGraph

variable {V : Type*}

/-- The arrival function along a walk `w` in `G` (`main.tex:111`). -/
def walkArrival (G : TDGraph V) : ∀ {u v : V}, G.graph.Walk u v → ArrivalFn
  | _, _, .nil => ArrivalFn.id
  | u, _, .cons (v := v) _ w => (G.walkArrival w).comp (G.arrival u v)

/-- Arrival function of the empty walk is the identity. -/
@[simp]
theorem walkArrival_nil (G : TDGraph V) (u : V) :
    G.walkArrival (SimpleGraph.Walk.nil : G.graph.Walk u u) = ArrivalFn.id := by
  rfl

/-- Arrival function of `cons` composes the first edge then the rest of the walk. -/
@[simp]
theorem walkArrival_cons (G : TDGraph V) {u v w : V} (h : G.graph.Adj u v) (p : G.graph.Walk v w) :
    G.walkArrival (.cons h p) = (G.walkArrival p).comp (G.arrival u v) := by
  rfl

/-- Arrival function of a copied walk is unchanged. -/
@[simp]
theorem walkArrival_copy (G : TDGraph V) {u v u' v' : V} (p : G.graph.Walk u v)
    (hu : u = u') (hv : v = v') :
    G.walkArrival (p.copy hu hv) = G.walkArrival p := by
  subst hu hv
  rfl

/-- Arrival function of concatenated walks is the composition of their arrival functions. -/
theorem walkArrival_append (G : TDGraph V) {u v w : V} (p : G.graph.Walk u v)
    (q : G.graph.Walk v w) :
    G.walkArrival (p.append q) = (G.walkArrival q).comp (G.walkArrival p) := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.nil_append, walkArrival_nil, ArrivalFn.comp_id]
  | cons h p ih =>
    simp only [SimpleGraph.Walk.cons_append, walkArrival_cons, ih, ArrivalFn.comp_assoc]

/-- Arrival function of `concat` composes the final edge after the prefix walk. -/
theorem walkArrival_concat (G : TDGraph V) {u v w : V} (p : G.graph.Walk u v)
    (h : G.graph.Adj v w) :
    G.walkArrival (p.concat h) = (G.arrival v w).comp (G.walkArrival p) := by
  rw [SimpleGraph.Walk.concat_eq_append, walkArrival_append, walkArrival_cons, walkArrival_nil,
    ArrivalFn.id_comp]

/-- Splitting a walk at an intermediate vertex factors its arrival function. -/
theorem walkArrival_dropUntil_comp_takeUntil [DecidableEq V] (G : TDGraph V) {u v w : V}
    (p : G.graph.Walk u v) (hw : w ∈ p.support) :
    (G.walkArrival (p.dropUntil w hw)).comp (G.walkArrival (p.takeUntil w hw)) =
      G.walkArrival p := by
  rw [← walkArrival_append, SimpleGraph.Walk.take_spec]

/-- Dropping a prefix never increases arrival time because traversal times are nonnegative. -/
theorem walkArrival_dropUntil_le [DecidableEq V] (G : TDGraph V) {u v w : V}
    (p : G.graph.Walk u v) (hw : w ∈ p.support) :
    G.walkArrival (p.dropUntil w hw) ≤ G.walkArrival p := by
  intro t
  rw [← walkArrival_dropUntil_comp_takeUntil G p hw, ArrivalFn.comp_apply]
  exact (G.walkArrival (p.dropUntil w hw)).mono ((G.walkArrival (p.takeUntil w hw)).le_apply t)

/-- Bypassing cycles in a walk never increases its arrival function (`main.tex:228-235`). -/
theorem walkArrival_bypass_le [DecidableEq V] (G : TDGraph V) {u v : V} (p : G.graph.Walk u v) :
    G.walkArrival p.bypass ≤ G.walkArrival p := by
  induction p with
  | nil => exact le_rfl
  | @cons a b c h q ih =>
    intro t
    change G.walkArrival (if hs : a ∈ q.bypass.support then q.bypass.dropUntil a hs
      else .cons h q.bypass) t ≤ G.walkArrival (.cons h q) t
    split_ifs with hs
    · have h1 := walkArrival_dropUntil_le G q.bypass hs t
      have h2 := (G.walkArrival q.bypass).mono ((G.arrival a b).le_apply t)
      have h3 := ih ((G.arrival a b) t)
      rw [walkArrival_cons, ArrivalFn.comp_apply]
      exact (h1.trans h2).trans h3
    · rw [walkArrival_cons, walkArrival_cons, ArrivalFn.comp_apply, ArrivalFn.comp_apply]
      exact ih ((G.arrival a b) t)

/-- The end-to-end arrival function `A_{(s, d)}^G` (`main.tex:111`), defined as the pointwise
infimum of `walkArrival` over all simple `s`-to-`d` paths in `G`. -/
noncomputable def endToEndArrival (G : TDGraph V) (s d : V) : ArrivalFn :=
  ArrivalFn.iInf fun p : G.graph.Path s d ↦ G.walkArrival p.1

/-- `endToEndArrival` is bounded above by the arrival function of every simple path. -/
theorem endToEndArrival_le_path (G : TDGraph V) {s d : V} (p : G.graph.Path s d) :
    G.endToEndArrival s d ≤ G.walkArrival p.1 :=
  ArrivalFn.iInf_le (fun q : G.graph.Path s d ↦ G.walkArrival q.1) p

/-- `endToEndArrival` is bounded above by the arrival function of every walk. -/
theorem endToEndArrival_le_walkArrival (G : TDGraph V) {s d : V} (w : G.graph.Walk s d) :
    G.endToEndArrival s d ≤ G.walkArrival w := by
  classical
  exact (G.endToEndArrival_le_path w.toPath).trans (G.walkArrival_bypass_le w)

/-- `endToEndArrival` equals the pointwise infimum over all walks. -/
theorem endToEndArrival_eq_iInf_walk (G : TDGraph V) (s d : V) :
    G.endToEndArrival s d = ArrivalFn.iInf fun w : G.graph.Walk s d ↦ G.walkArrival w := by
  apply le_antisymm
  · exact ArrivalFn.le_iInf fun w ↦ G.endToEndArrival_le_walkArrival w
  · exact ArrivalFn.le_iInf fun p ↦
      ArrivalFn.iInf_le (fun w : G.graph.Walk s d ↦ G.walkArrival w) p.1

/-- The end-to-end arrival function from a vertex to itself is the identity (`main.tex:111`). -/
@[simp]
theorem endToEndArrival_self (G : TDGraph V) (s : V) :
    G.endToEndArrival s s = ArrivalFn.id := by
  apply le_antisymm
  · exact (G.endToEndArrival_le_walkArrival SimpleGraph.Walk.nil).trans (by rw [walkArrival_nil])
  · intro t
    rw [ArrivalFn.id_apply]
    exact (G.endToEndArrival s s).le_apply t

/-- `endToEndArrival u v` is at most the direct edge arrival function `G.arrival u v`. -/
theorem endToEndArrival_le_arrival (G : TDGraph V) (u v : V) :
    G.endToEndArrival u v ≤ G.arrival u v := by
  by_cases hadj : G.graph.Adj u v
  · have hw := G.endToEndArrival_le_walkArrival (.cons hadj .nil)
    simpa only [walkArrival_cons, walkArrival_nil, ArrivalFn.id_comp] using hw
  · rw [G.arrival_eq_infty_of_not_adj hadj]
    intro t
    rw [ArrivalFn.infty_apply]
    exact le_top

/-- On a finite vertex type, there are finitely many simple `s`-to-`d` paths. -/
theorem finite_path [Finite V] (G : TDGraph V) (s d : V) : Finite (G.graph.Path s d) := by
  let _ : Fintype V := Fintype.ofFinite V
  let f : G.graph.Path s d → (Fin (Fintype.card V) → Option V) :=
    fun p i ↦ p.1.support[i.1]?
  have hinj : Function.Injective f := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ heq
    have hsupp : p.support = q.support := by
      apply List.ext_getElem?
      intro n
      by_cases hn : n < Fintype.card V
      · exact congrFun heq ⟨n, hn⟩
      · have hp_len : p.support.length ≤ Fintype.card V := by
          rw [SimpleGraph.Walk.length_support]
          have := hp.length_lt
          omega
        have hq_len : q.support.length ≤ Fintype.card V := by
          rw [SimpleGraph.Walk.length_support]
          have := hq.length_lt
          omega
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    exact Subtype.ext (SimpleGraph.Walk.ext_support hsupp)
  exact Finite.of_injective f hinj

/-- On a finite graph, `endToEndArrival` equals a finite `Finset.inf` over all simple paths. -/
theorem endToEndArrival_eq_finsetInf [Finite V] (G : TDGraph V) (s d : V) :
    let _ : Finite (G.graph.Path s d) := G.finite_path s d
    let _ : Fintype (G.graph.Path s d) := Fintype.ofFinite _
    G.endToEndArrival s d = ArrivalFn.finsetInf Finset.univ fun p : G.graph.Path s d ↦
      G.walkArrival p.1 := by
  let _ : Finite (G.graph.Path s d) := G.finite_path s d
  let _ : Fintype (G.graph.Path s d) := Fintype.ofFinite _
  apply ArrivalFn.ext_apply
  intro t
  simp only [endToEndArrival, ArrivalFn.iInf_apply, ArrivalFn.finsetInf_apply]
  rw [Finset.inf_eq_iInf]
  simp only [Finset.mem_univ, iInf_pos]

/-- On a finite graph, if `G.endToEndArrival s d t ≠ ⊤`, there exists a simple path achieving it. -/
theorem exists_isPath_eq_endToEndArrival [Finite V] (G : TDGraph V) {s d : V} {t : ℝ≥0∞}
    (hfin : G.endToEndArrival s d t ≠ ⊤) :
    ∃ p : G.graph.Walk s d, p.IsPath ∧ G.walkArrival p t = G.endToEndArrival s d t := by
  let _ : Finite (G.graph.Path s d) := G.finite_path s d
  let _ : Fintype (G.graph.Path s d) := Fintype.ofFinite _
  have hne : (Finset.univ : Finset (G.graph.Path s d)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have htop : G.endToEndArrival s d t = ⊤ := by
      rw [G.endToEndArrival_eq_finsetInf s d, ArrivalFn.finsetInf_apply, hemp, Finset.inf_empty]
    exact hfin htop
  obtain ⟨p, _, hp⟩ :=
    ArrivalFn.exists_mem_eq_finsetInf hne (fun q : G.graph.Path s d ↦ G.walkArrival q.1) t
  rw [← G.endToEndArrival_eq_finsetInf s d] at hp
  exact ⟨p.1, p.2, hp⟩

/-- Triangle inequality for end-to-end arrival functions on finite graphs (`main.tex:270`). -/
theorem endToEndArrival_triangle [Finite V] (G : TDGraph V) (s u d : V) :
    G.endToEndArrival s d ≤ (G.endToEndArrival u d).comp (G.endToEndArrival s u) := by
  intro t
  rw [ArrivalFn.comp_apply]
  by_cases h1 : G.endToEndArrival s u t = ⊤
  · rw [h1, ArrivalFn.map_top]; exact le_top
  · by_cases h2 : G.endToEndArrival u d (G.endToEndArrival s u t) = ⊤
    · rw [h2]; exact le_top
    · obtain ⟨p, _, hp⟩ := G.exists_isPath_eq_endToEndArrival h1
      obtain ⟨q, _, hq⟩ := G.exists_isPath_eq_endToEndArrival h2
      have hle := G.endToEndArrival_le_walkArrival (p.append q) t
      rw [walkArrival_append, ArrivalFn.comp_apply, hp, hq] at hle
      exact hle

/-- If `d` is unreachable from `s`, then `G.endToEndArrival s d = ArrivalFn.infty`. -/
theorem endToEndArrival_eq_infty_of_not_reachable (G : TDGraph V) {s d : V}
    (h : ¬ G.graph.Reachable s d) : G.endToEndArrival s d = ArrivalFn.infty := by
  apply ArrivalFn.ext_apply
  intro t
  rw [endToEndArrival_eq_iInf_walk, ArrivalFn.iInf_apply, ArrivalFn.infty_apply, iInf_eq_top]
  intro w
  exact (h ⟨w⟩).elim

/-- The induced time-dependent subgraph on a vertex subset `S : Set V`. -/
@[expose]
def induce (G : TDGraph V) (S : Set V) : TDGraph S where
  graph := G.graph.induce S
  arrival u v := G.arrival u.1 v.1
  arrival_eq_infty_of_not_adj _ _ h := G.arrival_eq_infty_of_not_adj h

/-- Mapping a walk in `G.induce S` to `G` preserves `walkArrival`. -/
theorem walkArrival_induce_map (G : TDGraph V) (S : Set V) {u v : S}
    (w : (G.graph.induce S).Walk u v) :
    G.walkArrival (w.map (SimpleGraph.Embedding.induce S).toHom) = (G.induce S).walkArrival w := by
  induction w with
  | nil => rfl
  | cons h p ih =>
    rw [SimpleGraph.Walk.map_cons, walkArrival_cons, ih]
    rfl

/-- Mapping a walk in `G` whose support lies in `S` into `G.induce S` preserves `walkArrival`. -/
theorem walkArrival_induce (G : TDGraph V) (S : Set V) {u v : V} (w : G.graph.Walk u v)
    (hw : ∀ x ∈ w.support, x ∈ S) :
    (G.induce S).walkArrival (w.induce S hw) = G.walkArrival w := by
  induction w with
  | nil => rfl
  | @cons a b c h p ih =>
    have ha : a ∈ S := hw a List.mem_cons_self
    have hb : b ∈ S := hw b (List.mem_cons_of_mem _ p.start_mem_support)
    have hp : ∀ x ∈ p.support, x ∈ S := fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)
    change ((G.induce S).walkArrival (p.induce S hp)).comp
      ((G.induce S).arrival ⟨a, ha⟩ ⟨b, hb⟩) = (G.walkArrival p).comp (G.arrival a b)
    rw [ih hp]
    rfl

/-- End-to-end arrival in `G` is at most end-to-end arrival in any induced subgraph `G.induce S`. -/
theorem endToEndArrival_le_induce (G : TDGraph V) (S : Set V) (s d : S) :
    G.endToEndArrival s.1 d.1 ≤ (G.induce S).endToEndArrival s d := by
  rw [endToEndArrival_eq_iInf_walk, endToEndArrival_eq_iInf_walk]
  refine ArrivalFn.le_iInf fun w ↦ ?_
  rw [← G.walkArrival_induce_map S w]
  exact ArrivalFn.iInf_le (fun q : G.graph.Walk s.1 d.1 ↦ G.walkArrival q) _

/-! ### Repeated-Squaring Walk Minima (`walkMinPow`) -/

/-- Any walk `p` can be split at length `m` into prefix `p₁` (length `≤ m`) and suffix `p₂`
(length `≤ p.length - m`). -/
private theorem exists_walk_split {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (m : ℕ) :
    ∃ (w : V) (p₁ : G.Walk u w) (p₂ : G.Walk w v),
      p₁.length ≤ m ∧ p₂.length ≤ p.length - m ∧ p₁.append p₂ = p := by
  induction p generalizing m with
  | nil => exact ⟨_, .nil, .nil, Nat.zero_le _, Nat.zero_le _, rfl⟩
  | @cons a b c h q ih =>
    cases m with
    | zero => exact ⟨a, .nil, .cons h q, le_rfl, le_rfl, rfl⟩
    | succ m =>
      obtain ⟨w, q₁, q₂, h1, h2, happ⟩ := ih m
      refine ⟨w, .cons h q₁, q₂, ?_, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons]; omega
      · simp only [SimpleGraph.Walk.length_cons]; omega
      · simp only [SimpleGraph.Walk.cons_append, happ]

/-- Minimum arrival function over walks of length at most `2 ^ k` between `u` and `v`, computed by
repeated squaring (`k = 0`: walks of length `≤ 1`; `k + 1`: `min_w (f_k(w, v) ∘ f_k(u, w))`). -/
noncomputable def walkMinPow [Fintype V] [DecidableEq V] (G : TDGraph V) :
    ℕ → V → V → ArrivalFn
  | 0, u, v => if u = v then ArrivalFn.id else G.arrival u v
  | k + 1, u, v => ArrivalFn.finsetInf Finset.univ fun w : V ↦
      (G.walkMinPow k w v).comp (G.walkMinPow k u w)

/-- Base case equation for `walkMinPow`. -/
theorem walkMinPow_zero [Fintype V] [DecidableEq V] (G : TDGraph V) (u v : V) :
    G.walkMinPow 0 u v = if u = v then ArrivalFn.id else G.arrival u v := by
  rfl

/-- Inductive step equation for `walkMinPow`. -/
theorem walkMinPow_succ [Fintype V] [DecidableEq V] (G : TDGraph V) (k : ℕ) (u v : V) :
    G.walkMinPow (k + 1) u v =
      ArrivalFn.finsetInf Finset.univ fun w : V ↦
        (G.walkMinPow k w v).comp (G.walkMinPow k u w) := by
  rfl

/-- Every walk of length at most `2 ^ k` is bounded below by `walkMinPow G k`. -/
theorem walkMinPow_le_walkArrival [Fintype V] [DecidableEq V] (G : TDGraph V) :
    ∀ (k : ℕ) {u v : V} (p : G.graph.Walk u v), p.length ≤ 2 ^ k →
      G.walkMinPow k u v ≤ G.walkArrival p
  | 0, u, v, p, hp => by
    cases p with
    | nil =>
      simp only [walkMinPow, ↓reduceIte, walkArrival_nil]
      exact le_rfl
    | @cons a b c h q =>
      cases q with
      | nil =>
        simp only [walkMinPow, walkArrival_cons, walkArrival_nil, ArrivalFn.id_comp]
        split_ifs with hab
        · subst hab; exact (h.ne rfl).elim
        · exact le_rfl
      | cons _ _ =>
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
  | k + 1, u, v, p, hp => by
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    obtain ⟨w, p₁, p₂, hlen1, hlen2, hspec⟩ := exists_walk_split p (2 ^ k)
    have hlen2' : p₂.length ≤ 2 ^ k := by omega
    have h1 : G.walkMinPow k u w ≤ G.walkArrival p₁ :=
      G.walkMinPow_le_walkArrival k p₁ hlen1
    have h2 : G.walkMinPow k w v ≤ G.walkArrival p₂ :=
      G.walkMinPow_le_walkArrival k p₂ hlen2'
    have hcomp : (G.walkMinPow k w v).comp (G.walkMinPow k u w) ≤ G.walkArrival p := by
      calc
        (G.walkMinPow k w v).comp (G.walkMinPow k u w)
            ≤ (G.walkArrival p₂).comp (G.walkArrival p₁) := ArrivalFn.comp_le_comp h2 h1
        _ = G.walkArrival (p₁.append p₂) := (G.walkArrival_append p₁ p₂).symm
        _ = G.walkArrival p := by rw [hspec]
    exact (ArrivalFn.finsetInf_le (s := Finset.univ) (Finset.mem_univ w)).trans hcomp

/-- `endToEndArrival` is bounded above by `walkMinPow G k` for every `k`. -/
theorem endToEndArrival_le_walkMinPow [Fintype V] [DecidableEq V] (G : TDGraph V) :
    ∀ (k : ℕ) (u v : V), G.endToEndArrival u v ≤ G.walkMinPow k u v
  | 0, u, v => by
    simp only [walkMinPow]
    split_ifs with huv
    · subst huv; rw [endToEndArrival_self]
    · exact G.endToEndArrival_le_arrival u v
  | k + 1, u, v => by
    refine ArrivalFn.le_finsetInf fun w _ ↦ ?_
    have h1 := G.endToEndArrival_le_walkMinPow k u w
    have h2 := G.endToEndArrival_le_walkMinPow k w v
    exact (G.endToEndArrival_triangle u w v).trans (ArrivalFn.comp_le_comp h2 h1)

/-- For `Fintype.card V ≤ 2 ^ k + 1`, `walkMinPow G k` equals `endToEndArrival`. -/
theorem endToEndArrival_eq_walkMinPow [Fintype V] [DecidableEq V] (G : TDGraph V) {k : ℕ}
    (hk : Fintype.card V ≤ 2 ^ k + 1) (s d : V) :
    G.endToEndArrival s d = G.walkMinPow k s d := by
  apply le_antisymm
  · exact G.endToEndArrival_le_walkMinPow k s d
  · refine ArrivalFn.le_iInf fun p : G.graph.Path s d ↦ ?_
    have hlen : p.1.length < Fintype.card V := p.2.length_lt
    exact G.walkMinPow_le_walkArrival k p.1 (by omega)

end TDGraph

/-! ### Time-Dependent Multigraphs & Section 4.1 Transformations (`lem:transformations_work`) -/

/-- A time-dependent undirected multigraph (`arXiv:1706.01508`, Section 2.2 & Section 4.1):
each edge `e : E` connects `src e` and `dst e` with forward arrival function `fwd e`
(from `src e` to `dst e`) and backward arrival function `bwd e` (from `dst e` to `src e`). -/
@[ext]
structure TDMultigraph (V E : Type*) where
  /-- First endpoint of each edge. -/
  src : E → V
  /-- Second endpoint of each edge. -/
  dst : E → V
  /-- Arrival function from `src e` to `dst e`. -/
  fwd : E → ArrivalFn
  /-- Arrival function from `dst e` to `src e`. -/
  bwd : E → ArrivalFn

namespace TDMultigraph

variable {V E : Type*}

/-- A walk in a time-dependent multigraph, recording the traversed edge and orientation at each
step. -/
inductive MWalk (M : TDMultigraph V E) : V → V → Type _
  | nil {u : V} : MWalk M u u
  | consFwd {u v w : V} (e : E) (hs : M.src e = u) (hd : M.dst e = v) (p : MWalk M v w) :
      MWalk M u w
  | consBwd {u v w : V} (e : E) (hs : M.dst e = u) (hd : M.src e = v) (p : MWalk M v w) :
      MWalk M u w

/-- The arrival function along a multigraph walk. -/
def mwalkArrival (M : TDMultigraph V E) : ∀ {u v : V}, M.MWalk u v → ArrivalFn
  | _, _, .nil => ArrivalFn.id
  | _, _, .consFwd e _ _ p => (M.mwalkArrival p).comp (M.fwd e)
  | _, _, .consBwd e _ _ p => (M.mwalkArrival p).comp (M.bwd e)

/-- Concatenation of multigraph walks. -/
def MWalk.append {M : TDMultigraph V E} {u v w : V} :
    M.MWalk u v → M.MWalk v w → M.MWalk u w
  | .nil, q => q
  | .consFwd e hs hd p, q => .consFwd e hs hd (p.append q)
  | .consBwd e hs hd p, q => .consBwd e hs hd (p.append q)

/-- Arrival function of concatenated multigraph walks is the composition. -/
theorem mwalkArrival_append (M : TDMultigraph V E) {u v w : V}
    (p : M.MWalk u v) (q : M.MWalk v w) :
    M.mwalkArrival (p.append q) = (M.mwalkArrival q).comp (M.mwalkArrival p) := by
  induction p with
  | nil => simp only [MWalk.append, mwalkArrival, ArrivalFn.comp_id]
  | consFwd e hs hd p ih =>
    simp only [MWalk.append, mwalkArrival, ih, ArrivalFn.comp_assoc]
  | consBwd e hs hd p ih =>
    simp only [MWalk.append, mwalkArrival, ih, ArrivalFn.comp_assoc]

/-- The support vertex list of a multigraph walk. -/
def MWalk.support {M : TDMultigraph V E} : ∀ {u v : V}, M.MWalk u v → List V
  | u, _, .nil => [u]
  | u, _, .consFwd _ _ _ p => u :: p.support
  | u, _, .consBwd _ _ _ p => u :: p.support

/-- The number of edges in a multigraph walk. -/
def MWalk.length {M : TDMultigraph V E} : ∀ {u v : V}, M.MWalk u v → ℕ
  | _, _, .nil => 0
  | _, _, .consFwd _ _ _ p => p.length + 1
  | _, _, .consBwd _ _ _ p => p.length + 1

/-- End-to-end arrival function between `s` and `d` in a time-dependent multigraph. -/
noncomputable def endToEndArrival (M : TDMultigraph V E) (s d : V) : ArrivalFn :=
  ArrivalFn.iInf fun w : M.MWalk s d ↦ M.mwalkArrival w

/-- `endToEndArrival` in a multigraph is bounded above by every multigraph walk. -/
theorem endToEndArrival_le_mwalkArrival (M : TDMultigraph V E) {s d : V} (w : M.MWalk s d) :
    M.endToEndArrival s d ≤ M.mwalkArrival w :=
  ArrivalFn.iInf_le (fun q : M.MWalk s d ↦ M.mwalkArrival q) w

/-- One-step forward bound on `endToEndArrival`. -/
theorem endToEndArrival_le_comp_fwd (M : TDMultigraph V E) {u v z : V} {e : E}
    (hs : M.src e = u) (hd : M.dst e = v) :
    M.endToEndArrival u z ≤ (M.endToEndArrival v z).comp (M.fwd e) := by
  intro t
  rw [endToEndArrival, ArrivalFn.comp_apply, endToEndArrival, ArrivalFn.iInf_apply,
    ArrivalFn.iInf_apply]
  refine le_iInf fun q ↦ ?_
  have hle := iInf_le (fun r : M.MWalk u z ↦ M.mwalkArrival r t) (.consFwd e hs hd q)
  simpa only [mwalkArrival, ArrivalFn.comp_apply] using hle

/-- One-step backward bound on `endToEndArrival`. -/
theorem endToEndArrival_le_comp_bwd (M : TDMultigraph V E) {u v z : V} {e : E}
    (hs : M.dst e = u) (hd : M.src e = v) :
    M.endToEndArrival u z ≤ (M.endToEndArrival v z).comp (M.bwd e) := by
  intro t
  rw [endToEndArrival, ArrivalFn.comp_apply, endToEndArrival, ArrivalFn.iInf_apply,
    ArrivalFn.iInf_apply]
  refine le_iInf fun q ↦ ?_
  have hle := iInf_le (fun r : M.MWalk u z ↦ M.mwalkArrival r t) (.consBwd e hs hd q)
  simpa only [mwalkArrival, ArrivalFn.comp_apply] using hle

/-- Single-step arrival function between `u` and `v` in `M` (infimum over all edges connecting `u`
to `v` in either orientation, or `infty` if no such edge exists). -/
noncomputable def edgeArrival (M : TDMultigraph V E) (u v : V) : ArrivalFn := by
  classical
  exact ArrivalFn.iInf fun e : E ↦
    (if M.src e = u ∧ M.dst e = v then M.fwd e else ArrivalFn.infty).pointMin
      (if M.dst e = u ∧ M.src e = v then M.bwd e else ArrivalFn.infty)

/-- Every forward edge traversal bounds `edgeArrival` from above. -/
theorem edgeArrival_le_fwd (M : TDMultigraph V E) {e : E} {u v : V}
    (hs : M.src e = u) (hd : M.dst e = v) : M.edgeArrival u v ≤ M.fwd e := by
  classical
  intro t
  have h1 : M.edgeArrival u v t ≤
      ((if M.src e = u ∧ M.dst e = v then M.fwd e else ArrivalFn.infty).pointMin
        (if M.dst e = u ∧ M.src e = v then M.bwd e else ArrivalFn.infty)) t := by
    unfold edgeArrival
    convert ArrivalFn.iInf_le _ e t using 2
  refine h1.trans ((ArrivalFn.pointMin_le_left _ _ t).trans ?_)
  simp only [hs, hd, and_self, ↓reduceIte, le_refl]

/-- Every backward edge traversal bounds `edgeArrival` from above. -/
theorem edgeArrival_le_bwd (M : TDMultigraph V E) {e : E} {u v : V}
    (hs : M.dst e = u) (hd : M.src e = v) : M.edgeArrival u v ≤ M.bwd e := by
  classical
  intro t
  have h1 : M.edgeArrival u v t ≤
      ((if M.src e = u ∧ M.dst e = v then M.fwd e else ArrivalFn.infty).pointMin
        (if M.dst e = u ∧ M.src e = v then M.bwd e else ArrivalFn.infty)) t := by
    unfold edgeArrival
    convert ArrivalFn.iInf_le _ e t using 2
  refine h1.trans ((ArrivalFn.pointMin_le_right _ _ t).trans ?_)
  simp only [hs, hd, and_self, ↓reduceIte, le_refl]

/-- Universal lower bound on `edgeArrival`: if `f` is below every forward and backward edge
between `u` and `v`, then `f ≤ M.edgeArrival u v`. -/
theorem le_edgeArrival (M : TDMultigraph V E) {u v : V} {f : ArrivalFn}
    (hfwd : ∀ e : E, M.src e = u → M.dst e = v → f ≤ M.fwd e)
    (hbwd : ∀ e : E, M.dst e = u → M.src e = v → f ≤ M.bwd e) :
    f ≤ M.edgeArrival u v := by
  classical
  intro t
  unfold edgeArrival
  simp only [ArrivalFn.iInf_apply, ArrivalFn.pointMin_apply]
  refine le_iInf fun e ↦ le_min ?_ ?_
  · split_ifs with hdir
    · exact hfwd e hdir.1 hdir.2 t
    · rw [ArrivalFn.infty_apply]; exact le_top
  · split_ifs with hdir
    · exact hbwd e hdir.1 hdir.2 t
    · rw [ArrivalFn.infty_apply]; exact le_top

/-- On a finite edge set, if `M.edgeArrival u v t ≠ ⊤`, it is attained by some oriented edge. -/
theorem exists_edge_eq_edgeArrival [Finite E] (M : TDMultigraph V E) {u v : V} {t : ℝ≥0∞}
    (hfin : M.edgeArrival u v t ≠ ⊤) :
    ∃ e : E, (M.src e = u ∧ M.dst e = v ∧ M.fwd e t = M.edgeArrival u v t) ∨
      (M.dst e = u ∧ M.src e = v ∧ M.bwd e t = M.edgeArrival u v t) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let g : E → ℝ≥0∞ := fun e ↦
    min (if M.src e = u ∧ M.dst e = v then M.fwd e t else ⊤)
      (if M.dst e = u ∧ M.src e = v then M.bwd e t else ⊤)
  have hval : M.edgeArrival u v t = ⨅ e : E, g e := by
    unfold edgeArrival
    simp only [ArrivalFn.iInf_apply, ArrivalFn.pointMin_apply, g]
    congr 1
    ext e
    congr 1 <;> split_ifs <;> simp only [ArrivalFn.infty_apply]
  have hne : (Finset.univ : Finset E).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : IsEmpty E := ⟨fun e ↦ by
      have := Finset.mem_univ e
      rw [hemp] at this
      exact Finset.notMem_empty e this⟩
    rw [hval, iInf_of_empty] at hfin
    exact hfin rfl
  obtain ⟨e, _, hmin⟩ := Finset.exists_min_image Finset.univ g hne
  have heq : g e = M.edgeArrival u v t := by
    rw [hval]
    exact le_antisymm (le_iInf fun e' ↦ hmin e' (Finset.mem_univ e')) (iInf_le g e)
  have hne_top : g e ≠ ⊤ := heq.symm ▸ hfin
  refine ⟨e, ?_⟩
  rcases min_cases (if M.src e = u ∧ M.dst e = v then M.fwd e t else ⊤)
    (if M.dst e = u ∧ M.src e = v then M.bwd e t else ⊤) with ⟨hm, _⟩ | ⟨hm, _⟩
  · have h1 : (if M.src e = u ∧ M.dst e = v then M.fwd e t else ⊤) = M.edgeArrival u v t :=
      hm.symm.trans heq
    split_ifs at h1 with hdir
    · exact Or.inl ⟨hdir.1, hdir.2, h1⟩
    · exact (hfin h1.symm).elim
  · have h1 : (if M.dst e = u ∧ M.src e = v then M.bwd e t else ⊤) = M.edgeArrival u v t :=
      hm.symm.trans heq
    split_ifs at h1 with hdir
    · exact Or.inr ⟨hdir.1, hdir.2, h1⟩
    · exact (hfin h1.symm).elim

/-- The simple time-dependent graph obtained by collapsing all parallel edges via pointwise
infimum and removing self-loops. -/
@[expose]
noncomputable def toTDGraph (M : TDMultigraph V E) : TDGraph V where
  graph := {
    Adj u v := u ≠ v ∧ ∃ e : E, (M.src e = u ∧ M.dst e = v) ∨ (M.dst e = u ∧ M.src e = v)
    symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ he ↦
      he.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩
  }
  arrival u v := by
    classical
    exact if u = v then ArrivalFn.infty else M.edgeArrival u v
  arrival_eq_infty_of_not_adj u v h := by
    classical
    split_ifs with huv
    · rfl
    · apply le_antisymm
      · intro t; rw [ArrivalFn.infty_apply]; exact le_top
      · refine M.le_edgeArrival ?_ ?_
        · intro e hs hd; exact (h ⟨huv, e, Or.inl ⟨hs, hd⟩⟩).elim
        · intro e hs hd; exact (h ⟨huv, e, Or.inr ⟨hs, hd⟩⟩).elim

/-- On a finite multigraph, `M.endToEndArrival` equals `M.toTDGraph.endToEndArrival`. -/
theorem endToEndArrival_eq_toTDGraph [Finite E] (M : TDMultigraph V E) (s d : V) :
    M.endToEndArrival s d = M.toTDGraph.endToEndArrival s d := by
  classical
  apply le_antisymm
  · rw [TDGraph.endToEndArrival_eq_iInf_walk]
    refine ArrivalFn.le_iInf fun w ↦ ?_
    induction w with
    | nil => exact M.endToEndArrival_le_mwalkArrival .nil
    | @cons u v z hadj q ih =>
      intro t
      have huv : u ≠ v := hadj.1
      have harr : M.toTDGraph.arrival u v t = M.edgeArrival u v t := by
        simp only [toTDGraph, huv, ↓reduceIte]
      rw [TDGraph.walkArrival_cons, ArrivalFn.comp_apply, harr]
      by_cases htop : M.edgeArrival u v t = ⊤
      · rw [htop, ArrivalFn.map_top]; exact le_top
      · obtain ⟨e, ⟨hs, hd, heq⟩ | ⟨hs, hd, heq⟩⟩ := M.exists_edge_eq_edgeArrival htop
        · have htri := M.endToEndArrival_le_comp_fwd (z := z) hs hd t
          rw [ArrivalFn.comp_apply, heq] at htri
          exact htri.trans (ih (M.edgeArrival u v t))
        · have htri := M.endToEndArrival_le_comp_bwd (z := z) hs hd t
          rw [ArrivalFn.comp_apply, heq] at htri
          exact htri.trans (ih (M.edgeArrival u v t))
  · refine ArrivalFn.le_iInf fun w ↦ ?_
    induction w with
    | nil => exact M.toTDGraph.endToEndArrival_le_walkArrival .nil
    | @consFwd u v z e hs hd p ih =>
      intro t
      rw [mwalkArrival, ArrivalFn.comp_apply]
      by_cases huv : u = v
      · subst huv
        exact (ih t).trans ((M.mwalkArrival p).mono ((M.fwd e).le_apply t))
      · have hadj : M.toTDGraph.graph.Adj u v := ⟨huv, e, Or.inl ⟨hs, hd⟩⟩
        have hle : M.toTDGraph.arrival u v t ≤ M.fwd e t := by
          simp only [toTDGraph, huv, ↓reduceIte]
          exact M.edgeArrival_le_fwd hs hd t
        have htri : M.toTDGraph.endToEndArrival u z t ≤
            M.toTDGraph.endToEndArrival v z (M.toTDGraph.arrival u v t) := by
          rw [TDGraph.endToEndArrival_eq_iInf_walk, TDGraph.endToEndArrival_eq_iInf_walk,
            ArrivalFn.iInf_apply, ArrivalFn.iInf_apply]
          refine le_iInf fun q ↦ ?_
          have hq := iInf_le (fun r : M.toTDGraph.graph.Walk u z ↦ M.toTDGraph.walkArrival r t)
            (.cons hadj q)
          simpa only [TDGraph.walkArrival_cons, ArrivalFn.comp_apply] using hq
        exact htri.trans (((M.toTDGraph.endToEndArrival v z).mono hle).trans (ih (M.fwd e t)))
    | @consBwd u v z e hs hd p ih =>
      intro t
      rw [mwalkArrival, ArrivalFn.comp_apply]
      by_cases huv : u = v
      · subst huv
        exact (ih t).trans ((M.mwalkArrival p).mono ((M.bwd e).le_apply t))
      · have hadj : M.toTDGraph.graph.Adj u v := ⟨huv, e, Or.inr ⟨hs, hd⟩⟩
        have hle : M.toTDGraph.arrival u v t ≤ M.bwd e t := by
          simp only [toTDGraph, huv, ↓reduceIte]
          exact M.edgeArrival_le_bwd hs hd t
        have htri : M.toTDGraph.endToEndArrival u z t ≤
            M.toTDGraph.endToEndArrival v z (M.toTDGraph.arrival u v t) := by
          rw [TDGraph.endToEndArrival_eq_iInf_walk, TDGraph.endToEndArrival_eq_iInf_walk,
            ArrivalFn.iInf_apply, ArrivalFn.iInf_apply]
          refine le_iInf fun q ↦ ?_
          have hq := iInf_le (fun r : M.toTDGraph.graph.Walk u z ↦ M.toTDGraph.walkArrival r t)
            (.cons hadj q)
          simpa only [TDGraph.walkArrival_cons, ArrivalFn.comp_apply] using hq
        exact htri.trans (((M.toTDGraph.endToEndArrival v z).mono hle).trans (ih (M.bwd e t)))

/-- Parallel reduction (Equation (2), `main.tex:260`): replaces two parallel edges `e₁ ≠ e₂`
sharing endpoints `u, v` with a single edge whose arrival functions are the pointwise minima
`min(A_{(uv)_1}, A_{(uv)_2})` and `min(A_{(vu)_1}, A_{(vu)_2})`. -/
def parallelReduce [DecidableEq E] (M : TDMultigraph V E) (e₁ e₂ : E) :
    TDMultigraph V {e : E // e ≠ e₂} where
  src e := M.src e.1
  dst e := M.dst e.1
  fwd e := if e.1 = e₁ then (M.fwd e₁).pointMin (M.fwd e₂) else M.fwd e.1
  bwd e := if e.1 = e₁ then (M.bwd e₁).pointMin (M.bwd e₂) else M.bwd e.1

/-- **Lemma `lem:transformations_work`, part 1 (`main.tex:266-268`, Equation (2))**:
parallel reduction preserves end-to-end arrival functions between all pairs of vertices. -/
theorem lem_transformations_work_parallel [DecidableEq E] (M : TDMultigraph V E)
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) (hsrc : M.src e₁ = M.src e₂) (hdst : M.dst e₁ = M.dst e₂)
    (s d : V) :
    (M.parallelReduce e₁ e₂).endToEndArrival s d = M.endToEndArrival s d := by
  let M' := M.parallelReduce e₁ e₂
  apply le_antisymm
  · refine ArrivalFn.le_iInf fun w ↦ ?_
    induction w with
    | nil => exact M'.endToEndArrival_le_mwalkArrival .nil
    | @consFwd u v z e hs hd p ih =>
      intro t
      rw [mwalkArrival, ArrivalFn.comp_apply]
      by_cases he : e = e₂
      · subst e
        have htri := M'.endToEndArrival_le_comp_fwd (e := ⟨e₁, hne⟩) (z := z)
          (hsrc.trans hs) (hdst.trans hd) t
        have hle : M'.fwd ⟨e₁, hne⟩ t ≤ M.fwd e₂ t := by
          simp only [M', parallelReduce, ↓reduceIte]
          exact ArrivalFn.pointMin_le_right _ _ t
        rw [ArrivalFn.comp_apply] at htri
        exact htri.trans (((M'.endToEndArrival v z).mono hle).trans (ih (M.fwd e₂ t)))
      · have htri := M'.endToEndArrival_le_comp_fwd (e := ⟨e, he⟩) (z := z) hs hd t
        have hle : M'.fwd ⟨e, he⟩ t ≤ M.fwd e t := by
          simp only [M', parallelReduce]
          split_ifs with h1
          · subst h1; exact ArrivalFn.pointMin_le_left _ _ t
          · exact le_rfl
        rw [ArrivalFn.comp_apply] at htri
        exact htri.trans (((M'.endToEndArrival v z).mono hle).trans (ih (M.fwd e t)))
    | @consBwd u v z e hs hd p ih =>
      intro t
      rw [mwalkArrival, ArrivalFn.comp_apply]
      by_cases he : e = e₂
      · subst e
        have htri := M'.endToEndArrival_le_comp_bwd (e := ⟨e₁, hne⟩) (z := z)
          (hdst.trans hs) (hsrc.trans hd) t
        have hle : M'.bwd ⟨e₁, hne⟩ t ≤ M.bwd e₂ t := by
          simp only [M', parallelReduce, ↓reduceIte]
          exact ArrivalFn.pointMin_le_right _ _ t
        rw [ArrivalFn.comp_apply] at htri
        exact htri.trans (((M'.endToEndArrival v z).mono hle).trans (ih (M.bwd e₂ t)))
      · have htri := M'.endToEndArrival_le_comp_bwd (e := ⟨e, he⟩) (z := z) hs hd t
        have hle : M'.bwd ⟨e, he⟩ t ≤ M.bwd e t := by
          simp only [M', parallelReduce]
          split_ifs with h1
          · subst h1; exact ArrivalFn.pointMin_le_left _ _ t
          · exact le_rfl
        rw [ArrivalFn.comp_apply] at htri
        exact htri.trans (((M'.endToEndArrival v z).mono hle).trans (ih (M.bwd e t)))
  · refine ArrivalFn.le_iInf fun w ↦ ?_
    induction w with
    | nil => exact M.endToEndArrival_le_mwalkArrival .nil
    | @consFwd u v z e hs hd p ih =>
      intro t
      rw [mwalkArrival, ArrivalFn.comp_apply]
      have hchoice : ∃ e' : E, M.src e' = u ∧ M.dst e' = v ∧ M.fwd e' t = M'.fwd e t := by
        simp only [M', parallelReduce]
        split_ifs with h1
        · subst h1
          rw [ArrivalFn.pointMin_apply]
          rcases min_cases (M.fwd e.1 t) (M.fwd e₂ t) with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact ⟨e.1, hs, hd, hm.symm⟩
          · exact ⟨e₂, hsrc.symm.trans hs, hdst.symm.trans hd, hm.symm⟩
        · exact ⟨e.1, hs, hd, rfl⟩
      obtain ⟨e', hs', hd', hval⟩ := hchoice
      have htri := M.endToEndArrival_le_comp_fwd (z := z) hs' hd' t
      rw [ArrivalFn.comp_apply, hval] at htri
      exact htri.trans (ih (M'.fwd e t))
    | @consBwd u v z e hs hd p ih =>
      intro t
      rw [mwalkArrival, ArrivalFn.comp_apply]
      have hchoice : ∃ e' : E, M.dst e' = u ∧ M.src e' = v ∧ M.bwd e' t = M'.bwd e t := by
        simp only [M', parallelReduce]
        split_ifs with h1
        · subst h1
          rw [ArrivalFn.pointMin_apply]
          rcases min_cases (M.bwd e.1 t) (M.bwd e₂ t) with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact ⟨e.1, hs, hd, hm.symm⟩
          · exact ⟨e₂, hdst.symm.trans hs, hsrc.symm.trans hd, hm.symm⟩
        · exact ⟨e.1, hs, hd, rfl⟩
      obtain ⟨e', hs', hd', hval⟩ := hchoice
      have htri := M.endToEndArrival_le_comp_bwd (z := z) hs' hd' t
      rw [ArrivalFn.comp_apply, hval] at htri
      exact htri.trans (ih (M'.bwd e t))

/-- Self-loop deletion ($R_0$, `main.tex:124, 258`): deletes a self-loop `e₀` with
`M.src e₀ = M.dst e₀`. -/
def deleteSelfLoop (M : TDMultigraph V E) (e₀ : E) :
    TDMultigraph V {e : E // e ≠ e₀} where
  src e := M.src e.1
  dst e := M.dst e.1
  fwd e := M.fwd e.1
  bwd e := M.bwd e.1

/-- Self-loop deletion ($R_0$) preserves end-to-end arrival functions (`main.tex:258`). -/
theorem lem_transformations_work_selfLoop (M : TDMultigraph V E) {e₀ : E}
    (hloop : M.src e₀ = M.dst e₀) (s d : V) :
    (M.deleteSelfLoop e₀).endToEndArrival s d = M.endToEndArrival s d := by
  let M' := M.deleteSelfLoop e₀
  apply le_antisymm
  · refine ArrivalFn.le_iInf fun w ↦ ?_
    induction w with
    | nil => exact M'.endToEndArrival_le_mwalkArrival .nil
    | @consFwd u v z e hs hd p ih =>
      intro t
      rw [mwalkArrival, ArrivalFn.comp_apply]
      by_cases he : e = e₀
      · subst he
        have huv : u = v := hs.symm.trans (hloop.trans hd)
        subst huv
        exact (ih t).trans ((M.mwalkArrival p).mono ((M.fwd e).le_apply t))
      · have htri := M'.endToEndArrival_le_comp_fwd (e := ⟨e, he⟩) (z := z) hs hd t
        rw [ArrivalFn.comp_apply] at htri
        exact htri.trans (ih (M.fwd e t))
    | @consBwd u v z e hs hd p ih =>
      intro t
      rw [mwalkArrival, ArrivalFn.comp_apply]
      by_cases he : e = e₀
      · subst he
        have huv : u = v := hs.symm.trans (hloop.symm.trans hd)
        subst huv
        exact (ih t).trans ((M.mwalkArrival p).mono ((M.bwd e).le_apply t))
      · have htri := M'.endToEndArrival_le_comp_bwd (e := ⟨e, he⟩) (z := z) hs hd t
        rw [ArrivalFn.comp_apply] at htri
        exact htri.trans (ih (M.bwd e t))
  · refine ArrivalFn.le_iInf fun w ↦ ?_
    induction w with
    | nil => exact M.endToEndArrival_le_mwalkArrival .nil
    | @consFwd u v z e hs hd p ih =>
      intro t
      rw [mwalkArrival, ArrivalFn.comp_apply]
      have htri := M.endToEndArrival_le_comp_fwd (e := e.1) (z := z) hs hd t
      rw [ArrivalFn.comp_apply] at htri
      exact htri.trans (ih (M.fwd e.1 t))
    | @consBwd u v z e hs hd p ih =>
      intro t
      rw [mwalkArrival, ArrivalFn.comp_apply]
      have htri := M.endToEndArrival_le_comp_bwd (e := e.1) (z := z) hs hd t
      rw [ArrivalFn.comp_apply] at htri
      exact htri.trans (ih (M.bwd e.1 t))

end TDMultigraph

/-! ### Star-Mesh Transformations on Simple Graphs & Induced-Subgraph Invariant -/

/-- The underlying simple graph after a star-mesh transformation deleting vertex `c` and turning
its neighborhood `N_G(c)` into a clique (`main.tex:153, 262`). -/
@[expose]
def starMeshSimpleGraph {V : Type*} (G : SimpleGraph V) (c : V) :
    SimpleGraph {v : V // v ≠ c} where
  Adj u v := u ≠ v ∧ (G.Adj u.1 v.1 ∨ (G.Adj u.1 c ∧ G.Adj c v.1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp SimpleGraph.Adj.symm fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Characterization of adjacency in `starMeshSimpleGraph`. -/
theorem starMeshSimpleGraph_adj {V : Type*} (G : SimpleGraph V) (c : V)
    {u v : {x : V // x ≠ c}} :
    (starMeshSimpleGraph G c).Adj u v ↔
      u ≠ v ∧ (G.Adj u.1 v.1 ∨ (G.Adj u.1 c ∧ G.Adj c v.1)) := Iff.rfl

/-- Star-mesh transformation on a simple time-dependent graph (`main.tex:262-265`, Equation (3)),
followed immediately by parallel reduction (Equation (2)) on any newly created parallel edges. -/
@[expose]
noncomputable def TDGraph.starMeshSimple {V : Type*} (G : TDGraph V) (c : V) :
    TDGraph {v : V // v ≠ c} where
  graph := starMeshSimpleGraph G.graph c
  arrival u v := by
    classical
    exact if u = v then ArrivalFn.infty
      else (G.arrival u.1 v.1).pointMin ((G.arrival c v.1).comp (G.arrival u.1 c))
  arrival_eq_infty_of_not_adj u v h := by
    classical
    split_ifs with huv
    · rfl
    · have hnot : ¬ G.graph.Adj u.1 v.1 ∧ ¬ (G.graph.Adj u.1 c ∧ G.graph.Adj c v.1) := by
        simpa only [starMeshSimpleGraph_adj, huv, ne_eq, not_false_eq_true, true_and, not_or]
          using h
      rw [G.arrival_eq_infty_of_not_adj hnot.1]
      rcases not_and_or.mp hnot.2 with h1 | h2
      · rw [G.arrival_eq_infty_of_not_adj h1, ArrivalFn.comp_infty, ArrivalFn.pointMin_self]
      · rw [G.arrival_eq_infty_of_not_adj h2, ArrivalFn.infty_comp, ArrivalFn.pointMin_self]

/-- Explicit edge arrival formula for `TDGraph.starMeshSimple` on distinct vertices. -/
theorem TDGraph.starMeshSimple_arrival {V : Type*} (G : TDGraph V) (c : V)
    {u v : {x : V // x ≠ c}} (huv : u ≠ v) :
    (G.starMeshSimple c).arrival u v =
      (G.arrival u.1 v.1).pointMin ((G.arrival c v.1).comp (G.arrival u.1 c)) := by
  classical
  simp only [starMeshSimple, huv, ↓reduceIte]

/-- Pure star-mesh transformation (Equation (3), `main.tex:264`) as a multigraph whose edges are
the old edges not incident to `c` together with one new mesh edge `(u, v)` with arrival function
`A_{cv} ∘ A_{uc}` for every pair of distinct neighbors `u, v` of `c`. -/
def TDGraph.starMeshMultigraph {V : Type*} (G : TDGraph V) (c : V) :
    TDMultigraph {v : V // v ≠ c}
      ({p : {v : V // v ≠ c} × {v : V // v ≠ c} // G.graph.Adj p.1.1 p.2.1} ⊕
        {p : {v : V // v ≠ c} × {v : V // v ≠ c} //
          p.1 ≠ p.2 ∧ G.graph.Adj p.1.1 c ∧ G.graph.Adj c p.2.1}) where
  src
    | .inl e => e.1.1
    | .inr e => e.1.1
  dst
    | .inl e => e.1.2
    | .inr e => e.1.2
  fwd
    | .inl e => G.arrival e.1.1.1 e.1.2.1
    | .inr e => (G.arrival c e.1.2.1).comp (G.arrival e.1.1.1 c)
  bwd
    | .inl e => G.arrival e.1.2.1 e.1.1.1
    | .inr e => (G.arrival c e.1.1.1).comp (G.arrival e.1.2.1 c)

/-- One-step bound for `endToEndArrival` on a `TDGraph`. -/
private theorem TDGraph.endToEndArrival_le_comp_adj {V : Type*} (G : TDGraph V)
    {u v z : V} (h : G.graph.Adj u v) :
    G.endToEndArrival u z ≤ (G.endToEndArrival v z).comp (G.arrival u v) := by
  intro t
  rw [TDGraph.endToEndArrival_eq_iInf_walk, ArrivalFn.comp_apply,
    TDGraph.endToEndArrival_eq_iInf_walk, ArrivalFn.iInf_apply, ArrivalFn.iInf_apply]
  refine le_iInf fun r ↦ ?_
  have hle := iInf_le (fun s' : G.graph.Walk u z ↦ G.walkArrival s' t) (.cons h r)
  simpa only [TDGraph.walkArrival_cons, ArrivalFn.comp_apply] using hle

/-- **Lemma `lem:transformations_work`, part 2 (`main.tex:266-268`, Equation (3))**:
performing a star-mesh transformation (and reducing any resulting parallel edges) on a non-terminal
vertex `c ∉ {s, d}` preserves the end-to-end arrival function `A_{(s, d)}`. -/
theorem lem_transformations_work_starMeshSimple {V : Type*} (G : TDGraph V) (c : V)
    (s d : {v : V // v ≠ c}) :
    (G.starMeshSimple c).endToEndArrival s d = G.endToEndArrival s.1 d.1 := by
  apply le_antisymm
  · refine ArrivalFn.le_iInf fun p : G.graph.Path s.1 d.1 ↦ ?_
    obtain ⟨w, hw⟩ := p
    suffices ∀ (n : ℕ) {u z : V} (hu : u ≠ c) (hz : z ≠ c) (q : G.graph.Walk u z),
        q.IsPath → q.length ≤ n →
          (G.starMeshSimple c).endToEndArrival ⟨u, hu⟩ ⟨z, hz⟩ ≤ G.walkArrival q by
      exact this w.length s.2 d.2 w hw le_rfl
    intro n
    induction n with
    | zero =>
      intro u z hu hz q _ hlen
      cases q with
      | nil => rw [TDGraph.endToEndArrival_self, TDGraph.walkArrival_nil]
      | cons _ _ =>
        simp only [SimpleGraph.Walk.length_cons] at hlen
        omega
    | succ n ih =>
      intro u z hu hz q hq hlen
      cases q with
      | nil => rw [TDGraph.endToEndArrival_self, TDGraph.walkArrival_nil]
      | @cons _ v _ huv q' =>
        by_cases hvc : v = c
        · subst v
          cases q' with
          | nil => exact (hz rfl).elim
          | @cons _ w _ hcw q'' =>
            have hwc : w ≠ c := hcw.ne'
            have huw : (⟨u, hu⟩ : {x : V // x ≠ c}) ≠ ⟨w, hwc⟩ := by
              intro heq
              have hval : u = w := congrArg Subtype.val heq
              have hnodup := hq.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
              exact hnodup.1 (List.mem_cons_of_mem _ (hval ▸ q''.start_mem_support))
            have hadj' : (G.starMeshSimple c).graph.Adj ⟨u, hu⟩ ⟨w, hwc⟩ :=
              ⟨huw, Or.inr ⟨huv, hcw⟩⟩
            have hq''_len : q''.length ≤ n := by
              simp only [SimpleGraph.Walk.length_cons] at hlen
              omega
            have hrec := ih hwc hz q'' hq.of_cons.of_cons hq''_len
            have htri := (G.starMeshSimple c).endToEndArrival_le_comp_adj (z := ⟨z, hz⟩) hadj'
            have hedge : (G.starMeshSimple c).arrival ⟨u, hu⟩ ⟨w, hwc⟩ ≤
                (G.arrival c w).comp (G.arrival u c) := by
              rw [G.starMeshSimple_arrival c huw]
              exact ArrivalFn.pointMin_le_right _ _
            have hstep := htri.trans (ArrivalFn.comp_le_comp hrec hedge)
            simpa only [TDGraph.walkArrival_cons, ArrivalFn.comp_assoc] using hstep
        · have huv' : (⟨u, hu⟩ : {x : V // x ≠ c}) ≠ ⟨v, hvc⟩ :=
            fun heq ↦ huv.ne (congrArg Subtype.val heq)
          have hadj' : (G.starMeshSimple c).graph.Adj ⟨u, hu⟩ ⟨v, hvc⟩ := ⟨huv', Or.inl huv⟩
          have hq'_len : q'.length ≤ n := by
            simp only [SimpleGraph.Walk.length_cons] at hlen
            omega
          have hrec := ih hvc hz q' hq.of_cons hq'_len
          have htri := (G.starMeshSimple c).endToEndArrival_le_comp_adj (z := ⟨z, hz⟩) hadj'
          have hedge : (G.starMeshSimple c).arrival ⟨u, hu⟩ ⟨v, hvc⟩ ≤ G.arrival u v := by
            rw [G.starMeshSimple_arrival c huv']
            exact ArrivalFn.pointMin_le_left _ _
          have hstep := htri.trans (ArrivalFn.comp_le_comp hrec hedge)
          simpa only [TDGraph.walkArrival_cons] using hstep
  · rw [(G.starMeshSimple c).endToEndArrival_eq_iInf_walk]
    refine ArrivalFn.le_iInf fun w ↦ ?_
    induction w with
    | nil => exact G.endToEndArrival_le_walkArrival .nil
    | @cons u v z hadj q ih =>
      intro t
      have huv : u ≠ v := hadj.1
      rw [TDGraph.walkArrival_cons, ArrivalFn.comp_apply, G.starMeshSimple_arrival c huv,
        ArrivalFn.pointMin_apply]
      rcases min_cases (G.arrival u.1 v.1 t) (((G.arrival c v.1).comp (G.arrival u.1 c)) t) with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]
        by_cases hadjG : G.graph.Adj u.1 v.1
        · have htri := G.endToEndArrival_le_comp_adj (z := z.1) hadjG t
          rw [ArrivalFn.comp_apply] at htri
          exact htri.trans (ih (G.arrival u.1 v.1 t))
        · rw [G.arrival_eq_infty_of_not_adj hadjG, ArrivalFn.infty_apply, ArrivalFn.map_top]
          exact le_top
      · rw [hm]
        by_cases hadj2 : G.graph.Adj u.1 c ∧ G.graph.Adj c v.1
        · have h1 := G.endToEndArrival_le_comp_adj (z := z.1) hadj2.1 t
          have h2 := G.endToEndArrival_le_comp_adj (z := z.1) hadj2.2 (G.arrival u.1 c t)
          rw [ArrivalFn.comp_apply] at h1 h2
          have h3 := ih (((G.arrival c v.1).comp (G.arrival u.1 c)) t)
          rw [ArrivalFn.comp_apply]
          rw [ArrivalFn.comp_apply] at h3
          exact (h1.trans h2).trans h3
        · rcases not_and_or.mp hadj2 with h1 | h2
          · rw [G.arrival_eq_infty_of_not_adj h1, ArrivalFn.comp_infty, ArrivalFn.infty_apply,
              ArrivalFn.map_top]
            exact le_top
          · rw [G.arrival_eq_infty_of_not_adj h2, ArrivalFn.infty_comp, ArrivalFn.infty_apply,
              ArrivalFn.map_top]
            exact le_top

/-- **Lemma `lem:transformations_work`, multigraph star-mesh (`main.tex:266-268`, Eq. (3))**:
the pure star-mesh multigraph `G.starMeshMultigraph c` (before parallel reduction) has the exact
same end-to-end arrival functions between all non-`c` vertices as `G`. -/
theorem lem_transformations_work_starMesh {V : Type*} [Finite V] (G : TDGraph V) (c : V)
    (s d : {v : V // v ≠ c}) :
    (G.starMeshMultigraph c).endToEndArrival s d = G.endToEndArrival s.1 d.1 := by
  classical
  have hto : (G.starMeshMultigraph c).toTDGraph = G.starMeshSimple c := by
    apply TDGraph.ext
    · ext u v
      simp only [TDMultigraph.toTDGraph, TDGraph.starMeshSimple, starMeshSimpleGraph_adj]
      constructor
      · rintro ⟨huv, e, he⟩
        refine ⟨huv, ?_⟩
        cases e with
        | inl e =>
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · dsimp only [TDGraph.starMeshMultigraph] at h1 h2
            left; exact h1 ▸ h2 ▸ e.2
          · dsimp only [TDGraph.starMeshMultigraph] at h1 h2
            left; exact (h2 ▸ h1 ▸ e.2).symm
        | inr e =>
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · dsimp only [TDGraph.starMeshMultigraph] at h1 h2
            right; exact ⟨h1 ▸ e.2.2.1, h2 ▸ e.2.2.2⟩
          · dsimp only [TDGraph.starMeshMultigraph] at h1 h2
            right; exact ⟨(h1 ▸ e.2.2.2).symm, (h2 ▸ e.2.2.1).symm⟩
      · rintro ⟨huv, h1 | ⟨h2, h3⟩⟩
        · exact ⟨huv, .inl ⟨(u, v), h1⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨huv, .inr ⟨(u, v), huv, h2, h3⟩, Or.inl ⟨rfl, rfl⟩⟩
    · funext u v
      by_cases huv : u = v
      · subst huv
        have h1 : (G.starMeshMultigraph c).toTDGraph.arrival u u = ArrivalFn.infty :=
          (G.starMeshMultigraph c).toTDGraph.arrival_eq_infty_of_not_adj
            ((G.starMeshMultigraph c).toTDGraph.graph.loopless.irrefl u)
        have h2 : (G.starMeshSimple c).arrival u u = ArrivalFn.infty :=
          (G.starMeshSimple c).arrival_eq_infty_of_not_adj
            ((G.starMeshSimple c).graph.loopless.irrefl u)
        exact h1.trans h2.symm
      · have h1 : (G.starMeshMultigraph c).toTDGraph.arrival u v =
            (G.starMeshMultigraph c).edgeArrival u v := by
          simp only [TDMultigraph.toTDGraph, huv, ↓reduceIte]
        rw [h1, G.starMeshSimple_arrival c huv]
        apply ArrivalFn.ext_apply
        intro t
        apply le_antisymm
        · simp only [ArrivalFn.pointMin_apply]
          refine le_min ?_ ?_
          · by_cases hadj : G.graph.Adj u.1 v.1
            · exact (G.starMeshMultigraph c).edgeArrival_le_fwd
                (e := .inl ⟨(u, v), hadj⟩) rfl rfl t
            · rw [G.arrival_eq_infty_of_not_adj hadj, ArrivalFn.infty_apply]; exact le_top
          · by_cases hadj2 : G.graph.Adj u.1 c ∧ G.graph.Adj c v.1
            · exact (G.starMeshMultigraph c).edgeArrival_le_fwd
                (e := .inr ⟨(u, v), huv, hadj2.1, hadj2.2⟩) rfl rfl t
            · rcases not_and_or.mp hadj2 with h1' | h2'
              · rw [G.arrival_eq_infty_of_not_adj h1', ArrivalFn.comp_infty, ArrivalFn.infty_apply]
                exact le_top
              · rw [G.arrival_eq_infty_of_not_adj h2', ArrivalFn.infty_comp, ArrivalFn.infty_apply]
                exact le_top
        · exact ((G.starMeshMultigraph c).le_edgeArrival
            (fun e hs hd ↦ by
              cases e with
              | inl e =>
                dsimp only [TDGraph.starMeshMultigraph] at hs hd ⊢
                rw [hs, hd]; exact ArrivalFn.pointMin_le_left _ _
              | inr e =>
                dsimp only [TDGraph.starMeshMultigraph] at hs hd ⊢
                rw [hs, hd]; exact ArrivalFn.pointMin_le_right _ _)
            (fun e hs hd ↦ by
              cases e with
              | inl e =>
                dsimp only [TDGraph.starMeshMultigraph] at hs hd ⊢
                rw [hs, hd]; exact ArrivalFn.pointMin_le_left _ _
              | inr e =>
                dsimp only [TDGraph.starMeshMultigraph] at hs hd ⊢
                rw [hs, hd]; exact ArrivalFn.pointMin_le_right _ _)) t
  rw [(G.starMeshMultigraph c).endToEndArrival_eq_toTDGraph s d, hto]
  exact lem_transformations_work_starMeshSimple G c s d

private theorem mem_support_tail_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) : v ∈ p.support.tail := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons _ r =>
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
    exact r.end_mem_support

private theorem mem_support_dropLast_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) : u ∈ p.support.dropLast := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons _ r =>
    simp only [SimpleGraph.Walk.support_cons,
      List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil r), List.mem_cons, true_or]

private theorem TDGraph.endToEndArrival_induce_le_of_walk {V : Type*} (G : TDGraph V)
    {S₁ S₂ : Set V} {u v : S₁} (w : (G.induce S₁).graph.Walk u v)
    (hw : ∀ x ∈ w.support, x.1 ∈ S₂) (hu : u.1 ∈ S₂) (hv : v.1 ∈ S₂) :
    (G.induce S₂).endToEndArrival ⟨u.1, hu⟩ ⟨v.1, hv⟩ ≤ (G.induce S₁).walkArrival w := by
  induction w with
  | nil => rw [TDGraph.endToEndArrival_self, TDGraph.walkArrival_nil]
  | @cons a b z h p ih =>
    have hb : b.1 ∈ S₂ := hw b (List.mem_cons_of_mem _ p.start_mem_support)
    have hp : ∀ x ∈ p.support, x.1 ∈ S₂ := fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)
    have hadj : (G.induce S₂).graph.Adj ⟨a.1, hu⟩ ⟨b.1, hb⟩ := h
    have htri := (G.induce S₂).endToEndArrival_le_comp_adj (z := ⟨z.1, hv⟩) hadj
    exact htri.trans (ArrivalFn.comp_le_comp (ih hp hb hv) le_rfl)

/-- **Induced-Subgraph Edge Invariant** (`main.tex:346`): if `G_D` is the simple graph after
eliminating vertex set `D` (so every edge `(u, v)` with `u ≠ v` in `G_D` equals
`endToEndArrival` in `G[D ∪ {u, v}]`), then eliminating one more vertex `c ∉ D` via
`starMeshSimple` preserves this exact invariant for `D' = insert c D`. -/
theorem TDGraph.starMeshSimple_edge_eq_induced {V : Type*} [Finite V] (G : TDGraph V) (D : Set V)
    (G_D : TDGraph {v : V // v ∉ D})
    (hinv : ∀ (u v : {v : V // v ∉ D}), u ≠ v →
      G_D.arrival u v = (G.induce (D ∪ {u.1, v.1})).endToEndArrival
        ⟨u.1, Or.inr (Set.mem_insert _ _)⟩ ⟨v.1, Or.inr (Set.mem_insert_of_mem _ rfl)⟩)
    (c : {v : V // v ∉ D}) (u v : {x : {v : V // v ∉ D} // x ≠ c}) (huv : u ≠ v) :
    (G_D.starMeshSimple c).arrival u v =
      (G.induce (insert c.1 D ∪ {u.1.1, v.1.1})).endToEndArrival
        ⟨u.1.1, Or.inr (Set.mem_insert _ _)⟩ ⟨v.1.1, Or.inr (Set.mem_insert_of_mem _ rfl)⟩ := by
  have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  have huc : u.1 ≠ c := u.2
  have hcv : c ≠ v.1 := v.2.symm
  rw [G_D.starMeshSimple_arrival c huv, hinv u.1 v.1 huv', hinv u.1 c huc, hinv c v.1 hcv]
  set S_uv : Set V := D ∪ {u.1.1, v.1.1}
  set S_uc : Set V := D ∪ {u.1.1, c.1}
  set S_cv : Set V := D ∪ {c.1, v.1.1}
  set S_all : Set V := insert c.1 D ∪ {u.1.1, v.1.1}
  have hsub_uv : S_uv ⊆ S_all := fun x hx ↦
    hx.elim (fun hxD ↦ Or.inl (Set.mem_insert_of_mem _ hxD)) Or.inr
  have hsub_uc : S_uc ⊆ S_all := by
    intro x hx
    rcases hx with hxD | hx | hx
    · exact Or.inl (Set.mem_insert_of_mem _ hxD)
    · exact Or.inr (Set.mem_insert_iff.mpr (Or.inl hx))
    · exact Or.inl (Set.mem_insert_iff.mpr (Or.inl hx))
  have hsub_cv : S_cv ⊆ S_all := by
    intro x hx
    rcases hx with hxD | hx | hx
    · exact Or.inl (Set.mem_insert_of_mem _ hxD)
    · exact Or.inl (Set.mem_insert_iff.mpr (Or.inl hx))
    · exact Or.inr (Set.mem_insert_of_mem _ hx)
  let c_all : S_all := ⟨c.1, Or.inl (Set.mem_insert _ _)⟩
  let u_all : S_all := ⟨u.1.1, Or.inr (Set.mem_insert _ _)⟩
  let v_all : S_all := ⟨v.1.1, Or.inr (Set.mem_insert_of_mem _ rfl)⟩
  apply le_antisymm
  · refine ArrivalFn.le_iInf fun p : (G.induce S_all).graph.Path u_all v_all ↦ ?_
    classical
    by_cases hc : c_all ∈ p.1.support
    · let p₁ := p.1.takeUntil c_all hc
      let p₂ := p.1.dropUntil c_all hc
      have hv_ne_c : v_all ≠ c_all := by
        intro h
        have hval : v.1.1 = c.1 := congrArg (Subtype.val : S_all → V) h
        exact hcv (Subtype.ext hval.symm)
      have hu_ne_c : u_all ≠ c_all := by
        intro h
        have hval : u.1.1 = c.1 := congrArg (Subtype.val : S_all → V) h
        exact huc (Subtype.ext hval)
      have hv_not_p₁ : v_all ∉ p₁.support := by
        intro hv_mem
        have hspec : p₁.append p₂ = p.1 := SimpleGraph.Walk.take_spec p.1 hc
        have hsupp : p.1.support = p₁.support ++ p₂.support.tail := by
          rw [← hspec, SimpleGraph.Walk.support_append]
        have hnodup : p.1.support.Nodup := p.2.support_nodup
        rw [hsupp, List.nodup_append] at hnodup
        exact hnodup.2.2 _ hv_mem _ (mem_support_tail_of_ne p₂ hv_ne_c.symm) rfl
      have hu_not_p₂ : u_all ∉ p₂.support := by
        intro hu_mem
        have hspec : p₁.append p₂ = p.1 := SimpleGraph.Walk.take_spec p.1 hc
        have hsupp : p.1.support = p₁.support.dropLast ++ p₂.support := by
          rw [← hspec, SimpleGraph.Walk.support_append]
          have h1 : p₁.support.dropLast ++ [c_all] = p₁.support := by
            have hne := SimpleGraph.Walk.support_ne_nil p₁
            simpa only [SimpleGraph.Walk.getLast_support] using
              List.dropLast_append_getLast hne
          have h2 : c_all :: p₂.support.tail = p₂.support := by
            have hne := SimpleGraph.Walk.support_ne_nil p₂
            simpa only [SimpleGraph.Walk.head_support] using List.cons_head_tail hne
          conv_lhs => rw [← h1]
          rw [List.append_assoc, List.singleton_append, h2]
        have hnodup : p.1.support.Nodup := p.2.support_nodup
        rw [hsupp, List.nodup_append] at hnodup
        exact hnodup.2.2 _ (mem_support_dropLast_of_ne p₁ hu_ne_c) _ hu_mem rfl
      have hp₁_mem : ∀ y ∈ p₁.support, y.1 ∈ S_uc := by
        intro y hy
        rcases y.2 with hycD | hyuv
        · rcases Set.mem_insert_iff.mp hycD with hyc | hyD
          · exact Or.inr (Set.mem_insert_of_mem _ hyc)
          · exact Or.inl hyD
        · rcases Set.mem_insert_iff.mp hyuv with hyu | hyv
          · exact Or.inr (Set.mem_insert_iff.mpr (Or.inl hyu))
          · have hy_eq : y = v_all := Subtype.ext (Set.mem_singleton_iff.mp hyv)
            exact (hv_not_p₁ (hy_eq ▸ hy)).elim
      have hp₂_mem : ∀ y ∈ p₂.support, y.1 ∈ S_cv := by
        intro y hy
        rcases y.2 with hycD | hyuv
        · rcases Set.mem_insert_iff.mp hycD with hyc | hyD
          · exact Or.inr (Set.mem_insert_iff.mpr (Or.inl hyc))
          · exact Or.inl hyD
        · rcases Set.mem_insert_iff.mp hyuv with hyu | hyv
          · have hy_eq : y = u_all := Subtype.ext hyu
            exact (hu_not_p₂ (hy_eq ▸ hy)).elim
          · exact Or.inr (Set.mem_insert_of_mem _ hyv)
      have hle1 := G.endToEndArrival_induce_le_of_walk p₁ hp₁_mem
        (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
      have hle2 := G.endToEndArrival_induce_le_of_walk p₂ hp₂_mem
        (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
      refine (ArrivalFn.pointMin_le_right _ _).trans ?_
      have hcomp := ArrivalFn.comp_le_comp hle2 hle1
      rwa [TDGraph.walkArrival_dropUntil_comp_takeUntil (G.induce S_all) p.1 hc] at hcomp
    · have hp_mem : ∀ y ∈ p.1.support, y.1 ∈ S_uv := by
        intro y hy
        rcases y.2 with hycD | hyuv
        · rcases Set.mem_insert_iff.mp hycD with hyc | hyD
          · have hy_eq : y = c_all := Subtype.ext hyc
            exact (hc (hy_eq ▸ hy)).elim
          · exact Or.inl hyD
        · exact Or.inr hyuv
      refine (ArrivalFn.pointMin_le_left _ _).trans ?_
      exact G.endToEndArrival_induce_le_of_walk p.1 hp_mem
        (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
  · refine ArrivalFn.le_pointMin ?_ ?_
    · rw [(G.induce S_uv).endToEndArrival_eq_iInf_walk]
      refine ArrivalFn.le_iInf fun w ↦ ?_
      exact G.endToEndArrival_induce_le_of_walk w (fun y _ ↦ hsub_uv y.2) u_all.2 v_all.2
    · have h1 : (G.induce S_all).endToEndArrival u_all c_all ≤
          (G.induce S_uc).endToEndArrival ⟨u.1.1, Or.inr (Set.mem_insert _ _)⟩
          ⟨c.1, Or.inr (Set.mem_insert_of_mem _ rfl)⟩ := by
        rw [(G.induce S_uc).endToEndArrival_eq_iInf_walk]
        refine ArrivalFn.le_iInf fun w ↦ ?_
        exact G.endToEndArrival_induce_le_of_walk w (fun y _ ↦ hsub_uc y.2) u_all.2 c_all.2
      have h2 : (G.induce S_all).endToEndArrival c_all v_all ≤
          (G.induce S_cv).endToEndArrival ⟨c.1, Or.inr (Set.mem_insert _ _)⟩
          ⟨v.1.1, Or.inr (Set.mem_insert_of_mem _ rfl)⟩ := by
        rw [(G.induce S_cv).endToEndArrival_eq_iInf_walk]
        refine ArrivalFn.le_iInf fun w ↦ ?_
        exact G.endToEndArrival_induce_le_of_walk w (fun y _ ↦ hsub_cv y.2) c_all.2 v_all.2
      exact ((G.induce S_all).endToEndArrival_triangle u_all c_all v_all).trans
        (ArrivalFn.comp_le_comp h2 h1)

end Papers.arxiv_1706_01508
