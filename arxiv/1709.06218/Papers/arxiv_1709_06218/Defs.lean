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

public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import PaperLib.InformationTheory.Coding.CSSCode.ToricCode

import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases

/-!
# Graph-Based Topological CSS Codes, Syndromes, and Half-Edge Subdivisions

This module sets up the mathematical framework of Section 1 ("Background - the surface code",
`main.tex:251-299`) of Nicolas Delfosse and Naomi H. Nickerson, *"Almost-linear time decoding
algorithm for topological codes"* (`arXiv:1709.06218`), building directly on `QuantumCoding.CSSCode`
and `QuantumCoding.CSSCode.toricCode2D` from `PaperLib` and `Cslib.Multigraph` from
`CslibFrontier`.

## Main definitions

* `Papers.arxiv_1709_06218.GraphCSSCode`: a CSS code whose qubits live on the edges `E` of a
  loopless multigraph `(V, E, ends)` and whose `X`-checks are the vertex star operators
  `X_v = ∏_{e ∋ v} X_e`.
* `Papers.arxiv_1709_06218.edgeIndicator`, `Papers.arxiv_1709_06218.GraphCSSCode.syndromeSet`:
  binary `Z`-error indicator vectors and their syndrome vertex sets `σ ⊆ V`.
* `Papers.arxiv_1709_06218.GraphCSSCode.erasureGraph`: the subgraph `(V, ε)` induced by an
  erasure `ε ⊆ E`.
* `Papers.arxiv_1709_06218.GraphCSSCode.HalfEdge`, `GraphCSSCode.subdivGraph`,
  `GraphCSSCode.halfEdgeGraph`, `GraphCSSCode.fullHalfEdges`, `GraphCSSCode.fullEdges`: the
  edge-subdivided bipartite graph `G_{1/2}` on `V ⊕ E` modeling half-edge cluster growth.
* `Papers.arxiv_1709_06218.toricCode2DGraph`: canonical instantiation on Kitaev's 2D toric code
  `QuantumCoding.CSSCode.toricCode2D q` (`q ≥ 2`).

## Main results

* `GraphCSSCode.mem_syndromeSet_iff_odd`, `GraphCSSCode.syndromeSet_symmDiff`,
  `GraphCSSCode.syndromeSet_eq_empty_iff_mem_zNormalizerCode`: exact syndrome algebra.
* `GraphCSSCode.card_fullHalfEdges`: `|fullHalfEdges S| = 2 * |S|`.
* `toricCode2DGraph_dist`, `toricCode2DGraph_zDistENat`, `toricCode2DGraph_commutes`,
  `toricCode2DGraph_card_qubits`: distance `q`, `Z`-distance `q`, CSS commutativity, and physical
  qubit count `2 * q ^ 2` of the 2D toric code graph.
-/

public section

namespace Papers.arxiv_1709_06218

open QuantumCoding
open scoped symmDiff

/-! ### Graph-Based CSS Codes -/

/-- A topological CSS code whose physical qubits live on the edges `E` of a loopless multigraph
`(V, E, ends)`, with vertex `X`-check operators `X_v = ∏_{e ∋ v} X_e` and face `Z`-check
operators indexed by `F`. -/
@[ext]
structure GraphCSSCode (V E F : Type*) where
  /-- Underlying binary CSS code with qubit index set `E`, `X`-checks `V`, and `Z`-checks `F`. -/
  code : CSSCode E V F
  /-- Unordered pair of endpoints of each qubit edge `e ∈ E`. -/
  ends : E → Sym2 V
  /-- Every edge connects two distinct vertices (no self-loops). -/
  loopless : ∀ e, ¬ (ends e).IsDiag
  /-- Each `X`-check row `v` is the incidence indicator of edges incident to vertex `v`. -/
  hX_ne_zero_iff : ∀ v e, code.hX v e ≠ 0 ↔ v ∈ ends e

namespace GraphCSSCode

variable {V E F : Type*}

/-- Every edge `e` of a `GraphCSSCode` has two distinct endpoints `u ≠ v` with
`ends e = s(u, v)`. -/
theorem exists_distinct_ends (G : GraphCSSCode V E F) (e : E) :
    ∃ u v : V, u ≠ v ∧ G.ends e = s(u, v) := by
  have hloopless := G.loopless e
  generalize he : G.ends e = s at hloopless ⊢
  induction s using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := by
      intro h
      subst h
      exact hloopless (Sym2.mk_isDiag_iff.mpr rfl)
    exact ⟨u, v, hne, rfl⟩

/-- Entry evaluation of `G.code.hX` in `ZMod 2`. -/
theorem hX_apply [DecidableEq V] (G : GraphCSSCode V E F) (v : V) (e : E) :
    G.code.hX v e = if v ∈ G.ends e then 1 else 0 := by
  split_ifs with h
  · have hne : G.code.hX v e ≠ 0 := (G.hX_ne_zero_iff v e).mpr h
    generalize G.code.hX v e = x at hne ⊢
    fin_cases x
    · exact absurd rfl hne
    · rfl
  · by_contra hne
    exact h ((G.hX_ne_zero_iff v e).mp hne)

/-- The other endpoint of an edge `e` opposite a given endpoint `v ∈ G.ends e`. -/
noncomputable def otherEnd (G : GraphCSSCode V E F) (e : E) {v : V} (hv : v ∈ G.ends e) : V :=
  (Sym2.mem_iff_exists.mp hv).choose

/-- `G.ends e = s(v, G.otherEnd e hv)` for any endpoint `v ∈ G.ends e`. -/
theorem ends_eq_otherEnd (G : GraphCSSCode V E F) (e : E) {v : V} (hv : v ∈ G.ends e) :
    G.ends e = s(v, G.otherEnd e hv) :=
  (Sym2.mem_iff_exists.mp (hv : v ∈ G.ends e)).choose_spec

/-- The opposite endpoint `G.otherEnd e hv` is distinct from `v`. -/
theorem otherEnd_ne (G : GraphCSSCode V E F) (e : E) {v : V} (hv : v ∈ G.ends e) :
    G.otherEnd e hv ≠ v := by
  intro heq
  have h := G.ends_eq_otherEnd e hv
  rw [heq] at h
  exact G.loopless e (h ▸ Sym2.mk_isDiag_iff.mpr rfl)

/-- `G.otherEnd e hv` belongs to `G.ends e`. -/
theorem otherEnd_mem_ends (G : GraphCSSCode V E F) (e : E) {v : V} (hv : v ∈ G.ends e) :
    G.otherEnd e hv ∈ G.ends e := by
  rw [G.ends_eq_otherEnd e hv]
  exact Sym2.mem_mk_right _ _

/-- The underlying simple graph of `G` via `Cslib.Multigraph.toSimpleGraph`. -/
def baseGraph (G : GraphCSSCode V E F) : SimpleGraph V :=
  Cslib.Multigraph.toSimpleGraph G.ends

/-- Adjacency in `G.baseGraph` is existence of an edge between two vertices. -/
theorem baseGraph_adj (G : GraphCSSCode V E F) {u v : V} :
    G.baseGraph.Adj u v ↔ ∃ e : E, G.ends e = s(u, v) := by
  rw [baseGraph, Cslib.Multigraph.toSimpleGraph_adj]
  refine ⟨fun h => h.2, fun ⟨e, he⟩ => ⟨?_, ⟨e, he⟩⟩⟩
  intro huv
  subst huv
  exact G.loopless e (he ▸ Sym2.mk_isDiag_iff.mpr rfl)

end GraphCSSCode

/-! ### Binary Error Indicators and Syndromes -/

section Indicators

variable {E : Type*}

/-- Binary indicator vector in `E → ZMod 2` of a finite edge subset `S : Finset E`. -/
@[expose] def edgeIndicator [DecidableEq E] (S : Finset E) : E → ZMod 2 :=
  fun e ↦ if e ∈ S then 1 else 0

@[simp]
theorem edgeIndicator_empty [DecidableEq E] : edgeIndicator (∅ : Finset E) = 0 := by
  ext e
  simp [edgeIndicator]

theorem edgeIndicator_apply_of_mem [DecidableEq E] {S : Finset E} {e : E} (he : e ∈ S) :
    edgeIndicator S e = 1 := by
  simp [edgeIndicator, he]

theorem edgeIndicator_apply_of_notMem [DecidableEq E] {S : Finset E} {e : E} (he : e ∉ S) :
    edgeIndicator S e = 0 := by
  simp [edgeIndicator, he]

/-- Pointwise addition of edge indicators corresponds to symmetric difference of edge sets. -/
theorem edgeIndicator_symmDiff [DecidableEq E] (S T : Finset E) :
    edgeIndicator (S ∆ T) = edgeIndicator S + edgeIndicator T := by
  ext e
  simp only [edgeIndicator, Pi.add_apply, Finset.mem_symmDiff]
  by_cases hs : e ∈ S <;> by_cases ht : e ∈ T
  · simp only [hs, ht, not_true_eq_false, and_false, or_self, ↓reduceIte]
    decide
  · simp only [hs, ht, not_false_eq_true, and_true, false_and, or_false, ↓reduceIte, add_zero]
  · simp only [hs, ht, not_false_eq_true, and_true, false_and, or_true, ↓reduceIte, zero_add]
  · simp only [hs, ht, false_and, or_self, ↓reduceIte, add_zero]

/-- The binary support of `edgeIndicator S` is `S`. -/
@[simp]
theorem support_edgeIndicator [Fintype E] [DecidableEq E] (S : Finset E) :
    CSSCode.support (edgeIndicator S) = S := by
  ext e
  simp [edgeIndicator]

/-- Reconstructing a binary vector from its support recovers the vector. -/
@[simp]
theorem edgeIndicator_support [Fintype E] [DecidableEq E] (v : E → ZMod 2) :
    edgeIndicator (CSSCode.support v) = v := by
  ext e
  simp only [edgeIndicator, CSSCode.mem_support_iff]
  have h2 : v e = 0 ∨ v e = 1 := by
    generalize v e = x
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h2 with h | h <;> rw [h] <;> decide

/-- The Hamming weight of `edgeIndicator S` is `S.card`. -/
@[simp]
theorem hammingNorm_edgeIndicator [Fintype E] [DecidableEq E] (S : Finset E) :
    hammingNorm (edgeIndicator S) = S.card := by
  rw [← CSSCode.card_support_eq_hammingNorm, support_edgeIndicator]

end Indicators

namespace GraphCSSCode

variable {V E F : Type*}

/-- The syndrome vertex set `σ ⊆ V` of a `Z`-error supported on `err : Finset E`, consisting of
all vertices whose `X`-stabilizer anticommutes with `err`. -/
def syndromeSet [Fintype V] [Fintype E] [DecidableEq E]
    (G : GraphCSSCode V E F) (err : Finset E) : Finset V :=
  Finset.univ.filter fun v ↦ G.code.zSyndrome (edgeIndicator err) v ≠ 0

/-- Membership in `G.syndromeSet err`. -/
theorem mem_syndromeSet_iff [Fintype V] [Fintype E] [DecidableEq E]
    (G : GraphCSSCode V E F) (err : Finset E) (v : V) :
    v ∈ G.syndromeSet err ↔ G.code.zSyndrome (edgeIndicator err) v ≠ 0 := by
  change (v ∈ Finset.univ.filter fun w ↦ G.code.zSyndrome (edgeIndicator err) w ≠ 0) ↔ _
  simp

/-- Parity characterization of `G.syndromeSet err`: vertex `v` is in the syndrome iff an odd
number of edges in `err` are incident to `v`. -/
theorem mem_syndromeSet_iff_odd [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (err : Finset E) (v : V) :
    v ∈ G.syndromeSet err ↔ Odd (err.filter fun e ↦ v ∈ G.ends e).card := by
  rw [mem_syndromeSet_iff, CSSCode.zSyndrome_def, Matrix.mulVec_apply, dotProduct]
  have hsum : (∑ e : E, G.code.hX.row v e * edgeIndicator err e) =
      ((err.filter fun e ↦ v ∈ G.ends e).card : ZMod 2) := by
    have hterm : ∀ e : E, G.code.hX.row v e * edgeIndicator err e =
        if e ∈ err ∧ v ∈ G.ends e then (1 : ZMod 2) else 0 := by
      intro e
      simp only [Matrix.row_apply]
      rw [G.hX_apply, edgeIndicator]
      by_cases he : e ∈ err <;> by_cases hv : v ∈ G.ends e <;> simp [he, hv]
    simp_rw [hterm, Finset.sum_boole]
    congr 1
    refine congrArg Finset.card ?_
    ext e
    simp
  rw [hsum, ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero,
    Nat.odd_iff, ← Nat.mod_two_ne_zero]

@[simp]
theorem syndromeSet_empty [Fintype V] [Fintype E] [DecidableEq E]
    (G : GraphCSSCode V E F) : G.syndromeSet ∅ = ∅ := by
  ext v
  simp [G.mem_syndromeSet_iff, CSSCode.zSyndrome_def]

/-- Syndrome of a single edge `e` with endpoints `s(u, v)` is `{u, v}`. -/
theorem syndromeSet_singleton [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) {e : E} {u v : V} (he : G.ends e = s(u, v)) :
    G.syndromeSet {e} = {u, v} := by
  ext w
  rw [mem_syndromeSet_iff_odd, Finset.mem_insert, Finset.mem_singleton]
  have hmem : w ∈ G.ends e ↔ w = u ∨ w = v := by rw [he, Sym2.mem_iff]
  by_cases hw : w ∈ G.ends e
  · have hfilt : ({e} : Finset E).filter (fun e' ↦ w ∈ G.ends e') = {e} := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hw⟩⟩
    rw [hfilt, Finset.card_singleton]
    exact iff_of_true ⟨0, rfl⟩ (hmem.mp hw)
  · have hfilt : ({e} : Finset E).filter (fun e' ↦ w ∈ G.ends e') = ∅ := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h⟩
      exact hw h
    rw [hfilt, Finset.card_empty]
    exact iff_of_false (by decide) (mt hmem.mpr hw)

/-- Syndrome is additive (symmetric difference) under symmetric difference of errors. -/
theorem syndromeSet_symmDiff [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (S T : Finset E) :
    G.syndromeSet (S ∆ T) = G.syndromeSet S ∆ G.syndromeSet T := by
  ext v
  simp only [mem_syndromeSet_iff, edgeIndicator_symmDiff, CSSCode.zSyndrome_add, Pi.add_apply,
    Finset.mem_symmDiff]
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hz2 (G.code.zSyndrome (edgeIndicator S) v) with ha | ha <;>
    rcases hz2 (G.code.zSyndrome (edgeIndicator T) v) with hb | hb <;>
    rw [ha, hb] <;> decide

/-- A `Z`-error has empty syndrome if and only if its indicator lies in `G.code.zNormalizerCode`. -/
theorem syndromeSet_eq_empty_iff_mem_zNormalizerCode [Fintype V] [Fintype E] [DecidableEq E]
    (G : GraphCSSCode V E F) (S : Finset E) :
    G.syndromeSet S = ∅ ↔ edgeIndicator S ∈ G.code.zNormalizerCode := by
  rw [G.code.mem_zNormalizerCode_iff_zSyndrome, Finset.eq_empty_iff_forall_notMem]
  simp only [G.mem_syndromeSet_iff, not_not, funext_iff, Pi.zero_apply]

/-- Two `Z`-errors with equal syndromes differ by an element of `G.code.zNormalizerCode`. -/
theorem edgeIndicator_symmDiff_mem_zNormalizerCode [Fintype V] [Fintype E] [DecidableEq E]
    {G : GraphCSSCode V E F} {err corr : Finset E}
    (hsyn : G.syndromeSet corr = G.syndromeSet err) :
    edgeIndicator (err ∆ corr) ∈ G.code.zNormalizerCode := by
  classical
  rw [← syndromeSet_eq_empty_iff_mem_zNormalizerCode, syndromeSet_symmDiff, hsyn, symmDiff_self]
  rfl

/-- Every vertex in `G.syndromeSet err` is incident to some edge of `err`. -/
theorem exists_mem_of_mem_syndromeSet [Fintype V] [Fintype E] [DecidableEq E]
    {G : GraphCSSCode V E F} {err : Finset E} {v : V} (hv : v ∈ G.syndromeSet err) :
    ∃ e ∈ err, v ∈ G.ends e := by
  classical
  rw [mem_syndromeSet_iff_odd] at hv
  have hpos : 0 < (err.filter fun e ↦ v ∈ G.ends e).card := by
    obtain ⟨k, hk⟩ := hv
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩

/-! ### Erasure Subgraph and Half-Edge Subdivision `G_{1/2}` -/

/-- The subgraph `(V, ε)` on vertices `V` formed by an edge subset (erasure) `ε : Finset E`. -/
def erasureGraph (G : GraphCSSCode V E F) (ε : Finset E) : SimpleGraph V where
  Adj u v := ∃ e ∈ ε, G.ends e = s(u, v)
  symm := ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨e, _, h⟩ => G.loopless e (h ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩

/-- Adjacency characterization for `G.erasureGraph ε`. -/
theorem erasureGraph_adj (G : GraphCSSCode V E F) (ε : Finset E) {u v : V} :
    (G.erasureGraph ε).Adj u v ↔ ∃ e ∈ ε, G.ends e = s(u, v) := by rfl

/-- Monotonicity of `G.erasureGraph` in the erasure subset `ε`. -/
theorem erasureGraph_mono (G : GraphCSSCode V E F) {ε₁ ε₂ : Finset E} (h : ε₁ ⊆ ε₂) :
    G.erasureGraph ε₁ ≤ G.erasureGraph ε₂ :=
  fun _ _ ⟨e, he, hend⟩ => ⟨e, h he, hend⟩

/-- Every erasure subgraph is a subgraph of `G.baseGraph`. -/
theorem erasureGraph_le_baseGraph (G : GraphCSSCode V E F) (ε : Finset E) :
    G.erasureGraph ε ≤ G.baseGraph :=
  fun _ _ ⟨e, _, hend⟩ => (G.baseGraph_adj).mpr ⟨e, hend⟩

/-- The set of vertices incident to at least one edge of `ε`. -/
def erasureVertices [Fintype V] [DecidableEq V] (G : GraphCSSCode V E F) (ε : Finset E) :
    Finset V :=
  Finset.univ.filter fun v ↦ ∃ e ∈ ε, v ∈ G.ends e

/-- Membership in `G.erasureVertices ε`. -/
theorem mem_erasureVertices_iff [Fintype V] [DecidableEq V] (G : GraphCSSCode V E F)
    (ε : Finset E) (v : V) :
    v ∈ G.erasureVertices ε ↔ ∃ e ∈ ε, v ∈ G.ends e := by
  change (v ∈ Finset.univ.filter fun w ↦ ∃ e ∈ ε, w ∈ G.ends e) ↔ _
  simp

/-- A half-edge of `G`: a pair `(edge, vertex)` with `vertex ∈ G.ends edge`. Since `G` is
loopless, each edge `e ∈ E` splits into exactly two distinct half-edges. -/
@[ext]
structure HalfEdge (G : GraphCSSCode V E F) where
  /-- The underlying qubit edge. -/
  edge : E
  /-- The incident vertex endpoint of this half-edge. -/
  vertex : V
  /-- Incidence proof `vertex ∈ G.ends edge`. -/
  mem_ends : vertex ∈ G.ends edge

instance instDecidableEqHalfEdge [DecidableEq V] [DecidableEq E] (G : GraphCSSCode V E F) :
    DecidableEq (HalfEdge G) := fun a b =>
  if h1 : a.edge = b.edge then
    if h2 : a.vertex = b.vertex then
      isTrue (HalfEdge.ext h1 h2)
    else
      isFalse (fun h => h2 (congrArg HalfEdge.vertex h))
  else
    isFalse (fun h => h1 (congrArg HalfEdge.edge h))

/-- Equivalence between `HalfEdge G` and `{ p : E × V // p.2 ∈ G.ends p.1 }`, providing
`Fintype (HalfEdge G)`. -/
def halfEdgeEquiv (G : GraphCSSCode V E F) :
    HalfEdge G ≃ { p : E × V // p.2 ∈ G.ends p.1 } where
  toFun h := ⟨(h.edge, h.vertex), h.mem_ends⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeHalfEdge [Fintype V] [Fintype E] [DecidableEq V] (G : GraphCSSCode V E F) :
    Fintype (HalfEdge G) :=
  Fintype.ofEquiv _ G.halfEdgeEquiv.symm

/-- The bipartite edge-subdivision simple graph `G_{1/2}` on `V ⊕ E`: `.inl v` is adjacent to
`.inr e` iff `v ∈ G.ends e`. -/
def subdivGraph (G : GraphCSSCode V E F) : SimpleGraph (V ⊕ E) where
  Adj
    | .inl v, .inr e => v ∈ G.ends e
    | .inr e, .inl v => v ∈ G.ends e
    | _, _ => False
  symm := ⟨by rintro (v₁ | e₁) (v₂ | e₂) h <;> exact h⟩
  loopless := ⟨by rintro (v | e) <;> exact id⟩

/-- The subgraph of `G_{1/2}` formed by a subset of active half-edges `H : Finset (HalfEdge G)`. -/
def halfEdgeGraph (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) : SimpleGraph (V ⊕ E) where
  Adj
    | .inl v, .inr e => ∃ hv : v ∈ G.ends e, ⟨e, v, hv⟩ ∈ H
    | .inr e, .inl v => ∃ hv : v ∈ G.ends e, ⟨e, v, hv⟩ ∈ H
    | _, _ => False
  symm := ⟨by rintro (v₁ | e₁) (v₂ | e₂) h <;> exact h⟩
  loopless := ⟨by rintro (v | e) <;> exact id⟩

/-- Adjacency between `.inl v` and `.inr e` in `G.subdivGraph`. -/
@[simp] theorem subdivGraph_adj_inl_inr (G : GraphCSSCode V E F) (v : V) (e : E) :
    G.subdivGraph.Adj (.inl v) (.inr e) ↔ v ∈ G.ends e := by rfl

/-- Adjacency between `.inr e` and `.inl v` in `G.subdivGraph`. -/
@[simp] theorem subdivGraph_adj_inr_inl (G : GraphCSSCode V E F) (e : E) (v : V) :
    G.subdivGraph.Adj (.inr e) (.inl v) ↔ v ∈ G.ends e := by rfl

/-- Vertices `.inl v₁` and `.inl v₂` are never adjacent in `G.subdivGraph`. -/
@[simp] theorem subdivGraph_adj_inl_inl (G : GraphCSSCode V E F) (v₁ v₂ : V) :
    G.subdivGraph.Adj (.inl v₁) (.inl v₂) ↔ False := by rfl

/-- Midpoints `.inr e₁` and `.inr e₂` are never adjacent in `G.subdivGraph`. -/
@[simp] theorem subdivGraph_adj_inr_inr (G : GraphCSSCode V E F) (e₁ e₂ : E) :
    G.subdivGraph.Adj (.inr e₁) (.inr e₂) ↔ False := by rfl

/-- Adjacency between `.inl v` and `.inr e` in `G.halfEdgeGraph H`. -/
theorem halfEdgeGraph_adj_inl_inr (G : GraphCSSCode V E F) (H : Finset (HalfEdge G))
    (v : V) (e : E) :
    (G.halfEdgeGraph H).Adj (.inl v) (.inr e) ↔ ∃ hv : v ∈ G.ends e, ⟨e, v, hv⟩ ∈ H := by rfl

/-- Adjacency between `.inr e` and `.inl v` in `G.halfEdgeGraph H`. -/
theorem halfEdgeGraph_adj_inr_inl (G : GraphCSSCode V E F) (H : Finset (HalfEdge G))
    (e : E) (v : V) :
    (G.halfEdgeGraph H).Adj (.inr e) (.inl v) ↔ ∃ hv : v ∈ G.ends e, ⟨e, v, hv⟩ ∈ H := by rfl

/-- Vertices `.inl v₁` and `.inl v₂` are never adjacent in `G.halfEdgeGraph H`. -/
@[simp] theorem halfEdgeGraph_adj_inl_inl (G : GraphCSSCode V E F) (H : Finset (HalfEdge G))
    (v₁ v₂ : V) :
    (G.halfEdgeGraph H).Adj (.inl v₁) (.inl v₂) ↔ False := by rfl

/-- Midpoints `.inr e₁` and `.inr e₂` are never adjacent in `G.halfEdgeGraph H`. -/
@[simp] theorem halfEdgeGraph_adj_inr_inr (G : GraphCSSCode V E F) (H : Finset (HalfEdge G))
    (e₁ e₂ : E) :
    (G.halfEdgeGraph H).Adj (.inr e₁) (.inr e₂) ↔ False := by rfl

/-- `G.halfEdgeGraph H` is always a subgraph of `G.subdivGraph`. -/
theorem halfEdgeGraph_le_subdivGraph (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) :
    G.halfEdgeGraph H ≤ G.subdivGraph := by
  rintro (v₁ | e₁) (v₂ | e₂) h
  · exact h
  · exact ((G.halfEdgeGraph_adj_inl_inr H v₁ e₂).mp h).1
  · exact ((G.halfEdgeGraph_adj_inr_inl H e₁ v₂).mp h).1
  · exact h

/-- Monotonicity of `G.halfEdgeGraph` in `H`. -/
theorem halfEdgeGraph_mono (G : GraphCSSCode V E F) {H₁ H₂ : Finset (HalfEdge G)} (h : H₁ ⊆ H₂) :
    G.halfEdgeGraph H₁ ≤ G.halfEdgeGraph H₂ := by
  rintro (v₁ | e₁) (v₂ | e₂) hadj
  · exact hadj
  · exact ⟨hadj.1, h hadj.2⟩
  · exact ⟨hadj.1, h hadj.2⟩
  · exact hadj

/-- Both half-edges of every edge in `S : Finset E`. -/
def fullHalfEdges [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (S : Finset E) : Finset (HalfEdge G) :=
  Finset.univ.filter fun h ↦ h.edge ∈ S

/-- Membership in `G.fullHalfEdges S`. -/
@[simp]
theorem mem_fullHalfEdges_iff [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (S : Finset E) (h : HalfEdge G) :
    h ∈ G.fullHalfEdges S ↔ h.edge ∈ S := by
  change (h ∈ Finset.univ.filter fun h' : G.HalfEdge ↦ h'.edge ∈ S) ↔ h.edge ∈ S
  simp

/-- The set of fully grown edges in `H : Finset (HalfEdge G)`: edges `e` for which every incident
half-edge lies in `H`. -/
def fullEdges [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) : Finset E :=
  Finset.univ.filter fun e ↦ ∀ h : HalfEdge G, h.edge = e → h ∈ H

/-- Membership in `G.fullEdges H`. -/
theorem mem_fullEdges_iff [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (H : Finset (HalfEdge G)) (e : E) :
    e ∈ G.fullEdges H ↔ ∀ v (hv : v ∈ G.ends e), ⟨e, v, hv⟩ ∈ H := by
  simp only [fullEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h v hv
    exact h ⟨e, v, hv⟩ rfl
  · rintro h ⟨e', v, hv⟩ rfl
    exact h v hv

/-- `G.fullEdges` recovers `S` from `G.fullHalfEdges S`. -/
@[simp]
theorem fullEdges_fullHalfEdges [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (S : Finset E) :
    G.fullEdges (G.fullHalfEdges S) = S := by
  ext e
  rw [mem_fullEdges_iff]
  simp only [mem_fullHalfEdges_iff]
  constructor
  · intro h
    obtain ⟨u, _, _, he⟩ := G.exists_distinct_ends e
    exact h u (he ▸ Sym2.mem_mk_left u _)
  · intro he _ _
    exact he

/-- Each edge `e ∈ E` has exactly `2` incident half-edges. -/
theorem card_halfEdges_of_edge [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (e : E) :
    (Finset.univ.filter fun h : HalfEdge G ↦ h.edge = e).card = 2 := by
  obtain ⟨u, v, huv, he⟩ := G.exists_distinct_ends e
  have hu : u ∈ G.ends e := he ▸ Sym2.mem_mk_left u v
  have hv : v ∈ G.ends e := he ▸ Sym2.mem_mk_right u v
  have hset : (Finset.univ.filter fun h : HalfEdge G ↦ h.edge = e) =
      {⟨e, u, hu⟩, ⟨e, v, hv⟩} := by
    ext ⟨e', w, hw⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, HalfEdge.mk.injEq]
    constructor
    · rintro rfl
      rw [he, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rw [hset, Finset.card_pair]
  intro hpair
  exact huv (congrArg HalfEdge.vertex hpair)

/-- Every edge set `S` contributes exactly `2 * S.card` half-edges. -/
theorem card_fullHalfEdges [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GraphCSSCode V E F) (S : Finset E) :
    (G.fullHalfEdges S).card = 2 * S.card := by
  have hpart : (G.fullHalfEdges S).card =
      ∑ e ∈ S, (Finset.univ.filter fun h : HalfEdge G ↦ h.edge = e).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := HalfEdge.edge)
      (fun h hh => (mem_fullHalfEdges_iff G S h).mp hh)]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext h
    simp only [Finset.mem_filter, mem_fullHalfEdges_iff, Finset.mem_univ, true_and]
    exact ⟨fun h1 => h1.2, fun h2 => ⟨h2 ▸ he, h2⟩⟩
  rw [hpart]
  simp [card_halfEdges_of_edge, Nat.mul_comm]

/-- Reachability of original vertices in `G.erasureGraph ε` agrees with reachability in
`G.halfEdgeGraph (G.fullHalfEdges ε)`. -/
theorem erasureGraph_reachable_iff_fullHalfEdges [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : GraphCSSCode V E F) (ε : Finset E) (u v : V) :
    (G.erasureGraph ε).Reachable u v ↔
      (G.halfEdgeGraph (G.fullHalfEdges ε)).Reachable (.inl u) (.inl v) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      obtain ⟨e, he, hend⟩ := hab
      have ha : a ∈ G.ends e := hend ▸ Sym2.mem_mk_left a b
      have hb : b ∈ G.ends e := hend ▸ Sym2.mem_mk_right a b
      have h1 : (G.halfEdgeGraph (G.fullHalfEdges ε)).Adj (.inl a) (.inr e) :=
        ⟨ha, (mem_fullHalfEdges_iff G ε ⟨e, a, ha⟩).mpr he⟩
      have h2 : (G.halfEdgeGraph (G.fullHalfEdges ε)).Adj (.inr e) (.inl b) :=
        ⟨hb, (mem_fullHalfEdges_iff G ε ⟨e, b, hb⟩).mpr he⟩
      exact (SimpleGraph.Adj.reachable h1).trans ((SimpleGraph.Adj.reachable h2).trans ih)
  · rintro ⟨w⟩
    suffices hlen : ∀ (n : ℕ) (u' v' : V)
        (p : (G.halfEdgeGraph (G.fullHalfEdges ε)).Walk (.inl u') (.inl v')),
        p.length = n → (G.erasureGraph ε).Reachable u' v' from
      hlen w.length u v w rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u' v' p hp
      cases p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons _ y _ hxy p1 =>
        cases y with
        | inl _ => exact False.elim hxy
        | inr e =>
          cases p1 with
          | @cons _ w' _ hyw p2 =>
            cases w' with
            | inr _ => exact False.elim hyw
            | inl b =>
              have he : e ∈ ε := (mem_fullHalfEdges_iff G ε ⟨e, u', hxy.1⟩).mp hxy.2
              have hab : (G.erasureGraph ε).Reachable u' b := by
                by_cases hEq : u' = b
                · subst hEq
                  exact SimpleGraph.Reachable.refl _
                · refine SimpleGraph.Adj.reachable ⟨e, he, ?_⟩
                  obtain ⟨a₁, a₂, _, hend⟩ := G.exists_distinct_ends e
                  have hu' := hxy.1
                  have hb' := hyw.1
                  rw [hend, Sym2.mem_iff] at hu' hb'
                  rw [hend]
                  rcases hu' with rfl | rfl <;> rcases hb' with rfl | rfl
                  · exact absurd rfl hEq
                  · rfl
                  · exact Sym2.eq_swap
                  · exact absurd rfl hEq
              have hlt : p2.length < n := by
                simp only [SimpleGraph.Walk.length_cons] at hp
                omega
              exact hab.trans (ih p2.length hlt b v' p2 rfl)

end GraphCSSCode

/-! ### Canonical 2D Toric Code Graph Instantiation (`QuantumCoding.CSSCode.toricCode2D`) -/

section ToricCode2D

/-- Unordered vertex endpoints of each horizontal (`.inl`) and vertical (`.inr`) edge of the
`q × q` 2D toric lattice `ZMod q × ZMod q`. -/
def toricCode2DEnds (q : ℕ) :
    ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) → Sym2 (ZMod q × ZMod q)
  | .inl (ex, ey) => s((ex, ey), (ex + 1, ey))
  | .inr (ex, ey) => s((ex, ey), (ex, ey + 1))

private lemma zmod_add_one_ne_self {q : ℕ} (hq : 2 ≤ q) (x : ZMod q) :
    x + 1 ≠ x := by
  intro h
  have h1 : (1 : ZMod q) = 0 := by
    have := sub_eq_zero.mpr h
    simpa using this
  have hchar : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using h1)
  have hle : q ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hchar
  omega

/-- Kitaev's `q × q` 2D toric code (`q ≥ 2`) as a `GraphCSSCode`, directly backed by
`PaperLib`'s `QuantumCoding.CSSCode.toricCode2D q`. -/
def toricCode2DGraph (q : ℕ) (hq : 2 ≤ q) :
    GraphCSSCode (ZMod q × ZMod q) ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) (ZMod q × ZMod q) where
  code := CSSCode.toricCode2D q
  ends := toricCode2DEnds q
  loopless := by
    rintro (⟨ex, ey⟩ | ⟨ex, ey⟩)
    · simp only [toricCode2DEnds, Sym2.mk_isDiag_iff, Prod.mk.injEq, not_and]
      intro h
      exact absurd h.symm (zmod_add_one_ne_self hq ex)
    · simp only [toricCode2DEnds, Sym2.mk_isDiag_iff, Prod.mk.injEq, not_and]
      intro _ h
      exact absurd h.symm (zmod_add_one_ne_self hq ey)
  hX_ne_zero_iff := by
    rintro ⟨vx, vy⟩ (⟨ex, ey⟩ | ⟨ex, ey⟩)
    · rw [CSSCode.toricCode2D_hX_apply_inl]
      simp only [toricCode2DEnds, Sym2.mem_iff, Prod.mk.injEq]
      have hne : ex + 1 ≠ ex := zmod_add_one_ne_self hq ex
      split_ifs with h1 h2 h3
      · exact absurd (h2.1.trans h1.1.symm) hne
      · exact iff_of_true (by decide) (Or.inl ⟨h1.1.symm, h1.2.symm⟩)
      · exact iff_of_true (by decide) (Or.inr ⟨h3.1.symm, h3.2.symm⟩)
      · refine iff_of_false (by decide) ?_
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h1 ⟨rfl, rfl⟩
        · exact h3 ⟨rfl, rfl⟩
    · rw [CSSCode.toricCode2D_hX_apply_inr]
      simp only [toricCode2DEnds, Sym2.mem_iff, Prod.mk.injEq]
      have hne : ey + 1 ≠ ey := zmod_add_one_ne_self hq ey
      split_ifs with h1 h2 h3
      · exact absurd (h2.2.trans h1.2.symm) hne
      · exact iff_of_true (by decide) (Or.inl ⟨h1.1.symm, h1.2.symm⟩)
      · exact iff_of_true (by decide) (Or.inr ⟨h3.1.symm, h3.2.symm⟩)
      · refine iff_of_false (by decide) ?_
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h1 ⟨rfl, rfl⟩
        · exact h3 ⟨rfl, rfl⟩

/-- The underlying CSS code of `toricCode2DGraph q hq` is `QuantumCoding.CSSCode.toricCode2D q`. -/
@[simp]
theorem toricCode2DGraph_code (q : ℕ) (hq : 2 ≤ q) :
    (toricCode2DGraph q hq).code = CSSCode.toricCode2D q := by
  rfl

/-- Endpoints of horizontal edges in `toricCode2DGraph q hq`. -/
@[simp]
theorem toricCode2DGraph_ends_inl (q : ℕ) (hq : 2 ≤ q) (ex ey : ZMod q) :
    (toricCode2DGraph q hq).ends (.inl (ex, ey)) = s((ex, ey), (ex + 1, ey)) := by
  rfl

/-- Endpoints of vertical edges in `toricCode2DGraph q hq`. -/
@[simp]
theorem toricCode2DGraph_ends_inr (q : ℕ) (hq : 2 ≤ q) (ex ey : ZMod q) :
    (toricCode2DGraph q hq).ends (.inr (ex, ey)) = s((ex, ey), (ex, ey + 1)) := by
  rfl

/-- `toricCode2DGraph q hq` satisfies CSS commutativity. -/
theorem toricCode2DGraph_commutes (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (toricCode2DGraph q hq).code.Commutes :=
  CSSCode.commutes_toricCode2D q

/-- For `2 ≤ q`, the extended `Z`-distance of `toricCode2DGraph q hq` is `q`. -/
theorem toricCode2DGraph_zDistENat (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (toricCode2DGraph q hq).code.zDistENat = q :=
  CSSCode.zDistENat_toricCode2D q hq

/-- For `2 ≤ q`, the CSS distance of `toricCode2DGraph q hq` is `q`. -/
theorem toricCode2DGraph_dist (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (toricCode2DGraph q hq).code.dist = q :=
  CSSCode.dist_toricCode2D q hq

/-- For `2 ≤ q`, `toricCode2DGraph q hq` encodes `2` logical qubits. -/
theorem toricCode2DGraph_logicalDim (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (toricCode2DGraph q hq).code.logicalDim = 2 :=
  CSSCode.logicalDim_toricCode2D q hq

/-- `toricCode2DGraph q hq` has `2 * q ^ 2` physical qubits and `q ^ 2` vertices. -/
theorem toricCode2DGraph_card_qubits (q : ℕ) [NeZero q] :
    Fintype.card ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) = 2 * q ^ 2 :=
  CSSCode.card_toricCode2D_qubits q

end ToricCode2D

end Papers.arxiv_1709_06218
