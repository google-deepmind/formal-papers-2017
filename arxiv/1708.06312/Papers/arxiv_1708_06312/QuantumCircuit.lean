module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Anticoli, Carla Piazza, Leonardo
   Taglialegne, Paolo Zuliani, "Verifying Quantum Programs: From Quipper to QPMC",
   arXiv:1708.06312, https://arxiv.org/abs/1708.06312. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import CslibFrontier.Foundations.Quantum.Measurement.Restrict
public import Papers.arxiv_1708_06312.WirePerm

import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort

/-!
# DAG Quantum Circuits and Topological-Order-Invariant Semantics

Formalization of the DAG quantum circuit model, circuit semantics `Sem(C) = (F(C), M(C))`, and
semantic circuit equivalence `C₁ ≈ C₂` from Section 3.1 (`main.tex:390-491`) of Anticoli, Piazza,
Taglialegne, and Zuliani, *Verifying Quantum Programs: From Quipper to QPMC* (`arXiv:1708.06312`).

## Main definitions

* `Papers.arxiv_1708_06312.GateKind`: node kinds `Q`, `U`, `M`, `T` (`main.tex:398-403`).
* `Papers.arxiv_1708_06312.QuantumCircuit`: DAG quantum circuit `C = (V, E)` with degree
  invariants, unitary matrices, and bijective 1-based port labels `S(e), T(e)` (`main.tex:397-411`).
* `Papers.arxiv_1708_06312.QuantumCircuit.IsUnitaryTopoOrder`: topological ordering of unitary
  gates.
* `Papers.arxiv_1708_06312.QuantumCircuit.WireFrontier`, `stepFrontier`, `sweepUnitary`:
  wire-tracking topological sweep semantics.
* `Papers.arxiv_1708_06312.QuantumCircuit.evalUnitary` / `evalState` / `measProb`: circuit
  semantics `F(C)` and `M(C)` (`main.tex:480-485`).
* `Papers.arxiv_1708_06312.QuantumCircuit.Equiv`: semantic equivalence `C₁ ≈ C₂`
  (`main.tex:488-491`).

## Main results

* `Papers.arxiv_1708_06312.QuantumCircuit.card_qubit_eq_card_meas_add_card_term`: wire
  conservation `#Q = #M + #T` in every DAG quantum circuit.
* `Papers.arxiv_1708_06312.QuantumCircuit.exists_isUnitaryTopoOrder`: every DAG quantum circuit
  admits a topological ordering of its unitary nodes.
* `Papers.arxiv_1708_06312.QuantumCircuit.dim_le_size`: every unitary gate in a circuit of size
  `k` has arity `dim(u) ≤ k`.
* `Papers.arxiv_1708_06312.QuantumCircuit.evalUnitaryAlong_eq`: circuit evaluation is invariant
  under the choice of topological ordering.
-/

public section

namespace Papers.arxiv_1708_06312

open Matrix Finset Cslib.Quantum
open scoped List

/-- The four node (gate) types of a quantum circuit (`main.tex:398-403`). -/
inductive GateKind where
  /-- Qubit input node (`Q`, `In = 0`, `Out = 1`). -/
  | qubit
  /-- Unitary gate node (`U`, `In = Out = dim`). -/
  | unitary
  /-- Single-qubit computational-basis measurement output node (`M`, `In = 1`, `Out = 0`). -/
  | measurement
  /-- Qubit termination output node (`T`, `In = 1`, `Out = 0`). -/
  | termination
  deriving DecidableEq

/-- A **Quantum Circuit** of size `k` with `h` measurement outputs (`main.tex:397-411`):
a finite DAG `C = (V, E)` whose nodes have types `Q`, `U`, `M`, `T` with degree invariants,
unitary matrices of dimension `2^{dim(v)}` on `U`-nodes, bijective 1-based port labels
`S(e) ∈ {1, ..., Out(src e)}` and `T(e) ∈ {1, ..., In(tgt e)}`, and ordered input/output
register interfaces (`Fin k` qubits, `Fin h` measurements, `Fin (k - h)` terminations). -/
structure QuantumCircuit (k h : ℕ) (V E : Type*) [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] where
  /-- Source node of each directed edge. -/
  src : E → V
  /-- Target node of each directed edge. -/
  tgt : E → V
  /-- Acyclicity of the directed graph `(V, E)` (DAG condition). -/
  acyclic : Relation.Acyclic (fun u v => ∃ e : E, src e = u ∧ tgt e = v)
  /-- Gate type (`Q`, `U`, `M`, or `T`) of each node. -/
  kind : V → GateKind
  /-- Arity `dim(v)` attached to each node (for unitary nodes, `In(v) = Out(v) = dim(v)`). -/
  dim : V → ℕ
  /-- Square unitary matrix `U(v)` of dimension `2^{dim(v)}` attached to each unitary node. -/
  unitary : ∀ v : V, kind v = .unitary → Gate (dim v)
  /-- Source port label `S(e) ∈ {1, ..., Out(src e)}`. -/
  srcLabel : E → ℕ
  /-- Target port label `T(e) ∈ {1, ..., In(tgt e)}`. -/
  tgtLabel : E → ℕ
  /-- `Q`-nodes have `In(v) = 0` and `Out(v) = 1`. -/
  qubit_deg : ∀ v, kind v = .qubit →
    (Finset.univ.filter fun e => tgt e = v).card = 0 ∧
    (Finset.univ.filter fun e => src e = v).card = 1
  /-- `U`-nodes have `In(v) = dim(v)` and `Out(v) = dim(v)`. -/
  unitary_deg : ∀ v, kind v = .unitary →
    (Finset.univ.filter fun e => tgt e = v).card = dim v ∧
    (Finset.univ.filter fun e => src e = v).card = dim v
  /-- `M`-nodes have `In(v) = 1` and `Out(v) = 0`. -/
  meas_deg : ∀ v, kind v = .measurement →
    (Finset.univ.filter fun e => tgt e = v).card = 1 ∧
    (Finset.univ.filter fun e => src e = v).card = 0
  /-- `T`-nodes have `In(v) = 1` and `Out(v) = 0`. -/
  term_deg : ∀ v, kind v = .termination →
    (Finset.univ.filter fun e => tgt e = v).card = 1 ∧
    (Finset.univ.filter fun e => src e = v).card = 0
  /-- For each node `u`, the incoming edge labels `T(·)` form `{1, ..., In(u)}`. -/
  tgtLabel_image : ∀ u,
    (Finset.univ.filter fun e => tgt e = u).image tgtLabel =
      Finset.Icc 1 (Finset.univ.filter fun e => tgt e = u).card
  /-- For each node `u`, the outgoing edge labels `S(·)` form `{1, ..., Out(u)}`. -/
  srcLabel_image : ∀ u,
    (Finset.univ.filter fun e => src e = u).image srcLabel =
      Finset.Icc 1 (Finset.univ.filter fun e => src e = u).card
  /-- Number of measurement nodes is at most the circuit size `k`. -/
  hle : h ≤ k
  /-- Ordered input register of `k` qubit nodes (circuit size `k`). -/
  qubitNode : Fin k ≃ {v : V // kind v = .qubit}
  /-- Ordered measurement output nodes (`h` measured qubits). -/
  measNode : Fin h ≃ {v : V // kind v = .measurement}
  /-- Ordered termination output nodes (`k - h` terminated qubits). -/
  termNode : Fin (k - h) ≃ {v : V // kind v = .termination}

namespace QuantumCircuit

variable {k h : ℕ} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Incoming edges of node `v`. -/
def inEdges (C : QuantumCircuit k h V E) (v : V) : Finset E :=
  Finset.univ.filter fun e => C.tgt e = v

/-- Outgoing edges of node `v`. -/
def outEdges (C : QuantumCircuit k h V E) (v : V) : Finset E :=
  Finset.univ.filter fun e => C.src e = v

/-- In-degree `In(v)` of node `v` (`main.tex:394`). -/
def inDeg (C : QuantumCircuit k h V E) (v : V) : ℕ :=
  (C.inEdges v).card

/-- Out-degree `Out(v)` of node `v` (`main.tex:394`). -/
def outDeg (C : QuantumCircuit k h V E) (v : V) : ℕ :=
  (C.outEdges v).card

theorem mem_inEdges_iff (C : QuantumCircuit k h V E) (v : V) (e : E) :
    e ∈ C.inEdges v ↔ C.tgt e = v := by
  simp [inEdges]

theorem mem_outEdges_iff (C : QuantumCircuit k h V E) (v : V) (e : E) :
    e ∈ C.outEdges v ↔ C.src e = v := by
  simp [outEdges]

theorem inDeg_eq_card_filter (C : QuantumCircuit k h V E) (v : V) :
    C.inDeg v = (Finset.univ.filter fun e => C.tgt e = v).card := by
  rfl

theorem outDeg_eq_card_filter (C : QuantumCircuit k h V E) (v : V) :
    C.outDeg v = (Finset.univ.filter fun e => C.src e = v).card := by
  rfl

/-- Wire conservation: in any quantum circuit, `#Q = #M + #T`. -/
theorem card_qubit_eq_card_meas_add_card_term (C : QuantumCircuit k h V E) :
    (Finset.univ.filter fun v => C.kind v = .qubit).card =
      (Finset.univ.filter fun v => C.kind v = .measurement).card +
      (Finset.univ.filter fun v => C.kind v = .termination).card := by
  have hsum_out : ∑ v : V, C.outDeg v = Fintype.card E := by
    simp only [outDeg_eq_card_filter]
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := C.src) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have hsum_in : ∑ v : V, C.inDeg v = Fintype.card E := by
    simp only [inDeg_eq_card_filter]
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := C.tgt) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have hdiff : ∑ v : V, (C.outDeg v : ℤ) = ∑ v : V, (C.inDeg v : ℤ) := by
    exact_mod_cast hsum_out.trans hsum_in.symm
  have hzero : ∑ v : V, ((C.outDeg v : ℤ) - (C.inDeg v : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib, hdiff, sub_self]
  have hterm : ∀ v : V, ((C.outDeg v : ℤ) - (C.inDeg v : ℤ)) =
      (if C.kind v = .qubit then (1 : ℤ) else 0) -
      (if C.kind v = .measurement then (1 : ℤ) else 0) -
      (if C.kind v = .termination then (1 : ℤ) else 0) := by
    intro v
    cases hk : C.kind v with
    | qubit =>
      have hd := C.qubit_deg v hk
      simp [inDeg_eq_card_filter, outDeg_eq_card_filter, hd.1, hd.2]
    | unitary =>
      have hd := C.unitary_deg v hk
      simp [inDeg_eq_card_filter, outDeg_eq_card_filter, hd.1, hd.2]
    | measurement =>
      have hd := C.meas_deg v hk
      simp [inDeg_eq_card_filter, outDeg_eq_card_filter, hd.1, hd.2]
    | termination =>
      have hd := C.term_deg v hk
      simp [inDeg_eq_card_filter, outDeg_eq_card_filter, hd.1, hd.2]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_boole] at hzero
  have hInt : ((Finset.univ.filter fun v => C.kind v = .qubit).card : ℤ) =
      ((Finset.univ.filter fun v => C.kind v = .measurement).card : ℤ) +
      ((Finset.univ.filter fun v => C.kind v = .termination).card : ℤ) := by
    linarith
  exact_mod_cast hInt

/-- No edge enters a Qubit node. -/
theorem kind_tgt_ne_qubit (C : QuantumCircuit k h V E) (e : E) :
    C.kind (C.tgt e) ≠ .qubit := by
  intro hq
  have h0 : (C.inEdges (C.tgt e)).card = 0 := (C.qubit_deg (C.tgt e) hq).1
  have hmem : e ∈ C.inEdges (C.tgt e) := (C.mem_inEdges_iff _ _).mpr rfl
  exact absurd (Finset.card_pos.mpr ⟨e, hmem⟩) (by omega)

/-- No edge leaves a Measurement node. -/
theorem kind_src_ne_measurement (C : QuantumCircuit k h V E) (e : E) :
    C.kind (C.src e) ≠ .measurement := by
  intro hm
  have h0 : (C.outEdges (C.src e)).card = 0 := (C.meas_deg (C.src e) hm).2
  have hmem : e ∈ C.outEdges (C.src e) := (C.mem_outEdges_iff _ _).mpr rfl
  exact absurd (Finset.card_pos.mpr ⟨e, hmem⟩) (by omega)

/-- No edge leaves a Termination node. -/
theorem kind_src_ne_termination (C : QuantumCircuit k h V E) (e : E) :
    C.kind (C.src e) ≠ .termination := by
  intro ht
  have h0 : (C.outEdges (C.src e)).card = 0 := (C.term_deg (C.src e) ht).2
  have hmem : e ∈ C.outEdges (C.src e) := (C.mem_outEdges_iff _ _).mpr rfl
  exact absurd (Finset.card_pos.mpr ⟨e, hmem⟩) (by omega)

/-- Every edge originates at a Qubit or Unitary node. -/
theorem kind_src_eq_qubit_or_unitary (C : QuantumCircuit k h V E) (e : E) :
    C.kind (C.src e) = .qubit ∨ C.kind (C.src e) = .unitary := by
  cases hk : C.kind (C.src e) with
  | qubit => exact Or.inl rfl
  | unitary => exact Or.inr rfl
  | measurement => exact absurd hk (C.kind_src_ne_measurement e)
  | termination => exact absurd hk (C.kind_src_ne_termination e)

/-- No edge is a self-loop (`src e ≠ tgt e`). -/
theorem src_ne_tgt (C : QuantumCircuit k h V E) (e : E) : C.src e ≠ C.tgt e := by
  intro heq
  exact C.acyclic.irrefl (C.src e) (Relation.TransGen.single ⟨e, rfl, heq.symm⟩)

/-- `tgtLabel` is injective on incoming edges of a given node `u`. -/
theorem tgtLabel_injOn (C : QuantumCircuit k h V E) (u : V) :
    Set.InjOn C.tgtLabel (C.inEdges u : Set E) := by
  have hcard : ((C.inEdges u).image C.tgtLabel).card = (C.inEdges u).card := by
    rw [inEdges, C.tgtLabel_image u, Nat.card_Icc]
    omega
  exact Finset.card_image_iff.mp hcard

/-- `srcLabel` is injective on outgoing edges of a given node `u`. -/
theorem srcLabel_injOn (C : QuantumCircuit k h V E) (u : V) :
    Set.InjOn C.srcLabel (C.outEdges u : Set E) := by
  have hcard : ((C.outEdges u).image C.srcLabel).card = (C.outEdges u).card := by
    rw [outEdges, C.srcLabel_image u, Nat.card_Icc]
    omega
  exact Finset.card_image_iff.mp hcard

/-- Every edge `e` has `1 ≤ tgtLabel e ≤ inDeg (tgt e)`. -/
theorem tgtLabel_bounds (C : QuantumCircuit k h V E) (e : E) :
    1 ≤ C.tgtLabel e ∧ C.tgtLabel e ≤ C.inDeg (C.tgt e) := by
  have hmem : C.tgtLabel e ∈ Finset.Icc 1 (C.inDeg (C.tgt e)) := by
    rw [inDeg_eq_card_filter, ← C.tgtLabel_image (C.tgt e)]
    exact Finset.mem_image_of_mem C.tgtLabel ((C.mem_inEdges_iff _ _).mpr rfl)
  exact Finset.mem_Icc.mp hmem

/-- Every edge `e` has `1 ≤ srcLabel e ≤ outDeg (src e)`. -/
theorem srcLabel_bounds (C : QuantumCircuit k h V E) (e : E) :
    1 ≤ C.srcLabel e ∧ C.srcLabel e ≤ C.outDeg (C.src e) := by
  have hmem : C.srcLabel e ∈ Finset.Icc 1 (C.outDeg (C.src e)) := by
    rw [outDeg_eq_card_filter, ← C.srcLabel_image (C.src e)]
    exact Finset.mem_image_of_mem C.srcLabel ((C.mem_outEdges_iff _ _).mpr rfl)
  exact Finset.mem_Icc.mp hmem

private theorem exists_inEdge (C : QuantumCircuit k h V E) (u : V) (j : Fin (C.inDeg u)) :
    ∃ e ∈ Finset.univ.filter (fun e => C.tgt e = u), C.tgtLabel e = j.1 + 1 := by
  refine Finset.mem_image.mp ?_
  rw [C.tgtLabel_image u]
  have hj : j.1 < (Finset.univ.filter fun e => C.tgt e = u).card := by
    simpa [C.inDeg_eq_card_filter u] using j.2
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- The unique incoming edge of node `u` at 0-based port `j : Fin (C.inDeg u)`. -/
noncomputable def inEdge (C : QuantumCircuit k h V E) (u : V) (j : Fin (C.inDeg u)) : E :=
  Classical.choose (C.exists_inEdge u j)

theorem tgt_inEdge (C : QuantumCircuit k h V E) (u : V) (j : Fin (C.inDeg u)) :
    C.tgt (C.inEdge u j) = u :=
  (Finset.mem_filter.mp (Classical.choose_spec (C.exists_inEdge u j)).1).2

theorem tgtLabel_inEdge (C : QuantumCircuit k h V E) (u : V) (j : Fin (C.inDeg u)) :
    C.tgtLabel (C.inEdge u j) = j.1 + 1 :=
  (Classical.choose_spec (C.exists_inEdge u j)).2

theorem inEdge_unique (C : QuantumCircuit k h V E) {u : V} {j : Fin (C.inDeg u)} {e : E}
    (htgt : C.tgt e = u) (hlab : C.tgtLabel e = j.1 + 1) : e = C.inEdge u j := by
  apply C.tgtLabel_injOn u
  · exact Finset.mem_coe.mpr ((C.mem_inEdges_iff u e).mpr htgt)
  · exact Finset.mem_coe.mpr ((C.mem_inEdges_iff u _).mpr (C.tgt_inEdge u j))
  · rw [hlab, C.tgtLabel_inEdge]

private theorem exists_outEdge (C : QuantumCircuit k h V E) (u : V) (j : Fin (C.outDeg u)) :
    ∃ e ∈ Finset.univ.filter (fun e => C.src e = u), C.srcLabel e = j.1 + 1 := by
  refine Finset.mem_image.mp ?_
  rw [C.srcLabel_image u]
  have hj : j.1 < (Finset.univ.filter fun e => C.src e = u).card := by
    simpa [C.outDeg_eq_card_filter u] using j.2
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- The unique outgoing edge of node `u` at 0-based port `j : Fin (C.outDeg u)`. -/
noncomputable def outEdge (C : QuantumCircuit k h V E) (u : V) (j : Fin (C.outDeg u)) : E :=
  Classical.choose (C.exists_outEdge u j)

theorem src_outEdge (C : QuantumCircuit k h V E) (u : V) (j : Fin (C.outDeg u)) :
    C.src (C.outEdge u j) = u :=
  (Finset.mem_filter.mp (Classical.choose_spec (C.exists_outEdge u j)).1).2

theorem srcLabel_outEdge (C : QuantumCircuit k h V E) (u : V) (j : Fin (C.outDeg u)) :
    C.srcLabel (C.outEdge u j) = j.1 + 1 :=
  (Classical.choose_spec (C.exists_outEdge u j)).2

theorem outEdge_unique (C : QuantumCircuit k h V E) {u : V} {j : Fin (C.outDeg u)} {e : E}
    (hsrc : C.src e = u) (hlab : C.srcLabel e = j.1 + 1) : e = C.outEdge u j := by
  apply C.srcLabel_injOn u
  · exact Finset.mem_coe.mpr ((C.mem_outEdges_iff u e).mpr hsrc)
  · exact Finset.mem_coe.mpr ((C.mem_outEdges_iff u _).mpr (C.src_outEdge u j))
  · rw [hlab, C.srcLabel_outEdge]

/-- The unique outgoing edge from the `i`-th Qubit node. -/
noncomputable def qubitOutEdge (C : QuantumCircuit k h V E) (i : Fin k) : E :=
  C.outEdge (C.qubitNode i).1 ⟨0, by
    rw [C.outDeg_eq_card_filter, (C.qubit_deg _ (C.qubitNode i).2).2]
    omega⟩

theorem src_qubitOutEdge (C : QuantumCircuit k h V E) (i : Fin k) :
    C.src (C.qubitOutEdge i) = (C.qubitNode i).1 :=
  C.src_outEdge _ _

theorem qubitOutEdge_injective (C : QuantumCircuit k h V E) :
    Function.Injective C.qubitOutEdge := by
  intro i j hij
  have hsrc : (C.qubitNode i).1 = (C.qubitNode j).1 := by
    rw [← C.src_qubitOutEdge i, ← C.src_qubitOutEdge j, hij]
  exact C.qubitNode.injective (Subtype.ext hsrc)

theorem eq_qubitOutEdge_of_kind_src_qubit (C : QuantumCircuit k h V E) {e : E}
    (hq : C.kind (C.src e) = .qubit) :
    e = C.qubitOutEdge (C.qubitNode.symm ⟨C.src e, hq⟩) := by
  have hb := C.srcLabel_bounds e
  have hd : C.outDeg (C.src e) = 1 := (C.qubit_deg (C.src e) hq).2
  have hlab : C.srcLabel e = 1 := by omega
  apply C.outEdge_unique
  · simp
  · simp [hlab]

theorem qubitOutEdge_unique (C : QuantumCircuit k h V E) {i : Fin k} {e : E}
    (hsrc : C.src e = (C.qubitNode i).1) : e = C.qubitOutEdge i := by
  have hb := C.srcLabel_bounds e
  have hd : C.outDeg (C.src e) = 1 := (C.qubit_deg (C.src e) (hsrc ▸ (C.qubitNode i).2)).2
  have hlab : C.srcLabel e = 1 := by omega
  exact C.outEdge_unique hsrc (by simp [hlab])

/-- The `i`-th output node (`0 ≤ i < h` are Measurement nodes, `h ≤ i < k` are Termination
nodes). -/
def outputNode (C : QuantumCircuit k h V E) (i : Fin k) : V :=
  if hi : i.1 < h then (C.measNode ⟨i.1, hi⟩).1
  else (C.termNode ⟨i.1 - h, by have := C.hle; omega⟩).1

theorem outputNode_of_lt (C : QuantumCircuit k h V E) {i : Fin k} (hi : i.1 < h) :
    C.outputNode i = (C.measNode ⟨i.1, hi⟩).1 := by
  simp [outputNode, hi]

theorem outputNode_of_ge (C : QuantumCircuit k h V E) {i : Fin k} (hi : ¬i.1 < h) :
    C.outputNode i = (C.termNode ⟨i.1 - h, by have := C.hle; omega⟩).1 := by
  simp [outputNode, hi]

theorem kind_outputNode_of_lt (C : QuantumCircuit k h V E) {i : Fin k} (hi : i.1 < h) :
    C.kind (C.outputNode i) = .measurement := by
  simp [outputNode, hi, (C.measNode ⟨i.1, hi⟩).2]

theorem kind_outputNode_of_ge (C : QuantumCircuit k h V E) {i : Fin k} (hi : ¬i.1 < h) :
    C.kind (C.outputNode i) = .termination := by
  simp [outputNode, hi, (C.termNode ⟨i.1 - h, by have := C.hle; omega⟩).2]

theorem outputNode_injective (C : QuantumCircuit k h V E) :
    Function.Injective C.outputNode := by
  intro i j hij
  by_cases hi : i.1 < h <;> by_cases hj : j.1 < h
  · simp only [outputNode, hi, hj, dite_true] at hij
    have hEq := C.measNode.injective (Subtype.ext hij)
    exact Fin.ext (by simpa using congrArg Fin.val hEq)
  · have hm := C.kind_outputNode_of_lt hi
    have ht := C.kind_outputNode_of_ge hj
    rw [hij] at hm
    exact absurd (hm.symm.trans ht) (by decide)
  · have ht := C.kind_outputNode_of_ge hi
    have hm := C.kind_outputNode_of_lt hj
    rw [hij] at ht
    exact absurd (ht.symm.trans hm) (by decide)
  · simp only [outputNode, hi, hj, dite_false] at hij
    have hEq := C.termNode.injective (Subtype.ext hij)
    have hval : i.1 - h = j.1 - h := congrArg Fin.val hEq
    exact Fin.ext (by omega)

theorem inDeg_outputNode (C : QuantumCircuit k h V E) (i : Fin k) :
    C.inDeg (C.outputNode i) = 1 := by
  by_cases hi : i.1 < h
  · exact (C.meas_deg _ (C.kind_outputNode_of_lt hi)).1
  · exact (C.term_deg _ (C.kind_outputNode_of_ge hi)).1

/-- The unique incoming edge of the `i`-th output node (`M` or `T`). -/
noncomputable def outputInEdge (C : QuantumCircuit k h V E) (i : Fin k) : E :=
  C.inEdge (C.outputNode i) ⟨0, by rw [C.inDeg_outputNode i]; omega⟩

theorem tgt_outputInEdge (C : QuantumCircuit k h V E) (i : Fin k) :
    C.tgt (C.outputInEdge i) = C.outputNode i :=
  C.tgt_inEdge _ _

theorem outputInEdge_injective (C : QuantumCircuit k h V E) :
    Function.Injective C.outputInEdge := by
  intro i j hij
  apply C.outputNode_injective
  rw [← C.tgt_outputInEdge i, ← C.tgt_outputInEdge j, hij]

theorem outputInEdge_unique (C : QuantumCircuit k h V E) {i : Fin k} {e : E}
    (htgt : C.tgt e = C.outputNode i) : e = C.outputInEdge i := by
  have hb := C.tgtLabel_bounds e
  have hd : C.inDeg (C.tgt e) = 1 := htgt ▸ C.inDeg_outputNode i
  exact C.inEdge_unique htgt (by dsimp only; omega)

theorem exists_outputInEdge_of_kind_tgt (C : QuantumCircuit k h V E) {e : E}
    (hk : C.kind (C.tgt e) = .measurement ∨ C.kind (C.tgt e) = .termination) :
    ∃ i : Fin k, C.outputInEdge i = e := by
  rcases hk with hm | ht
  · let idx := C.measNode.symm ⟨C.tgt e, hm⟩
    let i : Fin k := ⟨idx.1, lt_of_lt_of_le idx.2 C.hle⟩
    refine ⟨i, (C.inEdge_unique ?_ ?_).symm⟩
    · have hi : i.1 < h := idx.2
      simp only [outputNode, hi, dite_true]
      exact (congrArg Subtype.val (C.measNode.apply_symm_apply ⟨C.tgt e, hm⟩)).symm
    · have hb := C.tgtLabel_bounds e
      have hd : C.inDeg (C.tgt e) = 1 := (C.meas_deg _ hm).1
      dsimp only
      omega
  · let idx := C.termNode.symm ⟨C.tgt e, ht⟩
    let i : Fin k := ⟨h + idx.1, by have := C.hle; have := idx.2; omega⟩
    refine ⟨i, (C.inEdge_unique ?_ ?_).symm⟩
    · have hi : ¬i.1 < h := by simp [i]
      simp only [outputNode, hi, dite_false]
      have hsub : (⟨i.1 - h, by have := C.hle; omega⟩ : Fin (k - h)) = idx := by
        apply Fin.ext
        simp [i]
      rw [hsub]
      exact (congrArg Subtype.val (C.termNode.apply_symm_apply ⟨C.tgt e, ht⟩)).symm
    · have hb := C.tgtLabel_bounds e
      have hd : C.inDeg (C.tgt e) = 1 := (C.term_deg _ ht).1
      dsimp only
      omega

/-- The `j`-th incoming edge of unitary node `u` (`j : Fin (C.dim u)`). -/
noncomputable def unitaryInEdge (C : QuantumCircuit k h V E) (u : V) (hu : C.kind u = .unitary)
    (j : Fin (C.dim u)) : E :=
  C.inEdge u ⟨j.1, by rw [C.inDeg_eq_card_filter, (C.unitary_deg u hu).1]; exact j.2⟩

/-- The `j`-th outgoing edge of unitary node `u` (`j : Fin (C.dim u)`). -/
noncomputable def unitaryOutEdge (C : QuantumCircuit k h V E) (u : V) (hu : C.kind u = .unitary)
    (j : Fin (C.dim u)) : E :=
  C.outEdge u ⟨j.1, by rw [C.outDeg_eq_card_filter, (C.unitary_deg u hu).2]; exact j.2⟩

theorem tgt_unitaryInEdge (C : QuantumCircuit k h V E) (u : V) (hu : C.kind u = .unitary)
    (j : Fin (C.dim u)) : C.tgt (C.unitaryInEdge u hu j) = u :=
  C.tgt_inEdge u _

theorem tgtLabel_unitaryInEdge (C : QuantumCircuit k h V E) (u : V) (hu : C.kind u = .unitary)
    (j : Fin (C.dim u)) : C.tgtLabel (C.unitaryInEdge u hu j) = j.1 + 1 :=
  C.tgtLabel_inEdge u _

theorem src_unitaryOutEdge (C : QuantumCircuit k h V E) (u : V) (hu : C.kind u = .unitary)
    (j : Fin (C.dim u)) : C.src (C.unitaryOutEdge u hu j) = u :=
  C.src_outEdge u _

theorem srcLabel_unitaryOutEdge (C : QuantumCircuit k h V E) (u : V) (hu : C.kind u = .unitary)
    (j : Fin (C.dim u)) : C.srcLabel (C.unitaryOutEdge u hu j) = j.1 + 1 :=
  C.srcLabel_outEdge u _

theorem unitaryInEdge_injective (C : QuantumCircuit k h V E) (u : V) (hu : C.kind u = .unitary) :
    Function.Injective (C.unitaryInEdge u hu) := by
  intro j₁ j₂ hEq
  have h1 := C.tgtLabel_unitaryInEdge u hu j₁
  have h2 := C.tgtLabel_unitaryInEdge u hu j₂
  rw [hEq] at h1
  exact Fin.ext (by omega)

theorem unitaryOutEdge_injective (C : QuantumCircuit k h V E) (u : V) (hu : C.kind u = .unitary) :
    Function.Injective (C.unitaryOutEdge u hu) := by
  intro j₁ j₂ hEq
  have h1 := C.srcLabel_unitaryOutEdge u hu j₁
  have h2 := C.srcLabel_unitaryOutEdge u hu j₂
  rw [hEq] at h1
  exact Fin.ext (by omega)

theorem eq_unitaryInEdge_of_tgt (C : QuantumCircuit k h V E) {u : V} (hu : C.kind u = .unitary)
    {e : E} (htgt : C.tgt e = u) :
    ∃ j : Fin (C.dim u), C.unitaryInEdge u hu j = e := by
  have hb := C.tgtLabel_bounds e
  rw [htgt] at hb
  have hd : C.inDeg u = C.dim u := (C.unitary_deg u hu).1
  refine ⟨⟨C.tgtLabel e - 1, by omega⟩, (C.inEdge_unique htgt ?_).symm⟩
  dsimp only
  omega

theorem eq_unitaryOutEdge_of_src (C : QuantumCircuit k h V E) {u : V} (hu : C.kind u = .unitary)
    {e : E} (hsrc : C.src e = u) :
    ∃ j : Fin (C.dim u), C.unitaryOutEdge u hu j = e := by
  have hb := C.srcLabel_bounds e
  rw [hsrc] at hb
  have hd : C.outDeg u = C.dim u := (C.unitary_deg u hu).2
  refine ⟨⟨C.srcLabel e - 1, by omega⟩, (C.outEdge_unique hsrc ?_).symm⟩
  dsimp only
  omega

theorem unitaryInEdge_unique (C : QuantumCircuit k h V E) {u : V} (hu : C.kind u = .unitary)
    {j : Fin (C.dim u)} {e : E} (htgt : C.tgt e = u) (hlab : C.tgtLabel e = j.1 + 1) :
    e = C.unitaryInEdge u hu j :=
  C.inEdge_unique htgt hlab

theorem unitaryOutEdge_unique (C : QuantumCircuit k h V E) {u : V} (hu : C.kind u = .unitary)
    {j : Fin (C.dim u)} {e : E} (hsrc : C.src e = u) (hlab : C.srcLabel e = j.1 + 1) :
    e = C.unitaryOutEdge u hu j :=
  C.outEdge_unique hsrc hlab

/-! ### Topological Ordering of Unitary Nodes -/

/-- A topological ordering of the unitary nodes of `C`: a duplicate-free list containing exactly
all unitary nodes such that every directed edge between unitary nodes runs forward in the list. -/
structure IsUnitaryTopoOrder (C : QuantumCircuit k h V E) (L : List V) : Prop where
  /-- No unitary node is listed twice. -/
  nodup : L.Nodup
  /-- `L` contains precisely the unitary nodes of `C`. -/
  mem_iff : ∀ v, v ∈ L ↔ C.kind v = .unitary
  /-- Every edge between unitary nodes goes strictly forward in `L`. -/
  edge_lt : ∀ e : E, C.kind (C.src e) = .unitary → C.kind (C.tgt e) = .unitary →
    L.idxOf (C.src e) < L.idxOf (C.tgt e)

private theorem idxOf_lt_of_sublist_pair {α : Type*} [DecidableEq α] :
    ∀ {l : List α} {a b : α}, l.Nodup → [a, b] <+ l → l.idxOf a < l.idxOf b
  | [], _, _, _, h => by simp at h
  | x :: l, a, b, hl, h => by
    rw [List.nodup_cons] at hl
    rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, hrl⟩
    · have ha : x ≠ a := fun hxa => hl.1 (hxa ▸ h.subset List.mem_cons_self)
      have hb : x ≠ b := fun hxb => hl.1 (hxb ▸ h.subset (by simp))
      rw [List.idxOf_cons_ne _ ha, List.idxOf_cons_ne _ hb]
      exact Nat.succ_lt_succ (idxOf_lt_of_sublist_pair hl.2 h)
    · obtain ⟨hxa, rfl⟩ : x = a ∧ r = [b] := by simpa using hr.symm
      subst hxa
      have hb : x ≠ b := fun hxb => hl.1 (hxb ▸ List.singleton_sublist.1 hrl)
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hb]
      exact Nat.succ_pos _

/-- Every DAG quantum circuit admits a topological ordering of its unitary nodes
(`main.tex:502-503`). -/
theorem exists_isUnitaryTopoOrder (C : QuantumCircuit k h V E) :
    ∃ L : List V, C.IsUnitaryTopoOrder L := by
  let adj : V → List V := fun u =>
    (Finset.univ.filter fun v => ∃ e : E, C.src e = u ∧ C.tgt e = v).toList
  have hedge : ∀ u v, Cslib.Algorithms.Lean.DFS.Edge adj u v ↔
      ∃ e : E, C.src e = u ∧ C.tgt e = v := by
    intro u v
    simp [Cslib.Algorithms.Lean.DFS.Edge, adj]
  have hacyc : Relation.Acyclic (Cslib.Algorithms.Lean.DFS.Edge adj) := by
    refine ⟨fun v hv => C.acyclic.irrefl v ?_⟩
    exact Relation.TransGen.mono (fun a b hab => (hedge a b).mp hab) v v hv
  obtain ⟨Lall, hLall⟩ := Cslib.Algorithms.Lean.DFS.acyclic_iff_exists_isTopologicalOrder.mp hacyc
  let p : V → Bool := fun v => decide (C.kind v = .unitary)
  refine ⟨Lall.filter p, hLall.nodup.filter p, ?_, ?_⟩
  · intro v
    simp [p, hLall.mem v]
  · intro e hsrc htgt
    have hsub : [C.src e, C.tgt e] <+ Lall :=
      hLall.sublist (C.src e) (C.tgt e) ((hedge _ _).mpr ⟨e, rfl, rfl⟩)
    have hsubF : [C.src e, C.tgt e] <+ Lall.filter p := by
      have hf := hsub.filter p
      simpa [p, hsrc, htgt] using hf
    exact idxOf_lt_of_sublist_pair (hLall.nodup.filter p) hsubF

/-! ### Active Wire Frontier and Sweep Semantics -/

/-- A downward-closed prefix `P` of unitary nodes. -/
structure IsClosedPrefix (C : QuantumCircuit k h V E) (P : List V) : Prop where
  /-- No node is repeated in `P`. -/
  nodup : P.Nodup
  /-- Every node in `P` is unitary. -/
  all_unitary : ∀ v ∈ P, C.kind v = .unitary
  /-- Every edge entering a node of `P` originates at a Qubit node or a node of `P`. -/
  closed : ∀ e : E, C.tgt e ∈ P → C.kind (C.src e) = .qubit ∨ C.src e ∈ P

/-- A valid topological suffix `R` of remaining unitary nodes after prefix `P`. -/
structure IsValidSuffix (C : QuantumCircuit k h V E) (P R : List V) : Prop where
  /-- No node is repeated in `R`. -/
  nodup : R.Nodup
  /-- Every node in `R` is an unprocessed unitary node. -/
  mem_unitary_not_mem : ∀ v ∈ R, C.kind v = .unitary ∧ v ∉ P
  /-- `P` and `R` jointly cover all unitary nodes. -/
  cover : ∀ v, C.kind v = .unitary → v ∈ P ∨ v ∈ R
  /-- Every edge entering a node of `R` comes from `Q`, `P`, or an earlier node of `R`. -/
  edge_order : ∀ e : E, C.tgt e ∈ R →
    C.kind (C.src e) = .qubit ∨ C.src e ∈ P ∨
    (C.src e ∈ R ∧ R.idxOf (C.src e) < R.idxOf (C.tgt e))

/-- Active wire assignment `wire : Fin k → E` after processing the prefix `P` of unitary nodes. -/
structure WireFrontier (C : QuantumCircuit k h V E) (P : List V) where
  /-- The `k` currently active edges. -/
  wire : Fin k → E
  /-- Active wires carry distinct edges. -/
  injective : Function.Injective wire
  /-- Range characterization: active edges are precisely those crossing from `Q ∪ P` to `V \ P`. -/
  mem_range_iff : ∀ e : E, (∃ i : Fin k, wire i = e) ↔
    (C.kind (C.src e) = .qubit ∨ C.src e ∈ P) ∧ C.tgt e ∉ P

/-- Initial wire frontier immediately after the `k` Qubit input nodes. -/
noncomputable def initFrontier (C : QuantumCircuit k h V E) : WireFrontier C [] where
  wire := C.qubitOutEdge
  injective := C.qubitOutEdge_injective
  mem_range_iff e := by
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Or.inl (by rw [C.src_qubitOutEdge]; exact (C.qubitNode i).2), by simp⟩
    · rintro ⟨hq | hmem, _⟩
      · exact ⟨C.qubitNode.symm ⟨C.src e, hq⟩, (C.eq_qubitOutEdge_of_kind_src_qubit hq).symm⟩
      · simp at hmem

theorem initFrontier_wire (C : QuantumCircuit k h V E) (i : Fin k) :
    C.initFrontier.wire i = C.qubitOutEdge i := by
  rfl

theorem isClosedPrefix_nil (C : QuantumCircuit k h V E) : C.IsClosedPrefix [] :=
  ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem isValidSuffix_of_isUnitaryTopoOrder (C : QuantumCircuit k h V E) {L : List V}
    (hL : C.IsUnitaryTopoOrder L) : C.IsValidSuffix [] L where
  nodup := hL.nodup
  mem_unitary_not_mem v hv := ⟨(hL.mem_iff v).mp hv, by simp⟩
  cover v hv := Or.inr ((hL.mem_iff v).mpr hv)
  edge_order e htgt := by
    rcases C.kind_src_eq_qubit_or_unitary e with hq | hu
    · exact Or.inl hq
    · right; right
      exact ⟨(hL.mem_iff _).mpr hu, hL.edge_lt e hu ((hL.mem_iff _).mp htgt)⟩

/-- Given a ready unitary node `u` after prefix `P`, the wire embedding `Fin (C.dim u) ↪ Fin k`
selecting the active wires entering `u` in port order `1, ..., dim(u)`. -/
noncomputable def wiresEmb (C : QuantumCircuit k h V E) {P : List V} (wf : WireFrontier C P)
    (u : V) (hu : C.kind u = .unitary) (huP : u ∉ P)
    (hready : ∀ e : E, C.tgt e = u → C.kind (C.src e) = .qubit ∨ C.src e ∈ P) :
    Fin (C.dim u) ↪ Fin k where
  toFun j :=
    Classical.choose <| (wf.mem_range_iff (C.unitaryInEdge u hu j)).mpr
      ⟨hready _ (C.tgt_unitaryInEdge u hu j), by rw [C.tgt_unitaryInEdge]; exact huP⟩
  inj' j₁ j₂ hEq := by
    have h1 := Classical.choose_spec <| (wf.mem_range_iff (C.unitaryInEdge u hu j₁)).mpr
      ⟨hready _ (C.tgt_unitaryInEdge u hu j₁), by rw [C.tgt_unitaryInEdge]; exact huP⟩
    have h2 := Classical.choose_spec <| (wf.mem_range_iff (C.unitaryInEdge u hu j₂)).mpr
      ⟨hready _ (C.tgt_unitaryInEdge u hu j₂), by rw [C.tgt_unitaryInEdge]; exact huP⟩
    exact C.unitaryInEdge_injective u hu (h1.symm.trans ((congrArg wf.wire hEq).trans h2))

theorem wire_wiresEmb (C : QuantumCircuit k h V E) {P : List V} (wf : WireFrontier C P)
    (u : V) (hu : C.kind u = .unitary) (huP : u ∉ P)
    (hready : ∀ e : E, C.tgt e = u → C.kind (C.src e) = .qubit ∨ C.src e ∈ P)
    (j : Fin (C.dim u)) :
    wf.wire (C.wiresEmb wf u hu huP hready j) = C.unitaryInEdge u hu j :=
  Classical.choose_spec <| (wf.mem_range_iff (C.unitaryInEdge u hu j)).mpr
    ⟨hready _ (C.tgt_unitaryInEdge u hu j), by rw [C.tgt_unitaryInEdge]; exact huP⟩

/-- Step the active wire frontier across a ready unitary node `u`. -/
noncomputable def stepFrontier (C : QuantumCircuit k h V E) {P : List V} (hP : C.IsClosedPrefix P)
    (wf : WireFrontier C P) (u : V) (hu : C.kind u = .unitary) (huP : u ∉ P)
    (hready : ∀ e : E, C.tgt e = u → C.kind (C.src e) = .qubit ∨ C.src e ∈ P) :
    WireFrontier C (u :: P) where
  wire i :=
    if ht : C.tgt (wf.wire i) = u then
      C.unitaryOutEdge u hu ⟨C.tgtLabel (wf.wire i) - 1, by
        have hb := C.tgtLabel_bounds (wf.wire i)
        rw [ht] at hb
        have hd : C.inDeg u = C.dim u := (C.unitary_deg u hu).1
        omega⟩
    else wf.wire i
  injective := by
    intro i₁ i₂ hEq
    by_cases h1 : C.tgt (wf.wire i₁) = u <;> by_cases h2 : C.tgt (wf.wire i₂) = u
    · simp only [h1, h2, dite_true] at hEq
      have hidx := C.unitaryOutEdge_injective u hu hEq
      have hb1 := C.tgtLabel_bounds (wf.wire i₁)
      have hb2 := C.tgtLabel_bounds (wf.wire i₂)
      have hlab : C.tgtLabel (wf.wire i₁) = C.tgtLabel (wf.wire i₂) := by
        have hv1 : C.tgtLabel (wf.wire i₁) - 1 = C.tgtLabel (wf.wire i₂) - 1 :=
          congrArg Fin.val hidx
        omega
      apply wf.injective
      apply C.tgtLabel_injOn u
      · exact Finset.mem_coe.mpr ((C.mem_inEdges_iff u _).mpr h1)
      · exact Finset.mem_coe.mpr ((C.mem_inEdges_iff u _).mpr h2)
      · exact hlab
    · simp only [h1, h2, dite_true, dite_false] at hEq
      have hsrc : C.src (wf.wire i₂) = u := by rw [← hEq, C.src_unitaryOutEdge]
      have hmem2 := (wf.mem_range_iff (wf.wire i₂)).mp ⟨i₂, rfl⟩
      rcases hmem2.1 with hq | hp
      · rw [hsrc, hu] at hq
        exact absurd hq (by decide)
      · exact absurd (hsrc ▸ hp) huP
    · simp only [h1, h2, dite_true, dite_false] at hEq
      have hsrc : C.src (wf.wire i₁) = u := by rw [hEq, C.src_unitaryOutEdge]
      have hmem1 := (wf.mem_range_iff (wf.wire i₁)).mp ⟨i₁, rfl⟩
      rcases hmem1.1 with hq | hp
      · rw [hsrc, hu] at hq
        exact absurd hq (by decide)
      · exact absurd (hsrc ▸ hp) huP
    · simp only [h1, h2, dite_false] at hEq
      exact wf.injective hEq
  mem_range_iff e := by
    constructor
    · rintro ⟨i, hi⟩
      by_cases h1 : C.tgt (wf.wire i) = u
      · simp only [h1, dite_true] at hi
        rw [← hi, C.src_unitaryOutEdge]
        refine ⟨Or.inr List.mem_cons_self, ?_⟩
        intro htmem
        rcases List.mem_cons.mp htmem with htu | htP
        · exact C.src_ne_tgt _ (by rw [C.src_unitaryOutEdge u hu _, htu])
        · rcases hP.closed _ htP with hq | hp
          · rw [C.src_unitaryOutEdge u hu _, hu] at hq
            exact absurd hq (by decide)
          · rw [C.src_unitaryOutEdge u hu _] at hp
            exact huP hp
      · simp only [h1, dite_false] at hi
        rw [← hi]
        have hm := (wf.mem_range_iff (wf.wire i)).mp ⟨i, rfl⟩
        refine ⟨hm.1.imp id (List.mem_cons_of_mem u), ?_⟩
        intro htmem
        rcases List.mem_cons.mp htmem with htu | htP
        · exact h1 htu
        · exact hm.2 htP
    · rintro ⟨hsrc, htgt⟩
      have ht_ne : C.tgt e ≠ u := fun hEq => htgt (hEq ▸ List.mem_cons_self)
      have ht_notP : C.tgt e ∉ P := fun hmem => htgt (List.mem_cons_of_mem _ hmem)
      by_cases hsrc_u : C.src e = u
      · obtain ⟨j, rfl⟩ := C.eq_unitaryOutEdge_of_src hu hsrc_u
        let i := C.wiresEmb wf u hu huP hready j
        refine ⟨i, ?_⟩
        have hi_eq : wf.wire i = C.unitaryInEdge u hu j :=
          C.wire_wiresEmb wf u hu huP hready j
        have hi_tgt : C.tgt (wf.wire i) = u := by rw [hi_eq, C.tgt_unitaryInEdge]
        simp only [hi_tgt, dite_true]
        congr 1
        apply Fin.ext
        dsimp only
        rw [hi_eq, C.tgtLabel_unitaryInEdge]
        omega
      · have hsrc' : C.kind (C.src e) = .qubit ∨ C.src e ∈ P := by
          rcases hsrc with hq | hmem
          · exact Or.inl hq
          · rcases List.mem_cons.mp hmem with hEq | hPmem
            · exact absurd hEq hsrc_u
            · exact Or.inr hPmem
        obtain ⟨i, hi⟩ := (wf.mem_range_iff e).mpr ⟨hsrc', ht_notP⟩
        refine ⟨i, ?_⟩
        have hne : C.tgt (wf.wire i) ≠ u := by rw [hi]; exact ht_ne
        rw [dite_eq_right hne, hi]

theorem stepFrontier_wire_of_tgt_eq (C : QuantumCircuit k h V E) {P : List V}
    (hP : C.IsClosedPrefix P) (wf : WireFrontier C P) {u : V} (hu : C.kind u = .unitary)
    (huP : u ∉ P)
    (hready : ∀ e : E, C.tgt e = u → C.kind (C.src e) = .qubit ∨ C.src e ∈ P)
    {i : Fin k} {j : Fin (C.dim u)} (heq : wf.wire i = C.unitaryInEdge u hu j) :
    (C.stepFrontier hP wf u hu huP hready).wire i = C.unitaryOutEdge u hu j := by
  have htgt : C.tgt (wf.wire i) = u := by rw [heq, C.tgt_unitaryInEdge]
  change (if ht : C.tgt (wf.wire i) = u then _ else _) = _
  rw [dite_eq_left htgt]
  congr 1
  apply Fin.ext
  dsimp only
  rw [heq, C.tgtLabel_unitaryInEdge]
  omega

theorem stepFrontier_wire_of_tgt_ne (C : QuantumCircuit k h V E) {P : List V}
    (hP : C.IsClosedPrefix P) (wf : WireFrontier C P) {u : V} (hu : C.kind u = .unitary)
    (huP : u ∉ P)
    (hready : ∀ e : E, C.tgt e = u → C.kind (C.src e) = .qubit ∨ C.src e ∈ P)
    {i : Fin k} (hne : C.tgt (wf.wire i) ≠ u) :
    (C.stepFrontier hP wf u hu huP hready).wire i = wf.wire i := by
  change (if ht : C.tgt (wf.wire i) = u then _ else _) = _
  rw [dite_eq_right hne]

theorem isClosedPrefix_cons (C : QuantumCircuit k h V E) {P : List V} (hP : C.IsClosedPrefix P)
    {u : V} (hu : C.kind u = .unitary) (huP : u ∉ P)
    (hready : ∀ e : E, C.tgt e = u → C.kind (C.src e) = .qubit ∨ C.src e ∈ P) :
    C.IsClosedPrefix (u :: P) :=
  ⟨List.nodup_cons.mpr ⟨huP, hP.nodup⟩,
    fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hu) (hP.all_unitary w),
    fun e he => (List.mem_cons.mp he).elim
      (fun h => (hready e h).imp id (List.mem_cons_of_mem u))
      (fun h => (hP.closed e h).imp id (List.mem_cons_of_mem u))⟩

theorem isValidSuffix_tail (C : QuantumCircuit k h V E) {P R : List V} {u : V}
    (hR : C.IsValidSuffix P (u :: R)) : C.IsValidSuffix (u :: P) R where
  nodup := (List.nodup_cons.mp hR.nodup).2
  mem_unitary_not_mem w hw :=
    let ⟨hwu, hwP⟩ := hR.mem_unitary_not_mem w (List.mem_cons_of_mem _ hw)
    ⟨hwu, fun h => (List.mem_cons.mp h).elim
      (fun hEq => (List.nodup_cons.mp hR.nodup).1 (hEq ▸ hw)) hwP⟩
  cover w hwu := by
    rcases hR.cover w hwu with h1 | h2
    · exact Or.inl (List.mem_cons_of_mem _ h1)
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact Or.inl List.mem_cons_self
      · exact Or.inr h2'
  edge_order e he := by
    rcases hR.edge_order e (List.mem_cons_of_mem _ he) with h1 | h2 | ⟨hmem, hlt⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h2))
    · rcases List.mem_cons.mp hmem with hEq | hmem'
      · exact Or.inr (Or.inl (hEq ▸ List.mem_cons_self))
      · right; right
        have hne1 : u ≠ C.src e := fun h => (List.nodup_cons.mp hR.nodup).1 (h ▸ hmem')
        have hne2 : u ≠ C.tgt e := fun h => (List.nodup_cons.mp hR.nodup).1 (h ▸ he)
        rw [List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2] at hlt
        exact ⟨hmem', Nat.lt_of_succ_lt_succ hlt⟩

theorem ready_of_isValidSuffix_cons (C : QuantumCircuit k h V E) {P R : List V} {u : V}
    (hR : C.IsValidSuffix P (u :: R)) :
    ∀ e : E, C.tgt e = u → C.kind (C.src e) = .qubit ∨ C.src e ∈ P := by
  intro e he
  rcases hR.edge_order e (he ▸ List.mem_cons_self) with h1 | h2 | ⟨_, hlt⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · rw [he, List.idxOf_cons_self] at hlt
    exact absurd hlt (Nat.not_lt_zero _)

/-- Every unitary node in a quantum circuit has `dim(u) ≤ k`. -/
theorem dim_le_size (C : QuantumCircuit k h V E) {u : V} (hu : C.kind u = .unitary) :
    C.dim u ≤ k := by
  obtain ⟨L, hL⟩ := C.exists_isUnitaryTopoOrder
  have hwalk : ∀ (P R : List V), C.IsClosedPrefix P → C.IsValidSuffix P R →
      WireFrontier C P → u ∈ R → C.dim u ≤ k := by
    intro P R hP hR wf huR
    induction R generalizing P with
    | nil => simp at huR
    | cons v R' ih =>
      have hv_u := (hR.mem_unitary_not_mem v List.mem_cons_self).1
      have hvP := (hR.mem_unitary_not_mem v List.mem_cons_self).2
      have hv_ready := C.ready_of_isValidSuffix_cons hR
      rcases List.mem_cons.mp huR with rfl | huR'
      · have hemb := C.wiresEmb wf u hu hvP hv_ready
        simpa using Fintype.card_le_of_injective hemb hemb.injective
      · exact ih (v :: P) (C.isClosedPrefix_cons hP hv_u hvP hv_ready) (C.isValidSuffix_tail hR)
          (C.stepFrontier hP wf v hv_u hvP hv_ready) huR'
  exact hwalk [] L C.isClosedPrefix_nil (C.isValidSuffix_of_isUnitaryTopoOrder hL) C.initFrontier
    ((hL.mem_iff u).mpr hu)

/-- Output permutation aligning the final active wires to the ordered output interface
`(M_1, ..., M_h, T_1, ..., T_{k-h})`. -/
noncomputable def finalPerm (C : QuantumCircuit k h V E) {P : List V} (wf : WireFrontier C P)
    (hfull : ∀ v, C.kind v = .unitary → v ∈ P) : Equiv.Perm (Fin k) := by
  have hex : ∀ i : Fin k, ∃ j : Fin k, C.outputInEdge j = wf.wire i := by
    intro i
    have hmem := (wf.mem_range_iff (wf.wire i)).mp ⟨i, rfl⟩
    have hkind : C.kind (C.tgt (wf.wire i)) = .measurement ∨
        C.kind (C.tgt (wf.wire i)) = .termination := by
      cases hk : C.kind (C.tgt (wf.wire i)) with
      | qubit => exact absurd hk (C.kind_tgt_ne_qubit _)
      | unitary => exact absurd (hfull _ hk) hmem.2
      | measurement => exact Or.inl rfl
      | termination => exact Or.inr rfl
    exact C.exists_outputInEdge_of_kind_tgt hkind
  let f : Fin k → Fin k := fun i => Classical.choose (hex i)
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hEq
    have h1 := Classical.choose_spec (hex i₁)
    have h2 := Classical.choose_spec (hex i₂)
    exact wf.injective (h1.symm.trans ((congrArg C.outputInEdge hEq).trans h2))
  exact Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)

theorem outputInEdge_finalPerm (C : QuantumCircuit k h V E) {P : List V} (wf : WireFrontier C P)
    (hfull : ∀ v, C.kind v = .unitary → v ∈ P) (i : Fin k) :
    C.outputInEdge (C.finalPerm wf hfull i) = wf.wire i := by
  have hmem := (wf.mem_range_iff (wf.wire i)).mp ⟨i, rfl⟩
  have hkind : C.kind (C.tgt (wf.wire i)) = .measurement ∨
      C.kind (C.tgt (wf.wire i)) = .termination := by
    cases hk : C.kind (C.tgt (wf.wire i)) with
    | qubit => exact absurd hk (C.kind_tgt_ne_qubit _)
    | unitary => exact absurd (hfull _ hk) hmem.2
    | measurement => exact Or.inl rfl
    | termination => exact Or.inr rfl
  exact Classical.choose_spec (C.exists_outputInEdge_of_kind_tgt hkind)

/-- Total unitary accumulated by sweeping a valid suffix `R` of unitary nodes from frontier `wf`. -/
noncomputable def sweepUnitary (C : QuantumCircuit k h V E) :
    ∀ (P : List V), C.IsClosedPrefix P → WireFrontier C P →
      ∀ (R : List V), C.IsValidSuffix P R → Gate k
  | P, _, wf, [], hR =>
    wirePermGate (C.finalPerm wf fun v hv => (hR.cover v hv).resolve_right (by simp))
  | P, hP, wf, u :: R, hR =>
    let hu : C.kind u = .unitary := (hR.mem_unitary_not_mem u List.mem_cons_self).1
    let huP : u ∉ P := (hR.mem_unitary_not_mem u List.mem_cons_self).2
    let hready := C.ready_of_isValidSuffix_cons hR
    let wf' := C.stepFrontier hP wf u hu huP hready
    let hP' := C.isClosedPrefix_cons hP hu huP hready
    let hR' := C.isValidSuffix_tail hR
    C.sweepUnitary (u :: P) hP' wf' R hR' *
      place (C.wiresEmb wf u hu huP hready) (C.unitary u hu)

theorem sweepUnitary_nil (C : QuantumCircuit k h V E) {P : List V} (hP : C.IsClosedPrefix P)
    (wf : WireFrontier C P) (hR : C.IsValidSuffix P []) :
    C.sweepUnitary P hP wf [] hR =
      wirePermGate (C.finalPerm wf fun v hv => (hR.cover v hv).resolve_right (by simp)) := by
  rfl

theorem sweepUnitary_cons (C : QuantumCircuit k h V E) {P R : List V} {u : V}
    (hP : C.IsClosedPrefix P) (wf : WireFrontier C P) (hR : C.IsValidSuffix P (u :: R)) :
    C.sweepUnitary P hP wf (u :: R) hR =
      C.sweepUnitary (u :: P)
        (C.isClosedPrefix_cons hP (hR.mem_unitary_not_mem u List.mem_cons_self).1
          (hR.mem_unitary_not_mem u List.mem_cons_self).2 (C.ready_of_isValidSuffix_cons hR))
        (C.stepFrontier hP wf u (hR.mem_unitary_not_mem u List.mem_cons_self).1
          (hR.mem_unitary_not_mem u List.mem_cons_self).2 (C.ready_of_isValidSuffix_cons hR))
        R (C.isValidSuffix_tail hR) *
      place (C.wiresEmb wf u (hR.mem_unitary_not_mem u List.mem_cons_self).1
        (hR.mem_unitary_not_mem u List.mem_cons_self).2 (C.ready_of_isValidSuffix_cons hR))
        (C.unitary u (hR.mem_unitary_not_mem u List.mem_cons_self).1) := by
  rfl

theorem sweepUnitary_congr (C : QuantumCircuit k h V E) {P₁ P₂ R₁ R₂ : List V}
    (hP₁ : C.IsClosedPrefix P₁) (hP₂ : C.IsClosedPrefix P₂)
    (wf₁ : WireFrontier C P₁) (wf₂ : WireFrontier C P₂)
    (hR₁ : C.IsValidSuffix P₁ R₁) (hR₂ : C.IsValidSuffix P₂ R₂)
    (hPeq : P₁ = P₂) (hReq : R₁ = R₂) (hwf : ∀ i, wf₁.wire i = wf₂.wire i) :
    C.sweepUnitary P₁ hP₁ wf₁ R₁ hR₁ = C.sweepUnitary P₂ hP₂ wf₂ R₂ hR₂ := by
  subst hPeq hReq
  cases wf₁
  cases wf₂
  have hw : _ := funext hwf
  subst hw
  rfl

/-- Wire-relabeling invariance of `sweepUnitary`. -/
private theorem sweepUnitary_perm (C : QuantumCircuit k h V E) {P₁ P₂ : List V}
    (hP₁ : C.IsClosedPrefix P₁) (hP₂ : C.IsClosedPrefix P₂)
    (hPe : ∀ v, v ∈ P₁ ↔ v ∈ P₂)
    (wf₁ : WireFrontier C P₁) (wf₂ : WireFrontier C P₂)
    (π : Equiv.Perm (Fin k)) (hπ : ∀ i, wf₂.wire (π i) = wf₁.wire i)
    (R : List V) (hR₁ : C.IsValidSuffix P₁ R) (hR₂ : C.IsValidSuffix P₂ R) :
    C.sweepUnitary P₂ hP₂ wf₂ R hR₂ = C.sweepUnitary P₁ hP₁ wf₁ R hR₁ * wirePermGate π⁻¹ := by
  induction R generalizing P₁ P₂ π with
  | nil =>
    simp only [sweepUnitary]
    rw [← wirePermGate_mul]
    congr 1
    apply Equiv.ext
    intro i
    apply C.outputInEdge_injective
    have h1 := C.outputInEdge_finalPerm wf₁ (fun v hv => (hR₁.cover v hv).resolve_right (by simp))
      (π⁻¹ i)
    have h2 := C.outputInEdge_finalPerm wf₂ (fun v hv => (hR₂.cover v hv).resolve_right (by simp)) i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2]
    have hπi := hπ (π⁻¹ i)
    simpa using hπi
  | cons u R' ih =>
    simp only [sweepUnitary]
    set hu := (hR₁.mem_unitary_not_mem u List.mem_cons_self).1
    set huP₁ := (hR₁.mem_unitary_not_mem u List.mem_cons_self).2
    set huP₂ := (hR₂.mem_unitary_not_mem u List.mem_cons_self).2
    set hready₁ := C.ready_of_isValidSuffix_cons hR₁
    set hready₂ := C.ready_of_isValidSuffix_cons hR₂
    have hemb : C.wiresEmb wf₂ u hu huP₂ hready₂ =
        (C.wiresEmb wf₁ u hu huP₁ hready₁).trans π.toEmbedding := by
      apply Function.Embedding.ext
      intro j
      apply wf₂.injective
      rw [C.wire_wiresEmb, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hπ,
        C.wire_wiresEmb]
    have hstepπ : ∀ i, (C.stepFrontier hP₂ wf₂ u hu huP₂ hready₂).wire (π i) =
        (C.stepFrontier hP₁ wf₁ u hu huP₁ hready₁).wire i := by
      intro i
      by_cases ht : C.tgt (wf₁.wire i) = u
      · obtain ⟨j, hj⟩ := C.eq_unitaryInEdge_of_tgt hu ht
        have h1 : wf₁.wire i = C.unitaryInEdge u hu j := hj.symm
        have h2 : wf₂.wire (π i) = C.unitaryInEdge u hu j := (hπ i).trans h1
        rw [C.stepFrontier_wire_of_tgt_eq hP₂ wf₂ hu huP₂ hready₂ h2,
          C.stepFrontier_wire_of_tgt_eq hP₁ wf₁ hu huP₁ hready₁ h1]
      · have ht2 : C.tgt (wf₂.wire (π i)) ≠ u := by rw [hπ i]; exact ht
        rw [C.stepFrontier_wire_of_tgt_ne hP₂ wf₂ hu huP₂ hready₂ ht2,
          C.stepFrontier_wire_of_tgt_ne hP₁ wf₁ hu huP₁ hready₁ ht, hπ i]
    have hPe' : ∀ v, v ∈ u :: P₁ ↔ v ∈ u :: P₂ := fun v => by simp [hPe v]
    have hIH := ih (C.isClosedPrefix_cons hP₁ hu huP₁ hready₁)
      (C.isClosedPrefix_cons hP₂ hu huP₂ hready₂) hPe'
      (C.stepFrontier hP₁ wf₁ u hu huP₁ hready₁)
      (C.stepFrontier hP₂ wf₂ u hu huP₂ hready₂) π hstepπ
      (C.isValidSuffix_tail hR₁) (C.isValidSuffix_tail hR₂)
    rw [hIH, hemb, place_comp_perm, mul_assoc, mul_assoc, ← mul_assoc (wirePermGate π⁻¹),
      ← wirePermGate_mul, inv_mul_cancel, wirePermGate_one, one_mul, mul_assoc]

/-- Swapping two adjacent unitary nodes with no edge between them leaves `sweepUnitary`
unchanged. -/
private theorem sweepUnitary_swap_adj (C : QuantumCircuit k h V E) {P R : List V}
    (hP : C.IsClosedPrefix P) (wf : WireFrontier C P) {u v : V}
    (hR₁ : C.IsValidSuffix P (u :: v :: R)) (hR₂ : C.IsValidSuffix P (v :: u :: R)) :
    C.sweepUnitary P hP wf (u :: v :: R) hR₁ = C.sweepUnitary P hP wf (v :: u :: R) hR₂ := by
  simp only [sweepUnitary]
  set hu := (hR₁.mem_unitary_not_mem u List.mem_cons_self).1
  set huP := (hR₁.mem_unitary_not_mem u List.mem_cons_self).2
  set hv := (hR₂.mem_unitary_not_mem v List.mem_cons_self).1
  set hvP := (hR₂.mem_unitary_not_mem v List.mem_cons_self).2
  have huv : u ≠ v := fun hEq =>
    (List.nodup_cons.mp hR₁.nodup).1 (hEq ▸ List.mem_cons_self)
  set hru₁ := C.ready_of_isValidSuffix_cons hR₁
  set hrv₂ := C.ready_of_isValidSuffix_cons hR₂
  set hR₁' := C.isValidSuffix_tail hR₁
  set hR₂' := C.isValidSuffix_tail hR₂
  set hrv₁ := C.ready_of_isValidSuffix_cons hR₁'
  set hru₂ := C.ready_of_isValidSuffix_cons hR₂'
  set hP_u := C.isClosedPrefix_cons hP hu huP hru₁
  set hP_v := C.isClosedPrefix_cons hP hv hvP hrv₂
  set wf_u := C.stepFrontier hP wf u hu huP hru₁
  set wf_v := C.stepFrontier hP wf v hv hvP hrv₂
  set wf_uv := C.stepFrontier hP_u wf_u v hv
    (hR₁'.mem_unitary_not_mem v List.mem_cons_self).2 hrv₁
  set wf_vu := C.stepFrontier hP_v wf_v u hu
    (hR₂'.mem_unitary_not_mem u List.mem_cons_self).2 hru₂
  have hno_uv : ∀ e : E, ¬(C.src e = u ∧ C.tgt e = v) := by
    rintro e ⟨hs, ht⟩
    rcases hrv₂ e ht with hq | hp
    · rw [hs, hu] at hq; exact absurd hq (by decide)
    · exact huP (hs ▸ hp)
  have hno_vu : ∀ e : E, ¬(C.src e = v ∧ C.tgt e = u) := by
    rintro e ⟨hs, ht⟩
    rcases hru₁ e ht with hq | hp
    · rw [hs, hv] at hq; exact absurd hq (by decide)
    · exact hvP (hs ▸ hp)
  have hemb_v : C.wiresEmb wf_u v hv (hR₁'.mem_unitary_not_mem v List.mem_cons_self).2 hrv₁ =
      C.wiresEmb wf v hv hvP hrv₂ := by
    apply Function.Embedding.ext
    intro j
    apply wf_u.injective
    rw [C.wire_wiresEmb]
    have horig := C.wire_wiresEmb wf v hv hvP hrv₂ j
    have htne : C.tgt (wf.wire (C.wiresEmb wf v hv hvP hrv₂ j)) ≠ u := by
      rw [horig, C.tgt_unitaryInEdge]
      exact huv.symm
    rw [C.stepFrontier_wire_of_tgt_ne hP wf hu huP hru₁ htne, horig]
  have hemb_u : C.wiresEmb wf_v u hu (hR₂'.mem_unitary_not_mem u List.mem_cons_self).2 hru₂ =
      C.wiresEmb wf u hu huP hru₁ := by
    apply Function.Embedding.ext
    intro j
    apply wf_v.injective
    rw [C.wire_wiresEmb]
    have horig := C.wire_wiresEmb wf u hu huP hru₁ j
    have htne : C.tgt (wf.wire (C.wiresEmb wf u hu huP hru₁ j)) ≠ v := by
      rw [horig, C.tgt_unitaryInEdge]
      exact huv
    rw [C.stepFrontier_wire_of_tgt_ne hP wf hv hvP hrv₂ htne, horig]
  have hdisj : ∀ i j, C.wiresEmb wf u hu huP hru₁ i ≠ C.wiresEmb wf v hv hvP hrv₂ j := by
    intro i j hEq
    have h1 := C.wire_wiresEmb wf u hu huP hru₁ i
    have h2 := C.wire_wiresEmb wf v hv hvP hrv₂ j
    rw [hEq] at h1
    have ht := congrArg C.tgt (h1.symm.trans h2)
    rw [C.tgt_unitaryInEdge, C.tgt_unitaryInEdge] at ht
    exact huv ht
  have hwf_eq : ∀ i, wf_vu.wire i = wf_uv.wire i := by
    intro i
    by_cases hiu : C.tgt (wf.wire i) = u
    · obtain ⟨j, hj⟩ := C.eq_unitaryInEdge_of_tgt hu hiu
      have hwi : wf.wire i = C.unitaryInEdge u hu j := hj.symm
      have hiv : C.tgt (wf.wire i) ≠ v := fun h => huv (hiu.symm.trans h)
      have hstep_u : wf_u.wire i = C.unitaryOutEdge u hu j :=
        C.stepFrontier_wire_of_tgt_eq hP wf hu huP hru₁ hwi
      have hout_ne : C.tgt (wf_u.wire i) ≠ v := fun ht =>
        hno_uv _ ⟨by rw [hstep_u, C.src_unitaryOutEdge], ht⟩
      have hstep_v : wf_v.wire i = wf.wire i :=
        C.stepFrontier_wire_of_tgt_ne hP wf hv hvP hrv₂ hiv
      rw [C.stepFrontier_wire_of_tgt_eq hP_v wf_v hu _ hru₂ (hstep_v.trans hwi),
        C.stepFrontier_wire_of_tgt_ne hP_u wf_u hv _ hrv₁ hout_ne, hstep_u]
    · by_cases hiv : C.tgt (wf.wire i) = v
      · obtain ⟨j, hj⟩ := C.eq_unitaryInEdge_of_tgt hv hiv
        have hwi : wf.wire i = C.unitaryInEdge v hv j := hj.symm
        have hstep_v : wf_v.wire i = C.unitaryOutEdge v hv j :=
          C.stepFrontier_wire_of_tgt_eq hP wf hv hvP hrv₂ hwi
        have hout_ne : C.tgt (wf_v.wire i) ≠ u := fun ht =>
          hno_vu _ ⟨by rw [hstep_v, C.src_unitaryOutEdge], ht⟩
        have hstep_u : wf_u.wire i = wf.wire i :=
          C.stepFrontier_wire_of_tgt_ne hP wf hu huP hru₁ hiu
        rw [C.stepFrontier_wire_of_tgt_ne hP_v wf_v hu _ hru₂ hout_ne, hstep_v,
          C.stepFrontier_wire_of_tgt_eq hP_u wf_u hv _ hrv₁ (hstep_u.trans hwi)]
      · have hstep_u : wf_u.wire i = wf.wire i :=
          C.stepFrontier_wire_of_tgt_ne hP wf hu huP hru₁ hiu
        have hstep_v : wf_v.wire i = wf.wire i :=
          C.stepFrontier_wire_of_tgt_ne hP wf hv hvP hrv₂ hiv
        rw [C.stepFrontier_wire_of_tgt_ne hP_v wf_v hu _ hru₂ (by rw [hstep_v]; exact hiu),
          C.stepFrontier_wire_of_tgt_ne hP_u wf_u hv _ hrv₁ (by rw [hstep_u]; exact hiv),
          hstep_v, hstep_u]
  have hPe : ∀ w, w ∈ v :: u :: P ↔ w ∈ u :: v :: P := fun w => by simp [or_left_comm]
  have hsweep := C.sweepUnitary_perm
    (C.isClosedPrefix_cons hP_u hv (hR₁'.mem_unitary_not_mem v List.mem_cons_self).2 hrv₁)
    (C.isClosedPrefix_cons hP_v hu (hR₂'.mem_unitary_not_mem u List.mem_cons_self).2 hru₂)
    hPe wf_uv wf_vu 1 (by simpa using hwf_eq) R
    (C.isValidSuffix_tail hR₁') (C.isValidSuffix_tail hR₂')
  rw [inv_one, wirePermGate_one, mul_one] at hsweep
  rw [hsweep, hemb_v, hemb_u, mul_assoc, mul_assoc,
    place_comm_of_disjoint hdisj (C.unitary u hu) (C.unitary v hv)]

/-- Bubbling a ready element `v` from inside a valid suffix `A ++ v :: B` to the front preserves
`sweepUnitary`. -/
private theorem sweepUnitary_bubble (C : QuantumCircuit k h V E) {P : List V}
    (hP : C.IsClosedPrefix P) (wf : WireFrontier C P) (A B : List V) (v : V)
    (hready_v : ∀ e : E, C.tgt e = v → C.kind (C.src e) = .qubit ∨ C.src e ∈ P)
    (hR₁ : C.IsValidSuffix P (A ++ v :: B)) (hR₂ : C.IsValidSuffix P (v :: (A ++ B))) :
    C.sweepUnitary P hP wf (A ++ v :: B) hR₁ =
      C.sweepUnitary P hP wf (v :: (A ++ B)) hR₂ := by
  induction A generalizing P with
  | nil => rfl
  | cons a A' ih =>
    have hmid : C.IsValidSuffix P (a :: v :: (A' ++ B)) := by
      have ha_ne_v : a ≠ v := fun hEq =>
        (List.nodup_cons.mp hR₁.nodup).1 (hEq ▸ by simp)
      have hnd_tail : (A' ++ v :: B).Nodup := (List.nodup_cons.mp hR₁.nodup).2
      have hnd_vAB : (v :: (A' ++ B)).Nodup := by
        rw [List.nodup_cons]
        have hnd2 := List.nodup_append.mp hnd_tail
        refine ⟨fun hm => ?_, List.nodup_append.mpr ⟨hnd2.1, (List.nodup_cons.mp hnd2.2.1).2,
          fun x hx y hy => hnd2.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩⟩
        rcases List.mem_append.mp hm with hA | hB
        · exact hnd2.2.2 v hA v List.mem_cons_self rfl
        · exact (List.nodup_cons.mp hnd2.2.1).1 hB
      have hmem_iff : ∀ w, w ∈ a :: v :: (A' ++ B) ↔ w ∈ (a :: A') ++ v :: B := fun w => by
        simp [or_left_comm]
      refine
        { nodup := List.nodup_cons.mpr ⟨fun hm => by
            rcases List.mem_cons.mp hm with h | h
            · exact ha_ne_v h
            · exact (List.nodup_cons.mp hR₁.nodup).1 (by
                rcases List.mem_append.mp h with hA | hB
                · exact List.mem_append_left _ hA
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ hB)), hnd_vAB⟩
          mem_unitary_not_mem := fun w hw => hR₁.mem_unitary_not_mem w ((hmem_iff w).mp hw)
          cover := fun w hwu => (hR₁.cover w hwu).imp id (fun hm => (hmem_iff w).mpr hm)
          edge_order := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact (C.ready_of_isValidSuffix_cons hR₁ e rfl).imp id Or.inl
            · rcases List.mem_cons.mp he' with rfl | he''
              · exact (hready_v e rfl).imp id Or.inl
              · rcases hR₂.edge_order e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'')) with
                  hq | hp | ⟨hsrc_mem, hlt⟩
                · exact Or.inl hq
                · exact Or.inr (Or.inl hp)
                · right; right
                  refine ⟨(hmem_iff _).mpr (by simpa [or_left_comm] using hsrc_mem), ?_⟩
                  have htne_a : a ≠ C.tgt e := fun hEq =>
                    (List.nodup_cons.mp hR₁.nodup).1 (by
                      rcases List.mem_append.mp he'' with hA | hB
                      · exact List.mem_append_left _ (hEq ▸ hA)
                      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (hEq ▸ hB)))
                  have htne_v : v ≠ C.tgt e := fun hEq =>
                    (List.nodup_cons.mp hnd_vAB).1 (hEq ▸ he'')
                  by_cases hsa : C.src e = a
                  · rw [hsa, List.idxOf_cons_self, List.idxOf_cons_ne _ htne_a]
                    exact Nat.succ_pos _
                  · by_cases hsv : C.src e = v
                    · rw [hsv, List.idxOf_cons_ne _ ha_ne_v, List.idxOf_cons_self,
                        List.idxOf_cons_ne _ htne_a, List.idxOf_cons_ne _ htne_v]
                      exact Nat.succ_lt_succ (Nat.succ_pos _)
                    · rw [List.idxOf_cons_ne _ (Ne.symm hsa), List.idxOf_cons_ne _ (Ne.symm hsv),
                        List.idxOf_cons_ne _ htne_a, List.idxOf_cons_ne _ htne_v]
                      simp only [List.cons_append] at hlt
                      rw [List.idxOf_cons_ne _ (Ne.symm hsv), List.idxOf_cons_ne _ htne_v,
                        List.idxOf_cons_ne _ (Ne.symm hsa), List.idxOf_cons_ne _ htne_a] at hlt
                      omega }
    have hstep1 : C.sweepUnitary P hP wf ((a :: A') ++ v :: B) hR₁ =
        C.sweepUnitary P hP wf (a :: v :: (A' ++ B)) hmid := by
      simp only [List.cons_append, sweepUnitary]
      congr 1
      have ha_u : C.kind a = .unitary := (hR₁.mem_unitary_not_mem a List.mem_cons_self).1
      have haP : a ∉ P := (hR₁.mem_unitary_not_mem a List.mem_cons_self).2
      exact ih (C.isClosedPrefix_cons hP ha_u haP (C.ready_of_isValidSuffix_cons hR₁))
        (C.stepFrontier hP wf a ha_u haP (C.ready_of_isValidSuffix_cons hR₁))
        (fun e he => (hready_v e he).imp id (List.mem_cons_of_mem a))
        (C.isValidSuffix_tail hR₁) (C.isValidSuffix_tail hmid)
    exact hstep1.trans (C.sweepUnitary_swap_adj hP wf hmid hR₂)

/-- `sweepUnitary` is independent of the valid topological suffix `R`. -/
private theorem sweepUnitary_eq_of_isValidSuffix (C : QuantumCircuit k h V E) {P : List V}
    (hP : C.IsClosedPrefix P) (wf : WireFrontier C P) {R₁ R₂ : List V}
    (hR₁ : C.IsValidSuffix P R₁) (hR₂ : C.IsValidSuffix P R₂) :
    C.sweepUnitary P hP wf R₁ hR₁ = C.sweepUnitary P hP wf R₂ hR₂ := by
  induction R₂ generalizing P R₁ with
  | nil =>
    cases R₁ with
    | nil => rfl
    | cons u R₁' =>
      have ⟨hu, huP⟩ := hR₁.mem_unitary_not_mem u List.mem_cons_self
      exact absurd ((hR₂.cover u hu).resolve_right (by simp)) huP
  | cons v R₂' ih =>
    have hv := (hR₂.mem_unitary_not_mem v List.mem_cons_self).1
    have hvP := (hR₂.mem_unitary_not_mem v List.mem_cons_self).2
    have hvR₁ : v ∈ R₁ := (hR₁.cover v hv).resolve_left hvP
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hvR₁
    have hready_v := C.ready_of_isValidSuffix_cons hR₂
    have hAB_mem : ∀ w, w ∈ A ++ B ↔ w ∈ R₂' := by
      intro w
      have h1 : w ∈ A ++ v :: B ↔ w ∈ v :: R₂' := by
        constructor
        · intro hw
          have ⟨hwu, hwP⟩ := hR₁.mem_unitary_not_mem w hw
          exact (hR₂.cover w hwu).resolve_left hwP
        · intro hw
          have ⟨hwu, hwP⟩ := hR₂.mem_unitary_not_mem w hw
          exact (hR₁.cover w hwu).resolve_left hwP
      have hv_not_AB : v ∉ A ++ B := by
        have hnd := List.nodup_append.mp hR₁.nodup
        intro hm
        rcases List.mem_append.mp hm with hA | hB
        · exact hnd.2.2 v hA v List.mem_cons_self rfl
        · exact (List.nodup_cons.mp hnd.2.1).1 hB
      have hv_not_R₂' : v ∉ R₂' := (List.nodup_cons.mp hR₂.nodup).1
      constructor
      · intro hw
        have hne : w ≠ v := fun h => hv_not_AB (h ▸ hw)
        have hmem := h1.mp (by
          rcases List.mem_append.mp hw with hA | hB
          · exact List.mem_append_left _ hA
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hB))
        exact (List.mem_cons.mp hmem).resolve_left hne
      · intro hw
        have hne : w ≠ v := fun h => hv_not_R₂' (h ▸ hw)
        have hmem := h1.mpr (List.mem_cons_of_mem _ hw)
        rcases List.mem_append.mp hmem with hA | hB
        · exact List.mem_append_left _ hA
        · exact List.mem_append_right _ ((List.mem_cons.mp hB).resolve_left hne)
    have hvalid_vAB : C.IsValidSuffix P (v :: (A ++ B)) := by
      have hnd_orig := List.nodup_append.mp hR₁.nodup
      have hnd_AB : (A ++ B).Nodup := List.nodup_append.mpr
        ⟨hnd_orig.1, (List.nodup_cons.mp hnd_orig.2.1).2,
          fun x hx y hy => hnd_orig.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
      have hv_not_AB : v ∉ A ++ B := by
        intro hm
        rcases List.mem_append.mp hm with hA | hB
        · exact hnd_orig.2.2 v hA v List.mem_cons_self rfl
        · exact (List.nodup_cons.mp hnd_orig.2.1).1 hB
      refine
        { nodup := List.nodup_cons.mpr ⟨hv_not_AB, hnd_AB⟩
          mem_unitary_not_mem := fun w hw => by
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact ⟨hv, hvP⟩
            · exact hR₂.mem_unitary_not_mem w (List.mem_cons_of_mem _ ((hAB_mem w).mp hw'))
          cover := fun w hwu => by
            rcases hR₂.cover w hwu with hp | hr
            · exact Or.inl hp
            · rcases List.mem_cons.mp hr with rfl | hr'
              · exact Or.inr List.mem_cons_self
              · exact Or.inr (List.mem_cons_of_mem _ ((hAB_mem w).mpr hr'))
          edge_order := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact (hready_v e rfl).imp id Or.inl
            · have hmem_orig : C.tgt e ∈ A ++ v :: B := by
                rcases List.mem_append.mp he' with hA | hB
                · exact List.mem_append_left _ hA
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ hB)
              rcases hR₁.edge_order e hmem_orig with hq | hp | ⟨hsrc_mem, hlt⟩
              · exact Or.inl hq
              · exact Or.inr (Or.inl hp)
              · right; right
                have htne : v ≠ C.tgt e := fun hEq => hv_not_AB (hEq ▸ he')
                by_cases hsv : C.src e = v
                · refine ⟨hsv ▸ List.mem_cons_self, ?_⟩
                  rw [hsv, List.idxOf_cons_self, List.idxOf_cons_ne _ htne]
                  exact Nat.succ_pos _
                · have hsrc_AB : C.src e ∈ A ++ B := by
                    rcases List.mem_append.mp hsrc_mem with hA | hB
                    · exact List.mem_append_left _ hA
                    · exact List.mem_append_right _ ((List.mem_cons.mp hB).resolve_left hsv)
                  refine ⟨List.mem_cons_of_mem _ hsrc_AB, ?_⟩
                  rw [List.idxOf_cons_ne _ (Ne.symm hsv), List.idxOf_cons_ne _ htne]
                  apply Nat.succ_lt_succ
                  have hidx : ∀ (x : V), x ∈ A ++ B →
                      (A ++ v :: B).idxOf x =
                        if x ∈ A then (A ++ B).idxOf x else (A ++ B).idxOf x + 1 := by
                    intro x hx
                    by_cases hxA : x ∈ A
                    · rw [ite_eq_left hxA, List.idxOf_append_of_mem hxA,
                        List.idxOf_append_of_mem hxA]
                    · rw [ite_eq_right hxA]
                      have hxne : v ≠ x := fun hEq => hv_not_AB (hEq ▸ hx)
                      rw [List.idxOf_append_of_notMem hxA, List.idxOf_cons_ne _ hxne,
                        List.idxOf_append_of_notMem hxA]
                      omega
                  rw [hidx _ hsrc_AB, hidx _ he'] at hlt
                  split_ifs at hlt with h1 h2 h2
                  · exact hlt
                  · exact Nat.lt_of_lt_of_le
                      (by
                        rw [List.idxOf_append_of_mem h1]
                        exact List.idxOf_lt_length_of_mem h1)
                      (by
                        rw [List.idxOf_append_of_notMem h2]
                        omega)
                  · exfalso
                    have hlt1 : (A ++ B).idxOf (C.tgt e) < A.length := by
                      rw [List.idxOf_append_of_mem h2]
                      exact List.idxOf_lt_length_of_mem h2
                    have hle2 : A.length ≤ (A ++ B).idxOf (C.src e) := by
                      rw [List.idxOf_append_of_notMem h1]
                      omega
                    omega
                  · omega }
    rw [C.sweepUnitary_bubble hP wf A B v hready_v hR₁ hvalid_vAB]
    simp only [sweepUnitary]
    congr 1
    exact ih (C.isClosedPrefix_cons hP hv hvP hready_v)
      (C.stepFrontier hP wf v hv hvP hready_v)
      (C.isValidSuffix_tail hvalid_vAB) (C.isValidSuffix_tail hR₂)

/-- The total unitary operator of `C` evaluated along a chosen topological ordering `L`. -/
noncomputable def evalUnitaryAlong (C : QuantumCircuit k h V E) (L : List V)
    (hL : C.IsUnitaryTopoOrder L) : Gate k :=
  C.sweepUnitary [] C.isClosedPrefix_nil C.initFrontier L
    (C.isValidSuffix_of_isUnitaryTopoOrder hL)

theorem evalUnitaryAlong_eq_sweepUnitary (C : QuantumCircuit k h V E) (L : List V)
    (hL : C.IsUnitaryTopoOrder L) :
    C.evalUnitaryAlong L hL =
      C.sweepUnitary [] C.isClosedPrefix_nil C.initFrontier L
        (C.isValidSuffix_of_isUnitaryTopoOrder hL) := by
  rfl

/-- **Topological-order invariance**: evaluating a quantum circuit along any two topological
orderings of its unitary nodes produces the exact same `k`-qubit unitary operator. -/
theorem evalUnitaryAlong_eq (C : QuantumCircuit k h V E) {L₁ L₂ : List V}
    (hL₁ : C.IsUnitaryTopoOrder L₁) (hL₂ : C.IsUnitaryTopoOrder L₂) :
    C.evalUnitaryAlong L₁ hL₁ = C.evalUnitaryAlong L₂ hL₂ :=
  C.sweepUnitary_eq_of_isValidSuffix C.isClosedPrefix_nil C.initFrontier
    (C.isValidSuffix_of_isUnitaryTopoOrder hL₁) (C.isValidSuffix_of_isUnitaryTopoOrder hL₂)

/-- The canonical total `k`-qubit unitary operator implemented by a DAG quantum circuit `C`
(independent of topological ordering by `evalUnitaryAlong_eq`). -/
noncomputable def evalUnitary (C : QuantumCircuit k h V E) : Gate k :=
  C.evalUnitaryAlong (Classical.choose C.exists_isUnitaryTopoOrder)
    (Classical.choose_spec C.exists_isUnitaryTopoOrder)

/-- `evalUnitary` equals `evalUnitaryAlong` for every topological ordering `L`. -/
theorem evalUnitary_eq_along (C : QuantumCircuit k h V E) {L : List V}
    (hL : C.IsUnitaryTopoOrder L) : C.evalUnitary = C.evalUnitaryAlong L hL :=
  C.evalUnitaryAlong_eq _ hL

/-- The state-evolution component `F(C) : H^k → H^k` of `Sem(C)` (`main.tex:482`). -/
noncomputable def evalState (C : QuantumCircuit k h V E) (ψ : Qubits k) : Qubits k :=
  unitaryEquiv C.evalUnitary ψ

/-- The measurement-probability component `M(C) : H^k × {0, 1}^h → [0, 1]` of `Sem(C)`
(`main.tex:483-484`). -/
noncomputable def measProb (C : QuantumCircuit k h V E) (ψ : Qubits k) (b : Fin h → Bool) : ℝ :=
  measureProb (C.evalState ψ) (Finset.univ.filter fun x => prefixBits k h C.hle x = b)

theorem evalState_eq (C : QuantumCircuit k h V E) (ψ : Qubits k) :
    C.evalState ψ = unitaryEquiv C.evalUnitary ψ := by
  rfl

theorem measProb_eq (C : QuantumCircuit k h V E) (ψ : Qubits k) (b : Fin h → Bool) :
    C.measProb ψ b =
      measureProb (C.evalState ψ) (Finset.univ.filter fun x => prefixBits k h C.hle x = b) := by
  rfl

/-- `F(C)` preserves norms. -/
theorem norm_evalState (C : QuantumCircuit k h V E) (ψ : Qubits k) :
    ‖C.evalState ψ‖ = ‖ψ‖ :=
  (unitaryEquiv C.evalUnitary).norm_map ψ

/-- `M(C)(ψ, b)` lies in `[0, 1]` for every normalized state `ψ`. -/
theorem measProb_mem_Icc (C : QuantumCircuit k h V E) {ψ : Qubits k} (hψ : ‖ψ‖ = 1)
    (b : Fin h → Bool) : C.measProb ψ b ∈ Set.Icc 0 1 := by
  refine ⟨measureProb_nonneg _ _, ?_⟩
  calc
    C.measProb ψ b ≤ measureProb (C.evalState ψ) Finset.univ :=
      measureProb_le_measureProb_univ _ _
    _ = ‖C.evalState ψ‖ ^ 2 := measureProb_univ _
    _ = 1 := by rw [C.norm_evalState, hψ, one_pow]

/-- `M(C)(ψ, b)` equals the squared norm of projecting `F(C)(ψ)` onto outcomes with prefix `b`. -/
theorem measProb_eq_norm_projOutcomes_sq (C : QuantumCircuit k h V E) (ψ : Qubits k)
    (b : Fin h → Bool) :
    C.measProb ψ b =
      ‖projOutcomes (fun x => prefixBits k h C.hle x = b) (C.evalState ψ)‖ ^ 2 :=
  (norm_projOutcomes_sq (fun x => prefixBits k h C.hle x = b) (C.evalState ψ)).symm

/-- **Quantum Circuit Equivalence** `C₁ ≈ C₂` (`main.tex:488-491`): two quantum circuits of size `k`
with `h` measurements are equivalent iff `Sem(C₁) = Sem(C₂)`, i.e., `F(C₁) = F(C₂)` and
`M(C₁) = M(C₂)`. -/
def Equiv {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype E₁] [DecidableEq E₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype E₂] [DecidableEq E₂]
    (C₁ : QuantumCircuit k h V₁ E₁) (C₂ : QuantumCircuit k h V₂ E₂) : Prop :=
  (∀ ψ : Qubits k, C₁.evalState ψ = C₂.evalState ψ) ∧
  (∀ (ψ : Qubits k) (b : Fin h → Bool), C₁.measProb ψ b = C₂.measProb ψ b)

/-- Equality of total unitaries implies quantum circuit equivalence `C₁ ≈ C₂`. -/
theorem equiv_of_evalUnitary_eq {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype E₁] [DecidableEq E₁] [Fintype V₂] [DecidableEq V₂] [Fintype E₂] [DecidableEq E₂]
    {C₁ : QuantumCircuit k h V₁ E₁} {C₂ : QuantumCircuit k h V₂ E₂}
    (hU : C₁.evalUnitary = C₂.evalUnitary) : C₁.Equiv C₂ := by
  have hF : ∀ ψ, C₁.evalState ψ = C₂.evalState ψ := fun ψ => by simp [evalState, hU]
  exact ⟨hF, fun ψ b => by simp [measProb, hF ψ]⟩

theorem Equiv.refl (C : QuantumCircuit k h V E) : C.Equiv C :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Equiv.symm {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype E₁]
    [DecidableEq E₁] [Fintype V₂] [DecidableEq V₂] [Fintype E₂] [DecidableEq E₂]
    {C₁ : QuantumCircuit k h V₁ E₁} {C₂ : QuantumCircuit k h V₂ E₂}
    (h : C₁.Equiv C₂) : C₂.Equiv C₁ :=
  ⟨fun ψ => (h.1 ψ).symm, fun ψ b => (h.2 ψ b).symm⟩

theorem Equiv.trans {V₁ E₁ V₂ E₂ V₃ E₃ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype E₁]
    [DecidableEq E₁] [Fintype V₂] [DecidableEq V₂] [Fintype E₂] [DecidableEq E₂]
    [Fintype V₃] [DecidableEq V₃] [Fintype E₃] [DecidableEq E₃]
    {C₁ : QuantumCircuit k h V₁ E₁} {C₂ : QuantumCircuit k h V₂ E₂}
    {C₃ : QuantumCircuit k h V₃ E₃}
    (h₁ : C₁.Equiv C₂) (h₂ : C₂.Equiv C₃) : C₁.Equiv C₃ :=
  ⟨fun ψ => (h₁.1 ψ).trans (h₂.1 ψ), fun ψ b => (h₁.2 ψ b).trans (h₂.2 ψ b)⟩

end QuantumCircuit

end Papers.arxiv_1708_06312
