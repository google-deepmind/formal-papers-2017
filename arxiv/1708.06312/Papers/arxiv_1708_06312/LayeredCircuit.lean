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

public import Papers.arxiv_1708_06312.QuantumCircuit

/-!
# Layered Normal-Form and Strong-Normal-Form DAG Realizations

Concrete layered DAG realization of Normal-Form and Strong-Normal-Form quantum circuits
(`main.tex:439-487`) from Anticoli, Piazza, Taglialegne, and Zuliani,
*Verifying Quantum Programs: From Quipper to QPMC* (`arXiv:1708.06312`).

## Main definitions

* `Papers.arxiv_1708_06312.QuantumCircuit.IsNormalForm`: Circuit Normal Form (`main.tex:439-441`).
* `Papers.arxiv_1708_06312.QuantumCircuit.IsStrongNormalForm`: Strong Normal Form
  (`main.tex:450-452`, `470`).
* `Papers.arxiv_1708_06312.LayeredNode`, `LayeredEdge`, `LayeredCircuit`: concrete layered
  Normal-Form DAG specification with `n` `k`-qubit unitaries and inter-layer wire permutations.
* `Papers.arxiv_1708_06312.SNFCircuit`: tuple specification `⟨k, [U₁, ..., Uₙ], h⟩` of an SNF
  circuit (`main.tex:460`), together with its DAG realization `SNFCircuit.toQuantumCircuit`.

## Main results

* `Papers.arxiv_1708_06312.LayeredCircuit.isNormalForm_toQuantumCircuit`: every layered circuit
  is in Normal Form.
* `Papers.arxiv_1708_06312.LayeredCircuit.isStrongNormalForm_toQuantumCircuit`: identity
  inter-layer permutations yield a Strong Normal Form circuit.
* `Papers.arxiv_1708_06312.LayeredCircuit.evalUnitary_toQuantumCircuit`: exact closed form for
  the unitary operator of a layered DAG circuit.
* `Papers.arxiv_1708_06312.SNFCircuit.evalState_toQuantumCircuit`: for an SNF circuit
  `⟨k, [U₁, ..., Uₙ], h⟩`, `F(C)(|τ⟩) = Uₙ ⋯ U₁ |τ⟩` (`main.tex:487`).
-/

public section

namespace Papers.arxiv_1708_06312

open Matrix Finset Cslib.Quantum

section NormalFormDefs

variable {k h : ℕ} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Circuit Normal Form** (`main.tex:439-441`): every unitary node `v` has `dim(v) = k`. -/
def QuantumCircuit.IsNormalForm (C : QuantumCircuit k h V E) : Prop :=
  ∀ v : V, C.kind v = .unitary → C.dim v = k

/-- Characterization of `IsNormalForm`: every unitary node has dimension `k`. -/
theorem QuantumCircuit.isNormalForm_iff (C : QuantumCircuit k h V E) :
    C.IsNormalForm ↔ ∀ v : V, C.kind v = .unitary → C.dim v = k := by
  rfl

/-- In a Normal-Form circuit, every unitary node has dimension `k`. -/
theorem QuantumCircuit.IsNormalForm.dim_eq {C : QuantumCircuit k h V E} (hNF : C.IsNormalForm)
    {v : V} (hv : C.kind v = .unitary) : C.dim v = k :=
  hNF v hv

/-- **Strong Normal Form (SNF)** (`main.tex:450-452`, `470`): `C` is in Normal Form, every edge
between two unitary nodes satisfies `S(e) = T(e)`, inputs connect in register order, and the
outgoing edges of any unitary node entering output nodes map port `j + 1` to `outputNode j`
(so the first `h ≤ k` enter Measurement nodes and the remaining `k - h` enter Termination nodes).
-/
structure QuantumCircuit.IsStrongNormalForm (C : QuantumCircuit k h V E) : Prop where
  /-- Every unitary node has `dim(v) = k`. -/
  normalForm : C.IsNormalForm
  /-- Every edge between two unitary nodes satisfies `S(e) = T(e)`. -/
  unitary_edge_eq : ∀ e : E, C.kind (C.src e) = .unitary → C.kind (C.tgt e) = .unitary →
    C.srcLabel e = C.tgtLabel e
  /-- Input alignment: qubit `i` enters port `i + 1` of the first unitary (or `outputNode i` if
  there are no unitary nodes). -/
  input_aligned : ∀ i : Fin k,
    (C.kind (C.tgt (C.qubitOutEdge i)) = .unitary → C.tgtLabel (C.qubitOutEdge i) = i.1 + 1) ∧
    (C.kind (C.tgt (C.qubitOutEdge i)) ≠ .unitary → C.tgt (C.qubitOutEdge i) = C.outputNode i)
  /-- Output alignment: outgoing edge with label `j + 1` entering an output node enters
  `outputNode j`. -/
  output_aligned : ∀ e : E, C.kind (C.src e) = .unitary →
    (C.kind (C.tgt e) = .measurement ∨ C.kind (C.tgt e) = .termination) →
    ∃ hlt : C.srcLabel e - 1 < k, C.tgt e = C.outputNode ⟨C.srcLabel e - 1, hlt⟩

/-- In a Strong Normal Form circuit, any edge from a unitary node to an output node with source
port label `≤ h` enters a Measurement node (`main.tex:451`). -/
theorem QuantumCircuit.IsStrongNormalForm.first_h_enter_measurement
    {C : QuantumCircuit k h V E} (hSNF : C.IsStrongNormalForm) {e : E}
    (hsrc : C.kind (C.src e) = .unitary)
    (hout : C.kind (C.tgt e) = .measurement ∨ C.kind (C.tgt e) = .termination)
    (hlab : C.srcLabel e ≤ h) :
    C.kind (C.tgt e) = .measurement := by
  obtain ⟨hlt, heq⟩ := hSNF.output_aligned e hsrc hout
  have hb := C.srcLabel_bounds e
  rw [heq]
  exact C.kind_outputNode_of_lt (by dsimp only; omega)

end NormalFormDefs

section LayeredDAG

/-- Vertex type for a layered Normal-Form DAG of size `k` with `n` unitary nodes. -/
inductive LayeredNode (k n : ℕ) where
  /-- The `i`-th Qubit input node. -/
  | qubit (i : Fin k)
  /-- The `r`-th `k`-qubit Unitary node. -/
  | unitary (r : Fin n)
  /-- The `i`-th output node (`i < h` Measurement, `h ≤ i < k` Termination). -/
  | output (i : Fin k)
  deriving DecidableEq

/-- Equivalence identifying `LayeredNode k n` with `Fin k ⊕ Fin n ⊕ Fin k`. -/
def layeredNodeEquiv (k n : ℕ) : LayeredNode k n ≃ Fin k ⊕ (Fin n ⊕ Fin k) where
  toFun
    | .qubit i => Sum.inl i
    | .unitary r => Sum.inr (Sum.inl r)
    | .output i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl i => .qubit i
    | Sum.inr (Sum.inl r) => .unitary r
    | Sum.inr (Sum.inr i) => .output i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | r | i <;> rfl

instance instFintypeLayeredNode (k n : ℕ) : Fintype (LayeredNode k n) :=
  Fintype.ofEquiv _ (layeredNodeEquiv k n).symm

/-- Edge type for a layered Normal-Form DAG: `n + 1` inter-layer gaps of `k` parallel wires. -/
abbrev LayeredEdge (k n : ℕ) := Fin (n + 1) × Fin k

/-- A concrete layered Normal-Form circuit specification of size `k`, `h ≤ k` measurements, `n`
`k`-qubit unitary gates, and `n + 1` inter-layer wire permutations. -/
structure LayeredCircuit (k h n : ℕ) where
  /-- Number of measurements is at most the circuit size. -/
  hle : h ≤ k
  /-- The `n` full-width `k`-qubit unitary gates. -/
  gate : Fin n → Gate k
  /-- The `n + 1` inter-layer permutations (gap `0` is inputs → `u₀`, gap `r` is `u_{r-1}` → `u_r`,
  gap `n` is `u_{n-1}` → outputs). -/
  perm : Fin (n + 1) → Equiv.Perm (Fin k)

namespace LayeredCircuit

variable {k h n : ℕ}

private def nodeLayer : LayeredNode k n → ℕ
  | .qubit _ => 0
  | .unitary r => r.1 + 1
  | .output _ => n + 1

/-- Source vertex of edge `(l, i)`. -/
def edgeSrc (e : LayeredEdge k n) : LayeredNode k n :=
  if hl : e.1.1 = 0 then .qubit e.2
  else .unitary ⟨e.1.1 - 1, by have := e.1.2; omega⟩

/-- Target vertex of edge `(l, i)` under inter-layer permutations `perm`. -/
def edgeTgt (L : LayeredCircuit k h n) (e : LayeredEdge k n) : LayeredNode k n :=
  if hl : e.1.1 < n then .unitary ⟨e.1.1, hl⟩
  else .output (L.perm e.1 e.2)

/-- Gate kind of each node in a `LayeredCircuit`. -/
def nodeKind (h : ℕ) : LayeredNode k n → GateKind
  | .qubit _ => .qubit
  | .unitary _ => .unitary
  | .output i => if i.1 < h then .measurement else .termination

/-- Source port label `S(e) ∈ {1, ..., Out(src e)}`. -/
def edgeSrcLabel (e : LayeredEdge k n) : ℕ :=
  if e.1.1 = 0 then 1 else e.2.1 + 1

/-- Target port label `T(e) ∈ {1, ..., In(tgt e)}`. -/
def edgeTgtLabel (L : LayeredCircuit k h n) (e : LayeredEdge k n) : ℕ :=
  if e.1.1 < n then (L.perm e.1 e.2).1 + 1 else 1

private theorem edgeSrc_of_eq_zero {e : LayeredEdge k n} (hl : e.1.1 = 0) :
    edgeSrc e = .qubit e.2 := by
  unfold edgeSrc; rw [dite_eq_left hl]

private theorem edgeSrc_of_ne_zero {e : LayeredEdge k n} (hl : e.1.1 ≠ 0) :
    edgeSrc e = .unitary ⟨e.1.1 - 1, by have := e.1.2; omega⟩ := by
  unfold edgeSrc; rw [dite_eq_right hl]

private theorem edgeTgt_of_lt (L : LayeredCircuit k h n) {e : LayeredEdge k n} (hl : e.1.1 < n) :
    L.edgeTgt e = .unitary ⟨e.1.1, hl⟩ := by
  unfold edgeTgt; rw [dite_eq_left hl]

private theorem edgeTgt_of_not_lt (L : LayeredCircuit k h n) {e : LayeredEdge k n}
    (hl : ¬e.1.1 < n) : L.edgeTgt e = .output (L.perm e.1 e.2) := by
  unfold edgeTgt; rw [dite_eq_right hl]

private theorem nodeLayer_edgeSrc (e : LayeredEdge k n) :
    nodeLayer (edgeSrc e) = e.1.1 := by
  by_cases hl : e.1.1 = 0
  · rw [edgeSrc_of_eq_zero hl, nodeLayer, hl]
  · rw [edgeSrc_of_ne_zero hl, nodeLayer]; dsimp only; omega

private theorem nodeLayer_edgeTgt (L : LayeredCircuit k h n) (e : LayeredEdge k n) :
    nodeLayer (L.edgeTgt e) = e.1.1 + 1 := by
  by_cases hl : e.1.1 < n
  · rw [L.edgeTgt_of_lt hl, nodeLayer]
  · rw [L.edgeTgt_of_not_lt hl, nodeLayer]; have := e.1.2; omega

private theorem filter_edgeTgt_qubit (L : LayeredCircuit k h n) (i : Fin k) :
    (Finset.univ.filter fun e : LayeredEdge k n => L.edgeTgt e = .qubit i) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro e _
  by_cases hl : e.1.1 < n
  · rw [L.edgeTgt_of_lt hl]; intro h; cases h
  · rw [L.edgeTgt_of_not_lt hl]; intro h; cases h

private theorem filter_edgeSrc_qubit (i : Fin k) :
    (Finset.univ.filter fun e : LayeredEdge k n => edgeSrc e = .qubit i) =
      {(⟨0, Nat.zero_lt_succ n⟩, i)} := by
  ext ⟨l, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro hs
    by_cases hl : l.1 = 0
    · rw [edgeSrc_of_eq_zero hl] at hs
      exact ⟨Fin.ext hl, LayeredNode.qubit.inj hs⟩
    · rw [edgeSrc_of_ne_zero hl] at hs
      cases hs
  · rintro ⟨rfl, rfl⟩
    exact edgeSrc_of_eq_zero rfl

private theorem filter_edgeTgt_unitary (L : LayeredCircuit k h n) (r : Fin n) :
    (Finset.univ.filter fun e : LayeredEdge k n => L.edgeTgt e = .unitary r) =
      Finset.univ.image (fun i : Fin k => (⟨r.1, by omega⟩, i)) := by
  ext ⟨l, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro ht
    by_cases hl : l.1 < n
    · rw [L.edgeTgt_of_lt hl] at ht
      have hval : l.1 = r.1 := congrArg Fin.val (LayeredNode.unitary.inj ht)
      exact ⟨j, Prod.ext (Fin.ext hval.symm) rfl⟩
    · rw [L.edgeTgt_of_not_lt hl] at ht
      cases ht
  · rintro ⟨i, hEq⟩
    obtain ⟨hl, rfl⟩ := Prod.mk.inj hEq
    subst hl
    rw [L.edgeTgt_of_lt r.2]

private theorem filter_edgeSrc_unitary (r : Fin n) :
    (Finset.univ.filter fun e : LayeredEdge k n => edgeSrc e = .unitary r) =
      Finset.univ.image (fun i : Fin k => (⟨r.1 + 1, by omega⟩, i)) := by
  ext ⟨l, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hs
    by_cases hl : l.1 = 0
    · rw [edgeSrc_of_eq_zero hl] at hs
      cases hs
    · rw [edgeSrc_of_ne_zero hl] at hs
      have hval : l.1 - 1 = r.1 := congrArg Fin.val (LayeredNode.unitary.inj hs)
      exact ⟨j, Prod.ext (Fin.ext (by dsimp only; omega)) rfl⟩
  · rintro ⟨i, hEq⟩
    obtain ⟨hl, rfl⟩ := Prod.mk.inj hEq
    subst hl
    rw [edgeSrc_of_ne_zero (Nat.succ_ne_zero r.1)]
    rfl

private theorem filter_edgeTgt_output (L : LayeredCircuit k h n) (j : Fin k) :
    (Finset.univ.filter fun e : LayeredEdge k n => L.edgeTgt e = .output j) =
      {(⟨n, Nat.lt_succ_self n⟩, (L.perm ⟨n, Nat.lt_succ_self n⟩).symm j)} := by
  ext ⟨l, i⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro ht
    by_cases hl : l.1 < n
    · rw [L.edgeTgt_of_lt hl] at ht
      cases ht
    · have hln : l = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; have := l.2; omega)
      subst hln
      rw [L.edgeTgt_of_not_lt (lt_irrefl n)] at ht
      exact ⟨rfl, (Equiv.eq_symm_apply _).mpr (LayeredNode.output.inj ht)⟩
  · rintro ⟨rfl, rfl⟩
    rw [L.edgeTgt_of_not_lt (lt_irrefl n)]
    simp

private theorem filter_edgeSrc_output (j : Fin k) :
    (Finset.univ.filter fun e : LayeredEdge k n => edgeSrc e = .output j) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro e _
  by_cases hl : e.1.1 = 0
  · rw [edgeSrc_of_eq_zero hl]; intro h; cases h
  · rw [edgeSrc_of_ne_zero hl]; intro h; cases h

private theorem nodeKind_output_ne_unitary (n : ℕ) (i : Fin k) :
    nodeKind (n := n) h (.output i) ≠ .unitary := by
  dsimp only [nodeKind]
  split_ifs <;> intro hc <;> cases hc

private theorem nodeKind_output_ne_qubit (n : ℕ) (i : Fin k) :
    nodeKind (n := n) h (.output i) ≠ .qubit := by
  dsimp only [nodeKind]
  split_ifs <;> intro hc <;> cases hc

/-- Convert a `LayeredCircuit k h n` into a genuine DAG `QuantumCircuit`. -/
noncomputable def toQuantumCircuit (L : LayeredCircuit k h n) :
    QuantumCircuit k h (LayeredNode k n) (LayeredEdge k n) where
  src := edgeSrc
  tgt := L.edgeTgt
  acyclic := by
    have hlt : ∀ u v, Relation.TransGen (fun a b => ∃ e : LayeredEdge k n,
        edgeSrc e = a ∧ L.edgeTgt e = b) u v → nodeLayer u < nodeLayer v := by
      intro u v hp
      induction hp with
      | single h =>
        obtain ⟨e, rfl, rfl⟩ := h
        rw [nodeLayer_edgeSrc, nodeLayer_edgeTgt]
        exact Nat.lt_succ_self _
      | tail _ hbc ih =>
        obtain ⟨e, rfl, rfl⟩ := hbc
        rw [nodeLayer_edgeSrc, nodeLayer_edgeTgt] at *
        omega
    exact ⟨fun v hv => lt_irrefl _ (hlt v v hv)⟩
  kind := nodeKind h
  dim _ := k
  unitary v hv := match v with
    | .unitary r => L.gate r
    | .qubit _ => nomatch hv
    | .output i => absurd hv (nodeKind_output_ne_unitary n i)
  srcLabel := edgeSrcLabel
  tgtLabel := L.edgeTgtLabel
  qubit_deg v hv := by
    cases v with
    | qubit i => rw [L.filter_edgeTgt_qubit, filter_edgeSrc_qubit]; simp
    | unitary _ => cases hv
    | output i => exact absurd hv (nodeKind_output_ne_qubit n i)
  unitary_deg v hv := by
    cases v with
    | unitary r =>
      rw [L.filter_edgeTgt_unitary, filter_edgeSrc_unitary,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      simp
    | qubit _ => cases hv
    | output i => exact absurd hv (nodeKind_output_ne_unitary n i)
  meas_deg v hv := by
    cases v with
    | output j => rw [L.filter_edgeTgt_output, filter_edgeSrc_output]; simp
    | qubit _ => cases hv
    | unitary _ => cases hv
  term_deg v hv := by
    cases v with
    | output j => rw [L.filter_edgeTgt_output, filter_edgeSrc_output]; simp
    | qubit _ => cases hv
    | unitary _ => cases hv
  tgtLabel_image u := by
    cases u with
    | qubit i => rw [L.filter_edgeTgt_qubit]; simp
    | unitary r =>
      rw [L.filter_edgeTgt_unitary,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_univ, Fintype.card_fin]
      ext m
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc, edgeTgtLabel]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        rw [ite_eq_left r.2]
        have := (L.perm ⟨r.1, by omega⟩ i).2
        omega
      · rintro ⟨h1, h2⟩
        let t : Fin k := ⟨m - 1, by omega⟩
        let i : Fin k := (L.perm ⟨r.1, by omega⟩).symm t
        refine ⟨(⟨r.1, by omega⟩, i), ⟨i, rfl⟩, ?_⟩
        rw [ite_eq_left r.2]
        simp only [i, Equiv.apply_symm_apply, t]
        omega
    | output j =>
      rw [L.filter_edgeTgt_output]
      simp [edgeTgtLabel]
  srcLabel_image u := by
    cases u with
    | qubit i =>
      rw [filter_edgeSrc_qubit]
      simp [edgeSrcLabel]
    | unitary r =>
      rw [filter_edgeSrc_unitary,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_univ, Fintype.card_fin]
      ext m
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc, edgeSrcLabel]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        rw [ite_eq_right (Nat.succ_ne_zero r.1)]
        have := i.2
        omega
      · rintro ⟨h1, h2⟩
        let i : Fin k := ⟨m - 1, by omega⟩
        refine ⟨(⟨r.1 + 1, by omega⟩, i), ⟨i, rfl⟩, ?_⟩
        rw [ite_eq_right (Nat.succ_ne_zero r.1)]
        simp only [i]
        omega
    | output j => rw [filter_edgeSrc_output]; simp
  hle := L.hle
  qubitNode :=
    { toFun := fun i => ⟨.qubit i, rfl⟩
      invFun := fun v => match v with
        | ⟨.qubit i, _⟩ => i
        | ⟨.unitary _, hv⟩ => nomatch hv
        | ⟨.output i, hv⟩ => absurd hv (nodeKind_output_ne_qubit n i)
      left_inv := fun _ => rfl
      right_inv := fun v => by
        rcases v with ⟨v, hv⟩
        cases v with
        | qubit i => rfl
        | unitary _ => cases hv
        | output i => exact absurd hv (nodeKind_output_ne_qubit n i) }
  measNode :=
    { toFun := fun i => ⟨.output ⟨i.1, lt_of_lt_of_le i.2 L.hle⟩, by
        dsimp only [nodeKind]; rw [ite_eq_left i.2]⟩
      invFun := fun v => match v with
        | ⟨.output i, hv⟩ => ⟨i.1, by
            dsimp only [nodeKind] at hv
            by_cases hi : i.1 < h
            · exact hi
            · rw [ite_eq_right hi] at hv; cases hv⟩
        | ⟨.qubit _, hv⟩ => nomatch hv
        | ⟨.unitary _, hv⟩ => nomatch hv
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun v => by
        rcases v with ⟨v, hv⟩
        cases v with
        | output _ => exact Subtype.ext rfl
        | qubit _ => cases hv
        | unitary _ => cases hv }
  termNode :=
    { toFun := fun i => ⟨.output ⟨h + i.1, by have := L.hle; have := i.2; omega⟩, by
        dsimp only [nodeKind]; rw [ite_eq_right (by omega)]⟩
      invFun := fun v => match v with
        | ⟨.output i, hv⟩ => ⟨i.1 - h, by
            dsimp only [nodeKind] at hv
            by_cases hi : i.1 < h
            · rw [ite_eq_left hi] at hv; cases hv
            · have := i.2; have := L.hle; omega⟩
        | ⟨.qubit _, hv⟩ => nomatch hv
        | ⟨.unitary _, hv⟩ => nomatch hv
      left_inv := fun _ => Fin.ext (by dsimp only; omega)
      right_inv := fun v => by
        rcases v with ⟨v, hv⟩
        cases v with
        | output i =>
          apply Subtype.ext
          dsimp only
          congr 1
          apply Fin.ext
          dsimp only
          dsimp only [nodeKind] at hv
          by_cases hi : i.1 < h
          · rw [ite_eq_left hi] at hv; cases hv
          · omega
        | qubit _ => cases hv
        | unitary _ => cases hv }

private theorem outputNode_toQuantumCircuit (L : LayeredCircuit k h n) (i : Fin k) :
    L.toQuantumCircuit.outputNode i = .output i := by
  by_cases hi : i.1 < h
  · rw [L.toQuantumCircuit.outputNode_of_lt hi]
    rfl
  · rw [L.toQuantumCircuit.outputNode_of_ge hi]
    change LayeredNode.output ⟨h + (i.1 - h), _⟩ = .output i
    congr 1
    apply Fin.ext
    dsimp only
    omega

private theorem qubitOutEdge_toQuantumCircuit (L : LayeredCircuit k h n) (i : Fin k) :
    L.toQuantumCircuit.qubitOutEdge i = (⟨0, Nat.zero_lt_succ n⟩, i) := by
  symm
  exact L.toQuantumCircuit.qubitOutEdge_unique
    (edgeSrc_of_eq_zero (e := (⟨0, Nat.zero_lt_succ n⟩, i)) rfl)

/-- Every `LayeredCircuit` is in Normal Form (`main.tex:439-441`). -/
theorem isNormalForm_toQuantumCircuit (L : LayeredCircuit k h n) :
    L.toQuantumCircuit.IsNormalForm :=
  fun _ _ => rfl

/-- When every inter-layer permutation is the identity, `L.toQuantumCircuit` is in Strong Normal
Form (`main.tex:450-452`, `470`). -/
theorem isStrongNormalForm_toQuantumCircuit (L : LayeredCircuit k h n)
    (hperm : ∀ l : Fin (n + 1), L.perm l = 1) :
    L.toQuantumCircuit.IsStrongNormalForm where
  normalForm := L.isNormalForm_toQuantumCircuit
  unitary_edge_eq e hsrc htgt := by
    have h1 : e.1.1 ≠ 0 := by
      intro h0
      have hs : L.toQuantumCircuit.src e = .qubit e.2 := edgeSrc_of_eq_zero h0
      rw [hs] at hsrc
      cases hsrc
    have h2 : e.1.1 < n := by
      by_contra hge
      have ht : L.toQuantumCircuit.tgt e = .output (L.perm e.1 e.2) := L.edgeTgt_of_not_lt hge
      rw [ht] at htgt
      exact nodeKind_output_ne_unitary n _ htgt
    change edgeSrcLabel e = L.edgeTgtLabel e
    unfold edgeSrcLabel edgeTgtLabel
    rw [ite_eq_right h1, ite_eq_left h2, hperm e.1, Equiv.Perm.one_apply]
  input_aligned i := by
    rw [L.qubitOutEdge_toQuantumCircuit]
    by_cases hn : 0 < n
    · constructor
      · intro _
        change L.edgeTgtLabel (⟨0, Nat.zero_lt_succ n⟩, i) = i.1 + 1
        unfold edgeTgtLabel
        rw [ite_eq_left hn, hperm, Equiv.Perm.one_apply]
      · intro hnu
        exfalso
        apply hnu
        change nodeKind h (L.edgeTgt (⟨0, Nat.zero_lt_succ n⟩, i)) = .unitary
        rw [L.edgeTgt_of_lt hn]
        rfl
    · constructor
      · intro hu
        exfalso
        have hu' : nodeKind h (L.edgeTgt (⟨0, Nat.zero_lt_succ n⟩, i)) = .unitary := hu
        rw [L.edgeTgt_of_not_lt hn] at hu'
        exact nodeKind_output_ne_unitary n _ hu'
      · intro _
        rw [L.outputNode_toQuantumCircuit]
        change L.edgeTgt (⟨0, Nat.zero_lt_succ n⟩, i) = .output i
        rw [L.edgeTgt_of_not_lt hn, hperm, Equiv.Perm.one_apply]
  output_aligned e hsrc hout := by
    have h1 : e.1.1 ≠ 0 := by
      intro h0
      have hs : L.toQuantumCircuit.src e = .qubit e.2 := edgeSrc_of_eq_zero h0
      rw [hs] at hsrc
      cases hsrc
    have h2 : ¬e.1.1 < n := by
      intro hlt
      have ht : L.toQuantumCircuit.tgt e = .unitary ⟨e.1.1, hlt⟩ := L.edgeTgt_of_lt hlt
      rw [ht] at hout
      rcases hout with hm | ht'
      · cases hm
      · cases ht'
    have hlab : L.toQuantumCircuit.srcLabel e = e.2.1 + 1 := by
      change edgeSrcLabel e = e.2.1 + 1
      unfold edgeSrcLabel
      rw [ite_eq_right h1]
    refine ⟨by rw [hlab]; have := e.2.2; omega, ?_⟩
    have hfin : (⟨L.toQuantumCircuit.srcLabel e - 1, by rw [hlab]; have := e.2.2; omega⟩ : Fin k) =
        e.2 := Fin.ext (by dsimp only; rw [hlab]; omega)
    rw [hfin, L.outputNode_toQuantumCircuit]
    change L.edgeTgt e = .output e.2
    rw [L.edgeTgt_of_not_lt h2, hperm, Equiv.Perm.one_apply]

/-- Cumulative permutation `perm (r - 1) * ... * perm 0` after `r` gaps (`0 ≤ r ≤ n + 1`). -/
def cumPerm (perm : Fin (n + 1) → Equiv.Perm (Fin k)) : ∀ r : ℕ, r ≤ n + 1 → Equiv.Perm (Fin k)
  | 0, _ => 1
  | r + 1, hr => perm ⟨r, by omega⟩ * cumPerm perm r (by omega)

/-- `cumPerm` at layer `0` is the identity permutation. -/
theorem cumPerm_zero (perm : Fin (n + 1) → Equiv.Perm (Fin k)) (hr : 0 ≤ n + 1) :
    cumPerm perm 0 hr = 1 := by rfl

/-- Step equation for `cumPerm` at `r + 1`. -/
theorem cumPerm_succ (perm : Fin (n + 1) → Equiv.Perm (Fin k)) (r : ℕ) (hr : r + 1 ≤ n + 1) :
    cumPerm perm (r + 1) hr = perm ⟨r, by omega⟩ * cumPerm perm r (by omega) := by rfl

/-- Product of the remaining layers `r, r + 1, ..., n - 1` of `L` followed by the final output
permutation. -/
noncomputable def layeredSuffixUnitary (L : LayeredCircuit k h n) :
    ∀ r : ℕ, r ≤ n → Gate k :=
  fun r hr =>
    if hlt : r < n then
      L.layeredSuffixUnitary (r + 1) (by omega) *
        place (cumPerm L.perm (r + 1) (by omega))⁻¹.toEmbedding (L.gate ⟨r, hlt⟩)
    else wirePermGate (cumPerm L.perm (n + 1) le_rfl)
termination_by r _ => n - r

/-- Step equation for `layeredSuffixUnitary` when `r < n`. -/
theorem layeredSuffixUnitary_of_lt (L : LayeredCircuit k h n) {r : ℕ} (hlt : r < n) :
    L.layeredSuffixUnitary r (Nat.le_of_lt hlt) =
      L.layeredSuffixUnitary (r + 1) hlt *
        place (cumPerm L.perm (r + 1) (by omega))⁻¹.toEmbedding (L.gate ⟨r, hlt⟩) := by
  conv_lhs => unfold layeredSuffixUnitary
  rw [dite_eq_left hlt]

/-- Base equation for `layeredSuffixUnitary` at `r = n`. -/
theorem layeredSuffixUnitary_end (L : LayeredCircuit k h n) :
    L.layeredSuffixUnitary n le_rfl = wirePermGate (cumPerm L.perm (n + 1) le_rfl) := by
  unfold layeredSuffixUnitary
  rw [dite_eq_right (lt_irrefl n)]

/-- Number of unitary nodes in `L.toQuantumCircuit` is `n`. -/
theorem card_unitary_toQuantumCircuit (L : LayeredCircuit k h n) :
    (Finset.univ.filter fun v : LayeredNode k n => L.toQuantumCircuit.kind v = .unitary).card =
      n := by
  have heq : (Finset.univ.filter fun v : LayeredNode k n => L.toQuantumCircuit.kind v = .unitary) =
      Finset.univ.map ⟨LayeredNode.unitary, fun _ _ h => LayeredNode.unitary.inj h⟩ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    cases v with
    | qubit i =>
      constructor
      · intro h; cases h
      · rintro ⟨_, h⟩; cases h
    | unitary r =>
      exact ⟨fun _ => ⟨r, rfl⟩, fun _ => rfl⟩
    | output i =>
      constructor
      · intro h; exact absurd h (nodeKind_output_ne_unitary n i)
      · rintro ⟨_, h⟩; cases h
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Total unitary of a `LayeredCircuit` equals `L.layeredSuffixUnitary 0`. -/
theorem evalUnitary_toQuantumCircuit (L : LayeredCircuit k h n) :
    L.toQuantumCircuit.evalUnitary = L.layeredSuffixUnitary 0 (Nat.zero_le n) := by
  let C := L.toQuantumCircuit
  let Ltopo : List (LayeredNode k n) := (List.finRange n).map LayeredNode.unitary
  have hLtopo : C.IsUnitaryTopoOrder Ltopo := by
    refine ⟨(List.nodup_finRange n).map (fun _ _ h => LayeredNode.unitary.inj h), ?_, ?_⟩
    · intro v
      cases v with
      | qubit _ => simp [Ltopo, C, toQuantumCircuit, nodeKind]
      | unitary r => simp [Ltopo, C, toQuantumCircuit, nodeKind]
      | output i =>
        constructor
        · intro hm
          simp only [Ltopo, List.mem_map] at hm
          obtain ⟨_, _, hc⟩ := hm
          cases hc
        · intro hu
          exact absurd hu (nodeKind_output_ne_unitary n i)
    · intro e hsrc htgt
      have h1 : e.1.1 ≠ 0 := by
        intro h0
        have hs : C.src e = .qubit e.2 := edgeSrc_of_eq_zero h0
        rw [hs] at hsrc; cases hsrc
      have h2 : e.1.1 < n := by
        by_contra hge
        have ht : C.tgt e = .output (L.perm e.1 e.2) := L.edgeTgt_of_not_lt hge
        rw [ht] at htgt
        exact nodeKind_output_ne_unitary n _ htgt
      have hs : C.src e = .unitary ⟨e.1.1 - 1, by omega⟩ := edgeSrc_of_ne_zero h1
      have ht : C.tgt e = .unitary ⟨e.1.1, h2⟩ := L.edgeTgt_of_lt h2
      rw [hs, ht]
      have hidx : ∀ r : Fin n, Ltopo.idxOf (.unitary r) = r.1 := by
        intro r
        have hget : Ltopo[r.1]'(by simp [Ltopo]) = .unitary r := by simp [Ltopo]
        have hnd : Ltopo.Nodup :=
          (List.nodup_finRange n).map (fun _ _ h => LayeredNode.unitary.inj h)
        have hlt : r.1 < Ltopo.length := by simp [Ltopo]
        simpa [hget] using List.Nodup.idxOf_getElem hnd r.1 hlt
      rw [hidx, hidx]
      dsimp only
      omega
  rw [C.evalUnitary_eq_along hLtopo]
  let pref (r : ℕ) (hr : r ≤ n) : List (LayeredNode k n) :=
    ((List.finRange r).map fun j : Fin r => LayeredNode.unitary ⟨j.1, by omega⟩).reverse
  let suff (r : ℕ) (hr : r ≤ n) : List (LayeredNode k n) :=
    (List.finRange (n - r)).map fun j : Fin (n - r) => LayeredNode.unitary ⟨r + j.1, by omega⟩
  have hmem_pref : ∀ (r : ℕ) (hr : r ≤ n) (v : LayeredNode k n),
      v ∈ pref r hr ↔ ∃ j : Fin n, j.1 < r ∧ v = .unitary j := by
    intro r hr v
    simp only [pref, List.mem_reverse, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.1, by omega⟩, j.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j.1, hj⟩, rfl⟩
  let wfLayer (r : ℕ) (hr : r ≤ n) : C.WireFrontier (pref r hr) :=
    { wire := fun i => (⟨r, by omega⟩, cumPerm L.perm r (by omega) i)
      injective := fun i₁ i₂ h => (cumPerm L.perm r (by omega)).injective (Prod.mk.inj h).2
      mem_range_iff := fun ⟨l, j⟩ => by
        constructor
        · rintro ⟨i, hEq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          constructor
          · by_cases hr0 : r = 0
            · left
              change nodeKind h (edgeSrc (⟨r, by omega⟩, _)) = .qubit
              rw [edgeSrc_of_eq_zero hr0]
              rfl
            · right
              rw [hmem_pref r hr]
              refine ⟨⟨r - 1, by omega⟩, by dsimp only; omega, ?_⟩
              exact edgeSrc_of_ne_zero hr0
          · intro hmem
            rw [hmem_pref r hr] at hmem
            obtain ⟨t, ht, hEq'⟩ := hmem
            by_cases hrn : r < n
            · have h2 : C.tgt (⟨r, by omega⟩, cumPerm L.perm r (by omega) i) =
                  .unitary ⟨r, hrn⟩ := L.edgeTgt_of_lt hrn
              rw [h2] at hEq'
              have hval : r = t.1 := congrArg Fin.val (LayeredNode.unitary.inj hEq')
              omega
            · have h2 : C.tgt (⟨r, by omega⟩, cumPerm L.perm r (by omega) i) =
                  .output (L.perm ⟨r, by omega⟩ (cumPerm L.perm r (by omega) i)) :=
                L.edgeTgt_of_not_lt hrn
              rw [h2] at hEq'
              cases hEq'
        · rintro ⟨hsrc, htgt⟩
          have hl_le : l.1 ≤ r := by
            rcases hsrc with hq | hp
            · by_cases hl0 : l.1 = 0
              · omega
              · exfalso
                have hs : C.src (l, j) = .unitary ⟨l.1 - 1, by have := l.2; omega⟩ :=
                  edgeSrc_of_ne_zero hl0
                rw [hs] at hq
                cases hq
            · rw [hmem_pref r hr] at hp
              obtain ⟨t, ht, hs⟩ := hp
              by_cases hl0 : l.1 = 0
              · have hsq : C.src (l, j) = .qubit j := edgeSrc_of_eq_zero hl0
                rw [hsq] at hs; cases hs
              · have hsu : C.src (l, j) = .unitary ⟨l.1 - 1, by have := l.2; omega⟩ :=
                  edgeSrc_of_ne_zero hl0
                rw [hsu] at hs
                have hval : l.1 - 1 = t.1 := congrArg Fin.val (LayeredNode.unitary.inj hs)
                omega
          have hl_ge : r ≤ l.1 := by
            by_contra hlt
            push Not at hlt
            have hln : l.1 < n := by omega
            have ht : C.tgt (l, j) = .unitary ⟨l.1, hln⟩ := L.edgeTgt_of_lt hln
            apply htgt
            rw [hmem_pref r hr]
            exact ⟨⟨l.1, hln⟩, hlt, ht⟩
          have hlr : (⟨r, by omega⟩ : Fin (n + 1)) = l := Fin.ext (by dsimp only; omega)
          refine ⟨(cumPerm L.perm r (by omega)).symm j, ?_⟩
          exact Prod.ext hlr (by simp) }
  have hmain : ∀ (m : ℕ) (r : ℕ) (hr : r ≤ n) (_hm : n - r = m)
      (hP : C.IsClosedPrefix (pref r hr)) (hR : C.IsValidSuffix (pref r hr) (suff r hr)),
      C.sweepUnitary (pref r hr) hP (wfLayer r hr) (suff r hr) hR =
        L.layeredSuffixUnitary r hr := by
    intro m
    induction m with
    | zero =>
      intro r hr hm hP hR
      have hrn : r = n := by omega
      subst r
      have hsuff : suff n le_rfl = [] := by simp [suff]
      have hRnil : C.IsValidSuffix (pref n le_rfl) [] := hsuff ▸ hR
      rw [C.sweepUnitary_congr hP hP (wfLayer n le_rfl) (wfLayer n le_rfl) hR hRnil rfl hsuff
        (fun _ => rfl), C.sweepUnitary_nil]
      unfold layeredSuffixUnitary
      rw [dite_eq_right (lt_irrefl n)]
      congr 1
      apply Equiv.ext
      intro i
      apply C.outputInEdge_injective
      rw [C.outputInEdge_finalPerm]
      apply C.outputInEdge_unique
      rw [L.outputNode_toQuantumCircuit]
      change L.edgeTgt (⟨n, Nat.lt_succ_self n⟩, cumPerm L.perm n (by omega) i) =
        .output (cumPerm L.perm (n + 1) le_rfl i)
      rw [L.edgeTgt_of_not_lt (lt_irrefl n)]
      rfl
    | succ m ih =>
      intro r hr hm hP hR
      have hrn : r < n := by omega
      have hsuff_cons : suff r hr = LayeredNode.unitary ⟨r, hrn⟩ :: suff (r + 1) (by omega) := by
        simp only [suff]
        apply List.ext_getElem
        · simp; omega
        · intro idx h1 h2
          cases idx with
          | zero => simp
          | succ idx' =>
            simp only [List.getElem_map, List.getElem_finRange, List.getElem_cons_succ,
              Fin.cast_mk, LayeredNode.unitary.injEq]
            apply Fin.ext
            dsimp only
            omega
      have hpref_cons : pref (r + 1) (by omega) =
          LayeredNode.unitary ⟨r, hrn⟩ :: pref r hr := by
        simp only [pref, List.finRange_succ_last, List.map_append, List.map_singleton,
          List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_map]
        rfl
      have hR_cons : C.IsValidSuffix (pref r hr)
          (LayeredNode.unitary ⟨r, hrn⟩ :: suff (r + 1) (by omega)) :=
        hsuff_cons ▸ hR
      rw [C.sweepUnitary_congr hP hP (wfLayer r hr) (wfLayer r hr) hR hR_cons rfl hsuff_cons
        (fun _ => rfl), C.sweepUnitary_cons]
      set hu := (hR_cons.mem_unitary_not_mem _ List.mem_cons_self).1
      set huP := (hR_cons.mem_unitary_not_mem _ List.mem_cons_self).2
      set hready := C.ready_of_isValidSuffix_cons hR_cons
      have hemb : C.wiresEmb (wfLayer r hr) (.unitary ⟨r, hrn⟩) hu huP hready =
          (cumPerm L.perm (r + 1) (by omega))⁻¹.toEmbedding := by
        apply Function.Embedding.ext
        intro j
        apply (wfLayer r hr).injective
        rw [C.wire_wiresEmb]
        symm
        apply C.unitaryInEdge_unique hu
        · exact L.edgeTgt_of_lt hrn
        · change L.edgeTgtLabel (⟨r, by omega⟩,
            cumPerm L.perm r (by omega) ((cumPerm L.perm (r + 1) (by omega))⁻¹ j)) = j.1 + 1
          have hcancel : L.perm ⟨r, by omega⟩
              (cumPerm L.perm r (by omega) ((cumPerm L.perm (r + 1) (by omega))⁻¹ j)) = j := by
            exact (cumPerm L.perm (r + 1) (by omega)).apply_symm_apply j
          unfold edgeTgtLabel
          rw [ite_eq_left hrn, hcancel]
      have hwf_step : ∀ i : Fin k,
          (C.stepFrontier hP (wfLayer r hr) (.unitary ⟨r, hrn⟩) hu huP hready).wire i =
            (wfLayer (r + 1) (by omega)).wire i := by
        intro i
        let j : Fin k := cumPerm L.perm (r + 1) (by omega) i
        have hwire_in : (wfLayer r hr).wire i = C.unitaryInEdge (.unitary ⟨r, hrn⟩) hu j := by
          apply C.unitaryInEdge_unique hu
          · exact L.edgeTgt_of_lt hrn
          · change L.edgeTgtLabel (⟨r, by omega⟩, cumPerm L.perm r (by omega) i) = j.1 + 1
            unfold edgeTgtLabel
            rw [ite_eq_left hrn]
            rfl
        rw [C.stepFrontier_wire_of_tgt_eq hP (wfLayer r hr) hu huP hready hwire_in]
        symm
        apply C.unitaryOutEdge_unique hu
        · exact edgeSrc_of_ne_zero (e := (wfLayer (r + 1) (by omega)).wire i) (Nat.succ_ne_zero r)
        · change edgeSrcLabel (⟨r + 1, by omega⟩, j) = j.1 + 1
          unfold edgeSrcLabel
          rw [ite_eq_right (Nat.succ_ne_zero r)]
      have hP' : C.IsClosedPrefix (pref (r + 1) (by omega)) :=
        hpref_cons ▸ C.isClosedPrefix_cons hP hu huP hready
      have hR' : C.IsValidSuffix (pref (r + 1) (by omega)) (suff (r + 1) (by omega)) :=
        hpref_cons ▸ C.isValidSuffix_tail hR_cons
      rw [C.sweepUnitary_congr (C.isClosedPrefix_cons hP hu huP hready) hP'
        (C.stepFrontier hP (wfLayer r hr) (.unitary ⟨r, hrn⟩) hu huP hready)
        (wfLayer (r + 1) (by omega)) (C.isValidSuffix_tail hR_cons) hR'
        hpref_cons.symm rfl hwf_step,
        ih (r + 1) (by omega) (by omega) hP' hR', hemb]
      conv_rhs => unfold layeredSuffixUnitary; rw [dite_eq_left hrn]
      rfl
  have hsuff0 : suff 0 (Nat.zero_le n) = Ltopo := by
    simp [suff, Ltopo]
  have hpref0 : pref 0 (Nat.zero_le n) = [] := rfl
  have hR0 : C.IsValidSuffix (pref 0 (Nat.zero_le n)) (suff 0 (Nat.zero_le n)) := by
    rw [hpref0, hsuff0]
    exact C.isValidSuffix_of_isUnitaryTopoOrder hLtopo
  have hwf0 : ∀ i : Fin k, C.initFrontier.wire i = (wfLayer 0 (Nat.zero_le n)).wire i := by
    intro i
    rw [C.initFrontier_wire, L.qubitOutEdge_toQuantumCircuit]
    simp [wfLayer, cumPerm]
  rw [C.evalUnitaryAlong_eq_sweepUnitary Ltopo hLtopo]
  exact (C.sweepUnitary_congr C.isClosedPrefix_nil C.isClosedPrefix_nil C.initFrontier
    (wfLayer 0 (Nat.zero_le n)) (C.isValidSuffix_of_isUnitaryTopoOrder hLtopo) hR0
    hpref0.symm hsuff0.symm hwf0).trans
    (hmain n 0 (Nat.zero_le n) (Nat.sub_zero n) C.isClosedPrefix_nil hR0)

end LayeredCircuit

end LayeredDAG

section SNFCircuitSection

/-- Tuple specification `⟨k, [U₁, ..., Uₙ], h⟩` of a quantum circuit in Strong Normal Form
(`main.tex:460`). -/
structure SNFCircuit (k h : ℕ) where
  /-- Ordered list `[U₁, ..., Uₙ]` of `k`-qubit unitary operators, applied first to last. -/
  gates : List (Gate k)
  /-- Number of Measurement nodes is at most the circuit size `k`. -/
  hle : h ≤ k

namespace SNFCircuit

variable {k h : ℕ}

/-- Total unitary operator `Uₙ ⋯ U₁` of an SNF circuit (`main.tex:487`). -/
noncomputable def unitary (S : SNFCircuit k h) : Gate k :=
  gateListProd S.gates

/-- `S.unitary` equals the left-to-right product `gateListProd S.gates`. -/
theorem unitary_eq (S : SNFCircuit k h) : S.unitary = gateListProd S.gates := by rfl

/-- State evolution `F(C)(|τ⟩) = Uₙ ⋯ U₁ |τ⟩` of an SNF circuit (`main.tex:487`). -/
noncomputable def evalState (S : SNFCircuit k h) (τ : Qubits k) : Qubits k :=
  unitaryEquiv S.unitary τ

/-- `S.evalState τ` applies `S.unitary` to `τ`. -/
theorem evalState_eq (S : SNFCircuit k h) (τ : Qubits k) :
    S.evalState τ = unitaryEquiv S.unitary τ := by rfl

/-- Measurement probability `M(C)(|τ⟩, (b₁, ..., bₕ))` of an SNF circuit (`main.tex:483-484`). -/
noncomputable def measProb (S : SNFCircuit k h) (τ : Qubits k) (b : Fin h → Bool) : ℝ :=
  measureProb (S.evalState τ) (Finset.univ.filter fun x => prefixBits k h S.hle x = b)

/-- `S.measProb τ b` equals the projective measurement probability on strings with prefix `b`. -/
theorem measProb_eq (S : SNFCircuit k h) (τ : Qubits k) (b : Fin h → Bool) :
    S.measProb τ b =
      measureProb (S.evalState τ) (Finset.univ.filter fun x => prefixBits k h S.hle x = b) := by
  rfl

/-- Realize `S = ⟨k, [U₁, ..., Uₙ], h⟩` as a layered circuit with identity inter-layer
permutations. -/
def toLayered (S : SNFCircuit k h) : LayeredCircuit k h S.gates.length where
  hle := S.hle
  gate r := S.gates[r.1]
  perm _ := 1

/-- Realize `S = ⟨k, [U₁, ..., Uₙ], h⟩` as a DAG `QuantumCircuit`. -/
noncomputable def toQuantumCircuit (S : SNFCircuit k h) :
    QuantumCircuit k h (LayeredNode k S.gates.length) (LayeredEdge k S.gates.length) :=
  S.toLayered.toQuantumCircuit

/-- The DAG realization of any `SNFCircuit` is in Strong Normal Form (`main.tex:450-460`). -/
theorem isStrongNormalForm_toQuantumCircuit (S : SNFCircuit k h) :
    S.toQuantumCircuit.IsStrongNormalForm :=
  S.toLayered.isStrongNormalForm_toQuantumCircuit fun _ => rfl

/-- The total unitary of `S.toQuantumCircuit` is `Uₙ ⋯ U₁` (`main.tex:487`). -/
theorem evalUnitary_toQuantumCircuit (S : SNFCircuit k h) :
    S.toQuantumCircuit.evalUnitary = S.unitary := by
  rw [toQuantumCircuit, LayeredCircuit.evalUnitary_toQuantumCircuit]
  have hcum : ∀ (r : ℕ) (hr : r ≤ S.gates.length + 1),
      LayeredCircuit.cumPerm S.toLayered.perm r hr = 1 := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      simp only [LayeredCircuit.cumPerm, ih (by omega), mul_one]
      rfl
  have hsuff : ∀ (m r : ℕ) (hr : r ≤ S.gates.length), S.gates.length - r = m →
      S.toLayered.layeredSuffixUnitary r hr = gateListProd (S.gates.drop r) := by
    intro m
    induction m with
    | zero =>
      intro r hr hm
      have hrn : r = S.gates.length := by omega
      subst r
      unfold LayeredCircuit.layeredSuffixUnitary
      rw [dite_eq_right (lt_irrefl _), hcum, wirePermGate_one, List.drop_length, gateListProd_nil]
    | succ m ih =>
      intro r hr hm
      have hlt : r < S.gates.length := by omega
      unfold LayeredCircuit.layeredSuffixUnitary
      rw [dite_eq_left hlt, ih (r + 1) (by omega) (by omega), hcum, inv_one]
      have hrefl : (1 : Equiv.Perm (Fin k)).toEmbedding = Function.Embedding.refl (Fin k) := by
        apply Function.Embedding.ext; intro _; rfl
      rw [hrefl, place_refl]
      have hdrop : S.gates.drop r = S.gates[r] :: S.gates.drop (r + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hdrop, gateListProd_cons]
      rfl
  simpa [unitary] using hsuff S.gates.length 0 (Nat.zero_le _) (Nat.sub_zero _)

/-- For any SNF circuit `S = ⟨k, [U₁, ..., Uₙ], h⟩`, `F(S.toQuantumCircuit)(|τ⟩) = Uₙ ⋯ U₁ |τ⟩`
(`main.tex:487`). -/
theorem evalState_toQuantumCircuit (S : SNFCircuit k h) (τ : Qubits k) :
    S.toQuantumCircuit.evalState τ = S.evalState τ := by
  rw [QuantumCircuit.evalState_eq, evalState, evalUnitary_toQuantumCircuit]

/-- For any SNF circuit `S`, `M(S.toQuantumCircuit) = S.measProb`. -/
theorem measProb_toQuantumCircuit (S : SNFCircuit k h) (τ : Qubits k) (b : Fin h → Bool) :
    S.toQuantumCircuit.measProb τ b = S.measProb τ b := by
  rw [QuantumCircuit.measProb_eq, measProb, evalState_toQuantumCircuit]

end SNFCircuit

end SNFCircuitSection

end Papers.arxiv_1708_06312
