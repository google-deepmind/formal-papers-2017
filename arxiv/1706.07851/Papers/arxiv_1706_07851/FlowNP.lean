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

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Reduction.TruthTableVariants
public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import Papers.arxiv_1706_07851.Instances

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Papers.arxiv_1706_07851.X3HS

/-!
# NP Membership and Flow-Splitting Characterizations for Flow Decomposition Problems

This module establishes:

* `encKFDUnary`: encoding of `KFDInstance` with `k` in unary (matching Section 5 Turing reduction
  from `{1, 2, 4}`-`k`FD to `{1, 2, 4}`-`k`FR).
* `StPath.nodup_arcs`: every `s`-`t`-path in an `s`-`t`-DAG has no duplicate arcs.
* `IsFlowSplit124`, `hasWeightRestrictedFlowDecomp_124_iff_split`, and
  `hasPrescribedWeightFlowDecomp_124_iff_split`: exact characterization of `{1, 2, 4}` flow
  decompositions via three conserved nonnegative subflows `f₁, f₂, f₄` with `f = f₁ + 2f₂ + 4f₄`.
* `KFD_mem_NP`, `UKFD_124_mem_NP`, `UKFD_124_mem_NP_unary`, and `UKFR_124_mem_NP`.
* `polyTimeDTTReducible_UKFD_UKFR` and `polyTimeTuringReducible_UKFD_UKFR`: the polynomial-time
  disjunctive truth-table and Turing reduction of `UKFD {1, 2, 4}` to `UKFR {1, 2, 4}` using at
  most `(k + 1)^2` queries (Section 5, `main.tex:931-938`).
-/

public section

namespace Papers.arxiv_1706_07851

open Finset Cslib.Complexity Turing.MultiTapeTM

/-! ### Unary-parameter encoding of `KFDInstance` -/

/-- Encoding of `KFDInstance` with `k` encoded in unary (`encUnary`), used for the polynomial-time
Turing reduction from `UKFD {1, 2, 4}` to `UKFR {1, 2, 4}` (`main.tex:931-938`). -/
@[expose] def encKFDUnary : KFDInstance ↪ List Bool :=
  ⟨fun x => encPair encFlowDAG encUnary (x.dag, x.k),
   by
     rintro ⟨d₁, k₁⟩ ⟨d₂, k₂⟩ h
     have h' := (encPair encFlowDAG encUnary).injective h
     simp only [Prod.mk.injEq] at h'
     rcases h' with ⟨rfl, rfl⟩
     rfl⟩

open ComputableInPolyTime in
private theorem computableInPolyTime_KFDUnary_tuple :
    ComputableInPolyTime (fun x : KFDInstance => (x.dag, x.k)) encKFDUnary
      (encPair encFlowDAG encUnary) :=
  id'.of_enc_eq fun _ => rfl

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_KFDUnary_dag :
    ComputableInPolyTime KFDInstance.dag encKFDUnary encFlowDAG :=
  computableInPolyTime_KFDUnary_tuple.fst'

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_KFDUnary_k :
    ComputableInPolyTime KFDInstance.k encKFDUnary encUnary :=
  computableInPolyTime_KFDUnary_tuple.snd'

open ComputableInPolyTime in
theorem computableInPolyTime_KFDUnary_mk {α : Type} {enc : α ↪ List Bool}
    {d : α → FlowDAG} {k : α → ℕ}
    (hd : ComputableInPolyTime d enc encFlowDAG)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => KFDInstance.mk (d x) (k x)) enc encKFDUnary :=
  (hd.prod hk).of_enc_eq fun _ => rfl

/-! ### Path simplicity and vertex balance in `StDAG` -/

private lemma ord_src_lt_of_isChain {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {G : StDAG V A} (ord : G.TopOrder) {K : List A}
    (hK : K.IsChain (fun u w => G.tgt u = G.src w)) :
    ∀ r s (hr : r < K.length) (hs : s < K.length), r < s →
      (ord.ord (G.src K[r])).val < (ord.ord (G.src K[s])).val := by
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
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hu : (ord.ord (G.src u)).val < (ord.ord (G.src w)).val := by
          rw [← hK.1]; exact ord.lt_of_arc u
        rcases s with _ | s
        · exact hu
        · exact hu.trans (ihK hK.2 0 (s + 1) (by simp)
            (Nat.lt_of_succ_lt_succ hs) (Nat.zero_lt_succ s))
      · omega
      · exact ihK hK.2 r s (Nat.lt_of_succ_lt_succ hr) (Nat.lt_of_succ_lt_succ hs)
          (Nat.lt_of_succ_lt_succ hrs)

/-- Every `s`-`t`-path in an `s`-`t`-DAG has no repeated arcs. -/
theorem StPath.nodup_arcs {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {G : StDAG V A} (p : StPath G) : p.arcs.Nodup := by
  obtain ⟨ord⟩ := G.exists_topOrder
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  by_contra hne
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt.1 hne' with hlt | hgt
  · have := ord_src_lt_of_isChain ord p.chained i.val j.val i.2 j.2 hlt
    rw [hij] at this
    exact lt_irrefl _ this
  · have := ord_src_lt_of_isChain ord p.chained j.val i.val j.2 i.2 hgt
    rw [hij] at this
    exact lt_irrefl _ this

/-- Every `s`-`t`-path has length at most `|A|`. -/
theorem StPath.length_le_card_arcs {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {G : StDAG V A} (p : StPath G) :
    p.arcs.length ≤ Fintype.card A := by
  calc p.arcs.length = p.arcs.toFinset.card := (List.toFinset_card_of_nodup p.nodup_arcs).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = Fintype.card A := Finset.card_univ

/-- An `s`-`t`-path enters every internal vertex `v ∉ {s, t}` as many times as it leaves `v`. -/
theorem StPath.inArcs_inter_card_eq_outArcs_inter_card {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {G : StDAG V A} (p : StPath G)
    {v : V} (hvs : v ≠ G.s) (hvt : v ≠ G.t) :
    (G.inArcs v ∩ p.arcs.toFinset).card = (G.outArcs v ∩ p.arcs.toFinset).card := by
  obtain ⟨ord⟩ := G.exists_topOrder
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
  have hin_le : (G.inArcs v ∩ p.arcs.toFinset).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_inter, StDAG.mem_inArcs, List.mem_toFinset] at ha hb
    obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha.2
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb.2
    rcases lt_trichotomy ia ib with hlt | rfl | hgt
    · have := hstep p.arcs p.chained ia ib hia hib hlt
      rw [ha.1, hb.1] at this; exact absurd this (lt_irrefl _)
    · rfl
    · have := hstep p.arcs p.chained ib ia hib hia hgt
      rw [ha.1, hb.1] at this; exact absurd this (lt_irrefl _)
  have hout_le : (G.outArcs v ∩ p.arcs.toFinset).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_inter, StDAG.mem_outArcs, List.mem_toFinset] at ha hb
    obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha.2
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb.2
    rcases lt_trichotomy ia ib with hlt | rfl | hgt
    · have := ord_src_lt_of_isChain ord p.chained ia ib hia hib hlt
      rw [ha.1, hb.1] at this; exact absurd this (lt_irrefl _)
    · rfl
    · have := ord_src_lt_of_isChain ord p.chained ib ia hib hia hgt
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
        have heq : p.arcs[ia] = p.arcs.getLast p.ne_nil := by
          rw [List.getLast_eq_getElem]; congr 1
        rw [heq, p.last_tgt] at ha
        exact hvt ha.1.symm
      have hlink : G.tgt p.arcs[ia] = G.src p.arcs[ia + 1] :=
        List.isChain_iff_getElem.1 p.chained ia hlt
      exact ⟨p.arcs[ia + 1], mem_inter.2 ⟨StDAG.mem_outArcs.2 (hlink.symm.trans ha.1),
        List.mem_toFinset.2 (List.getElem_mem hlt)⟩⟩
    · rintro ⟨a, ha⟩
      simp only [mem_inter, StDAG.mem_outArcs, List.mem_toFinset] at ha
      obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha.2
      rcases ia with _ | ia'
      · have heq : p.arcs[0] = p.arcs.head p.ne_nil := (List.head_eq_getElem_zero p.ne_nil).symm
        rw [heq, p.head_src] at ha
        exact absurd ha.1.symm hvs
      · have hlink : G.tgt p.arcs[ia'] = G.src p.arcs[ia' + 1] :=
          List.isChain_iff_getElem.1 p.chained ia' hia
        exact ⟨p.arcs[ia'], mem_inter.2 ⟨StDAG.mem_inArcs.2 (hlink.trans ha.1),
          List.mem_toFinset.2 (List.getElem_mem (by omega))⟩⟩
  by_cases hne : (G.inArcs v ∩ p.arcs.toFinset).Nonempty
  · have hne' := hiff.1 hne
    have h1 := Finset.card_pos.2 hne
    have h2 := Finset.card_pos.2 hne'
    omega
  · have hne' : ¬ (G.outArcs v ∩ p.arcs.toFinset).Nonempty := fun h => hne (hiff.2 h)
    rw [Finset.not_nonempty_iff_eq_empty] at hne hne'
    simp [hne, hne']

/-- Every `s`-`t`-path uses exactly one arc leaving `s`. -/
theorem StPath.card_outArcs_s_inter_eq_one {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {G : StDAG V A} (p : StPath G) :
    (G.outArcs G.s ∩ p.arcs.toFinset).card = 1 := by
  obtain ⟨ord⟩ := G.exists_topOrder
  have h2 : 1 < Fintype.card V := by linarith [G.two_le_card_verts]
  obtain ⟨a0, ⟨ha0p, ha0c⟩, ha0u⟩ := p.existsUnique_mem_topCut ord le_rfl h2
  rw [ord.topCut_one] at ha0c
  have hset : G.outArcs G.s ∩ p.arcs.toFinset = {a0} := by
    ext a
    simp only [mem_inter, List.mem_toFinset, mem_singleton]
    constructor
    · rintro ⟨haout, hap⟩
      exact ha0u a ⟨hap, by rwa [ord.topCut_one]⟩
    · rintro rfl; exact ⟨ha0c, ha0p⟩
  rw [hset, card_singleton]

/-! ### Exact 3-flow-splitting characterization for `{1, 2, 4}` decompositions -/

/-- A `{1, 2, 4}`-flow splitting of `(G, f)` consists of three conserved nonnegative integral
subflows `f₁, f₂, f₄ : A → ℕ` such that `f = f₁ + 2f₂ + 4f₄`. -/
@[expose] def IsFlowSplit124 {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (G : StDAG V A) (f : StFlow G) (f1 f2 f4 : A → ℕ) : Prop :=
  (∀ v : V, v ≠ G.s → v ≠ G.t → ∑ a ∈ G.inArcs v, f1 a = ∑ a ∈ G.outArcs v, f1 a) ∧
  (∀ v : V, v ≠ G.s → v ≠ G.t → ∑ a ∈ G.inArcs v, f2 a = ∑ a ∈ G.outArcs v, f2 a) ∧
  (∀ v : V, v ≠ G.s → v ≠ G.t → ∑ a ∈ G.inArcs v, f4 a = ∑ a ∈ G.outArcs v, f4 a) ∧
  ∀ a : A, f.val a = f1 a + 2 * f2 a + 4 * f4 a

private lemma sum_indicator_conserve {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {G : StDAG V A} {k : ℕ} (P : Fin k → StPath G)
    (S : Finset (Fin k)) {v : V} (hvs : v ≠ G.s) (hvt : v ≠ G.t) :
    (∑ a ∈ G.inArcs v, ∑ j ∈ S, if a ∈ (P j).arcs then (1 : ℕ) else 0) =
      ∑ a ∈ G.outArcs v, ∑ j ∈ S, if a ∈ (P j).arcs then 1 else 0 := by
  rw [Finset.sum_comm, Finset.sum_comm (s := G.outArcs v)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcard : ∀ E : Finset A,
      (∑ a ∈ E, if a ∈ (P j).arcs then (1 : ℕ) else 0) = (E ∩ (P j).arcs.toFinset).card := by
    intro E
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext a; simp
  rw [hcard, hcard]
  exact (P j).inArcs_inter_card_eq_outArcs_inter_card hvs hvt

private lemma sum_indicator_outArcs_s {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {G : StDAG V A} {k : ℕ} (P : Fin k → StPath G)
    (S : Finset (Fin k)) :
    (∑ a ∈ G.outArcs G.s, ∑ j ∈ S, if a ∈ (P j).arcs then (1 : ℕ) else 0) = S.card := by
  rw [Finset.sum_comm]
  have h1 : ∀ j ∈ S, (∑ a ∈ G.outArcs G.s, if a ∈ (P j).arcs then (1 : ℕ) else 0) = 1 := by
    intro j _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    have hset : (G.outArcs G.s).filter (fun a => a ∈ (P j).arcs) =
        G.outArcs G.s ∩ (P j).arcs.toFinset := by ext a; simp
    rw [hset]
    exact (P j).card_outArcs_s_inter_eq_one
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

lemma card_filter_getElem_eq {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    (Finset.univ.filter fun j : Fin l.length => l[j.val] = x).card = l.count x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hsum : (∑ i : Fin (a :: l).length, if (a :: l)[i.val] = x then 1 else 0) =
        ∑ i : Fin (l.length + 1), if (a :: l)[i.val] = x then 1 else 0 := rfl
    rw [Finset.card_filter, hsum, Fin.sum_univ_succ, List.count_cons]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      ← Finset.card_filter, ih]
    by_cases h : a = x <;> simp [h, Nat.add_comm]

/-- **3-flow-splitting characterization of `UKFR {1, 2, 4}`**: when `ws` has entries in `{1, 2, 4}`,
`(G, f)` admits a prescribed-weight flow decomposition with weights `ws` iff `f = f₁ + 2f₂ + 4f₄`
for conserved nonnegative flows `f₁, f₂, f₄` whose total flows match `ws.count 1`, `ws.count 2`,
and `ws.count 4`. -/
theorem hasPrescribedWeightFlowDecomp_124_iff_split {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {G : StDAG V A} {f : StFlow G} {ws : List ℕ}
    (hws : ∀ w ∈ ws, w ∈ ({1, 2, 4} : Set ℕ)) :
    HasPrescribedWeightFlowDecomp G f ws.length (fun j => ws[j.val]) ↔
      ∃ f1 f2 f4 : A → ℕ, IsFlowSplit124 G f f1 f2 f4 ∧
        (∑ a ∈ G.outArcs G.s, f1 a) = ws.count 1 ∧
        (∑ a ∈ G.outArcs G.s, f2 a) = ws.count 2 ∧
        (∑ a ∈ G.outArcs G.s, f4 a) = ws.count 4 := by
  classical
  let I1 : Finset (Fin ws.length) := Finset.univ.filter fun j => ws[j.val] = 1
  let I2 : Finset (Fin ws.length) := Finset.univ.filter fun j => ws[j.val] = 2
  let I4 : Finset (Fin ws.length) := Finset.univ.filter fun j => ws[j.val] = 4
  have hcard1 : I1.card = ws.count 1 := card_filter_getElem_eq ws 1
  have hcard2 : I2.card = ws.count 2 := card_filter_getElem_eq ws 2
  have hcard4 : I4.card = ws.count 4 := card_filter_getElem_eq ws 4
  have hdisj12 : Disjoint I1 I2 := Finset.disjoint_left.2 fun j h1 h2 => by
    simp only [I1, I2, mem_filter] at h1 h2; omega
  have hdisj14 : Disjoint I1 I4 := Finset.disjoint_left.2 fun j h1 h4 => by
    simp only [I1, I4, mem_filter] at h1 h4; omega
  have hdisj24 : Disjoint I2 I4 := Finset.disjoint_left.2 fun j h2 h4 => by
    simp only [I2, I4, mem_filter] at h2 h4; omega
  have hcov : I1 ∪ I2 ∪ I4 = Finset.univ := by
    ext j
    simp only [I1, I2, I4, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have hj := hws ws[j.val] (List.getElem_mem j.2)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    tauto
  constructor
  · rintro ⟨P, _, hdec⟩
    refine ⟨fun a => ∑ j ∈ I1, if a ∈ (P j).arcs then 1 else 0,
      fun a => ∑ j ∈ I2, if a ∈ (P j).arcs then 1 else 0,
      fun a => ∑ j ∈ I4, if a ∈ (P j).arcs then 1 else 0,
      ⟨fun v hvs hvt => sum_indicator_conserve P I1 hvs hvt,
       fun v hvs hvt => sum_indicator_conserve P I2 hvs hvt,
       fun v hvs hvt => sum_indicator_conserve P I4 hvs hvt,
       fun a => ?_⟩,
      by rw [sum_indicator_outArcs_s, hcard1],
      by rw [sum_indicator_outArcs_s, hcard2],
      by rw [sum_indicator_outArcs_s, hcard4]⟩
    rw [hdec a, ← hcov, Finset.sum_union (Finset.disjoint_union_left.2 ⟨hdisj14, hdisj24⟩),
      Finset.sum_union hdisj12]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have h1 : ws[j.val] = 1 := (mem_filter.1 hj).2
        simp [h1]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have h2 : ws[j.val] = 2 := (mem_filter.1 hj).2
        split_ifs <;> omega
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h4 : ws[j.val] = 4 := (mem_filter.1 hj).2
      split_ifs <;> omega
  · rintro ⟨f1, f2, f4, ⟨hc1, hc2, hc4, hsum⟩, ht1, ht2, ht4⟩
    obtain ⟨P1, hP1⟩ := exists_nonnegFlow_unit_decomp G f1 hc1
    obtain ⟨P2, hP2⟩ := exists_nonnegFlow_unit_decomp G f2 hc2
    obtain ⟨P4, hP4⟩ := exists_nonnegFlow_unit_decomp G f4 hc4
    let e1 : I1 ≃ Fin (∑ a ∈ G.outArcs G.s, f1 a) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard1, ht1])
    let e2 : I2 ≃ Fin (∑ a ∈ G.outArcs G.s, f2 a) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard2, ht2])
    let e4 : I4 ≃ Fin (∑ a ∈ G.outArcs G.s, f4 a) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard4, ht4])
    let P : Fin ws.length → StPath G := fun j =>
      if h1 : ws[j.val] = 1 then P1 (e1 ⟨j, mem_filter.2 ⟨mem_univ _, h1⟩⟩)
      else if h2 : ws[j.val] = 2 then P2 (e2 ⟨j, mem_filter.2 ⟨mem_univ _, h2⟩⟩)
      else
        have h4 : ws[j.val] = 4 := by
          have hj := hws ws[j.val] (List.getElem_mem j.2)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
          tauto
        P4 (e4 ⟨j, mem_filter.2 ⟨mem_univ _, h4⟩⟩)
    refine ⟨P, fun j => ?_, fun a => ?_⟩
    · have hj := hws ws[j.val] (List.getElem_mem j.2)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
      dsimp only
      rcases hj with h | h | h <;> rw [h] <;> omega
    · rw [hsum a, hP1 a, hP2 a, hP4 a, ← hcov,
        Finset.sum_union (Finset.disjoint_union_left.2 ⟨hdisj14, hdisj24⟩),
        Finset.sum_union hdisj12]
      have hs1 : (∑ j ∈ I1, if a ∈ (P j).arcs then ws[j.val] else 0) =
          ∑ i : Fin (∑ b ∈ G.outArcs G.s, f1 b), if a ∈ (P1 i).arcs then 1 else 0 := by
        rw [← Finset.sum_attach I1]
        refine Finset.sum_equiv e1 (fun _ => by simp) fun x _ => ?_
        have h1 : ws[x.1.val] = 1 := (mem_filter.1 x.2).2
        simp [P, h1]
      have hs2 : (∑ j ∈ I2, if a ∈ (P j).arcs then ws[j.val] else 0) =
          2 * ∑ i : Fin (∑ b ∈ G.outArcs G.s, f2 b), if a ∈ (P2 i).arcs then 1 else 0 := by
        rw [Finset.mul_sum, ← Finset.sum_attach I2]
        refine Finset.sum_equiv e2 (fun _ => by simp) fun x _ => ?_
        have h2 : ws[x.1.val] = 2 := (mem_filter.1 x.2).2
        simp only [P, h2]; split_ifs <;> omega
      have hs4 : (∑ j ∈ I4, if a ∈ (P j).arcs then ws[j.val] else 0) =
          4 * ∑ i : Fin (∑ b ∈ G.outArcs G.s, f4 b), if a ∈ (P4 i).arcs then 1 else 0 := by
        rw [Finset.mul_sum, ← Finset.sum_attach I4]
        refine Finset.sum_equiv e4 (fun _ => by simp) fun x _ => ?_
        have h4 : ws[x.1.val] = 4 := (mem_filter.1 x.2).2
        simp only [P, h4]; split_ifs <;> omega
      rw [hs1, hs2, hs4]

/-- **3-flow-splitting characterization of `UKFD {1, 2, 4}`**: `(G, f)` admits a `k`-path flow
decomposition with weights in `{1, 2, 4}` iff `f = f₁ + 2f₂ + 4f₄` for conserved nonnegative flows
`f₁, f₂, f₄` whose total flows sum to `k`. -/
theorem hasWeightRestrictedFlowDecomp_124_iff_split {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {G : StDAG V A} {f : StFlow G} {k : ℕ} :
    HasWeightRestrictedFlowDecomp G f {1, 2, 4} k ↔
      ∃ f1 f2 f4 : A → ℕ, IsFlowSplit124 G f f1 f2 f4 ∧
        (∑ a ∈ G.outArcs G.s, f1 a) + (∑ a ∈ G.outArcs G.s, f2 a) +
          (∑ a ∈ G.outArcs G.s, f4 a) = k := by
  constructor
  · rintro ⟨P, w, hdec, hw⟩
    let ws : List ℕ := List.ofFn w
    have hws : ∀ u ∈ ws, u ∈ ({1, 2, 4} : Set ℕ) := by
      intro u hu; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu; exact hw j
    have hpres : HasPrescribedWeightFlowDecomp G f ws.length (fun j => ws[j.val]) := by
      refine ⟨fun j => P ⟨j.val, by simpa [ws] using j.2⟩,
        fun j => by simpa [ws] using hdec.1 ⟨j.val, by simpa [ws] using j.2⟩, fun a => ?_⟩
      rw [hdec.2 a]
      refine Finset.sum_equiv (finCongr (List.length_ofFn (f := w)).symm)
        (fun _ => by simp) fun j _ => ?_
      simp [ws]
    obtain ⟨f1, f2, f4, hsp, ht1, ht2, ht4⟩ :=
      (hasPrescribedWeightFlowDecomp_124_iff_split hws).1 hpres
    refine ⟨f1, f2, f4, hsp, ?_⟩
    rw [ht1, ht2, ht4]
    have hsum_cnt : ws.count 1 + ws.count 2 + ws.count 4 = ws.length := by
      have hc : ∀ l : List ℕ, (∀ u ∈ l, u ∈ ({1, 2, 4} : Set ℕ)) →
          l.count 1 + l.count 2 + l.count 4 = l.length := by
        intro l hl
        induction l with
        | nil => simp
        | cons u rest ih =>
          have hu := hl u (by simp)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
          have ih' := ih (fun v hv => hl v (by simp [hv]))
          rcases hu with rfl | rfl | rfl <;> simp <;> omega
      exact hc ws hws
    simpa [ws] using hsum_cnt
  · rintro ⟨f1, f2, f4, hsp, htot⟩
    let c1 := ∑ a ∈ G.outArcs G.s, f1 a
    let c2 := ∑ a ∈ G.outArcs G.s, f2 a
    let c4 := ∑ a ∈ G.outArcs G.s, f4 a
    let ws : List ℕ := List.replicate c1 1 ++ List.replicate c2 2 ++ List.replicate c4 4
    have hlen : ws.length = k := by simp [ws, c1, c2, c4]; omega
    have hws : ∀ u ∈ ws, u ∈ ({1, 2, 4} : Set ℕ) := by
      intro u hu
      simp only [ws, List.mem_append, List.mem_replicate] at hu
      rcases hu with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp
    have hcnt1 : ws.count 1 = c1 := by simp [ws, List.count_append, List.count_replicate]
    have hcnt2 : ws.count 2 = c2 := by simp [ws, List.count_append, List.count_replicate]
    have hcnt4 : ws.count 4 = c4 := by simp [ws, List.count_append, List.count_replicate]
    obtain ⟨P, hdec⟩ := (hasPrescribedWeightFlowDecomp_124_iff_split hws).2
      ⟨f1, f2, f4, hsp, hcnt1.symm, hcnt2.symm, hcnt4.symm⟩
    refine ⟨fun j => P ⟨j.val, hlen.symm ▸ j.2⟩, fun j => ws[j.val]'(hlen.symm ▸ j.2),
      ⟨fun j => hdec.1 ⟨j.val, hlen.symm ▸ j.2⟩, fun a => ?_⟩,
      fun j => hws _ (List.getElem_mem _)⟩
    rw [hdec.2 a]
    refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun j _ => by simp

/-! ### NP membership for `UKFD {1, 2, 4}` and `UKFR {1, 2, 4}` via 3-flow splittings -/

/-- Executable check that `(f1, (f2, f4))` is a valid `{1, 2, 4}`-flow splitting of `d`. -/
private def split124Check (d : FlowDAG) (f1 f2 f4 : List ℕ) : Bool :=
  d.isValidBool &&
  (f1.length == d.arcs.length) && (f2.length == d.arcs.length) && (f4.length == d.arcs.length) &&
  (d.arcs.zipIdx).all (fun ea =>
    f1.getD ea.2 0 + 2 * f2.getD ea.2 0 + 4 * f4.getD ea.2 0 == ea.1.2) &&
  (List.range d.numVerts).all (fun v =>
    (v == d.source) || (v == d.sink) ||
    ((((d.arcs.zipIdx).filter fun ea => ea.1.1.2 == v).map fun ea => f1.getD ea.2 0).sum ==
      (((d.arcs.zipIdx).filter fun ea => ea.1.1.1 == v).map fun ea => f1.getD ea.2 0).sum &&
     (((d.arcs.zipIdx).filter fun ea => ea.1.1.2 == v).map fun ea => f2.getD ea.2 0).sum ==
      (((d.arcs.zipIdx).filter fun ea => ea.1.1.1 == v).map fun ea => f2.getD ea.2 0).sum &&
     (((d.arcs.zipIdx).filter fun ea => ea.1.1.2 == v).map fun ea => f4.getD ea.2 0).sum ==
      (((d.arcs.zipIdx).filter fun ea => ea.1.1.1 == v).map fun ea => f4.getD ea.2 0).sum))

private def outFlowSum (d : FlowDAG) (g : List ℕ) : ℕ :=
  (((d.arcs.zipIdx).filter fun ea => ea.1.1.1 == d.source).map fun ea => g.getD ea.2 0).sum

open ComputableInPolyTime in
private theorem computableInPolyTime_outFlowSum {α : Type} {enc : α ↪ List Bool}
    {d : α → FlowDAG} {g : α → List ℕ}
    (hd : ComputableInPolyTime d enc encFlowDAG)
    (hg : ComputableInPolyTime g enc (encList encNat)) :
    ComputableInPolyTime (fun x => outFlowSum (d x) (g x)) enc encNat := by
  let encArc := encPair (encPair encNat encNat) encNat
  let encEA := encPair encArc encUnary
  have harcs := computableInPolyTime_FlowDAG_arcs.comp hd
  have hfilt : ComputableInPolyTime
      (fun x => ((d x).arcs.zipIdx).filter fun ea => ea.1.1.1 == (d x).source)
      enc (encList encEA) := by
    apply filterWithInput ((zipIdx encArc).comp harcs)
    exact cpoly_beq_nat (snd enc encEA).fst'.fst'.fst'
      (computableInPolyTime_FlowDAG_source.comp (hd.comp (fst enc encEA)))
  have hmap : ComputableInPolyTime
      (fun x => (((d x).arcs.zipIdx).filter fun ea => ea.1.1.1 == (d x).source).map
        fun ea => (g x).getD ea.2 0)
      enc (encList encNat) := by
    apply mapWithInput hfilt
    exact listGetDWithInput (hg.comp (fst enc encEA)) (snd enc encEA).snd' 0
  exact binary_sum.comp hmap

open ComputableInPolyTime in
private theorem computableInPolyTime_vertFlowSum {α : Type} {enc : α ↪ List Bool}
    {d : α → FlowDAG} {g : α → List ℕ} {v : α → ℕ}
    (hd : ComputableInPolyTime d enc encFlowDAG)
    (hg : ComputableInPolyTime g enc (encList encNat))
    (hv : ComputableInPolyTime v enc encNat) (isIn : Bool) :
    ComputableInPolyTime
      (fun x => (((d x).arcs.zipIdx).filter fun ea =>
          (if isIn then ea.1.1.2 else ea.1.1.1) == v x).map (fun ea => (g x).getD ea.2 0) |>.sum)
      enc encNat := by
  let encArc := encPair (encPair encNat encNat) encNat
  let encEA := encPair encArc encUnary
  have harcs := computableInPolyTime_FlowDAG_arcs.comp hd
  have hfilt : ComputableInPolyTime
      (fun x => ((d x).arcs.zipIdx).filter fun ea =>
          (if isIn then ea.1.1.2 else ea.1.1.1) == v x)
      enc (encList encEA) := by
    apply filterWithInput ((zipIdx encArc).comp harcs)
    cases isIn
    · exact cpoly_beq_nat (snd enc encEA).fst'.fst'.fst' (hv.comp (fst enc encEA))
    · exact cpoly_beq_nat (snd enc encEA).fst'.fst'.snd' (hv.comp (fst enc encEA))
  have hmap : ComputableInPolyTime
      (fun x => (((d x).arcs.zipIdx).filter fun ea =>
          (if isIn then ea.1.1.2 else ea.1.1.1) == v x).map fun ea => (g x).getD ea.2 0)
      enc (encList encNat) := by
    apply mapWithInput hfilt
    exact listGetDWithInput (hg.comp (fst enc encEA)) (snd enc encEA).snd' 0
  exact binary_sum.comp hmap

open ComputableInPolyTime in
private theorem computableInPolyTime_split124Check {α : Type} {enc : α ↪ List Bool}
    {d : α → FlowDAG} {f1 f2 f4 : α → List ℕ}
    (hd : ComputableInPolyTime d enc encFlowDAG)
    (hf1 : ComputableInPolyTime f1 enc (encList encNat))
    (hf2 : ComputableInPolyTime f2 enc (encList encNat))
    (hf4 : ComputableInPolyTime f4 enc (encList encNat)) :
    ComputableInPolyTime (fun x => split124Check (d x) (f1 x) (f2 x) (f4 x)) enc encBool := by
  let encArc := encPair (encPair encNat encNat) encNat
  let encEA := encPair encArc encUnary
  have harcs := computableInPolyTime_FlowDAG_arcs.comp hd
  have hm := (length_list encArc).comp harcs
  have hval := computableInPolyTime_FlowDAG_isValidBool.comp hd
  have hl1 := cpoly_beq_unary ((length_list encNat).comp hf1) hm
  have hl2 := cpoly_beq_unary ((length_list encNat).comp hf2) hm
  have hl4 := cpoly_beq_unary ((length_list encNat).comp hf4) hm
  have hsum : ComputableInPolyTime
      (fun x => ((d x).arcs.zipIdx).all fun ea =>
        (f1 x).getD ea.2 0 + 2 * (f2 x).getD ea.2 0 + 4 * (f4 x).getD ea.2 0 == ea.1.2)
      enc encBool := by
    apply allWithInput ((zipIdx encArc).comp harcs)
    have ha1 := listGetDWithInput (hf1.comp (fst enc encEA)) (snd enc encEA).snd' 0
    have ha2 := listGetDWithInput (hf2.comp (fst enc encEA)) (snd enc encEA).snd' 0
    have ha4 := listGetDWithInput (hf4.comp (fst enc encEA)) (snd enc encEA).snd' 0
    have ht2 := binary_mul' (.const 2) ha2
    have ht4 := binary_mul' (.const 4) ha4
    exact cpoly_beq_nat (binary_add' (binary_add' ha1 ht2) ht4) (snd enc encEA).fst'.snd'
  have hcons : ComputableInPolyTime
      (fun x => (List.range (d x).numVerts).all fun v =>
        (v == (d x).source) || (v == (d x).sink) ||
        ((((((d x).arcs.zipIdx).filter fun ea => ea.1.1.2 == v).map
            fun ea => (f1 x).getD ea.2 0).sum ==
          ((((d x).arcs.zipIdx).filter fun ea => ea.1.1.1 == v).map
            fun ea => (f1 x).getD ea.2 0).sum) &&
         (((((d x).arcs.zipIdx).filter fun ea => ea.1.1.2 == v).map
            fun ea => (f2 x).getD ea.2 0).sum ==
          ((((d x).arcs.zipIdx).filter fun ea => ea.1.1.1 == v).map
            fun ea => (f2 x).getD ea.2 0).sum) &&
         (((((d x).arcs.zipIdx).filter fun ea => ea.1.1.2 == v).map
            fun ea => (f4 x).getD ea.2 0).sum ==
          ((((d x).arcs.zipIdx).filter fun ea => ea.1.1.1 == v).map
            fun ea => (f4 x).getD ea.2 0).sum)))
      enc encBool := by
    apply allWithInput (range.comp (computableInPolyTime_FlowDAG_numVerts.comp hd))
    let encV := encPair enc encUnary
    have hvd := hd.comp (fst enc encUnary)
    have hvv : ComputableInPolyTime (fun p : α × ℕ => p.2) encV encNat :=
      unary_to_binary.comp (snd enc encUnary)
    have hvs := cpoly_beq_nat hvv (computableInPolyTime_FlowDAG_source.comp hvd)
    have hvt := cpoly_beq_nat hvv (computableInPolyTime_FlowDAG_sink.comp hvd)
    have hc1 := cpoly_beq_nat
      (computableInPolyTime_vertFlowSum hvd (hf1.comp (fst _ _)) hvv true)
      (computableInPolyTime_vertFlowSum hvd (hf1.comp (fst _ _)) hvv false)
    have hc2 := cpoly_beq_nat
      (computableInPolyTime_vertFlowSum hvd (hf2.comp (fst _ _)) hvv true)
      (computableInPolyTime_vertFlowSum hvd (hf2.comp (fst _ _)) hvv false)
    have hc4 := cpoly_beq_nat
      (computableInPolyTime_vertFlowSum hvd (hf4.comp (fst _ _)) hvv true)
      (computableInPolyTime_vertFlowSum hvd (hf4.comp (fst _ _)) hvv false)
    exact bool_or' (bool_or' hvs hvt) (bool_and' (bool_and' hc1 hc2) hc4)
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' hval hl1) hl2) hl4) hsum) hcons

private lemma list_zipIdx_filter_sum_eq_fin_sum (d : FlowDAG) (g : List ℕ)
    (P : ((ℕ × ℕ) × ℕ) → Bool) :
    (((d.arcs.zipIdx).filter fun ea => P ea.1).map fun ea => g.getD ea.2 0).sum =
      ∑ a : Fin d.arcs.length, if P d.arcs[a.val] then g.getD a.val 0 else 0 := by
  have h1 : d.arcs.zipIdx = List.ofFn (fun a : Fin d.arcs.length => (d.arcs[a.val], a.val)) := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp
  have hsum_map : ∀ {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ),
      ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
    intro α l p f
    induction l with
    | nil => simp
    | cons a l ih => cases h : p a <;> simp [h, ih]
  rw [h1, hsum_map, List.map_ofFn, List.sum_ofFn]
  rfl

private lemma outFlowSum_eq_fin_sum {d : FlowDAG} (hval : d.IsValid) (g : List ℕ) :
    outFlowSum d g = ∑ a ∈ (d.toStDAG hval).outArcs (d.toStDAG hval).s, g.getD a.val 0 := by
  unfold outFlowSum
  rw [list_zipIdx_filter_sum_eq_fin_sum d g (fun e => e.1.1 == d.source),
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, StDAG.mem_outArcs,
    Fin.ext_iff, FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val]

private lemma split124Check_eq_true_iff (d : FlowDAG) (f1 f2 f4 : List ℕ) :
    split124Check d f1 f2 f4 = true ↔
      ∃ h : d.IsValid, f1.length = d.arcs.length ∧ f2.length = d.arcs.length ∧
        f4.length = d.arcs.length ∧
        IsFlowSplit124 (d.toStDAG h) (d.toStFlow h)
          (fun a => f1.getD a.val 0) (fun a => f2.getD a.val 0) (fun a => f4.getD a.val 0) := by
  simp only [split124Check, Bool.and_eq_true, Bool.or_eq_true, FlowDAG.isValidBool_eq_true_iff,
    beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨hval, hl1⟩, hl2⟩, hl4⟩, hsum⟩, hcons⟩
    refine ⟨hval, hl1, hl2, hl4, ?_, ?_, ?_, ?_⟩
    · intro v hvs hvt
      have hv := hcons v.val v.2
      have hvs' : v.val ≠ d.source := fun h =>
        hvs (Fin.ext (by simpa [FlowDAG.toStDAG_s_val] using h))
      have hvt' : v.val ≠ d.sink := fun h =>
        hvt (Fin.ext (by simpa [FlowDAG.toStDAG_t_val] using h))
      simp only [hvs', hvt', false_or] at hv
      have h1 := hv.1.1
      rw [list_zipIdx_filter_sum_eq_fin_sum d f1 (fun e => e.1.2 == v.val),
        list_zipIdx_filter_sum_eq_fin_sum d f1 (fun e => e.1.1 == v.val)] at h1
      simpa only [← Finset.sum_filter, show (Finset.univ.filter fun a : Fin d.arcs.length =>
          (d.arcs[a.val].1.2 == v.val) = true) = (d.toStDAG hval).inArcs v by
          ext a; simp [StDAG.mem_inArcs, Fin.ext_iff, FlowDAG.toStDAG_tgt_val],
        show (Finset.univ.filter fun a : Fin d.arcs.length =>
          (d.arcs[a.val].1.1 == v.val) = true) = (d.toStDAG hval).outArcs v by
          ext a; simp [StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val]] using h1
    · intro v hvs hvt
      have hv := hcons v.val v.2
      have hvs' : v.val ≠ d.source := fun h =>
        hvs (Fin.ext (by simpa [FlowDAG.toStDAG_s_val] using h))
      have hvt' : v.val ≠ d.sink := fun h =>
        hvt (Fin.ext (by simpa [FlowDAG.toStDAG_t_val] using h))
      simp only [hvs', hvt', false_or] at hv
      have h2 := hv.1.2
      rw [list_zipIdx_filter_sum_eq_fin_sum d f2 (fun e => e.1.2 == v.val),
        list_zipIdx_filter_sum_eq_fin_sum d f2 (fun e => e.1.1 == v.val)] at h2
      simpa only [← Finset.sum_filter, show (Finset.univ.filter fun a : Fin d.arcs.length =>
          (d.arcs[a.val].1.2 == v.val) = true) = (d.toStDAG hval).inArcs v by
          ext a; simp [StDAG.mem_inArcs, Fin.ext_iff, FlowDAG.toStDAG_tgt_val],
        show (Finset.univ.filter fun a : Fin d.arcs.length =>
          (d.arcs[a.val].1.1 == v.val) = true) = (d.toStDAG hval).outArcs v by
          ext a; simp [StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val]] using h2
    · intro v hvs hvt
      have hv := hcons v.val v.2
      have hvs' : v.val ≠ d.source := fun h =>
        hvs (Fin.ext (by simpa [FlowDAG.toStDAG_s_val] using h))
      have hvt' : v.val ≠ d.sink := fun h =>
        hvt (Fin.ext (by simpa [FlowDAG.toStDAG_t_val] using h))
      simp only [hvs', hvt', false_or] at hv
      have h4 := hv.2
      rw [list_zipIdx_filter_sum_eq_fin_sum d f4 (fun e => e.1.2 == v.val),
        list_zipIdx_filter_sum_eq_fin_sum d f4 (fun e => e.1.1 == v.val)] at h4
      simpa only [← Finset.sum_filter, show (Finset.univ.filter fun a : Fin d.arcs.length =>
          (d.arcs[a.val].1.2 == v.val) = true) = (d.toStDAG hval).inArcs v by
          ext a; simp [StDAG.mem_inArcs, Fin.ext_iff, FlowDAG.toStDAG_tgt_val],
        show (Finset.univ.filter fun a : Fin d.arcs.length =>
          (d.arcs[a.val].1.1 == v.val) = true) = (d.toStDAG hval).outArcs v by
          ext a; simp [StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val]] using h4
    · intro a
      have hmem : (d.arcs[a.val], a.val) ∈ d.arcs.zipIdx := by
        rw [List.mem_iff_getElem]; exact ⟨a.val, by simp, by simp⟩
      rw [FlowDAG.toStFlow_val]
      exact (hsum _ hmem).symm
  · rintro ⟨hval, hl1, hl2, hl4, hc1, hc2, hc4, hsum⟩
    refine ⟨⟨⟨⟨⟨hval, hl1⟩, hl2⟩, hl4⟩, ?_⟩, ?_⟩
    · intro ea hea
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hea
      simp only [List.length_zipIdx] at hi
      simp only [List.getElem_zipIdx, Nat.zero_add]
      have hs := hsum ⟨i, hi⟩
      rw [FlowDAG.toStFlow_val] at hs
      exact hs.symm
    · intro v hv
      by_cases hvs : v = d.source
      · exact Or.inl (Or.inl hvs)
      · by_cases hvt : v = d.sink
        · exact Or.inl (Or.inr hvt)
        · right
          let vf : Fin d.numVerts := ⟨v, hv⟩
          have hvs' : vf ≠ (d.toStDAG hval).s := fun h =>
            hvs (by simpa [vf, FlowDAG.toStDAG_s_val] using congrArg Fin.val h)
          have hvt' : vf ≠ (d.toStDAG hval).t := fun h =>
            hvt (by simpa [vf, FlowDAG.toStDAG_t_val] using congrArg Fin.val h)
          have hconv : ∀ g : List ℕ,
              (∑ a ∈ (d.toStDAG hval).inArcs vf, g.getD a.val 0 =
                ∑ a ∈ (d.toStDAG hval).outArcs vf, g.getD a.val 0) →
              (((d.arcs.zipIdx).filter fun ea => ea.1.1.2 == v).map
                  fun ea => g.getD ea.2 0).sum =
                (((d.arcs.zipIdx).filter fun ea => ea.1.1.1 == v).map
                  fun ea => g.getD ea.2 0).sum := by
            intro g hg
            rw [list_zipIdx_filter_sum_eq_fin_sum d g (fun e => e.1.2 == v),
              list_zipIdx_filter_sum_eq_fin_sum d g (fun e => e.1.1 == v),
              ← Finset.sum_filter, ← Finset.sum_filter]
            simpa only [show (Finset.univ.filter fun a : Fin d.arcs.length =>
                (d.arcs[a.val].1.2 == v) = true) = (d.toStDAG hval).inArcs vf by
                ext a; simp [vf, StDAG.mem_inArcs, Fin.ext_iff, FlowDAG.toStDAG_tgt_val],
              show (Finset.univ.filter fun a : Fin d.arcs.length =>
                (d.arcs[a.val].1.1 == v) = true) = (d.toStDAG hval).outArcs vf by
                ext a; simp [vf, StDAG.mem_outArcs, Fin.ext_iff, FlowDAG.toStDAG_src_val]] using hg
          exact ⟨⟨hconv f1 (hc1 vf hvs' hvt'), hconv f2 (hc2 vf hvs' hvt')⟩,
            hconv f4 (hc4 vf hvs' hvt')⟩

private lemma length_encNat_le_encFlowDAG (d : FlowDAG) (a : (ℕ × ℕ) × ℕ) (ha : a ∈ d.arcs) :
    (encNat a.2).length ≤ (encFlowDAG d).length := by
  have h1 : (encNat a.2).length ≤ (encPair (encPair encNat encNat) encNat a).length := by
    simp only [encPair_apply, List.length_append, length_frame]; omega
  have h2 : (encPair (encPair encNat encNat) encNat a).length ≤
      (encList (encPair (encPair encNat encNat) encNat) d.arcs).length :=
    SizedListEncoding.length_elem_le _ a ha
  have h3 : (encList (encPair (encPair encNat encNat) encNat) d.arcs).length ≤
      (encFlowDAG d).length := by
    simp only [encFlowDAG_apply, encPair_apply, List.length_append, length_frame]; omega
  omega

private lemma length_arcs_le_encFlowDAG (d : FlowDAG) : d.arcs.length ≤ (encFlowDAG d).length := by
  have h1 : d.arcs.length ≤
      (encList (encPair (encPair encNat encNat) encNat) d.arcs).length :=
    SizedListEncoding.length_le
      (encA := encPair (encPair encNat encNat) encNat)
      (encL := encList (encPair (encPair encNat encNat) encNat)) d.arcs
  have h2 : (encList (encPair (encPair encNat encNat) encNat) d.arcs).length ≤
      (encFlowDAG d).length := by
    simp only [encFlowDAG_apply, encPair_apply, List.length_append, length_frame]; omega
  omega

private lemma length_encList_split_le (d : FlowDAG) (g : Fin d.arcs.length → ℕ)
    (hgle : ∀ a, g a ≤ d.arcs[a.val].2) :
    (encList encNat (List.ofFn g)).length ≤
      2 * (encFlowDAG d).length ^ 2 + (encFlowDAG d).length := by
  have hbd := length_encList_le encNat (List.ofFn g) (b := (encFlowDAG d).length) fun v hv => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hv
    have hs : (encNat (g a)).length ≤ (encNat d.arcs[a.val].2).length := by
      simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hgle a)
    exact hs.trans (length_encNat_le_encFlowDAG d _ (List.getElem_mem a.2))
  have hm := length_arcs_le_encFlowDAG d
  rw [List.length_ofFn] at hbd
  nlinarith

/-- `UKFD {1, 2, 4}` belongs to `NP` (even under the binary-`k` encoding `encKFD`). -/
theorem UKFD_124_mem_NP : UKFD {1, 2, 4} ∈ NP encKFD := by
  let dec := Decoder.pair (Decoder.list .nat) (Decoder.pair (Decoder.list .nat) (Decoder.list .nat))
  let check : KFDInstance × (List ℕ × (List ℕ × List ℕ)) → Bool := fun p =>
    !(p.1.k == 0) &&
    split124Check p.1.dag p.2.1 p.2.2.1 p.2.2.2 &&
    (outFlowSum p.1.dag p.2.1 + outFlowSum p.1.dag p.2.2.1 + outFlowSum p.1.dag p.2.2.2 == p.1.k)
  have hchk : ComputableInPolyTime check
      (encPair encKFD (encPair (encList encNat) (encPair (encList encNat) (encList encNat))))
      encBool := by
    open ComputableInPolyTime in
    have hx := fst encKFD (encPair (encList encNat) (encPair (encList encNat) (encList encNat)))
    have hw := snd encKFD (encPair (encList encNat) (encPair (encList encNat) (encList encNat)))
    have hdag := computableInPolyTime_KFD_dag.comp hx
    have hk := computableInPolyTime_KFD_k.comp hx
    have hf1 := hw.fst'
    have hf2 := hw.snd'.fst'
    have hf4 := hw.snd'.snd'
    have hpos := bool_not.comp (cpoly_beq_nat hk (.const 0))
    have hsp := computableInPolyTime_split124Check hdag hf1 hf2 hf4
    have htot := cpoly_beq_nat
      (binary_add' (binary_add' (computableInPolyTime_outFlowSum hdag hf1)
        (computableInPolyTime_outFlowSum hdag hf2))
        (computableInPolyTime_outFlowSum hdag hf4)) hk
    exact bool_and' (bool_and' hpos hsp) htot
  refine mem_NP_of_check dec (p := 12 * Polynomial.X ^ 2 + 6 * Polynomial.X + 10) hchk ?_ ?_
  · intro x ⟨f1, f2, f4⟩ h
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      split124Check_eq_true_iff, beq_iff_eq] at h
    rcases h with ⟨⟨hk0, ⟨hval, _, _, _, hsp⟩⟩, htot⟩
    rw [outFlowSum_eq_fin_sum hval, outFlowSum_eq_fin_sum hval, outFlowSum_eq_fin_sum hval] at htot
    exact ⟨hval, Nat.pos_of_ne_zero hk0, hasWeightRestrictedFlowDecomp_124_iff_split.2
      ⟨_, _, _, hsp, htot⟩⟩
  · rintro x ⟨hval, hkpos, hdec⟩
    obtain ⟨f1, f2, f4, hsp, htot⟩ := hasWeightRestrictedFlowDecomp_124_iff_split.1 hdec
    refine ⟨(List.ofFn f1, (List.ofFn f2, List.ofFn f4)), ?_, ?_⟩
    · simp only [check, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
        split124Check_eq_true_iff, beq_iff_eq]
      have hget : ∀ (g : Fin x.dag.arcs.length → ℕ) (a : Fin x.dag.arcs.length),
          (List.ofFn g).getD a.val 0 = g a := fun g a => by
        rw [List.getD_eq_getElem _ _ (by simp [a.2])]; simp
      refine ⟨⟨hkpos.ne', hval, by simp, by simp, by simp, ?_⟩, ?_⟩
      · simpa only [hget] using hsp
      · rw [outFlowSum_eq_fin_sum hval, outFlowSum_eq_fin_sum hval, outFlowSum_eq_fin_sum hval]
        simpa only [hget] using htot
    · have hle1 : ∀ a, f1 a ≤ x.dag.arcs[a.val].2 := fun a => by
        have := hsp.2.2.2 a; rw [FlowDAG.toStFlow_val] at this; omega
      have hle2 : ∀ a, f2 a ≤ x.dag.arcs[a.val].2 := fun a => by
        have := hsp.2.2.2 a; rw [FlowDAG.toStFlow_val] at this; omega
      have hle4 : ∀ a, f4 a ≤ x.dag.arcs[a.val].2 := fun a => by
        have := hsp.2.2.2 a; rw [FlowDAG.toStFlow_val] at this; omega
      have hb1 := length_encList_split_le x.dag f1 hle1
      have hb2 := length_encList_split_le x.dag f2 hle2
      have hb4 := length_encList_split_le x.dag f4 hle4
      have hd_le : (encFlowDAG x.dag).length ≤ (encKFD x).length := by
        simp only [encKFD_apply, encPair_apply, List.length_append, length_frame]; omega
      simp only [encPair_apply, List.length_append, length_frame,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
        Polynomial.eval_X]
      nlinarith

/-- `UKFD {1, 2, 4}` belongs to `NP` under the unary-`k` encoding `encKFDUnary`. -/
theorem UKFD_124_mem_NP_unary : UKFD {1, 2, 4} ∈ NP encKFDUnary := by
  have hred : PolyTimeReducible encKFDUnary encKFD (UKFD {1, 2, 4}) (UKFD {1, 2, 4}) :=
    ⟨id, computableInPolyTime_KFD_mk computableInPolyTime_KFDUnary_dag
      (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_KFDUnary_k),
      fun _ => Iff.rfl⟩
  exact hred.mem_NP UKFD_124_mem_NP

/-- `UKFR {1, 2, 4}` belongs to `NP`. -/
theorem UKFR_124_mem_NP : UKFR {1, 2, 4} ∈ NP encUKFR := by
  let dec := Decoder.pair (Decoder.list .nat) (Decoder.pair (Decoder.list .nat) (Decoder.list .nat))
  let check : UKFRInstance × (List ℕ × (List ℕ × List ℕ)) → Bool := fun p =>
    !(p.1.weights.isEmpty) &&
    (p.1.weights.all fun w => (w == 1) || (w == 2) || (w == 4)) &&
    split124Check p.1.dag p.2.1 p.2.2.1 p.2.2.2 &&
    (outFlowSum p.1.dag p.2.1 == (p.1.weights.filter fun w => w == 1).length) &&
    (outFlowSum p.1.dag p.2.2.1 == (p.1.weights.filter fun w => w == 2).length) &&
    (outFlowSum p.1.dag p.2.2.2 == (p.1.weights.filter fun w => w == 4).length)
  have hchk : ComputableInPolyTime check
      (encPair encUKFR (encPair (encList encNat) (encPair (encList encNat) (encList encNat))))
      encBool := by
    open ComputableInPolyTime in
    let encIn :=
      encPair encUKFR (encPair (encList encNat) (encPair (encList encNat) (encList encNat)))
    have hx := fst encUKFR (encPair (encList encNat) (encPair (encList encNat) (encList encNat)))
    have hw := snd encUKFR (encPair (encList encNat) (encPair (encList encNat) (encList encNat)))
    have hdag := computableInPolyTime_UKFR_dag.comp hx
    have hws := computableInPolyTime_UKFR_weights.comp hx
    have hf1 := hw.fst'
    have hf2 := hw.snd'.fst'
    have hf4 := hw.snd'.snd'
    have hne := bool_not.comp ((listIsEmpty' encNat).comp hws)
    have hmem124 : ComputableInPolyTime
        (fun p : UKFRInstance × (List ℕ × (List ℕ × List ℕ)) =>
          p.1.weights.all fun w => (w == 1) || (w == 2) || (w == 4))
        encIn encBool := by
      apply allWithInput hws
      have h2 := snd encIn encNat
      exact bool_or' (bool_or' (cpoly_beq_nat h2 (.const 1)) (cpoly_beq_nat h2 (.const 2)))
        (cpoly_beq_nat h2 (.const 4))
    have hsp := computableInPolyTime_split124Check hdag hf1 hf2 hf4
    have hcnt : ∀ c : ℕ, ComputableInPolyTime
        (fun p : UKFRInstance × (List ℕ × (List ℕ × List ℕ)) =>
          (p.1.weights.filter fun w => w == c).length) encIn encNat := fun c =>
      unary_to_binary.comp ((length_list encNat).comp
        (filterWithInput hws (cpoly_beq_nat (snd encIn encNat) (.const c))))
    have hc1 := cpoly_beq_nat (computableInPolyTime_outFlowSum hdag hf1) (hcnt 1)
    have hc2 := cpoly_beq_nat (computableInPolyTime_outFlowSum hdag hf2) (hcnt 2)
    have hc4 := cpoly_beq_nat (computableInPolyTime_outFlowSum hdag hf4) (hcnt 4)
    exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' hne hmem124) hsp) hc1) hc2) hc4
  have hcount_eq : ∀ (l : List ℕ) (c : ℕ), (l.filter fun w => w == c).length = l.count c := by
    intro l c; rw [List.count_eq_length_filter]
  refine mem_NP_of_check dec (p := 12 * Polynomial.X ^ 2 + 6 * Polynomial.X + 10) hchk ?_ ?_
  · intro x ⟨f1, f2, f4⟩ h
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, Bool.or_eq_true, beq_iff_eq, split124Check_eq_true_iff, hcount_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hne, hall⟩, ⟨hval, _, _, _, hsp⟩⟩, hc1⟩, hc2⟩, hc4⟩
    have hws : ∀ w ∈ x.weights, w ∈ ({1, 2, 4} : Set ℕ) := by
      intro w hw
      have := hall w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [outFlowSum_eq_fin_sum hval] at hc1 hc2 hc4
    exact ⟨hval, List.length_pos_of_ne_nil hne, hws,
      (hasPrescribedWeightFlowDecomp_124_iff_split hws).2 ⟨_, _, _, hsp, hc1, hc2, hc4⟩⟩
  · rintro x ⟨hval, hpos, hws, hdec⟩
    obtain ⟨f1, f2, f4, hsp, ht1, ht2, ht4⟩ :=
      (hasPrescribedWeightFlowDecomp_124_iff_split hws).1 hdec
    refine ⟨(List.ofFn f1, (List.ofFn f2, List.ofFn f4)), ?_, ?_⟩
    · simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true, Bool.or_eq_true, beq_iff_eq, split124Check_eq_true_iff, hcount_eq]
      have hget : ∀ (g : Fin x.dag.arcs.length → ℕ) (a : Fin x.dag.arcs.length),
          (List.ofFn g).getD a.val 0 = g a := fun g a => by
        rw [List.getD_eq_getElem _ _ (by simp [a.2])]; simp
      refine ⟨⟨⟨⟨⟨List.ne_nil_of_length_pos hpos, fun w hw => ?_⟩,
        hval, by simp, by simp, by simp, by simpa only [hget] using hsp⟩,
        by rw [outFlowSum_eq_fin_sum hval]; simpa only [hget] using ht1⟩,
        by rw [outFlowSum_eq_fin_sum hval]; simpa only [hget] using ht2⟩,
        by rw [outFlowSum_eq_fin_sum hval]; simpa only [hget] using ht4⟩
      have := hws w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; tauto
    · have hle1 : ∀ a, f1 a ≤ x.dag.arcs[a.val].2 := fun a => by
        have := hsp.2.2.2 a; rw [FlowDAG.toStFlow_val] at this; omega
      have hle2 : ∀ a, f2 a ≤ x.dag.arcs[a.val].2 := fun a => by
        have := hsp.2.2.2 a; rw [FlowDAG.toStFlow_val] at this; omega
      have hle4 : ∀ a, f4 a ≤ x.dag.arcs[a.val].2 := fun a => by
        have := hsp.2.2.2 a; rw [FlowDAG.toStFlow_val] at this; omega
      have hb1 := length_encList_split_le x.dag f1 hle1
      have hb2 := length_encList_split_le x.dag f2 hle2
      have hb4 := length_encList_split_le x.dag f4 hle4
      have hd_le : (encFlowDAG x.dag).length ≤ (encUKFR x).length := by
        simp only [encUKFR_apply, encPair_apply, List.length_append, length_frame]; omega
      simp only [encPair_apply, List.length_append, length_frame,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
        Polynomial.eval_X]
      nlinarith

/-! ### NP membership for `KFD` (`k`-Flow Decomposition) -/

private def kfdCheck (p : KFDInstance × (List (List ℕ) × List ℕ)) : Bool :=
  let d := p.1.dag
  let paths := p.2.1
  let ws := p.2.2
  d.isValidBool &&
  !(p.1.k == 0) &&
  !(paths.isEmpty) &&
  (paths.length == ws.length) &&
  decide (paths.length ≤ p.1.k) &&
  (ws.all fun w => !(w == 0)) &&
  (paths.all fun path =>
    !(path.isEmpty) &&
    (path.all fun e => decide (e < d.arcs.length)) &&
    ((d.arcs.getD (path.headD 0) ((0, 0), 0)).1.1 == d.source) &&
    ((d.arcs.getD (path.getD (path.length - 1) 0) ((0, 0), 0)).1.2 == d.sink) &&
    ((path.zip path.tail).all fun pr =>
      (d.arcs.getD pr.1 ((0, 0), 0)).1.2 == (d.arcs.getD pr.2 ((0, 0), 0)).1.1)) &&
  ((d.arcs.zipIdx).all fun ea =>
    (((paths.zip ws).filter fun pw => decide (ea.2 ∈ pw.1)).map Prod.snd).sum == ea.1.2)

open ComputableInPolyTime in
private theorem computableInPolyTime_kfdCheck :
    ComputableInPolyTime kfdCheck
      (encPair encKFD (encPair (encList (encList encNat)) (encList encNat))) encBool := by
  let encArc := encPair (encPair encNat encNat) encNat
  let encIn := encPair encKFD (encPair (encList (encList encNat)) (encList encNat))
  have h1 : ComputableInPolyTime
      (fun p : KFDInstance × (List (List ℕ) × List ℕ) => p.1) encIn encKFD := fst _ _
  have h2 : ComputableInPolyTime
      (fun p : KFDInstance × (List (List ℕ) × List ℕ) => p.2) encIn
      (encPair (encList (encList encNat)) (encList encNat)) := snd _ _
  have hdag := computableInPolyTime_KFD_dag.comp h1
  have hk := computableInPolyTime_KFD_k.comp h1
  have harcs := computableInPolyTime_FlowDAG_arcs.comp hdag
  have hpaths := h2.fst'
  have hws := h2.snd'
  have hval := computableInPolyTime_FlowDAG_isValidBool.comp hdag
  have hkpos := bool_not.comp (cpoly_beq_nat hk (.const 0))
  have hne := bool_not.comp ((listIsEmpty' (encList encNat)).comp hpaths)
  have hlen := cpoly_beq_unary ((length_list (encList encNat)).comp hpaths)
    ((length_list encNat).comp hws)
  have hle : ComputableInPolyTime
      (fun p : KFDInstance × (List (List ℕ) × List ℕ) => decide (p.2.1.length ≤ p.1.k))
      encIn encBool :=
    binary_le' (unary_to_binary.comp ((length_list (encList encNat)).comp hpaths)) hk
  have hpos : ComputableInPolyTime
      (fun p : KFDInstance × (List (List ℕ) × List ℕ) => p.2.2.all fun w => !(w == 0))
      encIn encBool :=
    allWithInput hws (bool_not.comp (cpoly_beq_nat (snd _ encNat) (.const 0)))
  have hpathChk : ComputableInPolyTime
      (fun p : KFDInstance × (List (List ℕ) × List ℕ) =>
        p.2.1.all fun path =>
          !path.isEmpty &&
          (path.all fun e => decide (e < p.1.dag.arcs.length)) &&
          ((p.1.dag.arcs.getD (path.headD 0) ((0, 0), 0)).1.1 == p.1.dag.source) &&
          ((p.1.dag.arcs.getD (path.getD (path.length - 1) 0) ((0, 0), 0)).1.2 == p.1.dag.sink) &&
          ((path.zip path.tail).all fun pr =>
            (p.1.dag.arcs.getD pr.1 ((0, 0), 0)).1.2 ==
              (p.1.dag.arcs.getD pr.2 ((0, 0), 0)).1.1))
      encIn encBool := by
    let encQ := encPair encIn (encList encNat)
    apply allWithInput hpaths
    have hq1 : ComputableInPolyTime
        (fun q : (KFDInstance × (List (List ℕ) × List ℕ)) × List ℕ => q.1) encQ encIn := fst _ _
    have hq2 : ComputableInPolyTime
        (fun q : (KFDInstance × (List (List ℕ) × List ℕ)) × List ℕ => q.2) encQ
        (encList encNat) := snd _ _
    have hqdag := hdag.comp hq1
    have hqarcs := harcs.comp hq1
    have hpne := bool_not.comp ((listIsEmpty' encNat).comp hq2)
    have hpbd : ComputableInPolyTime
        (fun q : (KFDInstance × (List (List ℕ) × List ℕ)) × List ℕ =>
          q.2.all fun e => decide (e < q.1.1.dag.arcs.length))
        encQ encBool := by
      apply allWithInput hq2
      exact binary_lt' (snd _ _)
        (unary_to_binary.comp ((length_list encArc).comp (hqarcs.comp (fst _ _))))
    have hhd : ComputableInPolyTime
        (fun q : (KFDInstance × (List (List ℕ) × List ℕ)) × List ℕ =>
          (q.1.1.dag.arcs.getD (q.2.headD 0) ((0, 0), 0)).1.1 == q.1.1.dag.source)
        encQ encBool := by
      have ha := listGetD_binary (encA := encArc) ((0, 0), 0) hqarcs
        (listHeadDWithInput hq2 (.const 0))
      exact cpoly_beq_nat ha.fst'.fst' (computableInPolyTime_FlowDAG_source.comp hqdag)
    have hlast : ComputableInPolyTime
        (fun q : (KFDInstance × (List (List ℕ) × List ℕ)) × List ℕ =>
          (q.1.1.dag.arcs.getD (q.2.getD (q.2.length - 1) 0) ((0, 0), 0)).1.2 == q.1.1.dag.sink)
        encQ encBool := by
      have hposIdx := unary_sub.comp (((length_list encNat).comp hq2).prod (.const 1))
      have ha := listGetD_binary (encA := encArc) ((0, 0), 0) hqarcs
        (listGetDWithInput hq2 hposIdx 0)
      exact cpoly_beq_nat ha.fst'.snd' (computableInPolyTime_FlowDAG_sink.comp hqdag)
    have hchain : ComputableInPolyTime
        (fun q : (KFDInstance × (List (List ℕ) × List ℕ)) × List ℕ =>
          (q.2.zip q.2.tail).all fun pr =>
            (q.1.1.dag.arcs.getD pr.1 ((0, 0), 0)).1.2 ==
              (q.1.1.dag.arcs.getD pr.2 ((0, 0), 0)).1.1)
        encQ encBool := by
      have hzip := (zip encNat encNat).comp (hq2.prod ((listTail encNat).comp hq2))
      apply allWithInput hzip
      have hra := hqarcs.comp (fst encQ (encPair encNat encNat))
      have ha1 := listGetD_binary (encA := encArc) ((0, 0), 0) hra
        (snd encQ (encPair encNat encNat)).fst'
      have ha2 := listGetD_binary (encA := encArc) ((0, 0), 0) hra
        (snd encQ (encPair encNat encNat)).snd'
      exact cpoly_beq_nat ha1.fst'.snd' ha2.fst'.fst'
    exact bool_and' (bool_and' (bool_and' (bool_and' hpne hpbd) hhd) hlast) hchain
  have hflowChk : ComputableInPolyTime
      (fun p : KFDInstance × (List (List ℕ) × List ℕ) =>
        (p.1.dag.arcs.zipIdx).all fun ea =>
          (((p.2.1.zip p.2.2).filter fun pw => decide (ea.2 ∈ pw.1)).map Prod.snd).sum ==
            ea.1.2)
      encIn encBool := by
    let encEA := encPair encArc encUnary
    let encQ := encPair encIn encEA
    apply allWithInput ((zipIdx encArc).comp harcs)
    have hq1 : ComputableInPolyTime
        (fun q : (KFDInstance × (List (List ℕ) × List ℕ)) × (((ℕ × ℕ) × ℕ) × ℕ) => q.1)
        encQ encIn := fst _ _
    have hq2 : ComputableInPolyTime
        (fun q : (KFDInstance × (List (List ℕ) × List ℕ)) × (((ℕ × ℕ) × ℕ) × ℕ) => q.2)
        encQ encEA := snd _ _
    have hpw := (zip (encList encNat) encNat).comp ((hpaths.comp hq1).prod (hws.comp hq1))
    have hfilt : ComputableInPolyTime
        (fun q : (KFDInstance × (List (List ℕ) × List ℕ)) × (((ℕ × ℕ) × ℕ) × ℕ) =>
          (q.1.2.1.zip q.1.2.2).filter fun pw => decide (q.2.2 ∈ pw.1))
        encQ (encList (encPair (encList encNat) encNat)) := by
      apply filterWithInput hpw
      exact decide_mem (snd _ _).fst' (unary_to_binary.comp (hq2.snd'.comp (fst _ _)))
    have hsum := binary_sum.comp ((map (snd (encList encNat) encNat)).comp hfilt)
    exact cpoly_beq_nat hsum hq2.fst'.snd'
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (bool_and' hval hkpos) hne) hlen) hle) hpos) hpathChk) hflowChk

private lemma list_filter_zip_sum_eq_fin_sum {k : ℕ} (P : Fin k → List ℕ) (w : Fin k → ℕ)
    (e : ℕ) :
    ((((List.ofFn P).zip (List.ofFn w)).filter fun pw => decide (e ∈ pw.1)).map Prod.snd).sum =
      ∑ j : Fin k, if e ∈ P j then w j else 0 := by
  have hzip : (List.ofFn P).zip (List.ofFn w) = List.ofFn (fun j : Fin k => (P j, w j)) := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂; simp
  have hsum_map : ∀ {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ),
      ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
    intro α l p f
    induction l with
    | nil => simp
    | cons a l ih => cases h : p a <;> simp [h, ih]
  rw [hzip, hsum_map, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => by by_cases hm : e ∈ P j <;> simp [hm]

/-- **`$k$-Flow Decomposition` (`KFD`) belongs to `NP`**. -/
theorem KFD_mem_NP : KFD ∈ NP encKFD := by
  let dec := Decoder.pair (Decoder.list (Decoder.list .nat)) (Decoder.list .nat)
  refine mem_NP_of_check dec
    (p := 12 * Polynomial.X ^ 3 + 12 * Polynomial.X ^ 2 + 10 * Polynomial.X + 10)
    computableInPolyTime_kfdCheck ?_ ?_
  · intro x ⟨paths, ws⟩ hchk
    simp only [kfdCheck, Bool.and_eq_true, FlowDAG.isValidBool_eq_true_iff, Bool.not_eq_true',
      beq_eq_false_iff_ne, List.isEmpty_eq_false_iff, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hval, hk0⟩, hne⟩, hlen⟩, hle⟩, hpos⟩, hpaths⟩, hflow⟩
    have hP_ex : ∀ j : Fin paths.length,
        ∃ p : StPath (x.dag.toStDAG hval), p.arcs.map Fin.val = paths[j.val] := by
      intro j
      obtain ⟨⟨⟨⟨hpne, hpbd⟩, hphd⟩, hplast⟩, hpch⟩ := hpaths _ (List.getElem_mem j.2)
      have hlen_p : 0 < paths[j.val].length := List.length_pos_of_ne_nil hpne
      let arcsFin : List (Fin x.dag.arcs.length) :=
        paths[j.val].attach.map fun e => ⟨e.1, hpbd e.1 e.2⟩
      have hlen_eq : arcsFin.length = paths[j.val].length := by simp [arcsFin]
      have hget_fin : ∀ (i : ℕ) (hi : i < arcsFin.length),
          (arcsFin[i]'hi).val = paths[j.val][i]'(hlen_eq ▸ hi) := fun i hi => by simp [arcsFin]
      have hmap_eq : arcsFin.map Fin.val = paths[j.val] :=
        List.ext_getElem (by simp [hlen_eq]) fun i hi _ => by
          rw [List.getElem_map]; exact hget_fin i (by simpa only [List.length_map] using hi)
      have harcs_ne : arcsFin ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hhead_val : (arcsFin.head harcs_ne).val = paths[j.val].headD 0 := by
        rw [List.head_eq_getElem_zero, hget_fin 0 (by omega), List.headD_eq_head?_getD,
          List.head?_eq_getElem?, List.getElem?_eq_getElem hlen_p]; rfl
      have hlast_val : (arcsFin.getLast harcs_ne).val =
          paths[j.val].getD (paths[j.val].length - 1) 0 := by
        rw [List.getLast_eq_getElem, hget_fin (arcsFin.length - 1) (by omega),
          List.getD_eq_getElem _ _ (by omega)]; simp [hlen_eq]
      refine ⟨⟨arcsFin, harcs_ne, ?_, ?_, ?_⟩, hmap_eq⟩
      · apply Fin.ext
        rw [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val]
        have hlt : paths[j.val].headD 0 < x.dag.arcs.length :=
          hhead_val ▸ (arcsFin.head harcs_ne).2
        have heq : x.dag.arcs[(arcsFin.head harcs_ne).val] =
            x.dag.arcs[paths[j.val].headD 0]'hlt := by congr 1
        rw [heq, ← List.getD_eq_getElem _ ((0, 0), 0) hlt]; exact hphd
      · apply Fin.ext
        rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val]
        have hlt : paths[j.val].getD (paths[j.val].length - 1) 0 < x.dag.arcs.length :=
          hlast_val ▸ (arcsFin.getLast harcs_ne).2
        have heq : x.dag.arcs[(arcsFin.getLast harcs_ne).val] =
            x.dag.arcs[paths[j.val].getD (paths[j.val].length - 1) 0]'hlt := by congr 1
        rw [heq, ← List.getD_eq_getElem _ ((0, 0), 0) hlt]; exact hplast
      · rw [List.isChain_iff_getElem]
        intro i hi
        have hi' : i + 1 < paths[j.val].length := by omega
        have hzip_mem : (paths[j.val][i], paths[j.val][i + 1]) ∈
            paths[j.val].zip paths[j.val].tail := by
          rw [List.mem_iff_getElem]
          exact ⟨i, by simp; omega, by simp [List.getElem_zip, List.getElem_tail]⟩
        have hpr := hpch _ hzip_mem
        have hv1 := hget_fin i (by omega)
        have hv2 := hget_fin (i + 1) hi
        have hlt1 : paths[j.val][i] < x.dag.arcs.length := hv1 ▸ (arcsFin[i]'(by omega)).2
        have hlt2 : paths[j.val][i + 1] < x.dag.arcs.length := hv2 ▸ (arcsFin[i + 1]'hi).2
        rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2] at hpr
        apply Fin.ext
        rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val]
        simpa [hv1, hv2] using hpr
    choose P hP using hP_ex
    refine ⟨hval, Nat.pos_of_ne_zero hk0, paths.length, hle, P, fun j => ws[j.val]'(by omega),
      fun j => Nat.pos_of_ne_zero (hpos _ (List.getElem_mem (by omega))), fun a => ?_⟩
    have hmem_ea : (x.dag.arcs[a.val], a.val) ∈ x.dag.arcs.zipIdx := by
      rw [List.mem_iff_getElem]; exact ⟨a.val, by simp, by simp⟩
    have hfl := hflow _ hmem_ea
    have hpaths_eq : paths = List.ofFn (fun j : Fin paths.length => (P j).arcs.map Fin.val) :=
      List.ext_getElem (by simp) fun i hi _ => by simp [hP ⟨i, hi⟩]
    have hws_eq : ws = List.ofFn (fun j : Fin paths.length => ws[j.val]'(by omega)) :=
      List.ext_getElem (by simp [hlen]) fun i hi _ => by simp
    rw [hpaths_eq, hws_eq, list_filter_zip_sum_eq_fin_sum] at hfl
    rw [FlowDAG.toStFlow_val, ← hfl]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : a.val ∈ (P j).arcs.map Fin.val ↔ a ∈ (P j).arcs :=
      ⟨fun h => by obtain ⟨b, hb, hba⟩ := List.mem_map.1 h; exact (Fin.ext hba) ▸ hb,
       fun h => List.mem_map.2 ⟨a, h, rfl⟩⟩
    simp [hiff]
  · rintro x ⟨hval, hkpos, k0, hk0_le, P0, w0, hdec0⟩
    -- Shrink decomposition size to `k' ≤ min x.k x.dag.arcs.length`.
    have hex_small : ∃ k' ≤ min x.k x.dag.arcs.length,
        HasExactFlowDecomp (x.dag.toStDAG hval) (x.dag.toStFlow hval) k' := by
      by_cases hsmall : k0 ≤ x.dag.arcs.length
      · exact ⟨k0, le_min hk0_le hsmall, P0, w0, hdec0⟩
      · obtain ⟨k1, hk1, hdec1⟩ := StFlow.exists_flowDecomp_card_arcs
          (x.dag.toStDAG hval) (x.dag.toStFlow hval)
        simp only [Fintype.card_fin] at hk1
        exact ⟨k1, le_min (by omega) hk1, hdec1⟩
    obtain ⟨k', hk'_le, P, w, hwpos, hdec⟩ := hex_small
    have hk'_pos : 0 < k' := by
      by_contra h0
      have hk0' : k' = 0 := by omega
      subst hk0'
      have htot := (IsFlowDecomp.sum_weights_eq_totalFlow ⟨hwpos, hdec⟩).symm
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at htot
      obtain ⟨a0, ha0⟩ :=
        (x.dag.toStDAG hval).outArcs_nonempty_of_ne_t (x.dag.toStDAG hval).s_ne_t
      have hpos_a0 := (x.dag.toStFlow hval).pos a0
      have hle_tot : (x.dag.toStFlow hval).val a0 ≤ (x.dag.toStFlow hval).totalFlow := by
        rw [StFlow.totalFlow_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha0
      omega
    let paths : List (List ℕ) := List.ofFn fun j : Fin k' => (P j).arcs.map Fin.val
    let ws : List ℕ := List.ofFn w
    refine ⟨(paths, ws), ?_, ?_⟩
    · simp only [kfdCheck, Bool.and_eq_true, FlowDAG.isValidBool_eq_true_iff, Bool.not_eq_true',
        beq_eq_false_iff_ne, List.isEmpty_eq_false_iff, beq_iff_eq, decide_eq_true_eq,
        List.all_eq_true]
      refine ⟨⟨⟨⟨⟨⟨⟨hval, hkpos.ne'⟩, by simp [paths, List.ofFn_eq_nil_iff, hk'_pos.ne']⟩,
        by simp [paths, ws]⟩, by rw [List.length_ofFn]; exact le_trans hk'_le (min_le_left _ _)⟩,
        fun v hv => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv; exact (hwpos j).ne'⟩, ?_⟩, ?_⟩
      · intro path hpath
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hpath
        have hlen_p : 0 < ((P j).arcs.map Fin.val).length := by
          rw [List.length_map]; exact List.length_pos_of_ne_nil (P j).ne_nil
        refine ⟨⟨⟨⟨List.ne_nil_of_length_pos hlen_p, fun e he => by
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 he; exact a.2⟩, ?_⟩, ?_⟩, ?_⟩
        · have hhd : ((P j).arcs.map Fin.val).headD 0 = ((P j).arcs.head (P j).ne_nil).val := by
            rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem hlen_p,
              List.head_eq_getElem_zero]; simp
          rw [hhd, List.getD_eq_getElem _ _ ((P j).arcs.head (P j).ne_nil).2]
          simpa [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val] using
            congrArg Fin.val (P j).head_src
        · have hlast : ((P j).arcs.map Fin.val).getD (((P j).arcs.map Fin.val).length - 1) 0 =
              ((P j).arcs.getLast (P j).ne_nil).val := by
            rw [List.length_map, List.getD_eq_getElem _ _ (by
              have := List.length_pos_of_ne_nil (P j).ne_nil; simp; omega),
              List.getElem_map, List.getLast_eq_getElem]
          rw [hlast, List.getD_eq_getElem _ _ ((P j).arcs.getLast (P j).ne_nil).2]
          simpa [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val] using
            congrArg Fin.val (P j).last_tgt
        · intro pr hpr
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hpr
          simp only [List.length_zip, List.length_tail, List.length_map, lt_min_iff] at hidx
          have hidx' : idx + 1 < (P j).arcs.length := by omega
          have hpr_eq : pr = (((P j).arcs[idx]'(by omega)).val,
              ((P j).arcs[idx + 1]'hidx').val) := by
            rw [← hget]
            simp only [List.getElem_zip, List.getElem_tail, List.getElem_map]
          rw [hpr_eq, List.getD_eq_getElem _ _ ((P j).arcs[idx]'(by omega)).2,
            List.getD_eq_getElem _ _ ((P j).arcs[idx + 1]'hidx').2]
          simpa [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val] using
            congrArg Fin.val (List.isChain_iff_getElem.1 (P j).chained idx hidx')
      · intro ea hea
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hea
        simp only [List.length_zipIdx] at hidx
        simp only [List.getElem_zipIdx, Nat.zero_add]
        rw [list_filter_zip_sum_eq_fin_sum]
        have hda := hdec ⟨idx, hidx⟩
        rw [FlowDAG.toStFlow_val] at hda
        rw [hda]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : idx ∈ (P j).arcs.map Fin.val ↔ ⟨idx, hidx⟩ ∈ (P j).arcs :=
          ⟨fun h => by obtain ⟨b, hb, hba⟩ := List.mem_map.1 h
                       exact (Fin.ext hba : b = ⟨idx, hidx⟩) ▸ hb,
           fun h => List.mem_map.2 ⟨⟨idx, hidx⟩, h, rfl⟩⟩
        simp [hiff]
    · have hd_le : (encFlowDAG x.dag).length ≤ (encKFD x).length := by
        simp only [encKFD_apply, encPair_apply, List.length_append, length_frame]; omega
      have hm_le : x.dag.arcs.length ≤ (encKFD x).length :=
        (length_arcs_le_encFlowDAG x.dag).trans hd_le
      have hk'_le_n : k' ≤ (encKFD x).length := (le_trans hk'_le (min_le_right _ _)).trans hm_le
      have hws_le : (encList encNat ws).length ≤
          2 * (encKFD x).length ^ 2 + (encKFD x).length := by
        have hbd := length_encList_le encNat ws (b := (encKFD x).length) fun v hv => by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
          let a0 := (P j).arcs.head (P j).ne_nil
          have hwj : w j ≤ x.dag.arcs[a0.val].2 := by
            have hda := hdec a0; rw [FlowDAG.toStFlow_val] at hda; rw [hda]
            have := Finset.single_le_sum
              (f := fun i : Fin k' => if a0 ∈ (P i).arcs then w i else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            simpa [a0, List.head_mem] using this
          have hs : (encNat (w j)).length ≤ (encNat x.dag.arcs[a0.val].2).length := by
            simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hwj
          exact (hs.trans (length_encNat_le_encFlowDAG x.dag _ (List.getElem_mem a0.2))).trans hd_le
        rw [List.length_ofFn] at hbd; nlinarith
      have hpaths_le : (encList (encList encNat) paths).length ≤
          (2 * (2 * (encKFD x).length ^ 2 + (encKFD x).length) + 1) * (encKFD x).length := by
        have hbd := length_encList_le (encList encNat) paths
          (b := 2 * (encKFD x).length ^ 2 + (encKFD x).length) fun path hpath => by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hpath
          have hp_len : ((P j).arcs.map Fin.val).length ≤ (encKFD x).length := by
            rw [List.length_map]
            have h := (P j).length_le_card_arcs
            simp only [Fintype.card_fin] at h
            exact h.trans hm_le
          have hp_bd := length_encList_le encNat ((P j).arcs.map Fin.val)
            (b := (encKFD x).length) fun e he => by
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 he
            have hsize : (encNat a.val).length ≤ a.val := by
              simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_self a.val
            omega
          nlinarith
        rw [List.length_ofFn] at hbd; nlinarith
      simp only [encPair_apply, List.length_append, length_frame,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
        Polynomial.eval_X]
      nlinarith

/-! ### Polynomial-time disjunctive truth-table and Turing reduction `UKFD {1,2,4} ≤ UKFR {1,2,4}`
(Section 5, `main.tex:931-938`) -/

/-- Query `i < (x.k + 1)^2` in the disjunctive truth-table reduction of `UKFD {1, 2, 4}` to
`UKFR {1, 2, 4}`: unpack `(c₁, c₂) = (i / (x.k + 1), i % (x.k + 1))` and, when `c₁ + c₂ ≤ x.k`,
query `UKFR` with `c₁` ones, `c₂` twos, and `x.k - c₁ - c₂` fours. -/
private def ukfdToUkfrQuery (p : KFDInstance × ℕ) : UKFRInstance :=
  let k := p.1.k
  let c1 := p.2 / (k + 1)
  let c2 := p.2 % (k + 1)
  if decide (c1 + c2 ≤ k) then
    UKFRInstance.mk p.1.dag
      (List.replicate c1 1 ++ List.replicate c2 2 ++ List.replicate (k - (c1 + c2)) 4)
  else
    UKFRInstance.mk p.1.dag []

/-- **Section 5 reduction (`main.tex:931-938`)**: `UKFD {1, 2, 4}` (with `k` in unary)
polynomial-time disjunctive-truth-table reduces to `UKFR {1, 2, 4}` via `(k + 1)^2` queries
enumerating all triples `(c₁, c₂, c₄)` with `c₁ + c₂ + c₄ = k`. -/
theorem polyTimeDTTReducible_UKFD_UKFR :
    PolyTimeDTTReducible encKFDUnary encUKFR (UKFD {1, 2, 4}) (UKFR {1, 2, 4}) := by
  refine ⟨fun x => (x.k + 1) * (x.k + 1), ukfdToUkfrQuery, ⟨?_, ?_⟩, fun x => ?_⟩
  · open ComputableInPolyTime in
    have hk1 := unary_add' computableInPolyTime_KFDUnary_k (.const 1)
    exact unary_mul' hk1 hk1
  · open ComputableInPolyTime in
    have hx := fst encKFDUnary encUnary
    have hi := snd encKFDUnary encUnary
    have hdag := computableInPolyTime_KFDUnary_dag.comp hx
    have hk := computableInPolyTime_KFDUnary_k.comp hx
    have hk1 := unary_add' hk (.const 1)
    have hc1 := unary_div' hi hk1
    have hc2 := unary_mod' hi hk1
    have hc12 := unary_add' hc1 hc2
    have hcond := unary_le' hc12 hk
    have hc4 := unary_sub.comp (hk.prod hc12)
    have hr1 := replicate (encA := encNat) hc1 (.const 1)
    have hr2 := replicate (encA := encNat) hc2 (.const 2)
    have hr4 := replicate (encA := encNat) hc4 (.const 4)
    have hws := (listAppend encNat).comp (((listAppend encNat).comp (hr1.prod hr2)).prod hr4)
    have hyes := computableInPolyTime_UKFR_mk hdag hws
    have hno := computableInPolyTime_UKFR_mk hdag (.const [])
    exact ite' hcond hyes hno
  · constructor
    · rintro ⟨hval, hkpos, hdec⟩
      obtain ⟨f1, f2, f4, hsp, htot⟩ := hasWeightRestrictedFlowDecomp_124_iff_split.1 hdec
      set c1 := ∑ a ∈ (x.dag.toStDAG hval).outArcs (x.dag.toStDAG hval).s, f1 a
      set c2 := ∑ a ∈ (x.dag.toStDAG hval).outArcs (x.dag.toStDAG hval).s, f2 a
      set c4 := ∑ a ∈ (x.dag.toStDAG hval).outArcs (x.dag.toStDAG hval).s, f4 a
      refine ⟨(x.k + 1) * c1 + c2, by nlinarith, ?_⟩
      have hdiv : ((x.k + 1) * c1 + c2) / (x.k + 1) = c1 := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : ((x.k + 1) * c1 + c2) % (x.k + 1) = c2 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hle : c1 + c2 ≤ x.k := by omega
      have hsub : x.k - (c1 + c2) = c4 := by omega
      simp only [ukfdToUkfrQuery, hdiv, hmod, hle, decide_true, ↓reduceIte, hsub]
      let ws := List.replicate c1 1 ++ List.replicate c2 2 ++ List.replicate c4 4
      have hws : ∀ w ∈ ws, w ∈ ({1, 2, 4} : Set ℕ) := by
        intro w hw; simp only [ws, List.mem_append, List.mem_replicate] at hw
        rcases hw with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp
      refine ⟨hval, by simp only [List.length_append, List.length_replicate]; omega, hws,
        (hasPrescribedWeightFlowDecomp_124_iff_split hws).2
          ⟨f1, f2, f4, hsp, by simp [ws, List.count_append, List.count_replicate, c1],
            by simp [ws, List.count_append, List.count_replicate, c2],
            by simp [ws, List.count_append, List.count_replicate, c4]⟩⟩
    · rintro ⟨i, _, hmem⟩
      by_cases hle : i / (x.k + 1) + i % (x.k + 1) ≤ x.k
      · simp only [ukfdToUkfrQuery, hle, decide_true, ↓reduceIte] at hmem
        rcases hmem with ⟨hval, hpos, hws, hdec⟩
        obtain ⟨f1, f2, f4, hsp, ht1, ht2, ht4⟩ :=
          (hasPrescribedWeightFlowDecomp_124_iff_split hws).1 hdec
        simp only [List.length_append, List.length_replicate, List.count_append,
          List.count_replicate, beq_self_eq_true, ↓reduceIte,
          show (1 == 2) = false by decide, show (1 == 4) = false by decide,
          show (2 == 1) = false by decide, show (2 == 4) = false by decide,
          show (4 == 1) = false by decide, show (4 == 2) = false by decide,
          Bool.false_eq_true] at hpos ht1 ht2 ht4
        refine ⟨hval, by omega, hasWeightRestrictedFlowDecomp_124_iff_split.2
          ⟨f1, f2, f4, hsp, by omega⟩⟩
      · simp only [ukfdToUkfrQuery, hle, decide_false, Bool.false_eq_true, ↓reduceIte] at hmem
        rcases hmem with ⟨_, hpos, _⟩
        simp at hpos

/-- **Section 5 Turing reduction (`main.tex:931-938`)**: `UKFD {1, 2, 4}` polynomial-time
Turing-reduces to `UKFR {1, 2, 4}`. -/
theorem polyTimeTuringReducible_UKFD_UKFR :
    PolyTimeTuringReducible encKFDUnary encUKFR (UKFD {1, 2, 4}) (UKFR {1, 2, 4}) :=
  polyTimeDTTReducible_UKFD_UKFR.polyTimeTuringReducible

end Papers.arxiv_1706_07851
