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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_1706_07851.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain

/-!
# Encodable Flow Decomposition Problem Instances

This module defines concrete encodable instances and complexity-theoretic decision problems for
`arXiv:1706.07851`:

## Main definitions

* `FlowDAG`, `encFlowDAG`, `FlowDAG.IsValid`, `FlowDAG.isValidBool`, `FlowDAG.toStDAG`,
  `FlowDAG.toStFlow`.
* `KFDInstance`, `encKFD`, `KFD` (`k`-Flow Decomposition), `UKFD` (`U`-`k`-Flow Decomposition).
* `UKFRInstance`, `encUKFR`, `UKFR` (`U`-`k`-Flow Routing).
* `KFWAInstance`, `encKFWA`, `KFWA` (`k`-Flow Weight Assignment).
* `X3HSInstance`, `encX3HS`, `X3HS` (`Exact 3-Hitting Set`).

## Main results

* `FlowDAG.isValidBool_eq_true_iff`: exact soundness and completeness of the executable validity
  checker.
* Polynomial-time projection and constructor certificates (`ComputableInPolyTime`) for all
  problem instance types.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset Turing.MultiTapeTM

/-! ### Concrete encodable flow DAGs -/

/-- A concrete finite directed multigraph with positive integral arc flows, represented by a vertex
count `numVerts`, source `source`, sink `sink`, and arc list `((u, v), flow)`. -/
@[ext]
structure FlowDAG where
  /-- Number of vertices `V = {0, ..., numVerts - 1}`. -/
  numVerts : ℕ
  /-- Distinguished source vertex index. -/
  source : ℕ
  /-- Distinguished sink vertex index. -/
  sink : ℕ
  /-- List of arcs `((src, tgt), flowValue)`. Parallel arcs appear as distinct list entries. -/
  arcs : List ((ℕ × ℕ) × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `FlowDAG`: `numVerts` in unary, vertex indices and flow values in binary. -/
@[expose] def encFlowDAG : FlowDAG ↪ List Bool :=
  ⟨fun D =>
    encPair encUnary
      (encPair encNat (encPair encNat (encList (encPair (encPair encNat encNat) encNat))))
      (D.numVerts, (D.source, (D.sink, D.arcs))),
   by
     rintro ⟨n₁, s₁, t₁, a₁⟩ ⟨n₂, s₂, t₂, a₂⟩ h
     have h' := (encPair encUnary
       (encPair encNat (encPair encNat
         (encList (encPair (encPair encNat encNat) encNat))))).injective h
     simp only [Prod.mk.injEq] at h'
     rcases h' with ⟨rfl, rfl, rfl, rfl⟩
     rfl⟩

theorem encFlowDAG_apply (D : FlowDAG) :
    encFlowDAG D =
      encPair encUnary
        (encPair encNat (encPair encNat (encList (encPair (encPair encNat encNat) encNat))))
        (D.numVerts, (D.source, (D.sink, D.arcs))) := rfl

namespace FlowDAG

/-- One-step reachability relation on vertex indices `ℕ`. -/
@[expose] def Adj (D : FlowDAG) (u v : ℕ) : Prop :=
  ∃ e ∈ D.arcs, e.1.1 = u ∧ e.1.2 = v

theorem adj_iff (D : FlowDAG) (u v : ℕ) :
    D.Adj u v ↔ ∃ e ∈ D.arcs, e.1.1 = u ∧ e.1.2 = v := Iff.rfl

/-- Validity of a concrete `FlowDAG`: valid endpoints, positive flows, acyclicity, unique source
and sink (`source ≠ sink`), and flow conservation at interior vertices. -/
structure IsValid (D : FlowDAG) : Prop where
  source_lt : D.source < D.numVerts
  sink_lt : D.sink < D.numVerts
  source_ne_sink : D.source ≠ D.sink
  endpoints_lt : ∀ e ∈ D.arcs, e.1.1 < D.numVerts ∧ e.1.2 < D.numVerts
  flow_pos : ∀ e ∈ D.arcs, 0 < e.2
  acyclic : ∀ v : ℕ, ¬ Relation.TransGen D.Adj v v
  inArcs_empty_iff : ∀ v < D.numVerts, (∀ e ∈ D.arcs, e.1.2 ≠ v) ↔ v = D.source
  outArcs_empty_iff : ∀ v < D.numVerts, (∀ e ∈ D.arcs, e.1.1 ≠ v) ↔ v = D.sink
  conserve : ∀ v < D.numVerts, v ≠ D.source → v ≠ D.sink →
    ((D.arcs.filter fun e => e.1.2 == v).map Prod.snd).sum =
      ((D.arcs.filter fun e => e.1.1 == v).map Prod.snd).sum

/-- Convert a valid concrete `FlowDAG` into an abstract
`StDAG (Fin D.numVerts) (Fin D.arcs.length)`. -/
def toStDAG (D : FlowDAG) (h : D.IsValid) : StDAG (Fin D.numVerts) (Fin D.arcs.length) where
  src a := ⟨(D.arcs[a.val]).1.1, (h.endpoints_lt _ (List.getElem_mem a.isLt)).1⟩
  tgt a := ⟨(D.arcs[a.val]).1.2, (h.endpoints_lt _ (List.getElem_mem a.isLt)).2⟩
  s := ⟨D.source, h.source_lt⟩
  t := ⟨D.sink, h.sink_lt⟩
  s_ne_t := fun heq => h.source_ne_sink (congrArg Fin.val heq)
  acyclic := by
    intro v hv
    have hlift : ∀ {u w : Fin D.numVerts},
        Relation.TransGen (fun x y : Fin D.numVerts =>
          ∃ a : Fin D.arcs.length,
            (⟨(D.arcs[a.val]).1.1,
              (h.endpoints_lt _ (List.getElem_mem a.isLt)).1⟩ : Fin D.numVerts) = x ∧
            (⟨(D.arcs[a.val]).1.2,
              (h.endpoints_lt _ (List.getElem_mem a.isLt)).2⟩ : Fin D.numVerts) = y)
          u w →
        Relation.TransGen D.Adj u.val w.val := by
      intro u w htr
      induction htr with
      | single h1 =>
        obtain ⟨a, ha1, ha2⟩ := h1
        exact Relation.TransGen.single ⟨D.arcs[a.val], List.getElem_mem a.isLt,
          congrArg Fin.val ha1, congrArg Fin.val ha2⟩
      | tail _ h1 ih =>
        obtain ⟨a, ha1, ha2⟩ := h1
        exact ih.tail ⟨D.arcs[a.val], List.getElem_mem a.isLt,
          congrArg Fin.val ha1, congrArg Fin.val ha2⟩
    exact h.acyclic v.val (hlift hv)
  inArcs_empty_iff := by
    intro v
    constructor
    · intro hall
      apply Fin.ext
      refine (h.inArcs_empty_iff v.val v.isLt).1 fun e he htv => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact hall ⟨i, hi⟩ (Fin.ext htv)
    · intro hv a ha
      have htv : (D.arcs[a.val]).1.2 = v.val := congrArg Fin.val ha
      exact (h.inArcs_empty_iff v.val v.isLt).2 (congrArg Fin.val hv) _
        (List.getElem_mem a.isLt) htv
  outArcs_empty_iff := by
    intro v
    constructor
    · intro hall
      apply Fin.ext
      refine (h.outArcs_empty_iff v.val v.isLt).1 fun e he hsv => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact hall ⟨i, hi⟩ (Fin.ext hsv)
    · intro hv a ha
      have hsv : (D.arcs[a.val]).1.1 = v.val := congrArg Fin.val ha
      exact (h.outArcs_empty_iff v.val v.isLt).2 (congrArg Fin.val hv) _
        (List.getElem_mem a.isLt) hsv

/-- Helper equating finset sums over filtered `Fin L.length` with list filter sums. -/
private theorem sum_filter_fin_eq_list_filter_sum {α : Type*} (L : List α)
    (p : α → Bool) (f : α → ℕ) :
    (∑ i ∈ univ.filter (fun i : Fin L.length => p L[i.val] = true), f L[i.val]) =
      ((L.filter p).map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [sum_filter]
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.filter_cons, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ]
    rw [← sum_filter, ih]
    by_cases hx : p x = true <;> simp [hx]

/-- Convert a valid concrete `FlowDAG` into an abstract `StFlow (D.toStDAG h)`. -/
def toStFlow (D : FlowDAG) (h : D.IsValid) : StFlow (D.toStDAG h) where
  val a := (D.arcs[a.val]).2
  pos a := h.flow_pos _ (List.getElem_mem a.isLt)
  conserve := by
    intro v hvs hvt
    have hvs' : v.val ≠ D.source := fun heq => hvs (Fin.ext heq)
    have hvt' : v.val ≠ D.sink := fun heq => hvt (Fin.ext heq)
    have h1 : ∑ a ∈ (D.toStDAG h).inArcs v, (D.arcs[a.val]).2 =
        ((D.arcs.filter fun e => e.1.2 == v.val).map Prod.snd).sum := by
      rw [← sum_filter_fin_eq_list_filter_sum D.arcs (fun e => e.1.2 == v.val) Prod.snd]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext a
      simp [StDAG.mem_inArcs, toStDAG, Fin.ext_iff]
    have h2 : ∑ a ∈ (D.toStDAG h).outArcs v, (D.arcs[a.val]).2 =
        ((D.arcs.filter fun e => e.1.1 == v.val).map Prod.snd).sum := by
      rw [← sum_filter_fin_eq_list_filter_sum D.arcs (fun e => e.1.1 == v.val) Prod.snd]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext a
      simp [StDAG.mem_outArcs, toStDAG, Fin.ext_iff]
    rw [h1, h2]
    exact h.conserve v.val v.isLt hvs' hvt'

@[simp]
theorem toStDAG_src_val (D : FlowDAG) (h : D.IsValid) (a : Fin D.arcs.length) :
    ((D.toStDAG h).src a).val = (D.arcs[a.val]).1.1 := by rfl

@[simp]
theorem toStDAG_tgt_val (D : FlowDAG) (h : D.IsValid) (a : Fin D.arcs.length) :
    ((D.toStDAG h).tgt a).val = (D.arcs[a.val]).1.2 := by rfl

@[simp]
theorem toStDAG_s_val (D : FlowDAG) (h : D.IsValid) :
    ((D.toStDAG h).s).val = D.source := by rfl

@[simp]
theorem toStDAG_t_val (D : FlowDAG) (h : D.IsValid) :
    ((D.toStDAG h).t).val = D.sink := by rfl

@[simp]
theorem toStFlow_val (D : FlowDAG) (h : D.IsValid) (a : Fin D.arcs.length) :
    (D.toStFlow h).val a = (D.arcs[a.val]).2 := by rfl

/-- Total outgoing flow from the source in a concrete `FlowDAG`. -/
def totalFlowNat (D : FlowDAG) : ℕ :=
  ((D.arcs.filter fun e => e.1.1 == D.source).map Prod.snd).sum

theorem totalFlow_toStFlow (D : FlowDAG) (h : D.IsValid) :
    (D.toStFlow h).totalFlow = D.totalFlowNat := by
  rw [StFlow.totalFlow_eq_sum]
  unfold totalFlowNat
  rw [← sum_filter_fin_eq_list_filter_sum D.arcs (fun e => e.1.1 == D.source) Prod.snd]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext a
  simp [StDAG.mem_outArcs, toStDAG, Fin.ext_iff]

/-- One BFS-style reachability expansion step from a list of reached vertices. -/
def reachStep (D : FlowDAG) (reached : List ℕ) : List ℕ :=
  (List.range D.numVerts).filter fun w =>
    w ∈ reached || D.arcs.any fun e => (e.1.1 ∈ reached) && (e.1.2 == w)

/-- Reachability from `u` in at least one step using `numVerts` expansion rounds. -/
def reachableNonempty (D : FlowDAG) (u : ℕ) : List ℕ :=
  let init := (List.range D.numVerts).filter fun w =>
    D.arcs.any fun e => (e.1.1 == u) && (e.1.2 == w)
  (List.range D.numVerts).foldl (fun acc _ => D.reachStep acc) init

/-- Executable polynomial-time validity checker for `FlowDAG`. -/
def isValidBool (D : FlowDAG) : Bool :=
  decide (D.source < D.numVerts) &&
  decide (D.sink < D.numVerts) &&
  decide (D.source ≠ D.sink) &&
  (D.arcs.all fun e => decide (e.1.1 < D.numVerts) && decide (e.1.2 < D.numVerts) &&
    decide (0 < e.2)) &&
  ((List.range D.numVerts).all fun v => !(v ∈ D.reachableNonempty v)) &&
  ((List.range D.numVerts).all fun v =>
    (D.arcs.all fun e => !(e.1.2 == v)) == (v == D.source)) &&
  ((List.range D.numVerts).all fun v =>
    (D.arcs.all fun e => !(e.1.1 == v)) == (v == D.sink)) &&
  ((List.range D.numVerts).all fun v =>
    (v == D.source) || (v == D.sink) ||
      (((D.arcs.filter fun e => e.1.2 == v).map Prod.snd).sum ==
        ((D.arcs.filter fun e => e.1.1 == v).map Prod.snd).sum))

private theorem mem_reachStep_iff (D : FlowDAG) (R : List ℕ) (w : ℕ) :
    w ∈ D.reachStep R ↔
      w < D.numVerts ∧ (w ∈ R ∨ ∃ e ∈ D.arcs, e.1.1 ∈ R ∧ e.1.2 = w) := by
  simp [reachStep]

private theorem mem_foldl_reachStep_lt (D : FlowDAG) (n : ℕ) (R : List ℕ)
    (hR : ∀ x ∈ R, x < D.numVerts) :
    ∀ x ∈ (List.range n).foldl (fun acc _ => D.reachStep acc) R, x < D.numVerts := by
  induction n generalizing R with
  | zero => simpa using hR
  | succ n ih =>
    intro x hx
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hx
    exact ((mem_reachStep_iff D _ x).1 hx).1

private theorem transGen_of_mem_foldl_reachStep (D : FlowDAG) (u : ℕ) :
    ∀ (n : ℕ) (R : List ℕ), (∀ x ∈ R, Relation.TransGen D.Adj u x) →
      ∀ x ∈ (List.range n).foldl (fun acc _ => D.reachStep acc) R,
        Relation.TransGen D.Adj u x := by
  intro n
  induction n with
  | zero => intro R hR x hx; exact hR x (by simpa using hx)
  | succ n ih =>
    intro R hR x hx
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hx
    rcases ((mem_reachStep_iff D _ x).1 hx).2 with hx' | ⟨e, he, hsrc, htgt⟩
    · exact ih R hR x hx'
    · exact (ih R hR e.1.1 hsrc).tail ⟨e, he, rfl, htgt⟩

private theorem mem_foldl_reachStep_of_path (D : FlowDAG)
    (hbd : ∀ e ∈ D.arcs, e.1.1 < D.numVerts ∧ e.1.2 < D.numVerts) (u : ℕ) :
    ∀ (k : ℕ) (w : ℕ),
      (∃ L : List ℕ, L.length = k + 2 ∧ L.head? = some u ∧ L.getLast? = some w ∧
        L.IsChain D.Adj) →
      w ∈ (List.range k).foldl (fun acc _ => D.reachStep acc)
        ((List.range D.numVerts).filter fun z =>
          D.arcs.any fun e => (e.1.1 == u) && (e.1.2 == z)) := by
  intro k
  induction k with
  | zero =>
    rintro w ⟨L, hlen, hhead, hlast, hch⟩
    rcases L with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead hlast
    rw [List.isChain_cons_cons] at hch
    obtain ⟨e, he, h1, h2⟩ := hch.1
    simp only [List.range_zero, List.foldl_nil, List.mem_filter, List.mem_range,
      List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨h2 ▸ (hbd e he).2, e, he, h1, h2⟩
  | succ k ih =>
    rintro w ⟨L, hlen, hhead, hlast, hch⟩
    have hL_ne : L ≠ [] := by intro h; simp [h] at hlen
    have hdl := List.dropLast_append_getLast hL_ne
    have hlast_eq : L.getLast hL_ne = w := by
      rw [List.getLast?_eq_some_getLast hL_ne] at hlast
      exact Option.some.inj hlast
    set P := L.dropLast
    have hP_len : P.length = k + 2 := by simp [P, List.length_dropLast, hlen]
    have hP_ne : P ≠ [] := by intro h; simp [h] at hP_len
    have hP_head : P.head? = some u := by
      have : L = P ++ [w] := by rw [← hlast_eq]; exact hdl.symm
      rw [this, List.head?_append_of_ne_nil _ hP_ne] at hhead
      exact hhead
    set y := P.getLast hP_ne
    have hP_last : P.getLast? = some y := List.getLast?_eq_some_getLast hP_ne
    have hL_eq : L = P ++ [w] := by rw [← hlast_eq]; exact hdl.symm
    have hch_split : P.IsChain D.Adj ∧ D.Adj y w := by
      rw [hL_eq] at hch
      have h1 : P.IsChain D.Adj := hch.prefix (List.prefix_append P [w])
      have h2 : D.Adj y w := by
        have hP_eq : P = P.dropLast ++ [y] := (List.dropLast_append_getLast hP_ne).symm
        have hch' : (P.dropLast ++ [y, w]).IsChain D.Adj := by
          have : P.dropLast ++ [y, w] = P ++ [w] := by
            conv_rhs => rw [hP_eq, List.append_assoc]
            rfl
          rwa [this]
        have hsuf : [y, w].IsChain D.Adj := hch'.suffix (List.suffix_append _ _)
        exact (List.isChain_cons_cons.1 hsuf).1
      exact ⟨h1, h2⟩
    have hy_mem := ih y ⟨P, hP_len, hP_head, hP_last, hch_split.1⟩
    obtain ⟨e, he, he1, he2⟩ := hch_split.2
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (mem_reachStep_iff D _ w).2 ⟨he2 ▸ (hbd e he).2, Or.inr ⟨e, he, he1 ▸ hy_mem, he2⟩⟩

private theorem mem_reachableNonempty_iff (D : FlowDAG)
    (hbd : ∀ e ∈ D.arcs, e.1.1 < D.numVerts ∧ e.1.2 < D.numVerts)
    {u w : ℕ} :
    w ∈ D.reachableNonempty u ↔ Relation.TransGen D.Adj u w := by
  classical
  constructor
  · intro h
    refine transGen_of_mem_foldl_reachStep D u D.numVerts _ (fun x hx => ?_) w h
    simp only [List.mem_filter, List.mem_range, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hx
    obtain ⟨_, e, he, h1, h2⟩ := hx
    exact Relation.TransGen.single ⟨e, he, h1, h2⟩
  · intro htr
    have hex_walk : ∃ L : List ℕ, 2 ≤ L.length ∧ L.head? = some u ∧ L.getLast? = some w ∧
        L.IsChain D.Adj := by
      induction htr with
      | single hadj =>
        exact ⟨[u, _], le_rfl, rfl, rfl,
          List.isChain_cons_cons.2 ⟨hadj, List.isChain_singleton _⟩⟩
      | @tail b c _ hbc ih =>
        obtain ⟨L, hlen, hhead, hlast, hch⟩ := ih
        have hne : L ≠ [] := by intro h; simp [h] at hlen
        have hb : L.getLast hne = b :=
          Option.some.inj (by rwa [List.getLast?_eq_some_getLast hne] at hlast)
        refine ⟨L ++ [c], by simp; omega, by rw [List.head?_append_of_ne_nil _ hne]; exact hhead,
          by simp, ?_⟩
        rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton c, ?_⟩
        intro x hx y hy
        have hx' : x = b := by
          rw [List.getLast?_eq_some_getLast hne] at hx
          exact (Option.some.inj hx).symm.trans hb
        have hy' : y = c := by
          simp only [List.head?_cons] at hy
          exact (Option.some.inj hy).symm
        subst hx' hy'; exact hbc
    let P (m : ℕ) : Prop := ∃ L : List ℕ, L.length = m ∧ 2 ≤ m ∧
      L.head? = some u ∧ L.getLast? = some w ∧ L.IsChain D.Adj
    have hexP : ∃ m, P m := by
      obtain ⟨L, hlen, hh, hl, hch⟩ := hex_walk
      exact ⟨L.length, L, rfl, hlen, hh, hl, hch⟩
    obtain ⟨L, hLlen, hm2, hhead, hlast, hch⟩ := Nat.find_spec hexP
    have htail_nodup : L.tail.Nodup := by
      by_contra hdup
      rw [List.nodup_iff_injective_getElem] at hdup
      unfold Function.Injective at hdup
      push Not at hdup
      obtain ⟨i, j, heq, hne_ij⟩ := hdup
      have hne_val : i.val ≠ j.val := fun h => hne_ij (Fin.ext h)
      have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt.1 hne_val
      have hsqueeze : ∀ (a b : ℕ) (ha : a < L.tail.length) (hb : b < L.tail.length),
          a < b → L.tail[a] = L.tail[b] → False := by
        intro a b ha hb hab heq_ab
        have ha' : a + 1 < L.length := by rw [List.length_tail] at ha; omega
        have hb' : b + 1 < L.length := by rw [List.length_tail] at hb; omega
        have hget_eq : L[a + 1] = L[b + 1] := by simpa [List.getElem_tail] using heq_ab
        let L' := L.take (a + 1) ++ L.drop (b + 1)
        have hL'_len : L'.length < L.length := by
          simp only [L', List.length_append, List.length_take, List.length_drop]; omega
        have hL'_ge2 : 2 ≤ L'.length := by
          simp only [L', List.length_append, List.length_take, List.length_drop]; omega
        have hL'_head : L'.head? = some u := by
          rw [List.head?_append_of_ne_nil]
          · rw [List.head?_take]; simp [hhead]
          · intro h; simp only [List.take_eq_nil_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              false_or] at h
            rw [h] at ha'; simp at ha'
        have hL'_last : L'.getLast? = some w := by
          have hdrop_ne : L.drop (b + 1) ≠ [] := by simp [List.drop_eq_nil_iff]; omega
          rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_drop,
            ite_eq_right_iff.2 (fun h => by omega)]
          exact hlast
        have hL'_ch : L'.IsChain D.Adj := by
          rw [List.isChain_append]
          refine ⟨hch.take _, hch.drop _, ?_⟩
          intro x hx y hy
          have htk_ne : L.take (a + 1) ≠ [] := by
            intro h; simp only [List.take_eq_nil_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              false_or] at h
            rw [h] at ha'; simp at ha'
          have hlast_tk : (L.take (a + 1)).getLast htk_ne = L[a]'(by omega) := by
            rw [List.getLast_eq_getElem]
            simp only [List.getElem_take]
            congr 1; simp; omega
          have hx' : x = L[a]'(by omega) := by
            rw [List.getLast?_eq_some_getLast htk_ne] at hx
            exact (Option.some.inj hx).symm.trans hlast_tk
          have hy' : y = L[b + 1]'hb' := by
            rw [List.head?_drop, List.getElem?_eq_getElem hb'] at hy
            exact (Option.some.inj hy).symm
          subst hx' hy'
          rw [← hget_eq]
          exact List.isChain_iff_getElem.1 hch a ha'
        exact Nat.find_min hexP (hLlen ▸ hL'_len) ⟨L', rfl, hL'_ge2, hL'_head, hL'_last, hL'_ch⟩
      rcases hlt_or with hlt | hgt
      · exact hsqueeze i.val j.val i.isLt j.isLt hlt heq
      · exact hsqueeze j.val i.val j.isLt i.isLt hgt heq.symm
    have htail_lt : ∀ x ∈ L.tail, x < D.numVerts := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hi' : i + 1 < L.length := by rw [List.length_tail] at hi; omega
      have hadj : D.Adj L[i] L[i + 1] := List.isChain_iff_getElem.1 hch i hi'
      obtain ⟨e, he, _, he2⟩ := hadj
      have : L.tail[i] = L[i + 1] := List.getElem_tail hi
      rw [this, ← he2]
      exact (hbd e he).2
    have htail_card : L.tail.length ≤ D.numVerts := by
      have hsub : L.tail.toFinset ⊆ Finset.range D.numVerts := fun x hx =>
        Finset.mem_range.2 (htail_lt x (List.mem_toFinset.1 hx))
      have h1 := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup htail_nodup, Finset.card_range] at h1
      exact h1
    have hL_le : L.length ≤ D.numVerts + 1 := by rw [List.length_tail] at htail_card; omega
    have hk_le : L.length - 2 ≤ D.numVerts := by omega
    have hmem_k := mem_foldl_reachStep_of_path D hbd u (L.length - 2) w
      ⟨L, by omega, hhead, hlast, hch⟩
    have hmono : ∀ a b, a ≤ b →
        ∀ z ∈ (List.range a).foldl (fun acc _ => D.reachStep acc)
          ((List.range D.numVerts).filter fun y =>
            D.arcs.any fun e => (e.1.1 == u) && (e.1.2 == y)),
          z ∈ (List.range b).foldl (fun acc _ => D.reachStep acc)
            ((List.range D.numVerts).filter fun y =>
              D.arcs.any fun e => (e.1.1 == u) && (e.1.2 == y)) := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction d with
      | zero => intro z hz; simpa using hz
      | succ d ihd =>
        intro z hz
        rw [← Nat.add_assoc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hz' := ihd z hz
        have hlt := mem_foldl_reachStep_lt D (a + d) _ (fun x hx => by
          simp only [List.mem_filter, List.mem_range] at hx; exact hx.1) z hz'
        exact (mem_reachStep_iff D _ z).2 ⟨hlt, Or.inl hz'⟩
    exact hmono _ _ hk_le w hmem_k

theorem isValidBool_eq_true_iff (D : FlowDAG) :
    D.isValidBool = true ↔ D.IsValid := by
  simp only [isValidBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hs, ht⟩, hst⟩, harcs⟩, hacyc⟩, hin⟩, hout⟩, hcons⟩
    have hbd : ∀ e ∈ D.arcs, e.1.1 < D.numVerts ∧ e.1.2 < D.numVerts :=
      fun e he => (harcs e he).1
    refine ⟨hs, ht, hst, hbd, fun e he => (harcs e he).2, ?_, ?_, ?_, ?_⟩
    · intro v hv
      have hv_lt : v < D.numVerts := by
        cases hv with
        | single h1 => obtain ⟨e, he, rfl, _⟩ := h1; exact (hbd e he).1
        | tail _ h1 => obtain ⟨e, he, _, rfl⟩ := h1; exact (hbd e he).2
      have hnot := hacyc v hv_lt
      have hmem := (mem_reachableNonempty_iff D hbd).2 hv
      simp [hmem] at hnot
    · intro v hv
      have h := congrArg (· = true) (hin v hv)
      simpa [List.all_eq_true] using h
    · intro v hv
      have h := congrArg (· = true) (hout v hv)
      simpa [List.all_eq_true] using h
    · intro v hv hvs hvt
      rcases hcons v hv with (h1 | h2) | h3
      · exact absurd h1 hvs
      · exact absurd h2 hvt
      · exact h3
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨h.source_lt, h.sink_lt⟩, h.source_ne_sink⟩,
      fun e he => ⟨h.endpoints_lt e he, h.flow_pos e he⟩⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro v _
      rw [decide_eq_false_iff_not]
      intro hmem
      exact h.acyclic v ((mem_reachableNonempty_iff D h.endpoints_lt).1 hmem)
    · intro v hv
      by_cases hvs : v = D.source
      · subst hvs
        simp only [beq_self_eq_true, List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
        exact (h.inArcs_empty_iff D.source h.source_lt).2 rfl
      · have hne : (v == D.source) = false := beq_false_of_ne hvs
        rw [hne]
        by_contra htrue
        simp only [Bool.not_eq_false, List.all_eq_true, Bool.not_eq_true',
          beq_eq_false_iff_ne] at htrue
        exact hvs ((h.inArcs_empty_iff v hv).1 htrue)
    · intro v hv
      by_cases hvt : v = D.sink
      · subst hvt
        simp only [beq_self_eq_true, List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
        exact (h.outArcs_empty_iff D.sink h.sink_lt).2 rfl
      · have hne : (v == D.sink) = false := beq_false_of_ne hvt
        rw [hne]
        by_contra htrue
        simp only [Bool.not_eq_false, List.all_eq_true, Bool.not_eq_true',
          beq_eq_false_iff_ne] at htrue
        exact hvt ((h.outArcs_empty_iff v hv).1 htrue)
    · intro v hv
      by_cases hvs : v = D.source
      · exact Or.inl (Or.inl hvs)
      · by_cases hvt : v = D.sink
        · exact Or.inl (Or.inr hvt)
        · exact Or.inr (h.conserve v hv hvs hvt)

end FlowDAG

/-! ### Polynomial-time projections for `FlowDAG` -/

open ComputableInPolyTime in
private theorem computableInPolyTime_FlowDAG_tuple :
    ComputableInPolyTime (fun D : FlowDAG => (D.numVerts, (D.source, (D.sink, D.arcs))))
      encFlowDAG
      (encPair encUnary (encPair encNat (encPair encNat
        (encList (encPair (encPair encNat encNat) encNat))))) :=
  id'.of_enc_eq fun _ => rfl

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_FlowDAG_numVerts :
    ComputableInPolyTime FlowDAG.numVerts encFlowDAG encUnary :=
  computableInPolyTime_FlowDAG_tuple.fst'

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_FlowDAG_source :
    ComputableInPolyTime FlowDAG.source encFlowDAG encNat :=
  computableInPolyTime_FlowDAG_tuple.snd'.fst'

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_FlowDAG_sink :
    ComputableInPolyTime FlowDAG.sink encFlowDAG encNat :=
  computableInPolyTime_FlowDAG_tuple.snd'.snd'.fst'

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_FlowDAG_arcs :
    ComputableInPolyTime FlowDAG.arcs encFlowDAG
      (encList (encPair (encPair encNat encNat) encNat)) :=
  computableInPolyTime_FlowDAG_tuple.snd'.snd'.snd'

open ComputableInPolyTime in
theorem computableInPolyTime_FlowDAG_mk {α : Type} {enc : α ↪ List Bool}
    {n s t : α → ℕ} {a : α → List ((ℕ × ℕ) × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime s enc encNat)
    (ht : ComputableInPolyTime t enc encNat)
    (ha : ComputableInPolyTime a enc (encList (encPair (encPair encNat encNat) encNat))) :
    ComputableInPolyTime (fun x => FlowDAG.mk (n x) (s x) (t x) (a x)) enc encFlowDAG :=
  (hn.prod (hs.prod (ht.prod ha))).of_enc_eq fun _ => rfl

private theorem length_encList_filter_le {α : Type} (enc : α ↪ List Bool) (p : α → Bool)
    (l : List α) : (encList enc (l.filter p)).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    split_ifs
    · simp only [encList_cons, List.length_append]; omega
    · simp only [encList_cons, List.length_append]; omega

open ComputableInPolyTime in
private theorem computableInPolyTime_beq_nat {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => f x == g x) enc encBool :=
  (decide_eq' hf hg).of_enc_eq fun x => congrArg encBool (Bool.eq_iff_iff.2 (by simp))

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_FlowDAG_totalFlowNat :
    ComputableInPolyTime FlowDAG.totalFlowNat encFlowDAG encNat := by
  unfold FlowDAG.totalFlowNat
  have hfilt : ComputableInPolyTime
      (fun D : FlowDAG => D.arcs.filter fun e => e.1.1 == D.source)
      encFlowDAG (encList (encPair (encPair encNat encNat) encNat)) := by
    apply filterWithInput computableInPolyTime_FlowDAG_arcs
    exact computableInPolyTime_beq_nat (by fun_prop) (by fun_prop)
  have hmap : ComputableInPolyTime
      (fun D : FlowDAG => (D.arcs.filter fun e => e.1.1 == D.source).map Prod.snd)
      encFlowDAG (encList encNat) :=
    mapWith (snd (encPair encNat encNat) encNat |>.comp (snd encFlowDAG _)) id' hfilt
  exact binary_sum.comp hmap

open ComputableInPolyTime in
private theorem computableInPolyTime_FlowDAG_reachStep :
    ComputableInPolyTime (fun p : FlowDAG × List ℕ => p.1.reachStep p.2)
      (encPair encFlowDAG (encList encNat)) (encList encNat) := by
  unfold FlowDAG.reachStep
  have hrange : ComputableInPolyTime (fun p : FlowDAG × List ℕ => List.range p.1.numVerts)
      (encPair encFlowDAG (encList encNat)) (encList encNat) :=
    Cslib.Complexity.Graph.RotationCertificate.range_binary' (by fun_prop)
  apply filterWithInput hrange
  have hmem1 : ComputableInPolyTime
      (fun q : (FlowDAG × List ℕ) × ℕ => decide (q.2 ∈ q.1.2))
      (encPair (encPair encFlowDAG (encList encNat)) encNat) encBool :=
    decide_mem (by fun_prop) (by fun_prop)
  have hany : ComputableInPolyTime
      (fun q : (FlowDAG × List ℕ) × ℕ =>
        q.1.1.arcs.any fun e => decide (e.1.1 ∈ q.1.2) && (e.1.2 == q.2))
      (encPair (encPair encFlowDAG (encList encNat)) encNat) encBool := by
    apply anyWithInput (by fun_prop)
    have hm : ComputableInPolyTime
        (fun r : ((FlowDAG × List ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => decide (r.2.1.1 ∈ r.1.1.2))
        (encPair (encPair (encPair encFlowDAG (encList encNat)) encNat)
          (encPair (encPair encNat encNat) encNat)) encBool :=
      decide_mem (by fun_prop) (by fun_prop)
    have heq : ComputableInPolyTime
        (fun r : ((FlowDAG × List ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => r.2.1.2 == r.1.2)
        (encPair (encPair (encPair encFlowDAG (encList encNat)) encNat)
          (encPair (encPair encNat encNat) encNat)) encBool :=
      computableInPolyTime_beq_nat (by fun_prop) (by fun_prop)
    exact bool_and' hm heq
  exact bool_or.comp (hmem1.prod hany)

open ComputableInPolyTime in
private theorem computableInPolyTime_FlowDAG_reachableNonempty :
    ComputableInPolyTime (fun p : FlowDAG × ℕ => p.1.reachableNonempty p.2)
      (encPair encFlowDAG encNat) (encList encNat) := by
  unfold FlowDAG.reachableNonempty
  have hrange : ComputableInPolyTime (fun p : FlowDAG × ℕ => List.range p.1.numVerts)
      (encPair encFlowDAG encNat) (encList encNat) :=
    Cslib.Complexity.Graph.RotationCertificate.range_binary' (by fun_prop)
  have hinit : ComputableInPolyTime
      (fun p : FlowDAG × ℕ => (List.range p.1.numVerts).filter fun w =>
        p.1.arcs.any fun e => (e.1.1 == p.2) && (e.1.2 == w))
      (encPair encFlowDAG encNat) (encList encNat) := by
    apply filterWithInput hrange
    apply anyWithInput (by fun_prop)
    exact bool_and' (computableInPolyTime_beq_nat (by fun_prop) (by fun_prop))
      (computableInPolyTime_beq_nat (by fun_prop) (by fun_prop))
  have hstep : ComputableInPolyTime
      (fun q : (FlowDAG × List ℕ) × ℕ => q.1.1.reachStep q.1.2)
      (encPair (encPair encFlowDAG (encList encNat)) encUnary) (encList encNat) :=
    computableInPolyTime_FlowDAG_reachStep.comp (fst _ _)
  have hlist : ComputableInPolyTime (fun p : FlowDAG × ℕ => List.range p.1.numVerts)
      (encPair encFlowDAG encNat) (encList encUnary) :=
    range.comp (by fun_prop)
  have hB := hrange.polyBounded_length
  refine foldlWith (encA := encUnary) (encL := encList encUnary) (encB := encList encNat)
    (par := Prod.fst) (list := fun p => List.range p.1.numVerts)
    (step := fun D acc _ => D.reachStep acc) (by fun_prop) hlist hinit hstep hB ?_
  intro p i _
  cases i with
  | zero =>
    simp only [List.take_zero, List.foldl_nil]
    exact length_encList_filter_le encNat _ _
  | succ i =>
    have htake : (∃ R, ((List.range p.1.numVerts).take (i + 1)).foldl
          (fun acc _ => p.1.reachStep acc)
          ((List.range p.1.numVerts).filter fun w =>
            p.1.arcs.any fun e => (e.1.1 == p.2) && (e.1.2 == w)) = p.1.reachStep R) ∨
        ((List.range p.1.numVerts).take (i + 1)).foldl (fun acc _ => p.1.reachStep acc)
          ((List.range p.1.numVerts).filter fun w =>
            p.1.arcs.any fun e => (e.1.1 == p.2) && (e.1.2 == w)) =
          ((List.range p.1.numVerts).filter fun w =>
            p.1.arcs.any fun e => (e.1.1 == p.2) && (e.1.2 == w)) := by
      cases hL : (List.range p.1.numVerts).take (i + 1) with
      | nil => exact Or.inr rfl
      | cons hd tl =>
        have hne : (hd :: tl) ≠ [] := List.cons_ne_nil _ _
        rw [← List.dropLast_append_getLast hne, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact Or.inl ⟨_, rfl⟩
    rcases htake with ⟨R, h1⟩ | h2
    · rw [h1]; exact length_encList_filter_le encNat _ _
    · rw [h2]; exact length_encList_filter_le encNat _ _

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_FlowDAG_isValidBool :
    ComputableInPolyTime FlowDAG.isValidBool encFlowDAG encBool := by
  unfold FlowDAG.isValidBool
  have hnv_bin : ComputableInPolyTime FlowDAG.numVerts encFlowDAG encNat :=
    unary_to_binary.comp computableInPolyTime_FlowDAG_numVerts
  have hrange : ComputableInPolyTime (fun D : FlowDAG => List.range D.numVerts)
      encFlowDAG (encList encNat) :=
    Cslib.Complexity.Graph.RotationCertificate.range_binary' computableInPolyTime_FlowDAG_numVerts
  have h1 : ComputableInPolyTime (fun D : FlowDAG => decide (D.source < D.numVerts))
      encFlowDAG encBool := binary_lt' computableInPolyTime_FlowDAG_source hnv_bin
  have h2 : ComputableInPolyTime (fun D : FlowDAG => decide (D.sink < D.numVerts))
      encFlowDAG encBool := binary_lt' computableInPolyTime_FlowDAG_sink hnv_bin
  have h3 : ComputableInPolyTime (fun D : FlowDAG => decide (D.source ≠ D.sink))
      encFlowDAG encBool :=
    decide_ne computableInPolyTime_FlowDAG_source computableInPolyTime_FlowDAG_sink
  have h4 : ComputableInPolyTime
      (fun D : FlowDAG => D.arcs.all fun e =>
        decide (e.1.1 < D.numVerts) && decide (e.1.2 < D.numVerts) && decide (0 < e.2))
      encFlowDAG encBool := by
    apply allWithInput computableInPolyTime_FlowDAG_arcs
    have ha1 : ComputableInPolyTime
        (fun p : FlowDAG × ((ℕ × ℕ) × ℕ) => decide (p.2.1.1 < p.1.numVerts))
        (encPair encFlowDAG (encPair (encPair encNat encNat) encNat)) encBool :=
      binary_lt' (by fun_prop) (hnv_bin.comp (fst _ _))
    have ha2 : ComputableInPolyTime
        (fun p : FlowDAG × ((ℕ × ℕ) × ℕ) => decide (p.2.1.2 < p.1.numVerts))
        (encPair encFlowDAG (encPair (encPair encNat encNat) encNat)) encBool :=
      binary_lt' (by fun_prop) (hnv_bin.comp (fst _ _))
    have ha3 : ComputableInPolyTime
        (fun p : FlowDAG × ((ℕ × ℕ) × ℕ) => decide (0 < p.2.2))
        (encPair encFlowDAG (encPair (encPair encNat encNat) encNat)) encBool :=
      binary_lt' (const 0) (by fun_prop)
    exact bool_and' (bool_and' ha1 ha2) ha3
  have h5 : ComputableInPolyTime
      (fun D : FlowDAG => (List.range D.numVerts).all fun v => !(v ∈ D.reachableNonempty v))
      encFlowDAG encBool := by
    apply allWithInput hrange
    exact bool_not.comp
      (decide_mem computableInPolyTime_FlowDAG_reachableNonempty (snd encFlowDAG encNat))
  have h6 : ComputableInPolyTime
      (fun D : FlowDAG => (List.range D.numVerts).all fun v =>
        (D.arcs.all fun e => !(e.1.2 == v)) == (v == D.source))
      encFlowDAG encBool := by
    apply allWithInput hrange
    have hall : ComputableInPolyTime
        (fun p : FlowDAG × ℕ => p.1.arcs.all fun e => !(e.1.2 == p.2))
        (encPair encFlowDAG encNat) encBool := by
      apply allWithInput (by fun_prop)
      exact bool_not.comp (computableInPolyTime_beq_nat (by fun_prop) (by fun_prop))
    have hrhs : ComputableInPolyTime (fun p : FlowDAG × ℕ => p.2 == p.1.source)
        (encPair encFlowDAG encNat) encBool :=
      computableInPolyTime_beq_nat (by fun_prop) (by fun_prop)
    exact (decide_eq' hall hrhs).of_enc_eq fun x => congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  have h7 : ComputableInPolyTime
      (fun D : FlowDAG => (List.range D.numVerts).all fun v =>
        (D.arcs.all fun e => !(e.1.1 == v)) == (v == D.sink))
      encFlowDAG encBool := by
    apply allWithInput hrange
    have hall : ComputableInPolyTime
        (fun p : FlowDAG × ℕ => p.1.arcs.all fun e => !(e.1.1 == p.2))
        (encPair encFlowDAG encNat) encBool := by
      apply allWithInput (by fun_prop)
      exact bool_not.comp (computableInPolyTime_beq_nat (by fun_prop) (by fun_prop))
    have hrhs : ComputableInPolyTime (fun p : FlowDAG × ℕ => p.2 == p.1.sink)
        (encPair encFlowDAG encNat) encBool :=
      computableInPolyTime_beq_nat (by fun_prop) (by fun_prop)
    exact (decide_eq' hall hrhs).of_enc_eq fun x => congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  have h8 : ComputableInPolyTime
      (fun D : FlowDAG => (List.range D.numVerts).all fun v =>
        (v == D.source) || (v == D.sink) ||
          (((D.arcs.filter fun e => e.1.2 == v).map Prod.snd).sum ==
            ((D.arcs.filter fun e => e.1.1 == v).map Prod.snd).sum))
      encFlowDAG encBool := by
    apply allWithInput hrange
    have hin : ComputableInPolyTime
        (fun p : FlowDAG × ℕ => ((p.1.arcs.filter fun e => e.1.2 == p.2).map Prod.snd).sum)
        (encPair encFlowDAG encNat) encNat := by
      have hf : ComputableInPolyTime
          (fun p : FlowDAG × ℕ => p.1.arcs.filter fun e => e.1.2 == p.2)
          (encPair encFlowDAG encNat) (encList (encPair (encPair encNat encNat) encNat)) := by
        apply filterWithInput (by fun_prop)
        exact computableInPolyTime_beq_nat (by fun_prop) (by fun_prop)
      exact binary_sum.comp (mapWith (snd (encPair encNat encNat) encNat |>.comp (snd _ _)) id' hf)
    have hout : ComputableInPolyTime
        (fun p : FlowDAG × ℕ => ((p.1.arcs.filter fun e => e.1.1 == p.2).map Prod.snd).sum)
        (encPair encFlowDAG encNat) encNat := by
      have hf : ComputableInPolyTime
          (fun p : FlowDAG × ℕ => p.1.arcs.filter fun e => e.1.1 == p.2)
          (encPair encFlowDAG encNat) (encList (encPair (encPair encNat encNat) encNat)) := by
        apply filterWithInput (by fun_prop)
        exact computableInPolyTime_beq_nat (by fun_prop) (by fun_prop)
      exact binary_sum.comp (mapWith (snd (encPair encNat encNat) encNat |>.comp (snd _ _)) id' hf)
    have hs : ComputableInPolyTime (fun p : FlowDAG × ℕ => p.2 == p.1.source)
        (encPair encFlowDAG encNat) encBool :=
      computableInPolyTime_beq_nat (by fun_prop) (by fun_prop)
    have ht : ComputableInPolyTime (fun p : FlowDAG × ℕ => p.2 == p.1.sink)
        (encPair encFlowDAG encNat) encBool :=
      computableInPolyTime_beq_nat (by fun_prop) (by fun_prop)
    have heq : ComputableInPolyTime
        (fun p : FlowDAG × ℕ =>
          ((p.1.arcs.filter fun e => e.1.2 == p.2).map Prod.snd).sum ==
            ((p.1.arcs.filter fun e => e.1.1 == p.2).map Prod.snd).sum)
        (encPair encFlowDAG encNat) encBool :=
      computableInPolyTime_beq_nat hin hout
    exact bool_or.comp ((bool_or.comp (hs.prod ht)).prod heq)
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (bool_and' h1 h2) h3) h4) h5) h6) h7) h8

/-! ### Formal decision problems from arXiv:1706.07851 -/

/-- Instance of `$k$-Flow Decomposition` (`k`-FD) and `$\mathcal{U}$-$k$-Flow Decomposition`. -/
@[ext]
structure KFDInstance where
  /-- Input `s`-`t`-DAG with integral flow. -/
  dag : FlowDAG
  /-- Target path count `k`. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `KFDInstance` as `(dag, k)`. -/
@[expose] def encKFD : KFDInstance ↪ List Bool :=
  ⟨fun x => encPair encFlowDAG encNat (x.dag, x.k),
   by
     rintro ⟨d₁, k₁⟩ ⟨d₂, k₂⟩ h
     have h' := (encPair encFlowDAG encNat).injective h
     simp only [Prod.mk.injEq] at h'
     rcases h' with ⟨rfl, rfl⟩
     rfl⟩

open ComputableInPolyTime in
private theorem computableInPolyTime_KFD_tuple :
    ComputableInPolyTime (fun x : KFDInstance => (x.dag, x.k)) encKFD
      (encPair encFlowDAG encNat) :=
  id'.of_enc_eq fun _ => rfl

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_KFD_dag :
    ComputableInPolyTime KFDInstance.dag encKFD encFlowDAG :=
  computableInPolyTime_KFD_tuple.fst'

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_KFD_k :
    ComputableInPolyTime KFDInstance.k encKFD encNat :=
  computableInPolyTime_KFD_tuple.snd'

open ComputableInPolyTime in
theorem computableInPolyTime_KFD_mk {α : Type} {enc : α ↪ List Bool}
    {d : α → FlowDAG} {k : α → ℕ}
    (hd : ComputableInPolyTime d enc encFlowDAG)
    (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun x => KFDInstance.mk (d x) (k x)) enc encKFD :=
  (hd.prod hk).of_enc_eq fun _ => rfl

/-- **Problem: `$k$-Flow Decomposition` (`k`-FD)** (Section 1, L258-261): given `(G, f, k)`,
does `(G, f)` admit an integral flow decomposition using at most `k` paths? -/
@[expose] def KFD : Set KFDInstance :=
  { x | ∃ h : x.dag.IsValid, 0 < x.k ∧ HasFlowDecompLe (x.dag.toStDAG h) (x.dag.toStFlow h) x.k }

theorem encKFD_apply (x : KFDInstance) :
    encKFD x = encPair encFlowDAG encNat (x.dag, x.k) := rfl

theorem mem_KFD_iff (x : KFDInstance) :
    x ∈ KFD ↔
      ∃ h : x.dag.IsValid, 0 < x.k ∧ HasFlowDecompLe (x.dag.toStDAG h) (x.dag.toStFlow h) x.k :=
  Iff.rfl

/-- **Problem: `$\mathcal{U}$-$k$-Flow Decomposition` (`U`-`k`FD)** (Section 5, L918-921): given
`(G, f, k)`, does `(G, f)` admit a flow decomposition into `k` paths whose weights lie in `U`? -/
@[expose] def UKFD (U : Set ℕ) : Set KFDInstance :=
  { x | ∃ h : x.dag.IsValid, 0 < x.k ∧
      HasWeightRestrictedFlowDecomp (x.dag.toStDAG h) (x.dag.toStFlow h) U x.k }

theorem mem_UKFD_iff (U : Set ℕ) (x : KFDInstance) :
    x ∈ UKFD U ↔
      ∃ h : x.dag.IsValid, 0 < x.k ∧
        HasWeightRestrictedFlowDecomp (x.dag.toStDAG h) (x.dag.toStFlow h) U x.k :=
  Iff.rfl

/-- Instance of `$\mathcal{U}$-$k$-Flow Routing` (`U`-`k`FR) (Section 5, L922-926). -/
@[ext]
structure UKFRInstance where
  /-- Input `s`-`t`-DAG with integral flow. -/
  dag : FlowDAG
  /-- Prescribed weight tuple `(w_1, ..., w_k)`. -/
  weights : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `UKFRInstance` as `(dag, weights)`. -/
@[expose] def encUKFR : UKFRInstance ↪ List Bool :=
  ⟨fun x => encPair encFlowDAG (encList encNat) (x.dag, x.weights),
   by
     rintro ⟨d₁, w₁⟩ ⟨d₂, w₂⟩ h
     have h' := (encPair encFlowDAG (encList encNat)).injective h
     simp only [Prod.mk.injEq] at h'
     rcases h' with ⟨rfl, rfl⟩
     rfl⟩

open ComputableInPolyTime in
private theorem computableInPolyTime_UKFR_tuple :
    ComputableInPolyTime (fun x : UKFRInstance => (x.dag, x.weights)) encUKFR
      (encPair encFlowDAG (encList encNat)) :=
  id'.of_enc_eq fun _ => rfl

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_UKFR_dag :
    ComputableInPolyTime UKFRInstance.dag encUKFR encFlowDAG :=
  computableInPolyTime_UKFR_tuple.fst'

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_UKFR_weights :
    ComputableInPolyTime UKFRInstance.weights encUKFR (encList encNat) :=
  computableInPolyTime_UKFR_tuple.snd'

open ComputableInPolyTime in
theorem computableInPolyTime_UKFR_mk {α : Type} {enc : α ↪ List Bool}
    {d : α → FlowDAG} {w : α → List ℕ}
    (hd : ComputableInPolyTime d enc encFlowDAG)
    (hw : ComputableInPolyTime w enc (encList encNat)) :
    ComputableInPolyTime (fun x => UKFRInstance.mk (d x) (w x)) enc encUKFR :=
  (hd.prod hw).of_enc_eq fun _ => rfl

/-- **Problem: `$\mathcal{U}$-$k$-Flow Routing` (`U`-`k`FR)** (Section 5, L922-926): given
`(G, f, w)` with `w_i ∈ U`, is there a flow decomposition into `k = |w|` paths with respective
weights `w`? -/
@[expose] def UKFR (U : Set ℕ) : Set UKFRInstance :=
  { x | ∃ h : x.dag.IsValid, 0 < x.weights.length ∧ (∀ w ∈ x.weights, w ∈ U) ∧
      HasPrescribedWeightFlowDecomp (x.dag.toStDAG h) (x.dag.toStFlow h) x.weights.length
        (fun j => x.weights[j.val]) }

theorem encUKFR_apply (x : UKFRInstance) :
    encUKFR x = encPair encFlowDAG (encList encNat) (x.dag, x.weights) := rfl

theorem mem_UKFR_iff (U : Set ℕ) (x : UKFRInstance) :
    x ∈ UKFR U ↔
      ∃ h : x.dag.IsValid, 0 < x.weights.length ∧ (∀ w ∈ x.weights, w ∈ U) ∧
        HasPrescribedWeightFlowDecomp (x.dag.toStDAG h) (x.dag.toStFlow h) x.weights.length
          (fun j => x.weights[j.val]) :=
  Iff.rfl

/-- Instance of `$k$-Flow Weight Assignment` (`k`FWA) (Section 6, L1063-1068): a flow DAG and a
prescribed list of `s`-`t`-paths (each given as a list of arc indices). -/
@[ext]
structure KFWAInstance where
  /-- Input `s`-`t`-DAG with integral flow. -/
  dag : FlowDAG
  /-- Prescribed `s`-`t`-paths `P = [p_1, ..., p_k]`, each encoded as a list of arc indices. -/
  paths : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `KFWAInstance` as `(dag, paths)`. -/
@[expose] def encKFWA : KFWAInstance ↪ List Bool :=
  ⟨fun x => encPair encFlowDAG (encList (encList encNat)) (x.dag, x.paths),
   by
     rintro ⟨d₁, p₁⟩ ⟨d₂, p₂⟩ h
     have h' := (encPair encFlowDAG (encList (encList encNat))).injective h
     simp only [Prod.mk.injEq] at h'
     rcases h' with ⟨rfl, rfl⟩
     rfl⟩

open ComputableInPolyTime in
private theorem computableInPolyTime_KFWA_tuple :
    ComputableInPolyTime (fun x : KFWAInstance => (x.dag, x.paths)) encKFWA
      (encPair encFlowDAG (encList (encList encNat))) :=
  id'.of_enc_eq fun _ => rfl

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_KFWA_dag :
    ComputableInPolyTime KFWAInstance.dag encKFWA encFlowDAG :=
  computableInPolyTime_KFWA_tuple.fst'

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_KFWA_paths :
    ComputableInPolyTime KFWAInstance.paths encKFWA (encList (encList encNat)) :=
  computableInPolyTime_KFWA_tuple.snd'

open ComputableInPolyTime in
theorem computableInPolyTime_KFWA_mk {α : Type} {enc : α ↪ List Bool}
    {d : α → FlowDAG} {p : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encFlowDAG)
    (hp : ComputableInPolyTime p enc (encList (encList encNat))) :
    ComputableInPolyTime (fun x => KFWAInstance.mk (d x) (p x)) enc encKFWA :=
  (hd.prod hp).of_enc_eq fun _ => rfl

/-- **Problem: `$k$-Flow Weight Assignment` (`k`FWA)** (Section 6, L1063-1068): given `(G, f, P)`
where `P` is a prescribed family of `s`-`t`-paths, do there exist positive integral weights `w`
such that `(P, w)` is a flow decomposition of `(G, f)`? -/
@[expose] def KFWA : Set KFWAInstance :=
  { x | ∃ h : x.dag.IsValid, 0 < x.paths.length ∧
      ∃ P : Fin x.paths.length → StPath (x.dag.toStDAG h),
        (∀ j : Fin x.paths.length, (P j).arcs.map Fin.val = x.paths[j.val]) ∧
        ∃ w : Fin x.paths.length → ℕ,
          IsFlowDecomp (x.dag.toStDAG h) (x.dag.toStFlow h) x.paths.length P w }

theorem encKFWA_apply (x : KFWAInstance) :
    encKFWA x = encPair encFlowDAG (encList (encList encNat)) (x.dag, x.paths) := rfl

/-- Instance of `Exact 3-Hitting Set` (`X3HS`) (Section 6, L1074-1080): universe `{0, ..., n-1}`
and a collection of 3-element subsets `(a, b, c)`. -/
@[ext]
structure X3HSInstance where
  /-- Size `|U|` of the finite universe `U = {0, ..., univSize - 1}`. -/
  univSize : ℕ
  /-- Collection of triads `(a, b, c)` of 3 distinct elements of `U`. -/
  triads : List ((ℕ × ℕ) × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `X3HSInstance` with `univSize` in unary and triads in binary. -/
@[expose] def encX3HS : X3HSInstance ↪ List Bool :=
  ⟨fun x => encPair encUnary (encList (encPair (encPair encNat encNat) encNat))
      (x.univSize, x.triads),
   by
     rintro ⟨n₁, t₁⟩ ⟨n₂, t₂⟩ h
     have h' := (encPair encUnary
       (encList (encPair (encPair encNat encNat) encNat))).injective h
     simp only [Prod.mk.injEq] at h'
     rcases h' with ⟨rfl, rfl⟩
     rfl⟩

open ComputableInPolyTime in
private theorem computableInPolyTime_X3HS_tuple :
    ComputableInPolyTime (fun x : X3HSInstance => (x.univSize, x.triads)) encX3HS
      (encPair encUnary (encList (encPair (encPair encNat encNat) encNat))) :=
  id'.of_enc_eq fun _ => rfl

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_X3HS_univSize :
    ComputableInPolyTime X3HSInstance.univSize encX3HS encUnary :=
  computableInPolyTime_X3HS_tuple.fst'

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_X3HS_triads :
    ComputableInPolyTime X3HSInstance.triads encX3HS
      (encList (encPair (encPair encNat encNat) encNat)) :=
  computableInPolyTime_X3HS_tuple.snd'

open ComputableInPolyTime in
theorem computableInPolyTime_X3HS_mk {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {t : α → List ((ℕ × ℕ) × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc (encList (encPair (encPair encNat encNat) encNat))) :
    ComputableInPolyTime (fun x => X3HSInstance.mk (n x) (t x)) enc encX3HS :=
  (hn.prod ht).of_enc_eq fun _ => rfl

/-- **Problem: `Exact 3-Hitting Set` (`X3HS`)** (Section 6, L1074-1080): every triad consists of 3
distinct elements of `{0, ..., univSize - 1}` and there is a subset `X ⊆ U` hitting each triad in
exactly one element. -/
@[expose] def X3HS : Set X3HSInstance :=
  { x | (∀ tr ∈ x.triads,
          tr.1.1 < x.univSize ∧ tr.1.2 < x.univSize ∧ tr.2 < x.univSize ∧
          tr.1.1 ≠ tr.1.2 ∧ tr.1.1 ≠ tr.2 ∧ tr.1.2 ≠ tr.2) ∧
        ∃ X : Finset ℕ, (∀ u ∈ X, u < x.univSize) ∧
          ∀ tr ∈ x.triads, ({tr.1.1, tr.1.2, tr.2} ∩ X).card = 1 }

theorem encX3HS_apply (x : X3HSInstance) :
    encX3HS x =
      encPair encUnary (encList (encPair (encPair encNat encNat) encNat))
        (x.univSize, x.triads) := rfl

end Papers.arxiv_1706_07851
