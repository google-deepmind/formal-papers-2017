module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, I. Vinod Reddy, "The
   Parameterized Complexity of Happy Colorings", arXiv:1708.03853v1,
   https://arxiv.org/abs/1708.03853v1. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_1708_03853.Cographs
public import Papers.arxiv_1708_03853.Defs
public import Papers.arxiv_1708_03853.TreewidthDPCommon
public import Papers.arxiv_1708_03853.TreewidthDecompCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Tactic.Linarith

/-!
# Treewidth DP Core for `MaxHappyEdges`: Definitions and Polynomial-Time Bound

Defines the bottom-up treewidth dynamic programming algorithm `dpMHE` and unary-budget driver
`tryMHETreewidth` for `MaxHappyEdges`, and proves polynomial-time computability in `(x, B_unary)`.

## Main definitions

* `Papers.«arxiv-1708.03853».dpMHE`, `Papers.«arxiv-1708.03853».tryMHETreewidth`

## Main results

* `Papers.«arxiv-1708.03853».computableInPolyTime_tryMHETreewidth`
-/
namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 1. Bottom-up DP definitions for `MHE` on a flat tree decomposition -/

/-- Upper cap `|V|²` on happy edge counts used to bound DP table entries. -/
@[expose]
def mheEdgeCap (x : HappyColoringInstance) : ℕ :=
  x.graph.vertices.length * x.graph.vertices.length

theorem mheEdgeCap_eq_sq (x : HappyColoringInstance) :
    mheEdgeCap x = x.graph.vertices.length * x.graph.vertices.length :=
  rfl

/-- Number of happy edges in `childBag` not already having both endpoints in `parentBag`. -/
@[expose]
def bagNewHappyEdges (x : HappyColoringInstance) (B : ℕ)
    (parentBag childBag : List ℕ) (childCode : ℕ) : ℕ :=
  (childBag.flatMap fun u =>
    childBag.filter fun v =>
      decide (u < v) && x.graph.adjBool u v &&
      !(parentBag.any (fun p => decide (p = u)) && parentBag.any (fun p => decide (p = v))) &&
      decide (bagColorAt x.numColors B childBag childCode u =
        bagColorAt x.numColors B childBag childCode v)).length

theorem bagNewHappyEdges_eq_length (x : HappyColoringInstance) (B : ℕ)
    (parentBag childBag : List ℕ) (childCode : ℕ) :
    bagNewHappyEdges x B parentBag childBag childCode =
      (childBag.flatMap fun u =>
        childBag.filter fun v =>
          decide (u < v) && x.graph.adjBool u v &&
          !(parentBag.any (fun p => decide (p = u)) && parentBag.any (fun p => decide (p = v))) &&
          decide (bagColorAt x.numColors B childBag childCode u =
            bagColorAt x.numColors B childBag childCode v)).length :=
  rfl

/-- Maximum contribution of a single child bag `childBag` compatible with `parentCode`. -/
@[expose]
def dpMHEChildBest (x : HappyColoringInstance) (B : ℕ)
    (parentBag childBag : List ℕ) (childTbl : List (Option ℕ)) (parentCode : ℕ) : Option ℕ :=
  let numChildCodes := powCapped x.numColors childBag.length B
  let cap := mheEdgeCap x
  maxOptionList ((List.range numChildCodes).map fun childCode =>
    if bagCodesAgree x.numColors B parentBag parentCode childBag childCode then
      (childTbl.getD childCode none).map fun val =>
        min cap (val + bagNewHappyEdges x B parentBag childBag childCode)
    else none)

/-- Bottom-up `MHE` DP table for the next unprocessed node in `nodes`. -/
@[expose]
def dpMHENodeTable (x : HappyColoringInstance) (B : ℕ) (nodes : List TDNode)
    (tables : List (List (Option ℕ))) : List (Option ℕ) :=
  let i := nodes.length - 1 - tables.length
  let nd := nodes.getD i ([], [])
  let bag := nd.1
  let ch := nd.2
  let numCodes := powCapped x.numColors bag.length B
  let cap := mheEdgeCap x
  (List.range numCodes).map fun code =>
    if bagCodeValid x B bag code then
      (sumOptionList (ch.map fun c =>
        let cNode := nodes.getD c ([], [])
        let cTbl := tables.getD (c - (i + 1)) []
        dpMHEChildBest x B bag cNode.1 cTbl code)).map (min cap)
    else none

theorem dpMHENodeTable_eq_map (x : HappyColoringInstance) (B : ℕ) (nodes : List TDNode)
    (tables : List (List (Option ℕ))) :
    dpMHENodeTable x B nodes tables =
      let i := nodes.length - 1 - tables.length
      let nd := nodes.getD i ([], [])
      let bag := nd.1
      let ch := nd.2
      (List.range (powCapped x.numColors bag.length B)).map fun code =>
        if bagCodeValid x B bag code then
          (sumOptionList (ch.map fun c =>
            let cNode := nodes.getD c ([], [])
            let cTbl := tables.getD (c - (i + 1)) []
            dpMHEChildBest x B bag cNode.1 cTbl code)).map (min (mheEdgeCap x))
        else none :=
  rfl

/-- Single bottom-up step prepending the DP table for the next node in `nodes`. -/
@[expose]
def dpMHEStep (x : HappyColoringInstance) (B : ℕ) (nodes : List TDNode)
    (tables : List (List (Option ℕ))) : List (List (Option ℕ)) :=
  dpMHENodeTable x B nodes tables :: tables

theorem dpMHEStep_eq_cons (x : HappyColoringInstance) (B : ℕ) (nodes : List TDNode)
    (tables : List (List (Option ℕ))) :
    dpMHEStep x B nodes tables = dpMHENodeTable x B nodes tables :: tables :=
  rfl

/-- Maximum happy edge count computed by bottom-up DP over flat tree decomposition `nodes`. -/
@[expose]
def dpMHE (x : HappyColoringInstance) (B : ℕ) (nodes : List TDNode) : Option ℕ :=
  let tables := (dpMHEStep x B nodes)^[nodes.length] []
  let rootTbl := tables.headD []
  let rootBag := (nodes.getD 0 ([], [])).1
  let numCodes := powCapped x.numColors rootBag.length B
  maxOptionList ((List.range numCodes).map fun code =>
    (rootTbl.getD code none).map fun val =>
      val + bagNewHappyEdges x B [] rootBag code)

/-- Unary-budget decision procedure for `MaxHappyEdges` parameterized by colors plus treewidth. -/
@[expose]
def tryMHETreewidth (p : HappyColoringInstance × ℕ) : Option Bool :=
  let x := p.1
  let B := p.2
  if !validPrecolors x then some false
  else if x.graph.vertices.isEmpty then some (decide (x.target = 0))
  else if decide (x.numColors = 0) then some false
  else
    match (List.range B).find? fun w =>
      decide (powCapped 2 (3 * (w + 1) + 3) B ≤ B) &&
      decide (powCapped x.numColors (4 * (w + 1) + 3) B ≤ B) &&
      (buildTreeDecomp x.graph w B).isSome with
    | none => none
    | some w =>
      match buildTreeDecomp x.graph w B with
      | none => none
      | some nodes =>
        (dpMHE x B nodes).map fun opt => decide (x.target ≤ opt)

theorem tryMHETreewidth_eq_ite (x : HappyColoringInstance) (B : ℕ) :
    tryMHETreewidth (x, B) =
      if !validPrecolors x then some false
      else if x.graph.vertices.isEmpty then some (decide (x.target = 0))
      else if decide (x.numColors = 0) then some false
      else
        match (List.range B).find? fun w =>
          decide (powCapped 2 (3 * (w + 1) + 3) B ≤ B) &&
          decide (powCapped x.numColors (4 * (w + 1) + 3) B ≤ B) &&
          (buildTreeDecomp x.graph w B).isSome with
        | none => none
        | some w =>
          match buildTreeDecomp x.graph w B with
          | none => none
          | some nodes =>
            (dpMHE x B nodes).map fun opt => decide (x.target ≤ opt) :=
  rfl

/-! ### 4. Polynomial-time computability of `dpMHE` and `tryMHETreewidth` -/

private abbrev DPEncTable : Type := List (Option ℕ)
private abbrev encDPTable : DPEncTable ↪ List Bool := encList (encOption encNat)
private abbrev encDPTables : List DPEncTable ↪ List Bool := encList encDPTable

private theorem computableInPolyTime_mheEdgeCap :
    ComputableInPolyTime mheEdgeCap encHappyColoringInstance encNat := by
  unfold mheEdgeCap
  have hV : ComputableInPolyTime (fun x : HappyColoringInstance => x.graph.vertices)
      encHappyColoringInstance (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp (computableInPolyTime_graph.of_enc_eq fun _ => rfl)
  have hlen := (ComputableInPolyTime.length_list_binary encNat).comp hV
  exact ComputableInPolyTime.binary_mul' hlen hlen

private theorem computableInPolyTime_bagNewHappyEdges :
    ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ) =>
        bagNewHappyEdges q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2)
      (encPair (encPair encHappyColoringInstance encUnary)
        (encPair (encPair (encList encNat) (encList encNat)) encNat)) encNat := by
  unfold bagNewHappyEdges
  let encQ := encPair (encPair encHappyColoringInstance encUnary)
    (encPair (encPair (encList encNat) (encList encNat)) encNat)
  have hcb : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ) => q.2.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hflat : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ) =>
        q.2.1.2.flatMap fun u =>
          q.2.1.2.filter fun v =>
            decide (u < v) && q.1.1.graph.adjBool u v &&
            !(q.2.1.1.any (fun p => decide (p = u)) && q.2.1.1.any (fun p => decide (p = v))) &&
            decide (bagColorAt q.1.1.numColors q.1.2 q.2.1.2 q.2.2 u =
              bagColorAt q.1.1.numColors q.1.2 q.2.1.2 q.2.2 v))
      encQ (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hcb ?_
    let encR := encPair encQ encNat
    have hq : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ)) × ℕ => r.1)
        encR encQ := ComputableInPolyTime.fst _ _
    refine ComputableInPolyTime.filterWithInput (hcb.comp hq) ?_
    let encS := encPair encR encNat
    have hr : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ => s.1)
        encS encR := ComputableInPolyTime.fst _ _
    have hx : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ =>
          s.1.1.1.1) encS encHappyColoringInstance :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (hq.comp hr))
    have hB : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ =>
          s.1.1.1.2) encS encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (hq.comp hr))
    have hpb : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ =>
          s.1.1.2.1.1) encS (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (hq.comp hr)))
    have hcb' : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ =>
          s.1.1.2.1.2) encS (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (hq.comp hr)))
    have hcc : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ =>
          s.1.1.2.2) encS encNat :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (hq.comp hr))
    have hu : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ => s.1.2)
        encS encNat := (ComputableInPolyTime.snd _ _).comp hr
    have hv : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ => s.2)
        encS encNat := ComputableInPolyTime.snd _ _
    have hlt := ComputableInPolyTime.binary_lt.comp (hu.prod hv)
    have hadj := Graph.computableInPolyTime_adjBool_comp
      (computableInPolyTime_graph.comp hx) hu hv
    have hpu : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ =>
          s.1.1.2.1.1.any fun p => decide (p = s.1.2)) encS encBool := by
      refine ComputableInPolyTime.anyWithInput hpb ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (hu.comp (ComputableInPolyTime.fst _ _))
    have hpv : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ =>
          s.1.1.2.1.1.any fun p => decide (p = s.2)) encS encBool := by
      refine ComputableInPolyTime.anyWithInput hpb ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (hv.comp (ComputableInPolyTime.fst _ _))
    have hL := computableInPolyTime_numColors.comp hx
    have hcolu : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ =>
          bagColorAt s.1.1.1.1.numColors s.1.1.1.2 s.1.1.2.1.2 s.1.1.2.2 s.1.2)
        encS encNat :=
      (computableInPolyTime_bagColorAt.comp (((hL.prod hB).prod hcb').prod (hcc.prod hu)))
        |>.of_enc_eq fun _ => rfl
    have hcolv : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ =>
          bagColorAt s.1.1.1.1.numColors s.1.1.1.2 s.1.1.2.1.2 s.1.1.2.2 s.2)
        encS encNat :=
      (computableInPolyTime_bagColorAt.comp (((hL.prod hB).prod hcb').prod (hcc.prod hv)))
        |>.of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hlt hadj)
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and' hpu hpv)))
      (ComputableInPolyTime.decide_eq' hcolu hcolv)
  exact (ComputableInPolyTime.length_list_binary encNat).comp hflat

private theorem computableInPolyTime_dpMHEChildBest :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ) =>
        dpMHEChildBest q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encHappyColoringInstance encUnary)
        (encPair (encList encNat) (encList encNat))) (encPair encDPTable encNat))
      (encOption encNat) := by
  unfold dpMHEChildBest
  let encQ := encPair (encPair (encPair encHappyColoringInstance encUnary)
    (encPair (encList encNat) (encList encNat))) (encPair encDPTable encNat)
  have hx : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ) => q.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hB : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ) => q.1.1.2)
      encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcb : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ) => q.1.2.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hnum : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ) =>
        powCapped q.1.1.1.numColors q.1.2.2.length q.1.1.2) encQ encUnary :=
    (computableInPolyTime_powCapped_unary.comp
      ((computableInPolyTime_numColors.comp hx).prod
        (((ComputableInPolyTime.length_list encNat).comp hcb).prod hB))).of_enc_eq fun _ => rfl
  have hrng := ComputableInPolyTime.range.comp hnum
  have hmap : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ) =>
        (List.range (powCapped q.1.1.1.numColors q.1.2.2.length q.1.1.2)).map fun childCode =>
          if bagCodesAgree q.1.1.1.numColors q.1.1.2 q.1.2.1 q.2.2 q.1.2.2 childCode then
            (q.2.1.getD childCode none).map fun val =>
              min (mheEdgeCap q.1.1.1)
                (val + bagNewHappyEdges q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 childCode)
          else none)
      encQ (encList (encOption encNat)) := by
    refine ComputableInPolyTime.mapWithInput hrng ?_
    let encR := encPair encQ encUnary
    have hq : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ)) × ℕ =>
          r.1) encR encQ := ComputableInPolyTime.fst _ _
    have hccU : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ)) × ℕ =>
          r.2) encR encUnary := ComputableInPolyTime.snd _ _
    have hccB : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ)) × ℕ =>
          r.2) encR encNat := ComputableInPolyTime.unary_to_binary.comp hccU
    have hx' := hx.comp hq
    have hB' := hB.comp hq
    have hpb' : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ)) × ℕ =>
          r.1.1.2.1) encR (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hq))
    have hcb' := hcb.comp hq
    have htbl' : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ)) × ℕ =>
          r.1.2.1) encR (encList (encOption encNat)) :=
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hq)).of_enc_eq
        fun _ => rfl
    have hpc' : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ)) × ℕ =>
          r.1.2.2) encR encNat :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hq)
    have hagr : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ)) × ℕ =>
          bagCodesAgree r.1.1.1.1.numColors r.1.1.1.2 r.1.1.2.1 r.1.2.2 r.1.1.2.2 r.2)
        encR encBool :=
      (computableInPolyTime_bagCodesAgree.comp
        (((computableInPolyTime_numColors.comp hx').prod hB').prod
          ((hpb'.prod hpc').prod (hcb'.prod hccB)))).of_enc_eq fun _ => rfl
    have hget : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ)) × ℕ =>
          r.1.2.1.getD r.2 none) encR (encOption encNat) :=
      ComputableInPolyTime.listGetDWithInput htbl' hccU none
    have hnew : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ)) × ℕ =>
          bagNewHappyEdges r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2 r.2) encR encNat :=
      (computableInPolyTime_bagNewHappyEdges.comp
        ((hx'.prod hB').prod ((hpb'.prod hcb').prod hccB))).of_enc_eq fun _ => rfl
    have hcap := computableInPolyTime_mheEdgeCap.comp hx'
    have hoptMap : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (DPEncTable × ℕ)) × ℕ =>
          (r.1.2.1.getD r.2 none).map fun val =>
            min (mheEdgeCap r.1.1.1.1)
              (val + bagNewHappyEdges r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2 r.2))
        encR (encOption encNat) := by
      refine ComputableInPolyTime.optionMapWithInput hget ?_
      have hcap' := hcap.comp (ComputableInPolyTime.fst encR encNat)
      have hsum' := ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd encR encNat)
        (hnew.comp (ComputableInPolyTime.fst encR encNat))
      have hle' := ComputableInPolyTime.binary_le.comp (hcap'.prod hsum')
      exact (ComputableInPolyTime.ite hle' hcap' hsum').of_enc_eq fun s => by
        dsimp only [Function.comp_apply]
        by_cases h : mheEdgeCap s.1.1.1.1.1 ≤
            s.2 + bagNewHappyEdges s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2.1 s.1.1.1.2.2 s.1.2
        · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left h]
        · have hgt : s.2 + bagNewHappyEdges s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2.1 s.1.1.1.2.2 s.1.2 ≤
              mheEdgeCap s.1.1.1.1.1 := by omega
          simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right hgt]
    exact ComputableInPolyTime.ite hagr hoptMap (ComputableInPolyTime.const none)
  exact computableInPolyTime_maxOptionList.comp hmap

private theorem computableInPolyTime_dpMHENodeTable :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable =>
        dpMHENodeTable q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encHappyColoringInstance encUnary) (encList encTDNode))
        encDPTables) encDPTable := by
  unfold dpMHENodeTable
  let encCtx := encPair (encPair encHappyColoringInstance encUnary) (encList encTDNode)
  let encQ := encPair encCtx encDPTables
  have hx : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable => q.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hB : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable => q.1.1.2)
      encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hnodes : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable => q.1.2)
      encQ (encList encTDNode) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have htables : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable => q.2)
      encQ (encList encDPTable) :=
    (ComputableInPolyTime.snd _ _).of_enc_eq fun _ => rfl
  have hi : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable =>
        q.1.2.length - 1 - q.2.length) encQ encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub'
        ((ComputableInPolyTime.length_list encTDNode).comp hnodes)
        (ComputableInPolyTime.const 1))
      ((ComputableInPolyTime.length_list encDPTable).comp htables)
  have hnd : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable =>
        q.1.2.getD (q.1.2.length - 1 - q.2.length) ([], [])) encQ encTDNode :=
    ComputableInPolyTime.listGetDWithInput hnodes hi ([], [])
  have hbag : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable =>
        (q.1.2.getD (q.1.2.length - 1 - q.2.length) ([], [])).1) encQ (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp (hnd.of_enc_eq fun _ => rfl)
  have hch : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable =>
        (q.1.2.getD (q.1.2.length - 1 - q.2.length) ([], [])).2) encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (hnd.of_enc_eq fun _ => rfl)
  have hnum : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable =>
        powCapped q.1.1.1.numColors
          (q.1.2.getD (q.1.2.length - 1 - q.2.length) ([], [])).1.length q.1.1.2)
      encQ encUnary :=
    (computableInPolyTime_powCapped_unary.comp
      ((computableInPolyTime_numColors.comp hx).prod
        (((ComputableInPolyTime.length_list encNat).comp hbag).prod hB))).of_enc_eq fun _ => rfl
  have hrng := ComputableInPolyTime.range.comp hnum
  refine (ComputableInPolyTime.mapWithInput hrng ?_).of_enc_eq fun _ => rfl
  let encR := encPair encQ encUnary
  have hq : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable) × ℕ => r.1)
      encR encQ := ComputableInPolyTime.fst _ _
  have hcodeB : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable) × ℕ => r.2)
      encR encNat := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  have hx' := hx.comp hq
  have hB' := hB.comp hq
  have hbag' := hbag.comp hq
  have hval : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable) × ℕ =>
        bagCodeValid r.1.1.1.1 r.1.1.1.2
          (r.1.1.2.getD (r.1.1.2.length - 1 - r.1.2.length) ([], [])).1 r.2)
      encR encBool :=
    (computableInPolyTime_bagCodeValid.comp
      ((hx'.prod hB').prod (hbag'.prod hcodeB))).of_enc_eq fun _ => rfl
  have hchVals : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable) × ℕ =>
        (r.1.1.2.getD (r.1.1.2.length - 1 - r.1.2.length) ([], [])).2.map fun c =>
          let cNode := r.1.1.2.getD c ([], [])
          let cTbl := r.1.2.getD (c - (r.1.1.2.length - 1 - r.1.2.length + 1)) []
          dpMHEChildBest r.1.1.1.1 r.1.1.1.2
            (r.1.1.2.getD (r.1.1.2.length - 1 - r.1.2.length) ([], [])).1 cNode.1 cTbl r.2)
      encR (encList (encOption encNat)) := by
    refine ComputableInPolyTime.mapWithInput (hch.comp hq) ?_
    let encS := encPair encR encNat
    have hr : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable) × ℕ) × ℕ =>
          s.1) encS encR := ComputableInPolyTime.fst _ _
    have hc : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable) × ℕ) × ℕ =>
          s.2) encS encNat := ComputableInPolyTime.snd _ _
    have hnodesS := (hnodes.comp hq).comp hr
    have htablesS := (htables.comp hq).comp hr
    have hcNode : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable) × ℕ) × ℕ =>
          s.1.1.1.2.getD s.2 ([], [])) encS encTDNode :=
      ComputableInPolyTime.listGetD_binary ([], []) hnodesS hc
    have hcBag : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable) × ℕ) × ℕ =>
          (s.1.1.1.2.getD s.2 ([], [])).1) encS (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp (hcNode.of_enc_eq fun _ => rfl)
    have hi1B : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable) × ℕ) × ℕ =>
          s.1.1.1.2.length - 1 - s.1.1.2.length + 1) encS encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_succ.comp ((hi.comp hq).comp hr))
    have hcIdx : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable) × ℕ) × ℕ =>
          s.2 - (s.1.1.1.2.length - 1 - s.1.1.2.length + 1)) encS encNat :=
      ComputableInPolyTime.binary_sub' hc hi1B
    have hcTbl : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable) × ℕ) × ℕ =>
          s.1.1.2.getD (s.2 - (s.1.1.1.2.length - 1 - s.1.1.2.length + 1)) [])
        encS encDPTable :=
      ComputableInPolyTime.listGetD_binary [] htablesS hcIdx
    exact (computableInPolyTime_dpMHEChildBest.comp
      ((((hx'.comp hr).prod (hB'.comp hr)).prod ((hbag'.comp hr).prod hcBag)).prod
        (hcTbl.prod (hcodeB.comp hr)))).of_enc_eq fun _ => rfl
  have hsum := computableInPolyTime_sumOptionList.comp hchVals
  have hcap := computableInPolyTime_mheEdgeCap.comp hx'
  have hcapped : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable) × ℕ =>
        (sumOptionList ((r.1.1.2.getD (r.1.1.2.length - 1 - r.1.2.length) ([], [])).2.map fun c =>
          dpMHEChildBest r.1.1.1.1 r.1.1.1.2
            (r.1.1.2.getD (r.1.1.2.length - 1 - r.1.2.length) ([], [])).1
            (r.1.1.2.getD c ([], [])).1
            (r.1.2.getD (c - (r.1.1.2.length - 1 - r.1.2.length + 1)) []) r.2)).map
          (min (mheEdgeCap r.1.1.1.1))) encR (encOption encNat) := by
    refine ComputableInPolyTime.optionMapWithInput hsum ?_
    have hcap' := hcap.comp (ComputableInPolyTime.fst encR encNat)
    have hv' := ComputableInPolyTime.snd encR encNat
    have hle' := ComputableInPolyTime.binary_le.comp (hcap'.prod hv')
    exact (ComputableInPolyTime.ite hle' hcap' hv').of_enc_eq fun s => by
      dsimp only [Function.comp_apply]
      by_cases h : mheEdgeCap s.1.1.1.1.1 ≤ s.2
      · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left h]
      · have hgt : s.2 ≤ mheEdgeCap s.1.1.1.1.1 := by omega
        simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right hgt]
  exact ComputableInPolyTime.ite hval hcapped (ComputableInPolyTime.const none)

private theorem dpMHENodeTable_bounds (x : HappyColoringInstance) (B : ℕ) (nodes : List TDNode)
    (tables : List DPEncTable) :
    (dpMHENodeTable x B nodes tables).length ≤ B + 1 ∧
    ∀ o ∈ dpMHENodeTable x B nodes tables, ∀ v, o = some v → v ≤ mheEdgeCap x := by
  unfold dpMHENodeTable
  dsimp only
  refine ⟨by rw [List.length_map, List.length_range]; exact powCapped_le_succ _ _ _, ?_⟩
  intro o ho v hv
  obtain ⟨code, _, hcode⟩ := List.mem_map.mp ho
  rw [hv] at hcode
  split_ifs at hcode with hval
  cases hs : sumOptionList _ with
  | none => rw [hs] at hcode; cases hcode
  | some s =>
    rw [hs, Option.map_some, Option.some.injEq] at hcode
    rw [← hcode]
    exact Nat.min_le_left _ _

private theorem computableInPolyTime_dpMHE :
    ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode => dpMHE q.1.1 q.1.2 q.2)
      (encPair (encPair encHappyColoringInstance encUnary) (encList encTDNode))
      (encOption encNat) := by
  unfold dpMHE
  let encCtx := encPair (encPair encHappyColoringInstance encUnary) (encList encTDNode)
  have hx : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode => q.1.1)
      encCtx encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hB : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode => q.1.2) encCtx encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hnodes : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode => q.2) encCtx (encList encTDNode) :=
    ComputableInPolyTime.snd _ _
  have hsteps : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode => q.2.length) encCtx encUnary :=
    (ComputableInPolyTime.length_list encTDNode).comp hnodes
  have hinit : ComputableInPolyTime
      (fun _ : (HappyColoringInstance × ℕ) × List TDNode => ([] : List DPEncTable))
      encCtx encDPTables := ComputableInPolyTime.const []
  have hstep : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × List TDNode) × List DPEncTable =>
        dpMHEStep r.1.1.1 r.1.1.2 r.1.2 r.2)
      (encPair encCtx encDPTables) encDPTables := by
    unfold dpMHEStep
    exact ((ComputableInPolyTime.cons encDPTable).comp
      (computableInPolyTime_dpMHENodeTable.prod (ComputableInPolyTime.snd _ _))).of_enc_eq
      fun _ => rfl
  have hinv : ∀ (x : HappyColoringInstance) (B : ℕ) (nodes : List TDNode) (t : ℕ),
      let tables := (dpMHEStep x B nodes)^[t] []
      tables.length = t ∧
      ∀ tbl ∈ tables, tbl.length ≤ B + 1 ∧ ∀ o ∈ tbl, ∀ v, o = some v → v ≤ mheEdgeCap x := by
    intro x B nodes t
    induction t with
    | zero => exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
    | succ t ih =>
      dsimp only
      rw [Function.iterate_succ_apply']
      set tables := (dpMHEStep x B nodes)^[t] []
      obtain ⟨hlen, hall⟩ := ih
      unfold dpMHEStep
      refine ⟨by simp [hlen], fun tbl htbl => ?_⟩
      rcases List.mem_cons.mp htbl with rfl | hmem
      · exact dpMHENodeTable_bounds x B nodes tables
      · exact hall tbl hmem
  have hbound : PolyBounded (fun q : (HappyColoringInstance × ℕ) × List TDNode => (encCtx q).length)
      (fun q =>
        let L := (encCtx q).length
        L * (2 * ((L + 1) * (2 * (L * L + 4) + 1)) + 1)) := by
    refine PolyBounded.of_forall_le 100 4 fun q => ?_
    dsimp only
    set L := (encCtx q).length
    have h4 : (L + 1) ^ 4 = L * L * L * L + 4 * L * L * L + 6 * L * L + 4 * L + 1 := by ring
    nlinarith
  have hiter : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode =>
        (dpMHEStep q.1.1 q.1.2 q.2)^[q.2.length] []) encCtx encDPTables := by
    refine ComputableInPolyTime.iterateWith
      (step := fun q : (HappyColoringInstance × ℕ) × List TDNode => dpMHEStep q.1.1 q.1.2 q.2)
      (ComputableInPolyTime.id' (encIn := encCtx)) hsteps hinit hstep hbound ?_
    intro q i hi
    obtain ⟨hlen, hall⟩ := hinv q.1.1 q.1.2 q.2 i
    set L := (encCtx q).length
    have hnodes_L : q.2.length ≤ L := by
      have h1 : q.2.length ≤ (encList encTDNode q.2).length :=
        SizedListEncoding.length_le (encA := encTDNode) (encL := encList encTDNode) q.2
      have h2 : (encList encTDNode q.2).length ≤ L := by
        simp only [L, encCtx, length_encPair]; omega
      omega
    have hB_L : q.1.2 ≤ L := by
      have h1 : (encUnary q.1.2).length = q.1.2 := List.length_replicate
      have h2 : (encUnary q.1.2).length ≤ L := by
        simp only [L, encCtx, length_encPair]; omega
      omega
    have hV_L : q.1.1.graph.vertices.length ≤ L := by
      have h1 := length_vertices_le_encHappyColoringInstance q.1.1
      have h2 : (encHappyColoringInstance q.1.1).length ≤ L := by
        simp only [L, encCtx, length_encPair]; omega
      omega
    change (encList encDPTable ((dpMHEStep q.1.1 q.1.2 q.2)^[i] [])).length ≤ _
    refine (length_encList_le encDPTable _
      (b := (L + 1) * (2 * (L * L + 4) + 1)) ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    intro tbl htbl
    obtain ⟨htbl_len, htbl_val⟩ := hall tbl htbl
    refine (length_encList_le (encOption encNat) tbl (b := L * L + 4) ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    intro o ho
    cases o with
    | none => simp [encOption_none]
    | some v =>
      have hv_le : v ≤ L * L := (htbl_val (some v) ho v rfl).trans
        (Nat.mul_le_mul hV_L hV_L)
      have h1 := length_encNat_le_log2 hv_le
      have h2 := Nat.log2_le_self (L * L)
      simp only [encOption_some, List.length_cons]
      omega
  have hrootTbl : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode =>
        ((dpMHEStep q.1.1 q.1.2 q.2)^[q.2.length] []).headD [])
      encCtx (encList (encOption encNat)) :=
    ((ComputableInPolyTime.headD (encA := encDPTable) (encL := encDPTables) []).comp hiter)
      |>.of_enc_eq fun _ => rfl
  have hrootBag : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode => (q.2.getD 0 ([], [])).1)
      encCtx (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.listGetDWithInput hnodes (ComputableInPolyTime.const 0) ([], []))
        |>.of_enc_eq fun _ => rfl)
  have hnum : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode =>
        powCapped q.1.1.numColors (q.2.getD 0 ([], [])).1.length q.1.2)
      encCtx encUnary :=
    (computableInPolyTime_powCapped_unary.comp
      ((computableInPolyTime_numColors.comp hx).prod
        (((ComputableInPolyTime.length_list encNat).comp hrootBag).prod hB))).of_enc_eq
      fun _ => rfl
  have hrng := ComputableInPolyTime.range.comp hnum
  have hmap : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode =>
        (List.range (powCapped q.1.1.numColors (q.2.getD 0 ([], [])).1.length q.1.2)).map
          fun code =>
            ((((dpMHEStep q.1.1 q.1.2 q.2)^[q.2.length] []).headD []).getD code none).map
              fun val =>
                val + bagNewHappyEdges q.1.1 q.1.2 [] (q.2.getD 0 ([], [])).1 code)
      encCtx (encList (encOption encNat)) := by
    refine ComputableInPolyTime.mapWithInput hrng ?_
    let encR := encPair encCtx encUnary
    have hq : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × List TDNode) × ℕ => r.1) encR encCtx :=
      ComputableInPolyTime.fst _ _
    have hcU : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × List TDNode) × ℕ => r.2) encR encUnary :=
      ComputableInPolyTime.snd _ _
    have hcB := ComputableInPolyTime.unary_to_binary.comp hcU
    have hget : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × List TDNode) × ℕ =>
          (((dpMHEStep r.1.1.1 r.1.1.2 r.1.2)^[r.1.2.length] []).headD []).getD r.2 none)
        encR (encOption encNat) :=
      ComputableInPolyTime.listGetDWithInput (hrootTbl.comp hq) hcU none
    have hnew : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × List TDNode) × ℕ =>
          bagNewHappyEdges r.1.1.1 r.1.1.2 [] (r.1.2.getD 0 ([], [])).1 r.2)
        encR encNat :=
      (computableInPolyTime_bagNewHappyEdges.comp
        (((hx.comp hq).prod (hB.comp hq)).prod
          (((ComputableInPolyTime.const []).prod (hrootBag.comp hq)).prod hcB))).of_enc_eq
        fun _ => rfl
    refine ComputableInPolyTime.optionMapWithInput hget ?_
    exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd _ _)
      (hnew.comp (ComputableInPolyTime.fst _ _))
  exact computableInPolyTime_maxOptionList.comp hmap

theorem computableInPolyTime_tryMHETreewidth :
    ComputableInPolyTime tryMHETreewidth
      (encPair encHappyColoringInstance encUnary) (encOption encBool) := by
  unfold tryMHETreewidth
  let encP := encPair encHappyColoringInstance encUnary
  have hx : ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => p.1)
      encP encHappyColoringInstance := ComputableInPolyTime.fst _ _
  have hB : ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => p.2) encP encUnary :=
    ComputableInPolyTime.snd _ _
  have hvp := computableInPolyTime_validPrecolors.comp hx
  have hV : ComputableInPolyTime (fun p : HappyColoringInstance × ℕ => p.1.graph.vertices)
      encP (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp
      ((computableInPolyTime_graph.comp hx).of_enc_eq fun _ => rfl)
  have hemp := (ComputableInPolyTime.listIsEmpty' encNat).comp hV
  have hk0 := ComputableInPolyTime.decide_eq'
    (computableInPolyTime_target.comp hx) (ComputableInPolyTime.const 0)
  have hL0 := ComputableInPolyTime.decide_eq'
    (computableInPolyTime_numColors.comp hx) (ComputableInPolyTime.const 0)
  have hfind : ComputableInPolyTime
      (fun p : HappyColoringInstance × ℕ =>
        (List.range p.2).find? fun w =>
          decide (powCapped 2 (3 * (w + 1) + 3) p.2 ≤ p.2) &&
          decide (powCapped p.1.numColors (4 * (w + 1) + 3) p.2 ≤ p.2) &&
          (buildTreeDecomp p.1.graph w p.2).isSome)
      encP (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput (ComputableInPolyTime.range.comp hB) ?_
    let encQ := encPair encP encUnary
    have hp : ComputableInPolyTime (fun q : (HappyColoringInstance × ℕ) × ℕ => q.1) encQ encP :=
      ComputableInPolyTime.fst _ _
    have hw : ComputableInPolyTime (fun q : (HappyColoringInstance × ℕ) × ℕ => q.2) encQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hx' := hx.comp hp
    have hB' := hB.comp hp
    have hBB := ComputableInPolyTime.unary_to_binary.comp hB'
    have he1 : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × ℕ => 3 * (q.2 + 1) + 3) encQ encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
          (ComputableInPolyTime.unary_succ.comp hw))
        (ComputableInPolyTime.const 3)
    have he2 : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × ℕ => 4 * (q.2 + 1) + 3) encQ encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
          (ComputableInPolyTime.unary_succ.comp hw))
        (ComputableInPolyTime.const 3)
    have hp1 : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × ℕ =>
          decide (powCapped 2 (3 * (q.2 + 1) + 3) q.1.2 ≤ q.1.2)) encQ encBool :=
      ComputableInPolyTime.binary_le.comp
        (((computableInPolyTime_powCapped.comp
          ((ComputableInPolyTime.const 2).prod (he1.prod hB'))).of_enc_eq fun _ => rfl).prod hBB)
    have hp2 : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × ℕ =>
          decide (powCapped q.1.1.numColors (4 * (q.2 + 1) + 3) q.1.2 ≤ q.1.2)) encQ encBool :=
      ComputableInPolyTime.binary_le.comp
        (((computableInPolyTime_powCapped.comp
          ((computableInPolyTime_numColors.comp hx').prod (he2.prod hB'))).of_enc_eq
          fun _ => rfl).prod hBB)
    have htd : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × ℕ =>
          (buildTreeDecomp q.1.1.graph q.2 q.1.2).isSome) encQ encBool :=
      ComputableInPolyTime.optionIsSome (encB := encList encTDNode)
        ((computableInPolyTime_buildTreeDecomp.comp
          (((computableInPolyTime_graph.comp hx').prod hw).prod hB')).of_enc_eq fun _ => rfl)
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hp1 hp2) htd
  have hmain : ComputableInPolyTime
      (fun p : HappyColoringInstance × ℕ =>
        match (List.range p.2).find? fun w =>
          decide (powCapped 2 (3 * (w + 1) + 3) p.2 ≤ p.2) &&
          decide (powCapped p.1.numColors (4 * (w + 1) + 3) p.2 ≤ p.2) &&
          (buildTreeDecomp p.1.graph w p.2).isSome with
        | none => none
        | some w =>
          match buildTreeDecomp p.1.graph w p.2 with
          | none => none
          | some nodes =>
            (dpMHE p.1 p.2 nodes).map fun opt => decide (p.1.target ≤ opt))
      encP (encOption encBool) := by
    refine (ComputableInPolyTime.optionElimWithInput hfind (ComputableInPolyTime.const none) ?_)
      |>.of_enc_eq fun p => by
        cases (List.range p.2).find? fun w =>
          decide (powCapped 2 (3 * (w + 1) + 3) p.2 ≤ p.2) &&
          decide (powCapped p.1.numColors (4 * (w + 1) + 3) p.2 ≤ p.2) &&
          (buildTreeDecomp p.1.graph w p.2).isSome <;> rfl
    let encQ := encPair encP encUnary
    have hp : ComputableInPolyTime (fun q : (HappyColoringInstance × ℕ) × ℕ => q.1) encQ encP :=
      ComputableInPolyTime.fst _ _
    have hw : ComputableInPolyTime (fun q : (HappyColoringInstance × ℕ) × ℕ => q.2) encQ encUnary :=
      ComputableInPolyTime.snd _ _
    have htd : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × ℕ => buildTreeDecomp q.1.1.graph q.2 q.1.2)
        encQ (encOption (encList encTDNode)) :=
      (computableInPolyTime_buildTreeDecomp.comp
        (((computableInPolyTime_graph.comp (hx.comp hp)).prod hw).prod (hB.comp hp))).of_enc_eq
        fun _ => rfl
    refine (ComputableInPolyTime.optionElimWithInput htd (ComputableInPolyTime.const none) ?_)
      |>.of_enc_eq fun q => by cases buildTreeDecomp q.1.1.graph q.2 q.1.2 <;> rfl
    let encR := encPair encQ (encList encTDNode)
    have hdp : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × ℕ) × List TDNode =>
          dpMHE r.1.1.1 r.1.1.2 r.2) encR (encOption encNat) :=
      (computableInPolyTime_dpMHE.comp
        ((hp.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))).of_enc_eq
        fun _ => rfl
    refine ComputableInPolyTime.optionMapWithInput hdp ?_
    exact ComputableInPolyTime.binary_le.comp
      ((computableInPolyTime_target.comp
        ((hx.comp hp).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))).prod
        (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hvp)
    (ComputableInPolyTime.const (some false))
    (ComputableInPolyTime.ite hemp
      ((ComputableInPolyTime.optionSome encBool).comp hk0)
      (ComputableInPolyTime.ite hL0 (ComputableInPolyTime.const (some false)) hmain))

end

end Papers.arxiv_1708_03853
