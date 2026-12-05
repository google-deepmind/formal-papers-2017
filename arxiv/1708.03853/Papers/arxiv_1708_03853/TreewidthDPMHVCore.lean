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
# Treewidth DP Core for `MaxHappyVertices`: Definitions and Polynomial-Time Bound

Defines the bottom-up treewidth dynamic programming algorithm `dpMHV` and unary-budget driver
`tryMHVTreewidth` for `MaxHappyVertices`, and proves polynomial-time computability in
`(x, B_unary)`.

## Main definitions

* `Papers.«arxiv-1708.03853».dpMHV`, `Papers.«arxiv-1708.03853».tryMHVTreewidth`

## Main results

* `Papers.«arxiv-1708.03853».computableInPolyTime_tryMHVTreewidth`
-/
namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 1. Bottom-up DP definitions for `MHV` on a flat tree decomposition -/

/-- Color assigned to vertex `u` in `bag` by an `MHV` DP state code (`digit / 2`). -/
@[expose]
def mhvColor (x : HappyColoringInstance) (B : ℕ) (bag : List ℕ) (state u : ℕ) : ℕ :=
  bagColorAt (2 * x.numColors) B bag state u / 2

theorem mhvColor_eq_div_two (x : HappyColoringInstance) (B : ℕ) (bag : List ℕ) (state u : ℕ) :
    mhvColor x B bag state u = bagColorAt (2 * x.numColors) B bag state u / 2 :=
  rfl

/-- Whether vertex `u` in `bag` is required to be happy under `MHV` DP state `state`
(`digit % 2 = 1`). -/
@[expose]
def mhvWant (x : HappyColoringInstance) (B : ℕ) (bag : List ℕ) (state u : ℕ) : Bool :=
  decide (bagColorAt (2 * x.numColors) B bag state u % 2 = 1)

theorem mhvWant_eq_decide (x : HappyColoringInstance) (B : ℕ) (bag : List ℕ) (state u : ℕ) :
    mhvWant x B bag state u = decide (bagColorAt (2 * x.numColors) B bag state u % 2 = 1) :=
  rfl

/-- Check that `MHV` DP state `state` on `bag` respects all precolors of `x`. -/
@[expose]
def mhvStateValid (x : HappyColoringInstance) (B : ℕ) (bag : List ℕ) (state : ℕ) : Bool :=
  (List.range bag.length).all fun d =>
    match x.precolorAt (bag.getD d 0) with
    | none => true
    | some col => decide (bagDigit (2 * x.numColors) B state d / 2 = col)

theorem mhvStateValid_eq_all (x : HappyColoringInstance) (B : ℕ) (bag : List ℕ) (state : ℕ) :
    mhvStateValid x B bag state =
      (List.range bag.length).all fun d =>
        match x.precolorAt (bag.getD d 0) with
        | none => true
        | some col => decide (bagDigit (2 * x.numColors) B state d / 2 = col) :=
  rfl

/-- Compatibility predicate between parent bag state `(parentBag, parentState)` and child bag state
`(childBag, childState)` for `MHV` bottom-up DP. -/
@[expose]
def dpMHVChildCompat (x : HappyColoringInstance) (B : ℕ)
    (parentBag : List ℕ) (parentState : ℕ) (childBag : List ℕ) (childState : ℕ) : Bool :=
  parentBag.all (fun u =>
    !(childBag.any fun v => decide (v = u)) ||
    decide (mhvColor x B parentBag parentState u = mhvColor x B childBag childState u)) &&
  parentBag.all (fun u =>
    !(mhvWant x B parentBag parentState u && childBag.any fun v => decide (v = u)) ||
    (mhvWant x B childBag childState u &&
      childBag.all fun w =>
        parentBag.any (fun p => decide (p = w)) ||
        !(x.graph.adjBool u w) ||
        decide (mhvColor x B childBag childState w = mhvColor x B childBag childState u))) &&
  childBag.all (fun v =>
    !(mhvWant x B childBag childState v && !(parentBag.any fun p => decide (p = v))) ||
    childBag.all fun w =>
      !(x.graph.adjBool v w) ||
      decide (mhvColor x B childBag childState w = mhvColor x B childBag childState v))

theorem dpMHVChildCompat_eq_and (x : HappyColoringInstance) (B : ℕ)
    (parentBag : List ℕ) (parentState : ℕ) (childBag : List ℕ) (childState : ℕ) :
    dpMHVChildCompat x B parentBag parentState childBag childState =
      (parentBag.all (fun u =>
        !(childBag.any fun v => decide (v = u)) ||
        decide (mhvColor x B parentBag parentState u = mhvColor x B childBag childState u)) &&
      parentBag.all (fun u =>
        !(mhvWant x B parentBag parentState u && childBag.any fun v => decide (v = u)) ||
        (mhvWant x B childBag childState u &&
          childBag.all fun w =>
            parentBag.any (fun p => decide (p = w)) ||
            !(x.graph.adjBool u w) ||
            decide (mhvColor x B childBag childState w = mhvColor x B childBag childState u))) &&
      childBag.all (fun v =>
        !(mhvWant x B childBag childState v && !(parentBag.any fun p => decide (p = v))) ||
        childBag.all fun w =>
          !(x.graph.adjBool v w) ||
          decide (mhvColor x B childBag childState w = mhvColor x B childBag childState v))) :=
  rfl

/-- Number of newly forgotten vertices in `childBag \ parentBag` marked happy by `childState`. -/
@[expose]
def bagNewHappyVerts (x : HappyColoringInstance) (B : ℕ)
    (parentBag childBag : List ℕ) (childState : ℕ) : ℕ :=
  (childBag.filter fun v =>
    !(parentBag.any fun p => decide (p = v)) &&
    mhvWant x B childBag childState v).length

theorem bagNewHappyVerts_eq_length (x : HappyColoringInstance) (B : ℕ)
    (parentBag childBag : List ℕ) (childState : ℕ) :
    bagNewHappyVerts x B parentBag childBag childState =
      (childBag.filter fun v =>
        !(parentBag.any fun p => decide (p = v)) &&
        mhvWant x B childBag childState v).length :=
  rfl

/-- Maximum contribution of child bag `childBag` compatible with `parentState` in `MHV` DP. -/
@[expose]
def dpMHVChildBest (x : HappyColoringInstance) (B : ℕ)
    (parentBag childBag : List ℕ) (childTbl : List (Option ℕ)) (parentState : ℕ) : Option ℕ :=
  let numChildStates := powCapped (2 * x.numColors) childBag.length B
  let cap := x.graph.vertices.length
  maxOptionList ((List.range numChildStates).map fun childState =>
    if dpMHVChildCompat x B parentBag parentState childBag childState then
      (childTbl.getD childState none).map fun val =>
        min cap (val + bagNewHappyVerts x B parentBag childBag childState)
    else none)

/-- Bottom-up `MHV` DP table for the next unprocessed node in `nodes`. -/
@[expose]
def dpMHVNodeTable (x : HappyColoringInstance) (B : ℕ) (nodes : List TDNode)
    (tables : List (List (Option ℕ))) : List (Option ℕ) :=
  let i := nodes.length - 1 - tables.length
  let nd := nodes.getD i ([], [])
  let bag := nd.1
  let ch := nd.2
  let numStates := powCapped (2 * x.numColors) bag.length B
  let cap := x.graph.vertices.length
  (List.range numStates).map fun state =>
    if mhvStateValid x B bag state then
      (sumOptionList (ch.map fun c =>
        let cNode := nodes.getD c ([], [])
        let cTbl := tables.getD (c - (i + 1)) []
        dpMHVChildBest x B bag cNode.1 cTbl state)).map (min cap)
    else none

theorem dpMHVNodeTable_eq_map (x : HappyColoringInstance) (B : ℕ) (nodes : List TDNode)
    (tables : List (List (Option ℕ))) :
    dpMHVNodeTable x B nodes tables =
      let i := nodes.length - 1 - tables.length
      let nd := nodes.getD i ([], [])
      let bag := nd.1
      let ch := nd.2
      (List.range (powCapped (2 * x.numColors) bag.length B)).map fun state =>
        if mhvStateValid x B bag state then
          (sumOptionList (ch.map fun c =>
            let cNode := nodes.getD c ([], [])
            let cTbl := tables.getD (c - (i + 1)) []
            dpMHVChildBest x B bag cNode.1 cTbl state)).map (min x.graph.vertices.length)
        else none :=
  rfl

/-- Single bottom-up step prepending the `MHV` DP table for the next node in `nodes`. -/
@[expose]
def dpMHVStep (x : HappyColoringInstance) (B : ℕ) (nodes : List TDNode)
    (tables : List (List (Option ℕ))) : List (List (Option ℕ)) :=
  dpMHVNodeTable x B nodes tables :: tables

theorem dpMHVStep_eq_cons (x : HappyColoringInstance) (B : ℕ) (nodes : List TDNode)
    (tables : List (List (Option ℕ))) :
    dpMHVStep x B nodes tables = dpMHVNodeTable x B nodes tables :: tables :=
  rfl

/-- Maximum happy vertex count computed by bottom-up DP over flat tree decomposition `nodes`. -/
@[expose]
def dpMHV (x : HappyColoringInstance) (B : ℕ) (nodes : List TDNode) : Option ℕ :=
  let tables := (dpMHVStep x B nodes)^[nodes.length] []
  let rootTbl := tables.headD []
  let rootBag := (nodes.getD 0 ([], [])).1
  let numStates := powCapped (2 * x.numColors) rootBag.length B
  maxOptionList ((List.range numStates).map fun state =>
    if dpMHVChildCompat x B [] 0 rootBag state then
      (rootTbl.getD state none).map fun val =>
        val + bagNewHappyVerts x B [] rootBag state
    else none)

/-- Unary-budget decision procedure for `MaxHappyVertices` parameterized by colors plus
treewidth. -/
@[expose]
def tryMHVTreewidth (p : HappyColoringInstance × ℕ) : Option Bool :=
  let x := p.1
  let B := p.2
  if !validPrecolors x then some false
  else if x.graph.vertices.isEmpty then some (decide (x.target = 0))
  else if decide (x.numColors = 0) then some false
  else
    match (List.range B).find? fun w =>
      decide (powCapped 2 (3 * (w + 1) + 3) B ≤ B) &&
      decide (powCapped (2 * x.numColors) (4 * (w + 1) + 3) B ≤ B) &&
      (buildTreeDecomp x.graph w B).isSome with
    | none => none
    | some w =>
      match buildTreeDecomp x.graph w B with
      | none => none
      | some nodes =>
        (dpMHV x B nodes).map fun opt => decide (x.target ≤ opt)

theorem tryMHVTreewidth_eq_ite (x : HappyColoringInstance) (B : ℕ) :
    tryMHVTreewidth (x, B) =
      if !validPrecolors x then some false
      else if x.graph.vertices.isEmpty then some (decide (x.target = 0))
      else if decide (x.numColors = 0) then some false
      else
        match (List.range B).find? fun w =>
          decide (powCapped 2 (3 * (w + 1) + 3) B ≤ B) &&
          decide (powCapped (2 * x.numColors) (4 * (w + 1) + 3) B ≤ B) &&
          (buildTreeDecomp x.graph w B).isSome with
        | none => none
        | some w =>
          match buildTreeDecomp x.graph w B with
          | none => none
          | some nodes =>
            (dpMHV x B nodes).map fun opt => decide (x.target ≤ opt) :=
  rfl

/-! ### 4. Polynomial-time computability of `dpMHV` and `tryMHVTreewidth` -/

private abbrev MHVEncTable : Type := List (Option ℕ)
private abbrev encMHVTable : MHVEncTable ↪ List Bool := encList (encOption encNat)
private abbrev encMHVTables : List MHVEncTable ↪ List Bool := encList encMHVTable

private theorem computableInPolyTime_mhvColor :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List ℕ) × (ℕ × ℕ) =>
        mhvColor q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encHappyColoringInstance encUnary) (encList encNat))
        (encPair encNat encNat)) encNat := by
  unfold mhvColor
  let encQ := encPair (encPair (encPair encHappyColoringInstance encUnary) (encList encNat))
    (encPair encNat encNat)
  have hx : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hB : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hbag : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List ℕ) × (ℕ × ℕ) => q.1.2) encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hL2 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
    (computableInPolyTime_numColors.comp hx)
  have hcol : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List ℕ) × (ℕ × ℕ) =>
        bagColorAt (2 * q.1.1.1.numColors) q.1.1.2 q.1.2 q.2.1 q.2.2) encQ encNat :=
    (computableInPolyTime_bagColorAt.comp
      (((hL2.prod hB).prod hbag).prod (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.binary_div' hcol (ComputableInPolyTime.const 2)

private theorem computableInPolyTime_mhvWant :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List ℕ) × (ℕ × ℕ) =>
        mhvWant q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encHappyColoringInstance encUnary) (encList encNat))
        (encPair encNat encNat)) encBool := by
  unfold mhvWant
  let encQ := encPair (encPair (encPair encHappyColoringInstance encUnary) (encList encNat))
    (encPair encNat encNat)
  have hx : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hB : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hbag : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List ℕ) × (ℕ × ℕ) => q.1.2) encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hL2 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
    (computableInPolyTime_numColors.comp hx)
  have hcol : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List ℕ) × (ℕ × ℕ) =>
        bagColorAt (2 * q.1.1.1.numColors) q.1.1.2 q.1.2 q.2.1 q.2.2) encQ encNat :=
    (computableInPolyTime_bagColorAt.comp
      (((hL2.prod hB).prod hbag).prod (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_mod' hcol (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.const 1)

private theorem computableInPolyTime_mhvStateValid :
    ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × (List ℕ × ℕ) =>
        mhvStateValid q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encHappyColoringInstance encUnary) (encPair (encList encNat) encNat))
      encBool := by
  unfold mhvStateValid
  let encQ := encPair (encPair encHappyColoringInstance encUnary) (encPair (encList encNat) encNat)
  have hbag : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × (List ℕ × ℕ) => q.2.1) encQ (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hrng := ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp hbag)
  refine ComputableInPolyTime.allWithInput hrng ?_
  let encR := encPair encQ encUnary
  have hq : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ => r.1) encR encQ :=
    ComputableInPolyTime.fst _ _
  have hd : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ => r.2) encR encUnary :=
    ComputableInPolyTime.snd _ _
  have hx : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ => r.1.1.1)
      encR encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hq)
  have hB : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ => r.1.1.2) encR encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hq)
  have hbag' := hbag.comp hq
  have hst : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ => r.1.2.2) encR encNat :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hq)
  have hv := ComputableInPolyTime.listGetDWithInput hbag' hd 0
  have hpc : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ =>
        r.1.1.1.precolorAt (r.1.2.1.getD r.2 0)) encR (encOption encNat) :=
    (computableInPolyTime_precolorAt.comp (hx.prod hv)).of_enc_eq fun _ => rfl
  have hL2 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
    (computableInPolyTime_numColors.comp hx)
  have hdig : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ =>
        bagDigit (2 * r.1.1.1.numColors) r.1.1.2 r.1.2.2 r.2 / 2) encR encNat :=
    ComputableInPolyTime.binary_div'
      ((computableInPolyTime_bagDigit.comp ((hL2.prod hB).prod (hst.prod hd))).of_enc_eq
        fun _ => rfl)
      (ComputableInPolyTime.const 2)
  have hbody : ComputableInPolyTime
      (fun p : (((HappyColoringInstance × ℕ) × (List ℕ × ℕ)) × ℕ) × ℕ =>
        decide (bagDigit (2 * p.1.1.1.1.numColors) p.1.1.1.2 p.1.1.2.2 p.1.2 / 2 = p.2))
      (encPair encR encNat) encBool :=
    (ComputableInPolyTime.decide_eq'
      (hdig.comp (ComputableInPolyTime.fst encR encNat))
      (ComputableInPolyTime.snd encR encNat)).of_enc_eq fun _ => rfl
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun r col => decide (bagDigit (2 * r.1.1.1.numColors) r.1.1.2 r.1.2.2 r.2 / 2 = col))
    hpc (ComputableInPolyTime.const true) hbody
  exact helim.of_enc_eq fun r => by cases r.1.1.1.precolorAt (r.1.2.1.getD r.2 0) <;> rfl

private theorem computableInPolyTime_dpMHVChildCompat :
    ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ)) =>
        dpMHVChildCompat q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2)
      (encPair (encPair encHappyColoringInstance encUnary)
        (encPair (encPair (encList encNat) encNat) (encPair (encList encNat) encNat)))
      encBool := by
  unfold dpMHVChildCompat
  let encQ := encPair (encPair encHappyColoringInstance encUnary)
    (encPair (encPair (encList encNat) encNat) (encPair (encList encNat) encNat))
  have hxB : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ)) => q.1)
      encQ (encPair encHappyColoringInstance encUnary) := ComputableInPolyTime.fst _ _
  have hpb : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ)) => q.2.1.1)
      encQ (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hps : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ)) => q.2.1.2)
      encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hcb : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ)) => q.2.2.1)
      encQ (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hcs : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ)) => q.2.2.2)
      encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hc1 : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ)) =>
        q.2.1.1.all fun u =>
          !(q.2.2.1.any fun v => decide (v = u)) ||
          decide (mhvColor q.1.1 q.1.2 q.2.1.1 q.2.1.2 u =
            mhvColor q.1.1 q.1.2 q.2.2.1 q.2.2.2 u)) encQ encBool := by
    refine ComputableInPolyTime.allWithInput hpb ?_
    let encR := encPair encQ encNat
    have hq := ComputableInPolyTime.fst encQ encNat
    have hu := ComputableInPolyTime.snd encQ encNat
    have hmem : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ =>
          r.1.2.2.1.any fun v => decide (v = r.2)) encR encBool := by
      refine ComputableInPolyTime.anyWithInput (hcb.comp hq) ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (hu.comp (ComputableInPolyTime.fst _ _))
    have hpcol := (computableInPolyTime_mhvColor.comp
      (((hxB.comp hq).prod (hpb.comp hq)).prod ((hps.comp hq).prod hu))).of_enc_eq fun _ => rfl
    have hccol := (computableInPolyTime_mhvColor.comp
      (((hxB.comp hq).prod (hcb.comp hq)).prod ((hcs.comp hq).prod hu))).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hmem)
      (ComputableInPolyTime.decide_eq' hpcol hccol)
  have hc2 : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ)) =>
        q.2.1.1.all fun u =>
          !(mhvWant q.1.1 q.1.2 q.2.1.1 q.2.1.2 u && q.2.2.1.any fun v => decide (v = u)) ||
          (mhvWant q.1.1 q.1.2 q.2.2.1 q.2.2.2 u &&
            q.2.2.1.all fun w =>
              q.2.1.1.any (fun p => decide (p = w)) ||
              !(q.1.1.graph.adjBool u w) ||
              decide (mhvColor q.1.1 q.1.2 q.2.2.1 q.2.2.2 w =
                mhvColor q.1.1 q.1.2 q.2.2.1 q.2.2.2 u))) encQ encBool := by
    refine ComputableInPolyTime.allWithInput hpb ?_
    let encR := encPair encQ encNat
    have hq := ComputableInPolyTime.fst encQ encNat
    have hu := ComputableInPolyTime.snd encQ encNat
    have hpw := (computableInPolyTime_mhvWant.comp
      (((hxB.comp hq).prod (hpb.comp hq)).prod ((hps.comp hq).prod hu))).of_enc_eq fun _ => rfl
    have hmem : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ =>
          r.1.2.2.1.any fun v => decide (v = r.2)) encR encBool := by
      refine ComputableInPolyTime.anyWithInput (hcb.comp hq) ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (hu.comp (ComputableInPolyTime.fst _ _))
    have hcw := (computableInPolyTime_mhvWant.comp
      (((hxB.comp hq).prod (hcb.comp hq)).prod ((hcs.comp hq).prod hu))).of_enc_eq fun _ => rfl
    have hallw : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ =>
          r.1.2.2.1.all fun w =>
            r.1.2.1.1.any (fun p => decide (p = w)) ||
            !(r.1.1.1.graph.adjBool r.2 w) ||
            decide (mhvColor r.1.1.1 r.1.1.2 r.1.2.2.1 r.1.2.2.2 w =
              mhvColor r.1.1.1 r.1.1.2 r.1.2.2.1 r.1.2.2.2 r.2)) encR encBool := by
      refine ComputableInPolyTime.allWithInput (hcb.comp hq) ?_
      let encS := encPair encR encNat
      have hr := ComputableInPolyTime.fst encR encNat
      have hw := ComputableInPolyTime.snd encR encNat
      have hmemp : ComputableInPolyTime
          (fun s : (((HappyColoringInstance × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ) × ℕ =>
            s.1.1.2.1.1.any fun p => decide (p = s.2)) encS encBool := by
        refine ComputableInPolyTime.anyWithInput ((hpb.comp hq).comp hr) ?_
        exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
          (hw.comp (ComputableInPolyTime.fst _ _))
      have hadj := Graph.computableInPolyTime_adjBool_comp
        (computableInPolyTime_graph.comp
          ((ComputableInPolyTime.fst _ _).comp ((hxB.comp hq).comp hr)))
        (hu.comp hr) hw
      have hcw_col := (computableInPolyTime_mhvColor.comp
        ((((hxB.comp hq).comp hr).prod ((hcb.comp hq).comp hr)).prod
          (((hcs.comp hq).comp hr).prod hw))).of_enc_eq fun _ => rfl
      have hcu_col := (computableInPolyTime_mhvColor.comp
        ((((hxB.comp hq).comp hr).prod ((hcb.comp hq).comp hr)).prod
          (((hcs.comp hq).comp hr).prod (hu.comp hr)))).of_enc_eq fun _ => rfl
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_or' hmemp (ComputableInPolyTime.bool_not.comp hadj))
        (ComputableInPolyTime.decide_eq' hcw_col hcu_col)
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and' hpw hmem))
      (ComputableInPolyTime.bool_and' hcw hallw)
  have hc3 : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ)) =>
        q.2.2.1.all fun v =>
          !(mhvWant q.1.1 q.1.2 q.2.2.1 q.2.2.2 v && !(q.2.1.1.any fun p => decide (p = v))) ||
          q.2.2.1.all fun w =>
            !(q.1.1.graph.adjBool v w) ||
            decide (mhvColor q.1.1 q.1.2 q.2.2.1 q.2.2.2 w =
              mhvColor q.1.1 q.1.2 q.2.2.1 q.2.2.2 v)) encQ encBool := by
    refine ComputableInPolyTime.allWithInput hcb ?_
    let encR := encPair encQ encNat
    have hq := ComputableInPolyTime.fst encQ encNat
    have hv := ComputableInPolyTime.snd encQ encNat
    have hcw := (computableInPolyTime_mhvWant.comp
      (((hxB.comp hq).prod (hcb.comp hq)).prod ((hcs.comp hq).prod hv))).of_enc_eq fun _ => rfl
    have hmemp : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ =>
          r.1.2.1.1.any fun p => decide (p = r.2)) encR encBool := by
      refine ComputableInPolyTime.anyWithInput (hpb.comp hq) ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (hv.comp (ComputableInPolyTime.fst _ _))
    have hallw : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × ((List ℕ × ℕ) × (List ℕ × ℕ))) × ℕ =>
          r.1.2.2.1.all fun w =>
            !(r.1.1.1.graph.adjBool r.2 w) ||
            decide (mhvColor r.1.1.1 r.1.1.2 r.1.2.2.1 r.1.2.2.2 w =
              mhvColor r.1.1.1 r.1.1.2 r.1.2.2.1 r.1.2.2.2 r.2)) encR encBool := by
      refine ComputableInPolyTime.allWithInput (hcb.comp hq) ?_
      let encS := encPair encR encNat
      have hr := ComputableInPolyTime.fst encR encNat
      have hw := ComputableInPolyTime.snd encR encNat
      have hadj := Graph.computableInPolyTime_adjBool_comp
        (computableInPolyTime_graph.comp
          ((ComputableInPolyTime.fst _ _).comp ((hxB.comp hq).comp hr)))
        (hv.comp hr) hw
      have hcw_col := (computableInPolyTime_mhvColor.comp
        ((((hxB.comp hq).comp hr).prod ((hcb.comp hq).comp hr)).prod
          (((hcs.comp hq).comp hr).prod hw))).of_enc_eq fun _ => rfl
      have hcv_col := (computableInPolyTime_mhvColor.comp
        ((((hxB.comp hq).comp hr).prod ((hcb.comp hq).comp hr)).prod
          (((hcs.comp hq).comp hr).prod (hv.comp hr)))).of_enc_eq fun _ => rfl
      exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hadj)
        (ComputableInPolyTime.decide_eq' hcw_col hcv_col)
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and' hcw (ComputableInPolyTime.bool_not.comp hmemp)))
      hallw
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3

private theorem computableInPolyTime_bagNewHappyVerts :
    ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ) =>
        bagNewHappyVerts q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2)
      (encPair (encPair encHappyColoringInstance encUnary)
        (encPair (encPair (encList encNat) (encList encNat)) encNat)) encNat := by
  unfold bagNewHappyVerts
  let encQ := encPair (encPair encHappyColoringInstance encUnary)
    (encPair (encPair (encList encNat) (encList encNat)) encNat)
  have hcb : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ) => q.2.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hfilt : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ) =>
        q.2.1.2.filter fun v =>
          !(q.2.1.1.any fun p => decide (p = v)) && mhvWant q.1.1 q.1.2 q.2.1.2 q.2.2 v)
      encQ (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hcb ?_
    let encR := encPair encQ encNat
    have hq := ComputableInPolyTime.fst encQ encNat
    have hv := ComputableInPolyTime.snd encQ encNat
    have hpb : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ)) × ℕ => r.1.2.1.1)
        encR (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hq))
    have hmem : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × ((List ℕ × List ℕ) × ℕ)) × ℕ =>
          r.1.2.1.1.any fun p => decide (p = r.2)) encR encBool := by
      refine ComputableInPolyTime.anyWithInput hpb ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (hv.comp (ComputableInPolyTime.fst _ _))
    have hwant := (computableInPolyTime_mhvWant.comp
      ((((ComputableInPolyTime.fst _ _).comp hq).prod (hcb.comp hq)).prod
        (((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hq)).prod hv)))
      |>.of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp hmem) hwant
  exact (ComputableInPolyTime.length_list_binary encNat).comp hfilt

private theorem computableInPolyTime_dpMHVChildBest :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (MHVEncTable × ℕ) =>
        dpMHVChildBest q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encHappyColoringInstance encUnary)
        (encPair (encList encNat) (encList encNat))) (encPair encMHVTable encNat))
      (encOption encNat) := by
  unfold dpMHVChildBest
  let encQ := encPair (encPair (encPair encHappyColoringInstance encUnary)
    (encPair (encList encNat) (encList encNat))) (encPair encMHVTable encNat)
  have hx : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (MHVEncTable × ℕ) => q.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hB : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (MHVEncTable × ℕ) => q.1.1.2)
      encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcb : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (MHVEncTable × ℕ) => q.1.2.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hL2 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
    (computableInPolyTime_numColors.comp hx)
  have hnum : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (MHVEncTable × ℕ) =>
        powCapped (2 * q.1.1.1.numColors) q.1.2.2.length q.1.1.2) encQ encUnary :=
    (computableInPolyTime_powCapped_unary.comp
      (hL2.prod (((ComputableInPolyTime.length_list encNat).comp hcb).prod hB))).of_enc_eq
      fun _ => rfl
  have hrng := ComputableInPolyTime.range.comp hnum
  have hmap : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (MHVEncTable × ℕ) =>
        (List.range (powCapped (2 * q.1.1.1.numColors) q.1.2.2.length q.1.1.2)).map
          fun childState =>
            if dpMHVChildCompat q.1.1.1 q.1.1.2 q.1.2.1 q.2.2 q.1.2.2 childState then
              (q.2.1.getD childState none).map fun val =>
                min q.1.1.1.graph.vertices.length
                  (val + bagNewHappyVerts q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 childState)
            else none)
      encQ (encList (encOption encNat)) := by
    refine ComputableInPolyTime.mapWithInput hrng ?_
    let encR := encPair encQ encUnary
    have hq := ComputableInPolyTime.fst encQ encUnary
    have hcsU := ComputableInPolyTime.snd encQ encUnary
    have hcsB := ComputableInPolyTime.unary_to_binary.comp hcsU
    have hx' := hx.comp hq
    have hB' := hB.comp hq
    have hpb' : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (MHVEncTable × ℕ)) × ℕ =>
          r.1.1.2.1) encR (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hq))
    have hcb' := hcb.comp hq
    have htbl' : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (MHVEncTable × ℕ)) × ℕ =>
          r.1.2.1) encR (encList (encOption encNat)) :=
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hq)).of_enc_eq
        fun _ => rfl
    have hps' : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (MHVEncTable × ℕ)) × ℕ =>
          r.1.2.2) encR encNat :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hq)
    have hcomp := (computableInPolyTime_dpMHVChildCompat.comp
      ((hx'.prod hB').prod ((hpb'.prod hps').prod (hcb'.prod hcsB)))).of_enc_eq fun _ => rfl
    have hget := ComputableInPolyTime.listGetDWithInput htbl' hcsU none
    have hnew := (computableInPolyTime_bagNewHappyVerts.comp
      ((hx'.prod hB').prod ((hpb'.prod hcb').prod hcsB))).of_enc_eq fun _ => rfl
    have hcap : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (MHVEncTable × ℕ)) × ℕ =>
          r.1.1.1.1.graph.vertices.length) encR encNat :=
      (ComputableInPolyTime.length_list_binary encNat).comp
        ((ComputableInPolyTime.fst _ _).comp
          ((computableInPolyTime_graph.comp hx').of_enc_eq fun _ => rfl))
    have hoptMap : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × ℕ) × (List ℕ × List ℕ)) × (MHVEncTable × ℕ)) × ℕ =>
          (r.1.2.1.getD r.2 none).map fun val =>
            min r.1.1.1.1.graph.vertices.length
              (val + bagNewHappyVerts r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2 r.2))
        encR (encOption encNat) := by
      refine ComputableInPolyTime.optionMapWithInput hget ?_
      have hcap' := hcap.comp (ComputableInPolyTime.fst encR encNat)
      have hsum' := ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd encR encNat)
        (hnew.comp (ComputableInPolyTime.fst encR encNat))
      have hle' := ComputableInPolyTime.binary_le.comp (hcap'.prod hsum')
      exact (ComputableInPolyTime.ite hle' hcap' hsum').of_enc_eq fun s => by
        dsimp only [Function.comp_apply]
        by_cases h : s.1.1.1.1.1.graph.vertices.length ≤
            s.2 + bagNewHappyVerts s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2.1 s.1.1.1.2.2 s.1.2
        · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left h]
        · have hgt : s.2 + bagNewHappyVerts s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2.1 s.1.1.1.2.2 s.1.2 ≤
              s.1.1.1.1.1.graph.vertices.length := by omega
          simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right hgt]
    exact ComputableInPolyTime.ite hcomp hoptMap (ComputableInPolyTime.const none)
  exact computableInPolyTime_maxOptionList.comp hmap

private theorem computableInPolyTime_dpMHVNodeTable :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable =>
        dpMHVNodeTable q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encHappyColoringInstance encUnary) (encList encTDNode))
        encMHVTables) encMHVTable := by
  unfold dpMHVNodeTable
  let encCtx := encPair (encPair encHappyColoringInstance encUnary) (encList encTDNode)
  let encQ := encPair encCtx encMHVTables
  have hx : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable => q.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hB : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable => q.1.1.2)
      encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hnodes : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable => q.1.2)
      encQ (encList encTDNode) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have htables : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable => q.2)
      encQ (encList encMHVTable) :=
    (ComputableInPolyTime.snd _ _).of_enc_eq fun _ => rfl
  have hi : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable =>
        q.1.2.length - 1 - q.2.length) encQ encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub'
        ((ComputableInPolyTime.length_list encTDNode).comp hnodes)
        (ComputableInPolyTime.const 1))
      ((ComputableInPolyTime.length_list encMHVTable).comp htables)
  have hnd := ComputableInPolyTime.listGetDWithInput hnodes hi ([], [])
  have hbag : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable =>
        (q.1.2.getD (q.1.2.length - 1 - q.2.length) ([], [])).1) encQ (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp (hnd.of_enc_eq fun _ => rfl)
  have hch : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable =>
        (q.1.2.getD (q.1.2.length - 1 - q.2.length) ([], [])).2) encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (hnd.of_enc_eq fun _ => rfl)
  have hL2 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
    (computableInPolyTime_numColors.comp hx)
  have hnum : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable =>
        powCapped (2 * q.1.1.1.numColors)
          (q.1.2.getD (q.1.2.length - 1 - q.2.length) ([], [])).1.length q.1.1.2)
      encQ encUnary :=
    (computableInPolyTime_powCapped_unary.comp
      (hL2.prod (((ComputableInPolyTime.length_list encNat).comp hbag).prod hB))).of_enc_eq
      fun _ => rfl
  have hrng := ComputableInPolyTime.range.comp hnum
  refine (ComputableInPolyTime.mapWithInput hrng ?_).of_enc_eq fun _ => rfl
  let encR := encPair encQ encUnary
  have hq := ComputableInPolyTime.fst encQ encUnary
  have hstB := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encQ encUnary)
  have hx' := hx.comp hq
  have hB' := hB.comp hq
  have hbag' := hbag.comp hq
  have hval : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable) × ℕ =>
        mhvStateValid r.1.1.1.1 r.1.1.1.2
          (r.1.1.2.getD (r.1.1.2.length - 1 - r.1.2.length) ([], [])).1 r.2)
      encR encBool :=
    (computableInPolyTime_mhvStateValid.comp
      ((hx'.prod hB').prod (hbag'.prod hstB))).of_enc_eq fun _ => rfl
  have hchVals : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable) × ℕ =>
        (r.1.1.2.getD (r.1.1.2.length - 1 - r.1.2.length) ([], [])).2.map fun c =>
          let cNode := r.1.1.2.getD c ([], [])
          let cTbl := r.1.2.getD (c - (r.1.1.2.length - 1 - r.1.2.length + 1)) []
          dpMHVChildBest r.1.1.1.1 r.1.1.1.2
            (r.1.1.2.getD (r.1.1.2.length - 1 - r.1.2.length) ([], [])).1 cNode.1 cTbl r.2)
      encR (encList (encOption encNat)) := by
    refine ComputableInPolyTime.mapWithInput (hch.comp hq) ?_
    let encS := encPair encR encNat
    have hr := ComputableInPolyTime.fst encR encNat
    have hc := ComputableInPolyTime.snd encR encNat
    have hnodesS := (hnodes.comp hq).comp hr
    have htablesS := (htables.comp hq).comp hr
    have hcNode : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable) × ℕ) × ℕ =>
          s.1.1.1.2.getD s.2 ([], [])) encS encTDNode :=
      ComputableInPolyTime.listGetD_binary ([], []) hnodesS hc
    have hcBag : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable) × ℕ) × ℕ =>
          (s.1.1.1.2.getD s.2 ([], [])).1) encS (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp (hcNode.of_enc_eq fun _ => rfl)
    have hi1B := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_succ.comp ((hi.comp hq).comp hr))
    have hcIdx := ComputableInPolyTime.binary_sub' hc hi1B
    have hcTbl : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable) × ℕ) × ℕ =>
          s.1.1.2.getD (s.2 - (s.1.1.1.2.length - 1 - s.1.1.2.length + 1)) [])
        encS encMHVTable :=
      ComputableInPolyTime.listGetD_binary [] htablesS hcIdx
    exact (computableInPolyTime_dpMHVChildBest.comp
      ((((hx'.comp hr).prod (hB'.comp hr)).prod ((hbag'.comp hr).prod hcBag)).prod
        (hcTbl.prod (hstB.comp hr)))).of_enc_eq fun _ => rfl
  have hsum := computableInPolyTime_sumOptionList.comp hchVals
  have hcap : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable) × ℕ =>
        r.1.1.1.1.graph.vertices.length) encR encNat :=
    (ComputableInPolyTime.length_list_binary encNat).comp
      ((ComputableInPolyTime.fst _ _).comp
        ((computableInPolyTime_graph.comp hx').of_enc_eq fun _ => rfl))
  have hcapped : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable) × ℕ =>
        (sumOptionList ((r.1.1.2.getD (r.1.1.2.length - 1 - r.1.2.length) ([], [])).2.map fun c =>
          dpMHVChildBest r.1.1.1.1 r.1.1.1.2
            (r.1.1.2.getD (r.1.1.2.length - 1 - r.1.2.length) ([], [])).1
            (r.1.1.2.getD c ([], [])).1
            (r.1.2.getD (c - (r.1.1.2.length - 1 - r.1.2.length + 1)) []) r.2)).map
          (min r.1.1.1.1.graph.vertices.length)) encR (encOption encNat) := by
    refine ComputableInPolyTime.optionMapWithInput hsum ?_
    have hcap' := hcap.comp (ComputableInPolyTime.fst encR encNat)
    have hv' := ComputableInPolyTime.snd encR encNat
    have hle' := ComputableInPolyTime.binary_le.comp (hcap'.prod hv')
    exact (ComputableInPolyTime.ite hle' hcap' hv').of_enc_eq fun s => by
      dsimp only [Function.comp_apply]
      by_cases h : s.1.1.1.1.1.graph.vertices.length ≤ s.2
      · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left h]
      · have hgt : s.2 ≤ s.1.1.1.1.1.graph.vertices.length := by omega
        simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right hgt]
  exact ComputableInPolyTime.ite hval hcapped (ComputableInPolyTime.const none)

private theorem dpMHVNodeTable_bounds (x : HappyColoringInstance) (B : ℕ) (nodes : List TDNode)
    (tables : List MHVEncTable) :
    (dpMHVNodeTable x B nodes tables).length ≤ B + 1 ∧
    ∀ o ∈ dpMHVNodeTable x B nodes tables, ∀ v, o = some v → v ≤ x.graph.vertices.length := by
  unfold dpMHVNodeTable
  dsimp only
  refine ⟨by rw [List.length_map, List.length_range]; exact powCapped_le_succ _ _ _, ?_⟩
  intro o ho v hv
  obtain ⟨st, _, hst⟩ := List.mem_map.mp ho
  rw [hv] at hst
  split_ifs at hst with hval
  cases hs : sumOptionList _ with
  | none => rw [hs] at hst; cases hst
  | some s =>
    rw [hs, Option.map_some, Option.some.injEq] at hst
    rw [← hst]
    exact Nat.min_le_left _ _

private theorem computableInPolyTime_dpMHV :
    ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode => dpMHV q.1.1 q.1.2 q.2)
      (encPair (encPair encHappyColoringInstance encUnary) (encList encTDNode))
      (encOption encNat) := by
  unfold dpMHV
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
  have hsteps := (ComputableInPolyTime.length_list encTDNode).comp hnodes
  have hinit : ComputableInPolyTime
      (fun _ : (HappyColoringInstance × ℕ) × List TDNode => ([] : List MHVEncTable))
      encCtx encMHVTables := ComputableInPolyTime.const []
  have hstep : ComputableInPolyTime
      (fun r : ((HappyColoringInstance × ℕ) × List TDNode) × List MHVEncTable =>
        dpMHVStep r.1.1.1 r.1.1.2 r.1.2 r.2)
      (encPair encCtx encMHVTables) encMHVTables := by
    unfold dpMHVStep
    exact ((ComputableInPolyTime.cons encMHVTable).comp
      (computableInPolyTime_dpMHVNodeTable.prod (ComputableInPolyTime.snd _ _))).of_enc_eq
      fun _ => rfl
  have hinv : ∀ (x : HappyColoringInstance) (B : ℕ) (nodes : List TDNode) (t : ℕ),
      let tables := (dpMHVStep x B nodes)^[t] []
      tables.length = t ∧
      ∀ tbl ∈ tables, tbl.length ≤ B + 1 ∧
        ∀ o ∈ tbl, ∀ v, o = some v → v ≤ x.graph.vertices.length := by
    intro x B nodes t
    induction t with
    | zero => exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
    | succ t ih =>
      dsimp only
      rw [Function.iterate_succ_apply']
      set tables := (dpMHVStep x B nodes)^[t] []
      obtain ⟨hlen, hall⟩ := ih
      unfold dpMHVStep
      refine ⟨by simp [hlen], fun tbl htbl => ?_⟩
      rcases List.mem_cons.mp htbl with rfl | hmem
      · exact dpMHVNodeTable_bounds x B nodes tables
      · exact hall tbl hmem
  have hbound : PolyBounded (fun q : (HappyColoringInstance × ℕ) × List TDNode => (encCtx q).length)
      (fun q =>
        let L := (encCtx q).length
        L * (2 * ((L + 1) * (2 * (L + 4) + 1)) + 1)) := by
    refine PolyBounded.of_forall_le 100 3 fun q => ?_
    dsimp only
    set L := (encCtx q).length
    have h3 : (L + 1) ^ 3 = L * L * L + 3 * L * L + 3 * L + 1 := by ring
    nlinarith
  have hiter : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode =>
        (dpMHVStep q.1.1 q.1.2 q.2)^[q.2.length] []) encCtx encMHVTables := by
    refine ComputableInPolyTime.iterateWith
      (step := fun q : (HappyColoringInstance × ℕ) × List TDNode => dpMHVStep q.1.1 q.1.2 q.2)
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
    change (encList encMHVTable ((dpMHVStep q.1.1 q.1.2 q.2)^[i] [])).length ≤ _
    refine (length_encList_le encMHVTable _
      (b := (L + 1) * (2 * (L + 4) + 1)) ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    intro tbl htbl
    obtain ⟨htbl_len, htbl_val⟩ := hall tbl htbl
    refine (length_encList_le (encOption encNat) tbl (b := L + 4) ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    intro o ho
    cases o with
    | none => simp [encOption_none]
    | some v =>
      have hv_le : v ≤ L := (htbl_val (some v) ho v rfl).trans hV_L
      have h1 := length_encNat_le_log2 hv_le
      have h2 := Nat.log2_le_self L
      simp only [encOption_some, List.length_cons]
      omega
  have hrootTbl : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode =>
        ((dpMHVStep q.1.1 q.1.2 q.2)^[q.2.length] []).headD [])
      encCtx (encList (encOption encNat)) :=
    ((ComputableInPolyTime.headD (encA := encMHVTable) (encL := encMHVTables) []).comp hiter)
      |>.of_enc_eq fun _ => rfl
  have hrootBag : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode => (q.2.getD 0 ([], [])).1)
      encCtx (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.listGetDWithInput hnodes (ComputableInPolyTime.const 0) ([], []))
        |>.of_enc_eq fun _ => rfl)
  have hL2 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
    (computableInPolyTime_numColors.comp hx)
  have hnum : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode =>
        powCapped (2 * q.1.1.numColors) (q.2.getD 0 ([], [])).1.length q.1.2)
      encCtx encUnary :=
    (computableInPolyTime_powCapped_unary.comp
      (hL2.prod (((ComputableInPolyTime.length_list encNat).comp hrootBag).prod hB))).of_enc_eq
      fun _ => rfl
  have hrng := ComputableInPolyTime.range.comp hnum
  have hmap : ComputableInPolyTime
      (fun q : (HappyColoringInstance × ℕ) × List TDNode =>
        (List.range (powCapped (2 * q.1.1.numColors) (q.2.getD 0 ([], [])).1.length q.1.2)).map
          fun state =>
            if dpMHVChildCompat q.1.1 q.1.2 [] 0 (q.2.getD 0 ([], [])).1 state then
              ((((dpMHVStep q.1.1 q.1.2 q.2)^[q.2.length] []).headD []).getD state none).map
                fun val =>
                  val + bagNewHappyVerts q.1.1 q.1.2 [] (q.2.getD 0 ([], [])).1 state
            else none)
      encCtx (encList (encOption encNat)) := by
    refine ComputableInPolyTime.mapWithInput hrng ?_
    let encR := encPair encCtx encUnary
    have hq := ComputableInPolyTime.fst encCtx encUnary
    have hstU := ComputableInPolyTime.snd encCtx encUnary
    have hstB := ComputableInPolyTime.unary_to_binary.comp hstU
    have hcomp := (computableInPolyTime_dpMHVChildCompat.comp
      (((hx.comp hq).prod (hB.comp hq)).prod
        (((ComputableInPolyTime.const []).prod (ComputableInPolyTime.const 0)).prod
          ((hrootBag.comp hq).prod hstB)))).of_enc_eq fun _ => rfl
    have hget := ComputableInPolyTime.listGetDWithInput (hrootTbl.comp hq) hstU none
    have hnew := (computableInPolyTime_bagNewHappyVerts.comp
      (((hx.comp hq).prod (hB.comp hq)).prod
        (((ComputableInPolyTime.const []).prod (hrootBag.comp hq)).prod hstB))).of_enc_eq
      fun _ => rfl
    have hoptMap : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × List TDNode) × ℕ =>
          ((((dpMHVStep r.1.1.1 r.1.1.2 r.1.2)^[r.1.2.length] []).headD []).getD r.2 none).map
            fun val => val + bagNewHappyVerts r.1.1.1 r.1.1.2 [] (r.1.2.getD 0 ([], [])).1 r.2)
        encR (encOption encNat) := by
      refine ComputableInPolyTime.optionMapWithInput hget ?_
      exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd _ _)
        (hnew.comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.ite hcomp hoptMap (ComputableInPolyTime.const none)
  exact computableInPolyTime_maxOptionList.comp hmap

theorem computableInPolyTime_tryMHVTreewidth :
    ComputableInPolyTime tryMHVTreewidth
      (encPair encHappyColoringInstance encUnary) (encOption encBool) := by
  unfold tryMHVTreewidth
  let encP := encPair encHappyColoringInstance encUnary
  have hx := ComputableInPolyTime.fst encHappyColoringInstance encUnary
  have hB := ComputableInPolyTime.snd encHappyColoringInstance encUnary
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
          decide (powCapped (2 * p.1.numColors) (4 * (w + 1) + 3) p.2 ≤ p.2) &&
          (buildTreeDecomp p.1.graph w p.2).isSome)
      encP (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput (ComputableInPolyTime.range.comp hB) ?_
    let encQ := encPair encP encUnary
    have hp := ComputableInPolyTime.fst encP encUnary
    have hw := ComputableInPolyTime.snd encP encUnary
    have hx' := hx.comp hp
    have hB' := hB.comp hp
    have hBB := ComputableInPolyTime.unary_to_binary.comp hB'
    have he1 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
        (ComputableInPolyTime.unary_succ.comp hw))
      (ComputableInPolyTime.const 3)
    have he2 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
        (ComputableInPolyTime.unary_succ.comp hw))
      (ComputableInPolyTime.const 3)
    have hp1 := ComputableInPolyTime.binary_le.comp
      (((computableInPolyTime_powCapped.comp
        ((ComputableInPolyTime.const 2).prod (he1.prod hB'))).of_enc_eq fun _ => rfl).prod hBB)
    have hL2 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
      (computableInPolyTime_numColors.comp hx')
    have hp2 := ComputableInPolyTime.binary_le.comp
      (((computableInPolyTime_powCapped.comp
        (hL2.prod (he2.prod hB'))).of_enc_eq fun _ => rfl).prod hBB)
    have htd := ComputableInPolyTime.optionIsSome (encB := encList encTDNode)
      ((computableInPolyTime_buildTreeDecomp.comp
        (((computableInPolyTime_graph.comp hx').prod hw).prod hB')).of_enc_eq fun _ => rfl)
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hp1 hp2) htd
  have hmain : ComputableInPolyTime
      (fun p : HappyColoringInstance × ℕ =>
        match (List.range p.2).find? fun w =>
          decide (powCapped 2 (3 * (w + 1) + 3) p.2 ≤ p.2) &&
          decide (powCapped (2 * p.1.numColors) (4 * (w + 1) + 3) p.2 ≤ p.2) &&
          (buildTreeDecomp p.1.graph w p.2).isSome with
        | none => none
        | some w =>
          match buildTreeDecomp p.1.graph w p.2 with
          | none => none
          | some nodes =>
            (dpMHV p.1 p.2 nodes).map fun opt => decide (p.1.target ≤ opt))
      encP (encOption encBool) := by
    refine (ComputableInPolyTime.optionElimWithInput hfind (ComputableInPolyTime.const none) ?_)
      |>.of_enc_eq fun p => by
        cases (List.range p.2).find? fun w =>
          decide (powCapped 2 (3 * (w + 1) + 3) p.2 ≤ p.2) &&
          decide (powCapped (2 * p.1.numColors) (4 * (w + 1) + 3) p.2 ≤ p.2) &&
          (buildTreeDecomp p.1.graph w p.2).isSome <;> rfl
    let encQ := encPair encP encUnary
    have hp := ComputableInPolyTime.fst encP encUnary
    have hw := ComputableInPolyTime.snd encP encUnary
    have htd : ComputableInPolyTime
        (fun q : (HappyColoringInstance × ℕ) × ℕ => buildTreeDecomp q.1.1.graph q.2 q.1.2)
        encQ (encOption (encList encTDNode)) :=
      (computableInPolyTime_buildTreeDecomp.comp
        (((computableInPolyTime_graph.comp (hx.comp hp)).prod hw).prod (hB.comp hp))).of_enc_eq
        fun _ => rfl
    let encR := encPair encQ (encList encTDNode)
    have hdp : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × ℕ) × List TDNode =>
          dpMHV r.1.1.1 r.1.1.2 r.2) encR (encOption encNat) :=
      (computableInPolyTime_dpMHV.comp
        ((hp.comp (ComputableInPolyTime.fst encQ (encList encTDNode))).prod
          (ComputableInPolyTime.snd encQ (encList encTDNode)))).of_enc_eq
        fun _ => rfl
    have hdpBool : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × ℕ) × ℕ) × List TDNode =>
          (dpMHV r.1.1.1 r.1.1.2 r.2).map fun opt => decide (r.1.1.1.target ≤ opt))
        encR (encOption encBool) := by
      refine ComputableInPolyTime.optionMapWithInput hdp ?_
      exact ComputableInPolyTime.binary_le.comp
        ((computableInPolyTime_target.comp
          ((hx.comp hp).comp
            ((ComputableInPolyTime.fst encQ (encList encTDNode)).comp
              (ComputableInPolyTime.fst encR encNat)))).prod
          (ComputableInPolyTime.snd encR encNat))
    exact (ComputableInPolyTime.optionElimWithInput htd (ComputableInPolyTime.const none) hdpBool)
      |>.of_enc_eq fun q => by cases buildTreeDecomp q.1.1.graph q.2 q.1.2 <;> rfl
  exact ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hvp)
    (ComputableInPolyTime.const (some false))
    (ComputableInPolyTime.ite hemp
      ((ComputableInPolyTime.optionSome encBool).comp hk0)
      (ComputableInPolyTime.ite hL0 (ComputableInPolyTime.const (some false)) hmain))

end

end Papers.arxiv_1708_03853
