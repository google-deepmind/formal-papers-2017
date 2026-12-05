module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody D. Murray and R. Ryan Williams, "On the
   (Non) NP-Hardness of Computing Circuit Complexity", toc-v013a004, DOI:
   https://doi.org/10.4086/toc.2017.v013a004. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v013a004.AC0ToNC0Layers
public import Papers.toc_v013a004.Defs
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derandomized `P`-Uniform `AC0` to `NC0` Collapse for `PARITY` (Section 4.2)

Certifies deterministic polynomial-time computability of the `d`-layer derandomized collapse
`ac0ToNC0Code` and concludes that any `P`-uniform `AC0` reduction from `PARITY` to `(encB, B)`
collapses to a `P`-uniform `NC0` reduction from `PARITY` to `(encB, B)`.

## Main results

* `Papers.«toc-v013a004».computableInPolyTime_ac0ToNC0Code`: `ac0ToNC0Code` runs in polynomial
  time for every fixed `(c_S, d, m₀)`.
* `Papers.«toc-v013a004».pUniformNC0Reducible_parity_of_pUniformAC0Reducible`: if `PARITY` is
  `P`-uniform `AC0`-reducible to `(encB, B)`, then `PARITY` is `P`-uniform `NC0`-reducible to
  `(encB, B)`.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM Polynomial

/-! ### Part 5: Polynomial-Time Certification of `ac0ToNC0Code` -/

private theorem computableInPolyTime_isOpAnd :
    ComputableInPolyTime
      (fun op : Unbounded.Op => match op with | .and _ => true | _ => false)
      Unbounded.encOp encBool := by
  have hstep : ComputableInPolyTime (fun p : Bool × Bool => !p.1)
      (encPair encBool encBool) encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.fst encBool encBool)
  have hodd : ComputableInPolyTime (fun bs : List Bool => bs.foldl (fun p _ => !p) false)
      encBits encBool :=
    ComputableInPolyTime.foldl' (encA := encBool) (encB := encBool) (encL := encBits)
      (list := id) (init := fun _ => false) (step := fun p _ => !p)
      .id' (ComputableInPolyTime.const false) hstep (B := fun _ => 1) (PolyBounded.const 1)
      (fun _ _ _ => by simp [encBool_apply])
  have hpar (k : ℕ) : (List.replicate k true).foldl (fun p _ => !p) false = decide (k % 2 = 1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      by_cases h : k % 2 = 1
      · have h2 : (k + 1) % 2 ≠ 1 := by omega
        simp [h, h2]
      · have h2 : (k + 1) % 2 = 1 := by omega
        simp [h, h2]
  refine (hodd.comp (ComputableInPolyTime.of_eq (encIn := Unbounded.encOp) (encOut := encBits)
    fun _ => rfl)).of_enc_eq fun op => ?_
  congr 1
  change (match op with | .and _ => true | _ => false) =
    (List.replicate op.toNat true).foldl (fun p _ => !p) false
  rw [hpar]
  cases op with
  | not => decide
  | and m => simp [Unbounded.Op.toNat]
  | or m => simp [Unbounded.Op.toNat]

private theorem computableInPolyTime_isOpOr :
    ComputableInPolyTime
      (fun op : Unbounded.Op => match op with | .or _ => true | _ => false)
      Unbounded.encOp encBool := by
  have hne0 : ComputableInPolyTime (fun op : Unbounded.Op => !((Unbounded.encOp op).isEmpty))
      Unbounded.encOp encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsIsEmpty.comp
        (ComputableInPolyTime.of_eq (encIn := Unbounded.encOp) (encOut := encBits) fun _ => rfl))
  have hand := computableInPolyTime_isOpAnd
  refine (hne0.bool_and' (ComputableInPolyTime.bool_not.comp hand)).of_enc_eq fun op => ?_
  cases op with
  | not => simp [Unbounded.encOp, Unbounded.Op.toNat, encUnary_apply]
  | and m => simp [Unbounded.encOp, Unbounded.Op.toNat, encUnary_apply]
  | or m => simp [Unbounded.encOp, Unbounded.Op.toNat, encUnary_apply]

private theorem computableInPolyTime_gateToCNF :
    ComputableInPolyTime
      (fun p : List (PartitionTree Bool) × (Unbounded.Op × List ℕ) => gateToCNF p.1 p.2)
      (encPair (encList (encPTree encBool)) (encPair Unbounded.encOp (encList encNat))) encCNF := by
  have hwt := ComputableInPolyTime.fst (encList (encPTree encBool))
    (encPair Unbounded.encOp (encList encNat))
  have hg := ComputableInPolyTime.snd (encList (encPTree encBool))
    (encPair Unbounded.encOp (encList encNat))
  have hop := (ComputableInPolyTime.fst Unbounded.encOp (encList encNat)).comp hg
  have hws := (ComputableInPolyTime.snd Unbounded.encOp (encList encNat)).comp hg
  have hposBranch : ComputableInPolyTime
      (fun q : List (PartitionTree Bool) × ℕ => ptreeToCNF (q.1.getD q.2 [([], false)]))
      (encPair (encList (encPTree encBool)) encNat) (encList encClause) := by
    have hget := ComputableInPolyTime.listGetD_binary
      (encA := encPTree encBool) (encL := encList (encPTree encBool)) [([], false)]
      (ComputableInPolyTime.fst (encList (encPTree encBool)) encNat)
      (ComputableInPolyTime.snd (encList (encPTree encBool)) encNat)
    have hpt : ComputableInPolyTime ptreeToCNF (encPTree encBool) (encList encClause) :=
      computableInPolyTime_ptreeToCNF
    exact hpt.comp hget
  have hnegBranch : ComputableInPolyTime
      (fun q : List (PartitionTree Bool) × ℕ => ptreeToCNF (negPTree (q.1.getD q.2 [([], false)])))
      (encPair (encList (encPTree encBool)) encNat) (encList encClause) := by
    have hget := ComputableInPolyTime.listGetD_binary
      (encA := encPTree encBool) (encL := encList (encPTree encBool)) [([], false)]
      (ComputableInPolyTime.fst (encList (encPTree encBool)) encNat)
      (ComputableInPolyTime.snd (encList (encPTree encBool)) encNat)
    have hpt : ComputableInPolyTime ptreeToCNF (encPTree encBool) (encList encClause) :=
      computableInPolyTime_ptreeToCNF
    exact hpt.comp (computableInPolyTime_negPTree.comp hget)
  have handCNF := ComputableInPolyTime.flatMapWith hposBranch hwt hws
  have hnotOrCNF := ComputableInPolyTime.flatMapWith hnegBranch hwt hws
  refine ((computableInPolyTime_isOpAnd.comp hop).ite handCNF hnotOrCNF).of_enc_eq fun p => ?_
  rcases p with ⟨wt, op, ws⟩
  congr 1
  dsimp only [Function.comp_apply]
  cases op <;> simp [gateToCNF_eq]

private theorem computableInPolyTime_fixedParity :
    ComputableInPolyTime fixedParity (encList (encOption encBool)) encBool := by
  rw [show fixedParity = _ from funext fixedParity_eq]
  have hstep : ComputableInPolyTime
      (fun q : Bool × Option Bool => match q.2 with | some true => !q.1 | _ => q.1)
      (encPair encBool (encOption encBool)) encBool := ComputableInPolyTime.of_finite _
  exact ComputableInPolyTime.foldl' (encA := encOption encBool) (encB := encBool)
    (encL := encList (encOption encBool))
    (list := id) (init := fun _ => false)
    (step := fun p o => match o with | some true => !p | _ => p)
    .id' (ComputableInPolyTime.const false) hstep (B := fun _ => 1) (PolyBounded.const 1)
    (fun _ _ _ => by simp [encBool_apply])

private theorem computableInPolyTime_parityFinalRest :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × Bool => parityFinalRest p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBool) (encList (encOption encBool)) := by
  simp only [parityFinalRest_eq]
  set encP := encPair (encPair encUnary encUnary) encBool
  have hM := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encBool)
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × Bool) × ℕ =>
        if q.2 < q.1.1.1 then none else if q.2 == q.1.1.1 then some q.1.2 else some false)
      (encPair encP encUnary) (encOption encBool) := by
    have hn := (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.fst (encPair encUnary encUnary) encBool).comp
        (ComputableInPolyTime.fst encP encUnary))
    have hpar := (ComputableInPolyTime.snd (encPair encUnary encUnary) encBool).comp
      (ComputableInPolyTime.fst encP encUnary)
    have hj := ComputableInPolyTime.snd encP encUnary
    have hlt := ComputableInPolyTime.unary_lt.comp (hj.prod hn)
    have heq := ComputableInPolyTime.decide_eq' hj hn
    have hsomePar := (ComputableInPolyTime.optionSome encBool).comp hpar
    exact (hlt.ite (ComputableInPolyTime.const none)
      (heq.ite hsomePar (ComputableInPolyTime.const (some false)))).of_enc_eq fun q => by simp
  exact (ComputableInPolyTime.mapWith hbody .id' (ComputableInPolyTime.range.comp hM)).of_enc_eq
    fun _ => rfl

private abbrev LayerIn : Type :=
  (((ℕ × ℕ) × ℕ) × (List (Unbounded.Op × List ℕ) × List ℕ)) ×
    (List (Option Bool) × List (PartitionTree Bool))

private def encLayerIn : LayerIn ↪ List Bool :=
  encPair
    (encPair (encPair (encPair encNat encUnary) encUnary)
      (encPair (encList (encPair Unbounded.encOp (encList encNat))) (encList encNat)))
    (encPair (encList (encOption encBool)) (encList (encPTree encBool)))

private theorem computableInPolyTime_collapseLayer (c_S d ℓ : ℕ) :
    ComputableInPolyTime
      (fun x : LayerIn => collapseLayer c_S d ℓ x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2.1 x.1.2.2 x.2)
      encLayerIn (encPair (encList (encOption encBool)) (encList (encPTree encBool))) := by
  simp only [collapseLayer_eq]
  set encG := encPair Unbounded.encOp (encList encNat)
  set encP1 := encPair (encPair encNat encUnary) encUnary
  set encP2 := encPair (encList encG) (encList encNat)
  set encP := encPair encP1 encP2
  set encSt := encPair (encList (encOption encBool)) (encList (encPTree encBool))
  have hP := ComputableInPolyTime.fst encP encSt
  have hSt := ComputableInPolyTime.snd encP encSt
  have hP1 := (ComputableInPolyTime.fst encP1 encP2).comp hP
  have hP2 := (ComputableInPolyTime.snd encP1 encP2).comp hP
  have hQB := (ComputableInPolyTime.fst (encPair encNat encUnary) encUnary).comp hP1
  have hNu := (ComputableInPolyTime.snd (encPair encNat encUnary) encUnary).comp hP1
  have hgates := (ComputableInPolyTime.fst (encList encG) (encList encNat)).comp hP2
  have hdepths := (ComputableInPolyTime.snd (encList encG) (encList encNat)).comp hP2
  have hρacc := (ComputableInPolyTime.fst (encList (encOption encBool))
    (encList (encPTree encBool))).comp hSt
  have hwt := (ComputableInPolyTime.snd (encList (encOption encBool))
    (encList (encPTree encBool))).comp hSt
  have hM := (ComputableInPolyTime.length_list encNat).comp
    (computableInPolyTime_freeVars.comp hρacc)
  have hS := (ComputableInPolyTime.length_list encG).comp hgates
  have hcnfEntry : ComputableInPolyTime
      (fun q : ((List (PartitionTree Bool) × List (Unbounded.Op × List ℕ)) × List ℕ) × ℕ =>
        if q.1.2.getD q.2 0 == ℓ + 1 then
          gateToCNF q.1.1.1 (q.1.1.2.getD q.2 (.or 0, []))
        else [])
      (encPair (encPair (encPair (encList (encPTree encBool)) (encList encG)) (encList encNat))
        encUnary) encCNF := by
    set encQ1 := encPair (encList (encPTree encBool)) (encList encG)
    set encQ := encPair encQ1 (encList encNat)
    have hq := ComputableInPolyTime.fst encQ encUnary
    have hk := ComputableInPolyTime.snd encQ encUnary
    have hq1 := (ComputableInPolyTime.fst encQ1 (encList encNat)).comp hq
    have hwt' := (ComputableInPolyTime.fst (encList (encPTree encBool)) (encList encG)).comp hq1
    have hgs' := (ComputableInPolyTime.snd (encList (encPTree encBool)) (encList encG)).comp hq1
    have hds' := (ComputableInPolyTime.snd encQ1 (encList encNat)).comp hq
    have hd_k := ComputableInPolyTime.listGetDWithInput hds' hk 0
    have hcond := ComputableInPolyTime.decide_eq' hd_k (ComputableInPolyTime.const (ℓ + 1))
    have hgk := ComputableInPolyTime.listGetDWithInput hgs' hk (.or 0, [])
    have hgate := computableInPolyTime_gateToCNF.comp (hwt'.prod hgk)
    exact (hcond.ite hgate (ComputableInPolyTime.const [])).of_enc_eq fun q => by simp
  have hlayerCnfs := ComputableInPolyTime.mapWith hcnfEntry ((hwt.prod hgates).prod hdepths)
    (ComputableInPolyTime.range.comp hS)
  have hres := (computableInPolyTime_collapseCNFs (layerK c_S ℓ) (layerK1 c_S ℓ)).comp
    ((hM.prod hQB).prod hlayerCnfs)
  have hρs := hres.fst'
  have hcol := hres.snd'
  have hinEntry : ComputableInPolyTime
      (fun q : (List (Option Bool) × List (PartitionTree Bool)) × ℕ =>
        restrictReindexPTree q.1.1 (q.1.2.getD q.2 [([], false)]))
      (encPair (encPair (encList (encOption encBool)) (encList (encPTree encBool))) encUnary)
      (encPTree encBool) := by
    have hp := ComputableInPolyTime.fst
      (encPair (encList (encOption encBool)) (encList (encPTree encBool))) encUnary
    have hw := ComputableInPolyTime.snd
      (encPair (encList (encOption encBool)) (encList (encPTree encBool))) encUnary
    have hρ' := (ComputableInPolyTime.fst (encList (encOption encBool))
      (encList (encPTree encBool))).comp hp
    have hwt' := (ComputableInPolyTime.snd (encList (encOption encBool))
      (encList (encPTree encBool))).comp hp
    exact computableInPolyTime_restrictReindexPTree.comp
      (hρ'.prod (ComputableInPolyTime.listGetDWithInput hwt' hw [([], false)]))
  have hnewIn := ComputableInPolyTime.mapWith hinEntry (hρs.prod hwt)
    (ComputableInPolyTime.range.comp hNu)
  have hgateEntry : ComputableInPolyTime
      (fun q : (((List (Option Bool) × List (PartitionTree Bool)) × List (PartitionTree Bool)) ×
          ((ℕ × List (Unbounded.Op × List ℕ)) × List ℕ)) × ℕ =>
        if q.1.2.2.getD q.2 0 == ℓ + 1 then
          let T := q.1.1.2.getD q.2 [([], false)]
          match (q.1.2.1.2.getD q.2 (.or 0, [])).1 with
          | .or _ => negPTree T
          | _ => T
        else restrictReindexPTree q.1.1.1.1 (q.1.1.1.2.getD (q.1.2.1.1 + q.2) [([], false)]))
      (encPair (encPair (encPair (encPair (encList (encOption encBool))
        (encList (encPTree encBool))) (encList (encPTree encBool)))
        (encPair (encPair encUnary (encList encG)) (encList encNat))) encUnary)
      (encPTree encBool) := by
    set encA1 := encPair (encList (encOption encBool)) (encList (encPTree encBool))
    set encA := encPair encA1 (encList (encPTree encBool))
    set encB1 := encPair encUnary (encList encG)
    set encB := encPair encB1 (encList encNat)
    set encAB := encPair encA encB
    have hab := ComputableInPolyTime.fst encAB encUnary
    have hk := ComputableInPolyTime.snd encAB encUnary
    have ha := (ComputableInPolyTime.fst encA encB).comp hab
    have hb := (ComputableInPolyTime.snd encA encB).comp hab
    have ha1 := (ComputableInPolyTime.fst encA1 (encList (encPTree encBool))).comp ha
    have hρ' := (ComputableInPolyTime.fst (encList (encOption encBool))
      (encList (encPTree encBool))).comp ha1
    have hwt' := (ComputableInPolyTime.snd (encList (encOption encBool))
      (encList (encPTree encBool))).comp ha1
    have hcol' := (ComputableInPolyTime.snd encA1 (encList (encPTree encBool))).comp ha
    have hb1 := (ComputableInPolyTime.fst encB1 (encList encNat)).comp hb
    have hN' := (ComputableInPolyTime.fst encUnary (encList encG)).comp hb1
    have hgs' := (ComputableInPolyTime.snd encUnary (encList encG)).comp hb1
    have hds' := (ComputableInPolyTime.snd encB1 (encList encNat)).comp hb
    have hcond := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.listGetDWithInput hds' hk 0) (ComputableInPolyTime.const (ℓ + 1))
    have hTk := ComputableInPolyTime.listGetDWithInput hcol' hk [([], false)]
    have hopk := (ComputableInPolyTime.fst Unbounded.encOp (encList encNat)).comp
      (ComputableInPolyTime.listGetDWithInput hgs' hk (.or 0, []))
    have hthen := (computableInPolyTime_isOpOr.comp hopk).ite
      (computableInPolyTime_negPTree.comp hTk) hTk
    have hNk := ComputableInPolyTime.unary_add.comp (hN'.prod hk)
    have helse := computableInPolyTime_restrictReindexPTree.comp
      (hρ'.prod (ComputableInPolyTime.listGetDWithInput hwt' hNk [([], false)]))
    refine (hcond.ite hthen helse).of_enc_eq fun q => ?_
    congr 1
    dsimp only [Function.comp_apply]
    by_cases h1 : q.1.2.2.getD q.2 0 = ℓ + 1
    · simp only [h1, beq_self_eq_true, decide_true, ↓reduceIte]
      have haux : ∀ (op : Unbounded.Op) (T : PartitionTree Bool),
          (match op with | .or _ => negPTree T | _ => T) =
          if (match op with | .or _ => true | _ => false) = true then negPTree T else T :=
        fun op T => by cases op <;> rfl
      exact haux _ _
    · simp only [h1, beq_false_of_ne h1, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hnewGate := ComputableInPolyTime.mapWith hgateEntry
    (((hρs.prod hwt).prod hcol).prod ((hNu.prod hgates).prod hdepths))
    (ComputableInPolyTime.range.comp hS)
  have hcomp := computableInPolyTime_composeRest.comp (hρacc.prod hρs)
  have happ := (ComputableInPolyTime.listAppend (encPTree encBool)).comp (hnewIn.prod hnewGate)
  exact (hcomp.prod happ).of_enc_eq fun _ => rfl

section AC0ToNC0PolyTime

attribute [local irreducible] ComputableInPolyTime

/-- Polynomial-time certifiability of `ac0ToNC0Code` on a `P`-uniform `AC0` circuit family. -/
theorem computableInPolyTime_ac0ToNC0Code (c_S d m₀ : ℕ)
    (gen : ℕ → EncodedAC0Circuit)
    (hgen : ComputableInPolyTime gen encUnary encAC0Circuit)
    (hN_eq : ∀ n, (gen ((n + m₀) ^ layerE0 c_S d)).1.1 = (n + m₀) ^ layerE0 c_S d) :
    ComputableInPolyTime
      (fun n : ℕ => ac0ToNC0Code c_S d m₀ n (gen ((n + m₀) ^ layerE0 c_S d)))
      encUnary encAC0Circuit := by
  have hm_u : ComputableInPolyTime (fun n : ℕ => n + m₀) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.id').prod (ComputableInPolyTime.const m₀))
  have hpow_u : ∀ e : ℕ, ComputableInPolyTime (fun n : ℕ => (n + m₀) ^ e) encUnary encUnary := by
    intro e
    induction e with
    | zero => simpa using (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1)
    | succ e ih =>
      exact (ComputableInPolyTime.unary_mul.comp (ih.prod hm_u)).of_enc_eq fun _ => rfl
  have hN_u : ComputableInPolyTime (fun n : ℕ => (n + m₀) ^ layerE0 c_S d) encUnary encUnary :=
    hpow_u (layerE0 c_S d)
  have hC : ComputableInPolyTime (fun n : ℕ => gen ((n + m₀) ^ layerE0 c_S d))
      encUnary encAC0Circuit := hgen.comp hN_u
  set encG := encPair Unbounded.encOp (encList encNat)
  have hC1 := (ComputableInPolyTime.fst (encPair encNat encNat)
    (encPair (encList encG) (encList encNat))).comp hC
  have hC2 := (ComputableInPolyTime.snd (encPair encNat encNat)
    (encPair (encList encG) (encList encNat))).comp hC
  have hN_b : ComputableInPolyTime (fun n : ℕ => (gen ((n + m₀) ^ layerE0 c_S d)).1.1)
      encUnary encNat := (ComputableInPolyTime.fst encNat encNat).comp hC1
  have hN_u' : ComputableInPolyTime (fun n : ℕ => (gen ((n + m₀) ^ layerE0 c_S d)).1.1)
      encUnary encUnary := hN_u.of_enc_eq fun n => congrArg encUnary (hN_eq n)
  have hgates : ComputableInPolyTime (fun n : ℕ => (gen ((n + m₀) ^ layerE0 c_S d)).2.1)
      encUnary (encList encG) :=
    (ComputableInPolyTime.fst (encList encG) (encList encNat)).comp hC2
  have houts : ComputableInPolyTime (fun n : ℕ => (gen ((n + m₀) ^ layerE0 c_S d)).2.2)
      encUnary (encList encNat) :=
    (ComputableInPolyTime.snd (encList encG) (encList encNat)).comp hC2
  have hdepths := computableInPolyTime_gateDepths.comp (hN_b.prod hgates)
  have hinit : ComputableInPolyTime
      (fun n : ℕ => initLayerState (gen ((n + m₀) ^ layerE0 c_S d)).1.1
        (gen ((n + m₀) ^ layerE0 c_S d)).2.1.length)
      encUnary (encPair (encList (encOption encBool)) (encList (encPTree encBool))) := by
    simp only [initLayerState_eq]
    have hS := (ComputableInPolyTime.length_list encG).comp hgates
    have hρ0 : ComputableInPolyTime
        (fun n : ℕ => List.replicate (gen ((n + m₀) ^ layerE0 c_S d)).1.1 (none : Option Bool))
        encUnary (encList (encOption encBool)) :=
      ComputableInPolyTime.replicate hN_u'
        (ComputableInPolyTime.const (encOut := encOption encBool) (none : Option Bool))
    have hvarT : ComputableInPolyTime
        (fun v : ℕ => ([([(v, false)], false), ([(v, true)], true)] : PartitionTree Bool))
        encUnary (encPTree encBool) := by
      have hvb := ComputableInPolyTime.unary_to_binary
      have hmk (b : Bool) : ComputableInPolyTime
          (fun v : ℕ => ([(v, b)], b)) encUnary (encPair encClause encBool) :=
        ((ComputableInPolyTime.cons encLit).comp
          ((hvb.prod (ComputableInPolyTime.const (encOut := encBool) b)).prod
            (ComputableInPolyTime.const (encOut := encClause) ([] : Clause)))).prod
          (ComputableInPolyTime.const (encOut := encBool) b)
      exact (ComputableInPolyTime.cons (encPair encClause encBool)).comp
        ((hmk false).prod ((ComputableInPolyTime.cons (encPair encClause encBool)).comp
          ((hmk true).prod (ComputableInPolyTime.const
            (encOut := encList (encPair encClause encBool)) ([] : PartitionTree Bool)))))
    have hinT : ComputableInPolyTime
        (fun n : ℕ => (List.range (gen ((n + m₀) ^ layerE0 c_S d)).1.1).map fun v =>
          ([([(v, false)], false), ([(v, true)], true)] : PartitionTree Bool))
        encUnary (encList (encPTree encBool)) :=
      ComputableInPolyTime.mapWith (hvarT.comp (ComputableInPolyTime.snd encBool encUnary))
        (ComputableInPolyTime.const (encOut := encBool) false)
        (ComputableInPolyTime.range.comp hN_u')
    have hgT : ComputableInPolyTime
        (fun n : ℕ => List.replicate (gen ((n + m₀) ^ layerE0 c_S d)).2.1.length
          ([([], false)] : PartitionTree Bool))
        encUnary (encList (encPTree encBool)) :=
      ComputableInPolyTime.replicate hS
        (ComputableInPolyTime.const (encOut := encPTree encBool)
          ([([], false)] : PartitionTree Bool))
    exact (hρ0.prod ((ComputableInPolyTime.listAppend (encPTree encBool)).comp
      (hinT.prod hgT))).of_enc_eq fun _ => rfl
  have hlayers : ∀ r : ℕ, ComputableInPolyTime
      (fun n : ℕ => collapseAllLayers c_S d r (n + m₀)
        (gen ((n + m₀) ^ layerE0 c_S d)).1.1
        (gen ((n + m₀) ^ layerE0 c_S d)).2.1
        (gateDepths (gen ((n + m₀) ^ layerE0 c_S d)).1.1
          (gen ((n + m₀) ^ layerE0 c_S d)).2.1))
      encUnary (encPair (encList (encOption encBool)) (encList (encPTree encBool))) := by
    intro r
    induction r with
    | zero => exact hinit
    | succ ℓ ih =>
      have hQ : ComputableInPolyTime (fun n : ℕ => (n + m₀) ^ layerQExp c_S d ℓ)
          encUnary encNat :=
        ComputableInPolyTime.binary_pow'
          (ComputableInPolyTime.unary_to_binary.comp hm_u)
          (ComputableInPolyTime.const (layerQExp c_S d ℓ))
      have hB : ComputableInPolyTime (fun n : ℕ => layerB c_S d ℓ (n + m₀))
          encUnary encUnary := by
        simp only [layerB_eq]
        have hmsz := ComputableInPolyTime.binary_size.comp
          (ComputableInPolyTime.unary_to_binary.comp hm_u)
        have hlin := ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const ((c_S + 1) * layerE0 c_S d + 1)).prod hmsz)).prod
            (ComputableInPolyTime.const (layerK c_S ℓ * layerK1 c_S ℓ + 4)))
        exact (ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const (3 ^ layerK c_S ℓ - 1)).prod hlin)).of_enc_eq fun _ => rfl
      have hlayerIn : ComputableInPolyTime
          (fun n : ℕ =>
            (((((n + m₀) ^ layerQExp c_S d ℓ, layerB c_S d ℓ (n + m₀)),
              (gen ((n + m₀) ^ layerE0 c_S d)).1.1),
              ((gen ((n + m₀) ^ layerE0 c_S d)).2.1,
               gateDepths (gen ((n + m₀) ^ layerE0 c_S d)).1.1
                 (gen ((n + m₀) ^ layerE0 c_S d)).2.1)),
              collapseAllLayers c_S d ℓ (n + m₀)
                (gen ((n + m₀) ^ layerE0 c_S d)).1.1
                (gen ((n + m₀) ^ layerE0 c_S d)).2.1
                (gateDepths (gen ((n + m₀) ^ layerE0 c_S d)).1.1
                  (gen ((n + m₀) ^ layerE0 c_S d)).2.1)))
          encUnary encLayerIn :=
        (((hQ.prod hB).prod hN_u').prod (hgates.prod hdepths)).prod ih
      exact ((computableInPolyTime_collapseLayer c_S d ℓ).comp hlayerIn).of_enc_eq fun _ =>
        congrArg _ rfl
  have hfin := hlayers d
  have hρall := hfin.fst'
  have hwtAll := hfin.snd'
  have hMfin := (ComputableInPolyTime.length_list encNat).comp
    (computableInPolyTime_freeVars.comp hρall)
  have hpar := computableInPolyTime_fixedParity.comp hρall
  have hρfin := computableInPolyTime_parityFinalRest.comp
    (((ComputableInPolyTime.id').prod hMfin).prod hpar)
  have houtEntry : ComputableInPolyTime
      (fun q : (List (Option Bool) × List (PartitionTree Bool)) × ℕ =>
        restrictReindexPTree q.1.1 (q.1.2.getD q.2 [([], false)]))
      (encPair (encPair (encList (encOption encBool)) (encList (encPTree encBool))) encNat)
      (encPTree encBool) := by
    have hp := ComputableInPolyTime.fst
      (encPair (encList (encOption encBool)) (encList (encPTree encBool))) encNat
    have hw := ComputableInPolyTime.snd
      (encPair (encList (encOption encBool)) (encList (encPTree encBool))) encNat
    have hρ' := (ComputableInPolyTime.fst (encList (encOption encBool))
      (encList (encPTree encBool))).comp hp
    have hwt' := (ComputableInPolyTime.snd (encList (encOption encBool))
      (encList (encPTree encBool))).comp hp
    have hget := ComputableInPolyTime.listGetD_binary
      (encA := encPTree encBool) (encL := encList (encPTree encBool)) [([], false)] hwt' hw
    exact computableInPolyTime_restrictReindexPTree.comp (hρ'.prod hget)
  have houtTrees := ComputableInPolyTime.mapWith houtEntry (hρfin.prod hwtAll) houts
  exact ((computableInPolyTime_compilePTreesCode (layerK c_S d)).comp
    ((ComputableInPolyTime.id').prod houtTrees)).of_enc_eq fun _ => congrArg encAC0Circuit rfl

end AC0ToNC0PolyTime

/-! ### Part 6: Main Theorem — `P`-Uniform `AC0` to `NC0` Reduction Collapse for `PARITY` -/

private theorem exists_poly_le_pow (p : Polynomial ℕ) :
    ∃ c_S N₀ : ℕ, 1 ≤ c_S ∧ 2 ≤ N₀ ∧ ∀ N, N₀ ≤ N → p.eval N + p.eval N + 1 ≤ N ^ c_S := by
  set S_c := ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j
  have hbound : ∃ C : ℕ, ∀ N : ℕ, 1 ≤ N → p.eval N + p.eval N + 1 ≤ C * N ^ p.natDegree := by
    refine ⟨2 * (p.natDegree + 1) * (S_c + 1) + 1, fun N hN => ?_⟩
    have hp_le : p.eval N ≤ (p.natDegree + 1) * (S_c + 1) * N ^ p.natDegree := by
      rw [Polynomial.eval_eq_sum_range]
      calc ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * N ^ i
          ≤ ∑ _i ∈ Finset.range (p.natDegree + 1), (S_c + 1) * N ^ p.natDegree := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            have hc : p.coeff i ≤ S_c + 1 :=
              (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans (Nat.le_succ _)
            exact Nat.mul_le_mul hc (Nat.pow_le_pow_right hN hi')
        _ = (p.natDegree + 1) * ((S_c + 1) * N ^ p.natDegree) := by simp
        _ = (p.natDegree + 1) * (S_c + 1) * N ^ p.natDegree := by ring
    have h1 : 1 ≤ N ^ p.natDegree := Nat.one_le_pow _ _ hN
    nlinarith
  obtain ⟨C, hC⟩ := hbound
  refine ⟨p.natDegree + 1, max 2 C, by omega, le_max_left _ _, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left 2 C).trans hN
  have hNC : C ≤ N := (le_max_right 2 C).trans hN
  calc p.eval N + p.eval N + 1 ≤ C * N ^ p.natDegree := hC N (by omega)
    _ ≤ N * N ^ p.natDegree := Nat.mul_le_mul_right _ hNC
    _ = N ^ (p.natDegree + 1) := (pow_succ' N p.natDegree).symm

/-- **Derandomized `P`-uniform `AC0`-to-`NC0` collapse for `PARITY`** (Section 4.2): if `PARITY`
is `P`-uniform `AC0`-reducible to `(encB, B)`, then `PARITY` is `P`-uniform `NC0`-reducible to
`(encB, B)`. -/
theorem pUniformNC0Reducible_parity_of_pUniformAC0Reducible {β : Type} (encB : β ↪ List Bool)
    {B : Set β} (hred : PUniformAC0Reducible encBits encB PARITY B) :
    PUniformNC0Reducible encBits encB PARITY B := by
  obtain ⟨d, outLen, C, p, hcomp, hbounds, hcorr⟩ := hred
  obtain ⟨c_S, N₀, hc_S, hN₀, hp_le⟩ := exists_poly_le_pow p
  -- Uniform threshold `m₀` beating `N₀`, `2 ^ (sumLayerK c_S d + 1) + 2`, and all `d` `hsmall`
  -- bounds
  have hex_m0 : ∃ m₀ : ℕ, max 3 (max N₀ (2 ^ (sumLayerK c_S d + 1) + 2)) ≤ m₀ ∧
      ∀ ℓ < d, ∀ m L : ℕ, m₀ ≤ m → L ≤ m ^ (c_S * layerE0 c_S d) →
        8 * (m ^ layerQExp c_S d ℓ) * (L * 2 ^ (layerK c_S ℓ * layerK1 c_S ℓ)) *
          (layerB c_S d ℓ m * layerK c_S ℓ) ^ layerK1 c_S ℓ <
        (m ^ layerQExp c_S d ℓ) ^ layerK1 c_S ℓ := by
    have haux : ∀ r ≤ d, ∃ M : ℕ, max 3 (max N₀ (2 ^ (sumLayerK c_S d + 1) + 2)) ≤ M ∧
        ∀ ℓ < r, ∀ m L : ℕ, M ≤ m → L ≤ m ^ (c_S * layerE0 c_S d) →
          8 * (m ^ layerQExp c_S d ℓ) * (L * 2 ^ (layerK c_S ℓ * layerK1 c_S ℓ)) *
            (layerB c_S d ℓ m * layerK c_S ℓ) ^ layerK1 c_S ℓ <
          (m ^ layerQExp c_S d ℓ) ^ layerK1 c_S ℓ := by
      intro r
      induction r with
      | zero => exact fun _ => ⟨_, le_rfl, fun _ h => by omega⟩
      | succ r ih =>
        intro hr
        obtain ⟨M1, hM1, hall1⟩ := ih (by omega)
        obtain ⟨M2, _, hM2⟩ := exists_layer_hsmall_bound c_S d r (by omega)
        refine ⟨max M1 M2, hM1.trans (le_max_left _ _), fun ℓ hℓ m L hm hL => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hℓ with hlt | rfl
        · exact hall1 ℓ hlt m L ((le_max_left _ _).trans hm) hL
        · exact hM2 m L ((le_max_right _ _).trans hm) hL
    exact haux d le_rfl
  obtain ⟨m₀, hm₀, hsmall_m₀⟩ := hex_m0
  set E := layerE0 c_S d
  set D_fin := layerK c_S d
  set N_fn : ℕ → ℕ := fun n => (n + m₀) ^ E
  have hE_ge2 : 2 ≤ E := by
    simp only [E, layerE0_eq]
    have h1 : 2 ≤ 2 ^ (d + 1) := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 := prodLayerK_pos c_S d
    nlinarith
  have hm_ge3 (n : ℕ) : 3 ≤ n + m₀ := by
    have : 3 ≤ m₀ := (le_max_left _ _).trans hm₀; omega
  have hN_ge_N₀ (n : ℕ) : N₀ ≤ N_fn n := by
    have hmN : N₀ ≤ n + m₀ := by
      have : N₀ ≤ m₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hm₀; omega
    calc N₀ ≤ n + m₀ := hmN
      _ = (n + m₀) ^ 1 := (pow_one _).symm
      _ ≤ (n + m₀) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  have hC_sz_le (n : ℕ) : (C (N_fn n)).size ≤ (n + m₀) ^ (c_S * E) := by
    have h1 := (hbounds (N_fn n)).2.1
    have h2 := hp_le (N_fn n) (hN_ge_N₀ n)
    have h3 : (N_fn n) ^ c_S = (n + m₀) ^ (c_S * E) := by
      dsimp only [N_fn]; rw [← pow_mul, mul_comm]
    omega
  -- Per input length `n`, construct the compiled fan-in-2 `NC0` circuit `C' n`
  have hbuild (n : ℕ) :
      ∃ C' : Circuit Unbounded.signature n (outLen (N_fn n)),
        encodeUnboundedCircuit C' = ac0ToNC0Code c_S d m₀ n (encodeUnboundedCircuit (C (N_fn n))) ∧
        C'.depth ≤ D_fin + 2 + 2 ^ D_fin ∧
        C'.FanInAtMost 2 ∧
        C'.size = n + 2 + outLen (N_fn n) * ptreeBlockSize D_fin ∧
        ∀ x : BitString n,
          (List.ofFn x ∈ PARITY ↔
            List.ofFn (C'.eval Unbounded.interpretation x) ∈ encB '' B) := by
    set N := N_fn n
    set CN := C N
    have hCN_dep : CN.depth ≤ d := (hbounds N).1
    have hst := collapseAllLayers_spec CN rfl (hC_sz_le n)
      (fun ℓ hℓ L hL => hsmall_m₀ ℓ hℓ (n + m₀) L (by omega) hL) (hm_ge3 n) d le_rfl
    obtain ⟨hρ_len, hM_pos, hN_bound, hwt_len, hin_ok, hgate_ok⟩ := hst
    set final := collapseAllLayers c_S d d (n + m₀) N CN.code.1 (gateDepths N CN.code.1)
    set ρ_all := final.1
    set wireTrees := final.2
    set M_final := (freeVars ρ_all).length
    -- Deduce `n + 1 ≤ M_final` from `hN_bound` and `sumKQExp_eq`
    have hM_ge : n + 1 ≤ M_final := by
      have hsum := sumKQExp_eq c_S d d le_rfl
      have h2P : 2 ≤ 2 ^ (d + 1 - d) * prodLayerK c_S d := by
        have hp := prodLayerK_pos c_S d
        have : d + 1 - d = 1 := by omega
        rw [this, pow_one]; omega
      have hpow_split : (n + m₀) ^ E =
          (n + m₀) ^ sumKQExp c_S d d * (n + m₀) ^ (2 ^ (d + 1 - d) * prodLayerK c_S d) := by
        rw [← pow_add, hsum]
      have hN_split : (n + m₀) ^ sumKQExp c_S d d * (n + m₀) ^ 2 ≤
          (n + m₀) ^ sumKQExp c_S d d * (2 ^ sumLayerK c_S d * M_final) := by
        have h1 : (n + m₀) ^ 2 ≤ (n + m₀) ^ (2 ^ (d + 1 - d) * prodLayerK c_S d) :=
          Nat.pow_le_pow_right (by omega) h2P
        calc (n + m₀) ^ sumKQExp c_S d d * (n + m₀) ^ 2
            ≤ (n + m₀) ^ sumKQExp c_S d d * (n + m₀) ^ (2 ^ (d + 1 - d) * prodLayerK c_S d) :=
              Nat.mul_le_mul_left _ h1
          _ = N := hpow_split.symm
          _ ≤ 2 ^ sumLayerK c_S d * (n + m₀) ^ sumKQExp c_S d d * M_final := hN_bound
          _ = (n + m₀) ^ sumKQExp c_S d d * (2 ^ sumLayerK c_S d * M_final) := by ring
      have hcancel1 : (n + m₀) ^ 2 ≤ 2 ^ sumLayerK c_S d * M_final :=
        Nat.le_of_mul_le_mul_left hN_split (Nat.pow_pos (by omega))
      have hm_big : 2 ^ (sumLayerK c_S d + 1) + 2 ≤ m₀ :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hm₀
      have h2m : 2 ^ sumLayerK c_S d * (n + 1) ≤ (n + m₀) ^ 2 := by
        have h1 : 2 ^ sumLayerK c_S d * 2 ≤ n + m₀ := by rw [← pow_succ]; omega
        have h2 : n + 1 ≤ n + m₀ := by omega
        calc 2 ^ sumLayerK c_S d * (n + 1)
            ≤ 2 ^ sumLayerK c_S d * 2 * (n + 1) := by
              have : 1 ≤ 2 := by omega
              calc 2 ^ sumLayerK c_S d * (n + 1) = 2 ^ sumLayerK c_S d * 1 * (n + 1) := by ring
                _ ≤ 2 ^ sumLayerK c_S d * 2 * (n + 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
          _ ≤ (n + m₀) * (n + m₀) := Nat.mul_le_mul h1 h2
          _ = (n + m₀) ^ 2 := (sq _).symm
      exact Nat.le_of_mul_le_mul_left (h2m.trans hcancel1) (by positivity)
    set ρ_fin := parityFinalRest n M_final (fixedParity ρ_all)
    set outTrees :=
      CN.code.2.map fun w => restrictReindexPTree ρ_fin (wireTrees.getD w [([], false)])
    have hρfin_len : ρ_fin.length = M_final := length_parityFinalRest n M_final _
    have hfv_fin : freeVars ρ_fin = List.range n := freeVars_parityFinalRest hM_ge _
    have hfv_fin_len : (freeVars ρ_fin).length = n := by rw [hfv_fin, List.length_range]
    have hout_len_eq : outTrees.length = outLen N := by simp [outTrees, Circuit.code]
    -- Every output wire `w` of `CN` has depth `≤ d`, so `wireTrees.getD w` is valid and accurate
    have hout_valid : ∀ T ∈ outTrees, PTreeValid n D_fin T := by
      intro T hT
      simp only [outTrees, List.mem_map] at hT
      rcases hT with ⟨w, hw, rfl⟩
      have hcode_snd : CN.code.2 = List.ofFn fun i : Fin (outLen N) => (CN.outputs i).toNat := rfl
      rw [hcode_snd, List.mem_ofFn] at hw
      rcases hw with ⟨i, rfl⟩
      have hwt_val : PTreeValid M_final D_fin (wireTrees.getD (CN.outputs i).toNat [([],
        false)]) := by
        cases hwo : CN.outputs i with
        | input v =>
          rw [Wire.toNat_input]; exact (hin_ok v.val v.isLt).1
        | gate k =>
          rw [Wire.toNat_gate]
          have hdep_k : (gateDepths N CN.code.1).getD k.val 0 ≤ d := by
            rw [gateDepths_getD_eq_depths CN k.val k.isLt]
            have h1 := (Circuit.depthWith_le_iff 1 CN).1
              (by simpa [Circuit.depthWith_one] using hCN_dep) i
            rw [hwo] at h1
            simpa [Program.wireDepthsWith_one, Program.wireDepths_gateWire] using h1
          exact (hgate_ok k.val k.isLt hdep_k).1
      simpa only [hfv_fin_len] using ptreeValid_restrictReindex hρfin_len hwt_val
    obtain ⟨C0, hC0_code, hC0_sz, hC0_fan, hC0_dep, hC0_ev⟩ :=
      compilePTrees_spec n D_fin outTrees hout_valid
    -- Cast `C0 : Circuit Unbounded.signature n outTrees.length` to output count `outLen N`
    let C' : Circuit Unbounded.signature n (outLen N) :=
      { program := C0.program, outputs := fun i => C0.outputs ⟨i.val, hout_len_eq.symm ▸ i.isLt⟩ }
    have hC'_code : encodeUnboundedCircuit C' =
        ac0ToNC0Code c_S d m₀ n (encodeUnboundedCircuit CN) := by
      simp only [encodeUnboundedCircuit_eq, ac0ToNC0Code_eq, compilePTreesCode_eq]
      have h1 : C'.code.1 = compilePTreesGates n D_fin outTrees := by
        change C0.code.1 = _; rw [hC0_code]
      have h2 : C'.code.2 = compilePTreesOuts n D_fin (outLen N) := by
        have hC0_2 : C0.code.2 = compilePTreesOuts n D_fin outTrees.length :=
          congrArg Prod.snd hC0_code
        apply List.ext_getElem (by simp [Circuit.code, compilePTreesOuts_eq])
        intro i hi1 hi2
        have hi : i < outLen N := by simpa [Circuit.code] using hi1
        have hleft : C'.code.2[i]'hi1 = (C0.outputs ⟨i, hout_len_eq.symm ▸ hi⟩).toNat := by
          change (List.ofFn fun j : Fin (outLen N) => (C'.outputs j).toNat)[i]'(by simp [hi]) = _
          rw [List.getElem_ofFn]
        have hright : (C0.outputs ⟨i, hout_len_eq.symm ▸ hi⟩).toNat =
            (compilePTreesOuts n D_fin outTrees.length)[i]'(by
              simp [compilePTreesOuts_eq, hout_len_eq, hi]) := by
          have := congrArg (fun l => l[i]?) hC0_2
          have hl : C0.code.2[i]? = some (C0.outputs ⟨i, hout_len_eq.symm ▸ hi⟩).toNat := by
            change (List.ofFn fun j => (C0.outputs j).toNat)[i]? = _
            rw [List.getElem?_ofFn, dite_eq_left (hout_len_eq.symm ▸ hi)]
          rw [hl, List.getElem?_eq_getElem (by simp [compilePTreesOuts_eq, hout_len_eq,
            hi])] at this
          exact Option.some.inj this
        rw [hleft, hright]
        simp [compilePTreesOuts_eq]
      change ((n, outLen N), C'.code) =
        ((n, outTrees.length), (compilePTreesGates n D_fin outTrees,
          compilePTreesOuts n D_fin outTrees.length))
      rw [hout_len_eq]
      exact Prod.ext rfl (Prod.ext h1 h2)
    have hC'_dep : C'.depth ≤ D_fin + 2 + 2 ^ D_fin := by
      rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
      intro i
      have hC0_w : C0.depthWith 1 ≤ D_fin + 2 + 2 ^ D_fin := by
        rw [Circuit.depthWith_one]; exact hC0_dep
      exact (Circuit.depthWith_le_iff 1 C0).1 hC0_w ⟨i.val, hout_len_eq.symm ▸ i.isLt⟩
    refine ⟨C', hC'_code, hC'_dep, hC0_fan, by simpa [hout_len_eq] using hC0_sz, fun x => ?_⟩
    -- Build the corresponding input string `z : List Bool` of length `N`
    set xNat : ℕ → Bool := fun v => if h : v < n then x ⟨v, h⟩ else false
    set y_mid : ℕ → Bool := restrictAssign ρ_fin xNat
    set z_fn : ℕ → Bool := restrictAssign ρ_all y_mid
    set z : List Bool := (List.range N).map z_fn
    have hz_len : z.length = N := by simp [z]
    have hpar_iff : List.ofFn x ∈ PARITY ↔ z ∈ PARITY := by
      rw [mem_PARITY_iff_foldl_bne, mem_PARITY_iff_foldl_bne]
      have hz_fold : z.foldl bne false =
          bne (fixedParity ρ_all) (((List.range M_final).map y_mid).foldl bne false) := by
        simpa [z, z_fn, hρ_len, M_final] using foldl_bne_restrictAssign ρ_all y_mid
      have hymid_fold : ((List.range M_final).map y_mid).foldl bne false =
          bne (fixedParity ρ_all) (((List.range n).map xNat).foldl bne false) := by
        have h1 := foldl_bne_restrictAssign ρ_fin xNat
        rw [hρfin_len, fixedParity_parityFinalRest hM_ge, hfv_fin_len] at h1
        exact h1
      have hx_map : (List.range n).map xNat = List.ofFn x := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        have hi : i < n := by simpa using hi1
        simp [xNat, hi]
      rw [hz_fold, hymid_fold, hx_map]
      cases fixedParity ρ_all <;> cases (List.ofFn x).foldl bne false <;> rfl
    have hev_eq : List.ofFn (C'.eval Unbounded.interpretation x) =
        List.ofFn ((C z.length).eval Unbounded.interpretation (BitString.ofList z.length z)) := by
      have hz_cast : List.ofFn ((C z.length).eval Unbounded.interpretation
          (BitString.ofList z.length z)) =
          List.ofFn (CN.eval Unbounded.interpretation (BitString.ofList N z)) := by
        generalize_proofs
        have : z.length = N := hz_len
        revert this
        generalize z.length = N'
        rintro rfl
        rfl
      rw [hz_cast]
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      have hi : i < outLen N := by simpa using hi1
      simp only [List.getElem_ofFn]
      have hC'_ev : C'.eval Unbounded.interpretation x ⟨i, hi⟩ =
          C0.eval Unbounded.interpretation x ⟨i, hout_len_eq.symm ▸ hi⟩ := rfl
      rw [hC'_ev, hC0_ev x ⟨i, hout_len_eq.symm ▸ hi⟩]
      have hout_i : outTrees[i]'(hout_len_eq.symm ▸ hi) =
          restrictReindexPTree ρ_fin (wireTrees.getD (CN.outputs ⟨i, hi⟩).toNat [([], false)]) := by
        simp only [outTrees, List.getElem_map]
        congr 2
        change (List.ofFn fun j : Fin (outLen N) => (CN.outputs j).toNat)[i]'(by simp [hi]) = _
        rw [List.getElem_ofFn]
      change evalPTree (fun v => if h : v < n then x ⟨v, h⟩ else false)
          (outTrees[i]'(hout_len_eq.symm ▸ hi)) =
        CN.eval Unbounded.interpretation (BitString.ofList N z) ⟨i, hi⟩
      rw [hout_i, evalPTree_restrictReindex]
      have hz_bit : BitString.ofList N z = fun v : Fin N => z_fn v.val := by
        funext v
        simp [BitString.ofList, z, v.isLt]
      rw [hz_bit]
      change evalPTree y_mid (wireTrees.getD (CN.outputs ⟨i, hi⟩).toNat [([], false)]) =
        CN.program.trace Unbounded.interpretation (fun v : Fin N => z_fn v.val) (CN.outputs ⟨i, hi⟩)
      cases hwo : CN.outputs ⟨i, hi⟩ with
      | input v =>
        rw [Wire.toNat_input, (hin_ok v.val v.isLt).2 y_mid, Program.trace_input]
      | gate k =>
        rw [Wire.toNat_gate]
        have hdep_k : (gateDepths N CN.code.1).getD k.val 0 ≤ d := by
          rw [gateDepths_getD_eq_depths CN k.val k.isLt]
          have h1 := (Circuit.depthWith_le_iff 1 CN).1
            (by simpa [Circuit.depthWith_one] using hCN_dep) ⟨i, hi⟩
          rw [hwo] at h1
          simpa [Program.wireDepthsWith_one, Program.wireDepths_gateWire] using h1
        exact (hgate_ok k.val k.isLt hdep_k).2 y_mid
    rw [hpar_iff, hev_eq]
    have hc := hcorr z
    simp only [encBits_apply] at hc
    exact hc
  choose C' hC'_code hC'_dep hC'_fan hC'_sz hC'_corr using hbuild
  -- Polynomial bound for `C'.size` and `outLen (N_fn n)`
  let p_out : Polynomial ℕ :=
    Polynomial.X + Polynomial.C 2 +
      Polynomial.C (ptreeBlockSize D_fin + 1) *
        (Polynomial.X + Polynomial.C m₀) ^ (c_S * E)
  refine ⟨D_fin + 2 + 2 ^ D_fin, fun n => outLen (N_fn n), C', p_out, ?_, fun n => ?_, fun a => ?_⟩
  · have hpt := computableInPolyTime_ac0ToNC0Code c_S d m₀ (fun N => encodeUnboundedCircuit (C N))
      hcomp (fun _ => rfl)
    exact hpt.of_enc_eq fun n => congrArg encAC0Circuit (hC'_code n)
  · have hout_le : outLen (N_fn n) ≤ (n + m₀) ^ (c_S * E) := by
      have h1 := (hbounds (N_fn n)).2.2
      have h2 := hp_le (N_fn n) (hN_ge_N₀ n)
      have h3 : (N_fn n) ^ c_S = (n + m₀) ^ (c_S * E) := by
        dsimp only [N_fn]; rw [← pow_mul, mul_comm]
      omega
    have hp_val : p_out.eval n =
        n + 2 + (ptreeBlockSize D_fin + 1) * (n + m₀) ^ (c_S * E) := by
      simp [p_out]
    refine ⟨hC'_dep n, hC'_fan n, ?_, ?_⟩
    · rw [hC'_sz n, hp_val]
      have hmul : outLen (N_fn n) * ptreeBlockSize D_fin ≤
          (ptreeBlockSize D_fin + 1) * (n + m₀) ^ (c_S * E) := by
        calc outLen (N_fn n) * ptreeBlockSize D_fin
            ≤ (n + m₀) ^ (c_S * E) * ptreeBlockSize D_fin := Nat.mul_le_mul_right _ hout_le
          _ = ptreeBlockSize D_fin * (n + m₀) ^ (c_S * E) := mul_comm _ _
          _ ≤ (ptreeBlockSize D_fin + 1) * (n + m₀) ^ (c_S * E) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
      omega
    · dsimp only
      rw [hp_val]
      have h1 : 1 ≤ ptreeBlockSize D_fin + 1 := by omega
      have h2 : (n + m₀) ^ (c_S * E) ≤ (ptreeBlockSize D_fin + 1) * (n + m₀) ^ (c_S * E) :=
        Nat.le_mul_of_pos_left _ h1
      omega
  · simp only [encBits_apply]
    have ha_eq : List.ofFn (BitString.ofList a.length a) = a := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      have hi : i < a.length := by simpa using hi1
      simp [BitString.ofList, hi]
    have hc := hC'_corr a.length (BitString.ofList a.length a)
    rwa [ha_eq] at hc

end Papers.toc_v013a004
