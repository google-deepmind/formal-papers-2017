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

public import Papers.toc_v013a004.AC0PartitionTrees
public import Papers.toc_v013a004.AC0RestrictionPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Polynomial-Time Certification of Partition-Tree Collapse (Section 4.2)

Certifies that all partition-tree operations (`negPTree`, `ptreeToCNF`, `freeVars`, `composeRest`,
`restrictReindexPTree`, `collapseOneRound`, `collapseCNFs`) run in deterministic polynomial time
for fixed constants `K` and `K1`.

## Main results

* `Papers.«toc-v013a004».computableInPolyTime_negPTree`,
  `Papers.«toc-v013a004».computableInPolyTime_ptreeToCNF`: negation and CNF conversion in P.
* `Papers.«toc-v013a004».computableInPolyTime_freeVars`,
  `Papers.«toc-v013a004».computableInPolyTime_composeRest`,
  `Papers.«toc-v013a004».computableInPolyTime_restrictReindexPTree`: restriction composition and
  partition-tree restriction in P.
* `Papers.«toc-v013a004».computableInPolyTime_collapseCNFs`: `K`-round width reduction in P.
-/

public section

namespace Papers.toc_v013a004

open Turing Turing.MultiTapeTM

private theorem computableInPolyTime_isNone :
    ComputableInPolyTime (Option.isNone : Option Bool → Bool) (encOption encBool) encBool :=
  ComputableInPolyTime.of_finite _

/-- Polynomial-time certifiability of `negPTree`. -/
theorem computableInPolyTime_negPTree :
    ComputableInPolyTime negPTree (encPTree encBool) (encPTree encBool) := by
  rw [show negPTree = _ from funext negPTree_eq]
  refine ComputableInPolyTime.mapWithInput .id' ?_
  have hp := ComputableInPolyTime.snd (encList (encPair encClause encBool))
    (encPair encClause encBool)
  exact ((ComputableInPolyTime.fst encClause encBool).comp hp).prod
    (ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.snd encClause encBool).comp hp))

/-- Polynomial-time certifiability of `ptreeToCNF`. -/
theorem computableInPolyTime_ptreeToCNF :
    ComputableInPolyTime ptreeToCNF (encPTree encBool) encCNF := by
  rw [show ptreeToCNF = _ from funext ptreeToCNF_eq]
  have hfilt : ComputableInPolyTime
      (fun T : PartitionTree Bool => T.filter fun p => !p.2)
      (encList (encPair encClause encBool)) (encList (encPair encClause encBool)) := by
    refine ComputableInPolyTime.filterWithInput .id' ?_
    exact ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.snd encClause encBool).comp (ComputableInPolyTime.snd _ _))
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hc : ComputableInPolyTime
      (fun q : PartitionTree Bool × (Clause × Bool) => q.2.1)
      (encPair (encList (encPair encClause encBool)) (encPair encClause encBool)) encClause :=
    (ComputableInPolyTime.fst encClause encBool).comp (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.mapWithInput hc ?_
  have hl := ComputableInPolyTime.snd
    (encPair (encList (encPair encClause encBool)) (encPair encClause encBool)) encLit
  exact ((ComputableInPolyTime.fst encNat encBool).comp hl).prod
    (ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.snd encNat encBool).comp hl))

/-- Polynomial-time certifiability of `freeVars`. -/
theorem computableInPolyTime_freeVars :
    ComputableInPolyTime freeVars (encList (encOption encBool)) (encList encNat) := by
  rw [show freeVars = _ from funext freeVars_eq]
  have hr : ComputableInPolyTime (fun ρ : List (Option Bool) => List.range ρ.length)
      (encList (encOption encBool)) (encList encNat) := by
    have hru : ComputableInPolyTime (fun ρ : List (Option Bool) => List.range ρ.length)
        (encList (encOption encBool)) (encList encUnary) :=
      ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list (encOption encBool))
    exact (ComputableInPolyTime.mapWith
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encBool encUnary))
      (ComputableInPolyTime.const false) hru).of_enc_eq fun ρ => by simp
  refine ComputableInPolyTime.filterWithInput hr ?_
  have hget := ComputableInPolyTime.listGetD_binary
    (encA := encOption encBool) (encL := encList (encOption encBool)) (some false)
    (ComputableInPolyTime.fst (encList (encOption encBool)) encNat)
    (ComputableInPolyTime.snd (encList (encOption encBool)) encNat)
  exact computableInPolyTime_isNone.comp hget

private theorem computableInPolyTime_litFalsified :
    ComputableInPolyTime (fun p : List (Option Bool) × Lit => litFalsified p.1 p.2)
      (encPair (encList (encOption encBool)) encLit) encBool := by
  simp only [litFalsified_eq]
  have hρ := ComputableInPolyTime.fst (encList (encOption encBool)) encLit
  have hl := ComputableInPolyTime.snd (encList (encOption encBool)) encLit
  have hv := (ComputableInPolyTime.fst encNat encBool).comp hl
  have hb := (ComputableInPolyTime.snd encNat encBool).comp hl
  have hget := ComputableInPolyTime.listGetD_binary
    (encA := encOption encBool) (encL := encList (encOption encBool)) none hρ hv
  have hmatch : ComputableInPolyTime
      (fun q : Option Bool × Bool => match q.1 with | some b => b == !q.2 | none => false)
      (encPair (encOption encBool) encBool) encBool :=
    ComputableInPolyTime.of_finite _
  exact hmatch.comp (hget.prod hb)

private theorem computableInPolyTime_litSat :
    ComputableInPolyTime (fun p : List (Option Bool) × Lit => litSat p.1 p.2)
      (encPair (encList (encOption encBool)) encLit) encBool := by
  simp only [litSat_eq]
  have hρ := ComputableInPolyTime.fst (encList (encOption encBool)) encLit
  have hl := ComputableInPolyTime.snd (encList (encOption encBool)) encLit
  have hv := (ComputableInPolyTime.fst encNat encBool).comp hl
  have hb := (ComputableInPolyTime.snd encNat encBool).comp hl
  have hget := ComputableInPolyTime.listGetD_binary
    (encA := encOption encBool) (encL := encList (encOption encBool)) none hρ hv
  have hmatch : ComputableInPolyTime
      (fun q : Option Bool × Bool => match q.1 with | some b => b == q.2 | none => false)
      (encPair (encOption encBool) encBool) encBool :=
    ComputableInPolyTime.of_finite _
  exact hmatch.comp (hget.prod hb)

private theorem computableInPolyTime_clauseFalsified :
    ComputableInPolyTime (fun p : List (Option Bool) × Clause => clauseFalsified p.1 p.2)
      (encPair (encList (encOption encBool)) encClause) encBool := by
  simp only [clauseFalsified_eq]
  refine ComputableInPolyTime.allWithInput
    (ComputableInPolyTime.snd (encList (encOption encBool)) (encList encLit)) ?_
  exact computableInPolyTime_litFalsified.comp
    (((ComputableInPolyTime.fst (encList (encOption encBool)) (encList encLit)).comp
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))

private theorem computableInPolyTime_clauseSat :
    ComputableInPolyTime (fun p : List (Option Bool) × Clause => clauseSat p.1 p.2)
      (encPair (encList (encOption encBool)) encClause) encBool := by
  simp only [clauseSat_eq]
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.snd (encList (encOption encBool)) (encList encLit)) ?_
  exact computableInPolyTime_litSat.comp
    (((ComputableInPolyTime.fst (encList (encOption encBool)) (encList encLit)).comp
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))

private theorem computableInPolyTime_cubeFalsified :
    ComputableInPolyTime (fun p : List (Option Bool) × Clause => cubeFalsified p.1 p.2)
      (encPair (encList (encOption encBool)) encClause) encBool := by
  simp only [cubeFalsified_eq]
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.snd (encList (encOption encBool)) (encList encLit)) ?_
  exact computableInPolyTime_litFalsified.comp
    (((ComputableInPolyTime.fst (encList (encOption encBool)) (encList encLit)).comp
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))

private theorem computableInPolyTime_applyRestToClause :
    ComputableInPolyTime (fun p : List (Option Bool) × Clause => applyRestToClause p.1 p.2)
      (encPair (encList (encOption encBool)) encClause) encClause := by
  simp only [applyRestToClause_eq]
  refine ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.snd (encList (encOption encBool)) (encList encLit)) ?_
  have hρ := (ComputableInPolyTime.fst (encList (encOption encBool)) (encList encLit)).comp
    (ComputableInPolyTime.fst (encPair (encList (encOption encBool)) (encList encLit)) encLit)
  have hv := (ComputableInPolyTime.fst encNat encBool).comp
    (ComputableInPolyTime.snd (encPair (encList (encOption encBool)) (encList encLit)) encLit)
  exact computableInPolyTime_isNone.comp (ComputableInPolyTime.listGetD_binary
    (encA := encOption encBool) (encL := encList (encOption encBool)) none hρ hv)

private theorem computableInPolyTime_applyRestToCNF :
    ComputableInPolyTime (fun p : List (Option Bool) × CNF => applyRestToCNF p.1 p.2)
      (encPair (encList (encOption encBool)) encCNF) encCNF := by
  simp only [applyRestToCNF_eq]
  set encIn := encPair (encList (encOption encBool)) (encList encClause)
  have hρ := ComputableInPolyTime.fst (encList (encOption encBool)) (encList encClause)
  have hφ := ComputableInPolyTime.snd (encList (encOption encBool)) (encList encClause)
  have hfal : ComputableInPolyTime
      (fun p : List (Option Bool) × CNF => p.2.any (clauseFalsified p.1)) encIn encBool :=
    ComputableInPolyTime.anyWithInput hφ
      (computableInPolyTime_clauseFalsified.comp
        ((hρ.comp (ComputableInPolyTime.fst encIn encClause)).prod
          (ComputableInPolyTime.snd encIn encClause)))
  have hfilt : ComputableInPolyTime
      (fun p : List (Option Bool) × CNF => p.2.filter fun c => !clauseSat p.1 c)
      encIn (encList encClause) :=
    ComputableInPolyTime.filterWithInput hφ
      (ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_clauseSat.comp
          ((hρ.comp (ComputableInPolyTime.fst encIn encClause)).prod
            (ComputableInPolyTime.snd encIn encClause))))
  have hmap : ComputableInPolyTime
      (fun p : List (Option Bool) × CNF =>
        (p.2.filter fun c => !clauseSat p.1 c).map (applyRestToClause p.1))
      encIn (encList encClause) :=
    ComputableInPolyTime.mapWithInput hfilt
      (computableInPolyTime_applyRestToClause.comp
        ((hρ.comp (ComputableInPolyTime.fst encIn encClause)).prod
          (ComputableInPolyTime.snd encIn encClause)))
  exact hfal.ite (ComputableInPolyTime.const [[]]) hmap

private theorem computableInPolyTime_reindexClause :
    ComputableInPolyTime (fun p : List ℕ × Clause => reindexClause p.1 p.2)
      (encPair (encList encNat) encClause) encClause := by
  simp only [reindexClause_eq]
  set encIn := encPair (encList encNat) (encList encLit)
  have hf := ComputableInPolyTime.fst (encList encNat) (encList encLit)
  have hc := ComputableInPolyTime.snd (encList encNat) (encList encLit)
  refine ComputableInPolyTime.mapWithInput hc ?_
  have hf' := hf.comp (ComputableInPolyTime.fst encIn encLit)
  have hl' := ComputableInPolyTime.snd encIn encLit
  have hidx := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.idxOfWithInput hf' ((ComputableInPolyTime.fst encNat encBool).comp hl'))
  exact hidx.prod ((ComputableInPolyTime.snd encNat encBool).comp hl')

private theorem computableInPolyTime_reindexCNF :
    ComputableInPolyTime (fun p : List ℕ × CNF => reindexCNF p.1 p.2)
      (encPair (encList encNat) encCNF) encCNF := by
  simp only [reindexCNF_eq]
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.snd (encList encNat) (encList encClause)) ?_
  exact computableInPolyTime_reindexClause.comp
    (((ComputableInPolyTime.fst (encList encNat) (encList encClause)).comp
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))

/-- Polynomial-time certifiability of `restrictReindexPTree`. -/
theorem computableInPolyTime_restrictReindexPTree :
    ComputableInPolyTime
      (fun p : List (Option Bool) × PartitionTree Bool => restrictReindexPTree p.1 p.2)
      (encPair (encList (encOption encBool)) (encPTree encBool)) (encPTree encBool) := by
  simp only [restrictReindexPTree_eq]
  set encIn := encPair (encList (encOption encBool)) (encList (encPair encClause encBool))
  have hρ := ComputableInPolyTime.fst (encList (encOption encBool))
    (encList (encPair encClause encBool))
  have hT := ComputableInPolyTime.snd (encList (encOption encBool))
    (encList (encPair encClause encBool))
  have hfilt : ComputableInPolyTime
      (fun p : List (Option Bool) × PartitionTree Bool =>
        p.2.filter fun q => !cubeFalsified p.1 q.1)
      encIn (encList (encPair encClause encBool)) :=
    ComputableInPolyTime.filterWithInput hT
      (ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_cubeFalsified.comp
          ((hρ.comp (ComputableInPolyTime.fst encIn (encPair encClause encBool))).prod
            ((ComputableInPolyTime.fst encClause encBool).comp
              (ComputableInPolyTime.snd encIn (encPair encClause encBool))))))
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hρ' := hρ.comp (ComputableInPolyTime.fst encIn (encPair encClause encBool))
  have hq' := ComputableInPolyTime.snd encIn (encPair encClause encBool)
  have hf' := computableInPolyTime_freeVars.comp hρ'
  have happ := computableInPolyTime_applyRestToClause.comp
    (hρ'.prod ((ComputableInPolyTime.fst encClause encBool).comp hq'))
  exact (computableInPolyTime_reindexClause.comp (hf'.prod happ)).prod
    ((ComputableInPolyTime.snd encClause encBool).comp hq')

/-- Polynomial-time certifiability of `composeRest`. -/
theorem computableInPolyTime_composeRest :
    ComputableInPolyTime (fun p : List (Option Bool) × List (Option Bool) => composeRest p.1 p.2)
      (encPair (encList (encOption encBool)) (encList (encOption encBool)))
      (encList (encOption encBool)) := by
  simp only [composeRest_eq]
  set encIn := encPair (encList (encOption encBool)) (encList (encOption encBool))
  have hρ1 := ComputableInPolyTime.fst (encList (encOption encBool)) (encList (encOption encBool))
  have hρ2 := ComputableInPolyTime.snd (encList (encOption encBool)) (encList (encOption encBool))
  have hrange : ComputableInPolyTime
      (fun p : List (Option Bool) × List (Option Bool) => List.range p.1.length)
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list (encOption encBool)).comp hρ1)
  refine ComputableInPolyTime.mapWithInput hrange ?_
  have hρ1' := hρ1.comp (ComputableInPolyTime.fst encIn encUnary)
  have hρ2' := hρ2.comp (ComputableInPolyTime.fst encIn encUnary)
  have hv_u := ComputableInPolyTime.snd encIn encUnary
  have hv_b := ComputableInPolyTime.unary_to_binary.comp hv_u
  have hget1 := ComputableInPolyTime.listGetDWithInput hρ1' hv_u none
  have hf1 := computableInPolyTime_freeVars.comp hρ1'
  have hidx := ComputableInPolyTime.idxOfWithInput hf1 hv_b
  have hget2 := ComputableInPolyTime.listGetDWithInput hρ2' hidx none
  have hcomb : ComputableInPolyTime
      (fun q : Option Bool × Option Bool => match q.1 with | some b => some b | none => q.2)
      (encPair (encOption encBool) (encOption encBool)) (encOption encBool) :=
    ComputableInPolyTime.of_finite _
  exact hcomb.comp (hget1.prod hget2)

private theorem computableInPolyTime_clauseSatVar :
    ComputableInPolyTime (fun p : (ℕ × Bool) × Clause => clauseSatVar p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encBool) encClause) encBool := by
  simp only [clauseSatVar_eq]
  set encIn := encPair (encPair encNat encBool) (encList encLit)
  refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.snd _ _) ?_
  have hu := (ComputableInPolyTime.fst encNat encBool).comp
    ((ComputableInPolyTime.fst (encPair encNat encBool) (encList encLit)).comp
      (ComputableInPolyTime.fst encIn encLit))
  have hb := (ComputableInPolyTime.snd encNat encBool).comp
    ((ComputableInPolyTime.fst (encPair encNat encBool) (encList encLit)).comp
      (ComputableInPolyTime.fst encIn encLit))
  have hl := ComputableInPolyTime.snd encIn encLit
  exact (ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.fst encNat encBool).comp hl) hu).bool_and'
    (ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.snd encNat encBool).comp hl) hb)

private theorem computableInPolyTime_clauseDelVar :
    ComputableInPolyTime (fun p : ℕ × Clause => clauseDelVar p.1 p.2)
      (encPair encNat encClause) encClause := by
  simp only [clauseDelVar_eq]
  refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.snd encNat (encList encLit)) ?_
  have hu := (ComputableInPolyTime.fst encNat (encList encLit)).comp
    (ComputableInPolyTime.fst (encPair encNat (encList encLit)) encLit)
  have hl1 := (ComputableInPolyTime.fst encNat encBool).comp
    (ComputableInPolyTime.snd (encPair encNat (encList encLit)) encLit)
  exact (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hl1 hu)).of_enc_eq
    fun q => by simp

private theorem computableInPolyTime_substCNFVar :
    ComputableInPolyTime (fun p : (ℕ × Bool) × CNF => substCNFVar p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encBool) encCNF) encCNF := by
  simp only [substCNFVar_eq]
  set encIn := encPair (encPair encNat encBool) (encList encClause)
  have hub := ComputableInPolyTime.fst (encPair encNat encBool) (encList encClause)
  have hu := (ComputableInPolyTime.fst encNat encBool).comp hub
  have hφ := ComputableInPolyTime.snd (encPair encNat encBool) (encList encClause)
  have hfal : ComputableInPolyTime
      (fun p : (ℕ × Bool) × CNF =>
        p.2.any fun c => !clauseSatVar p.1.1 p.1.2 c && (clauseDelVar p.1.1 c).isEmpty)
      encIn encBool := by
    refine ComputableInPolyTime.anyWithInput hφ ?_
    have hub' := hub.comp (ComputableInPolyTime.fst encIn encClause)
    have hu' := hu.comp (ComputableInPolyTime.fst encIn encClause)
    have hc' := ComputableInPolyTime.snd encIn encClause
    exact (ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_clauseSatVar.comp (hub'.prod hc'))).bool_and'
      ((ComputableInPolyTime.listIsEmpty' encLit).comp
        (computableInPolyTime_clauseDelVar.comp (hu'.prod hc')))
  have hfilt : ComputableInPolyTime
      (fun p : (ℕ × Bool) × CNF => p.2.filter fun c => !clauseSatVar p.1.1 p.1.2 c)
      encIn (encList encClause) :=
    ComputableInPolyTime.filterWithInput hφ
      (ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_clauseSatVar.comp
          ((hub.comp (ComputableInPolyTime.fst encIn encClause)).prod
            (ComputableInPolyTime.snd encIn encClause))))
  have hmap : ComputableInPolyTime
      (fun p : (ℕ × Bool) × CNF =>
        (p.2.filter fun c => !clauseSatVar p.1.1 p.1.2 c).map (clauseDelVar p.1.1))
      encIn (encList encClause) :=
    ComputableInPolyTime.mapWithInput hfilt
      (computableInPolyTime_clauseDelVar.comp
        ((hu.comp (ComputableInPolyTime.fst encIn encClause)).prod
          (ComputableInPolyTime.snd encIn encClause)))
  exact hfal.ite (ComputableInPolyTime.const [[]]) hmap

private def branchSingle (b : Bool) (u : ℕ) (p : Clause × CNF) : Clause × CNF :=
  (p.1 ++ [(u, b)], substCNFVar u b p.2)

private theorem computableInPolyTime_branchSingle (b : Bool) :
    ComputableInPolyTime (fun q : ℕ × (Clause × CNF) => branchSingle b q.1 q.2)
      (encPair encNat (encPair encClause encCNF)) (encPair encClause encCNF) := by
  unfold branchSingle
  have hu := ComputableInPolyTime.fst encNat (encPair encClause encCNF)
  have hp := ComputableInPolyTime.snd encNat (encPair encClause encCNF)
  have hc := (ComputableInPolyTime.fst encClause encCNF).comp hp
  have hφ := (ComputableInPolyTime.snd encClause encCNF).comp hp
  have hcube : ComputableInPolyTime (fun q : ℕ × (Clause × CNF) => q.2.1 ++ [(q.1, b)])
      (encPair encNat (encPair encClause encCNF)) encClause := by
    exact (ComputableInPolyTime.listAppend encLit).comp
      (hc.prod ((ComputableInPolyTime.cons encLit).comp
        ((hu.prod (ComputableInPolyTime.const b)).prod (ComputableInPolyTime.const []))))
  have hcnf := computableInPolyTime_substCNFVar.comp
    ((hu.prod (ComputableInPolyTime.const b)).prod hφ)
  exact (hcube.prod hcnf).of_enc_eq fun _ => rfl

private def branchPair (u : ℕ) (p : Clause × CNF) : PartitionTree CNF :=
  [branchSingle false u p, branchSingle true u p]

private theorem computableInPolyTime_branchPair :
    ComputableInPolyTime (fun q : ℕ × (Clause × CNF) => branchPair q.1 q.2)
      (encPair encNat (encPair encClause encCNF)) (encList (encPair encClause encCNF)) :=
  ((ComputableInPolyTime.cons (encPair encClause encCNF)).comp
    ((computableInPolyTime_branchSingle false).prod
      ((ComputableInPolyTime.cons (encPair encClause encCNF)).comp
        ((computableInPolyTime_branchSingle true).prod
          (ComputableInPolyTime.const []))))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_branchStep :
    ComputableInPolyTime (fun p : ℕ × PartitionTree CNF => branchStep p.1 p.2)
      (encPair encNat (encPTree encCNF)) (encPTree encCNF) := by
  exact (ComputableInPolyTime.flatMapWith computableInPolyTime_branchPair
    (ComputableInPolyTime.fst encNat (encList (encPair encClause encCNF)))
    (ComputableInPolyTime.snd encNat (encList (encPair encClause encCNF)))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_foldBranchTake (K1 : ℕ) :
    ComputableInPolyTime
      (fun p : List ℕ × PartitionTree CNF =>
        (p.1.take K1).foldl (fun br u => branchStep u br) p.2)
      (encPair (encList encNat) (encPTree encCNF)) (encPTree encCNF) := by
  induction K1 with
  | zero =>
    simpa only [List.take_zero, List.foldl_nil] using
      ComputableInPolyTime.snd (encList encNat) (encPTree encCNF)
  | succ k ih =>
    have hU := ComputableInPolyTime.fst (encList encNat) (encPTree encCNF)
    have hbr := ComputableInPolyTime.snd (encList encNat) (encPTree encCNF)
    have hempty := (ComputableInPolyTime.listIsEmpty' encNat).comp hU
    have hhead := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hU
    have htail := (ComputableInPolyTime.listTail encNat).comp hU
    have hstep := computableInPolyTime_branchStep.comp (hhead.prod hbr)
    have hrec := ih.comp (htail.prod hstep)
    refine (hempty.ite hbr hrec).of_enc_eq fun p => ?_
    rcases p with ⟨U, br⟩
    cases U with
    | nil => simp
    | cons u tl => simp [List.take_succ_cons, List.foldl_cons]

private abbrev RoundCtx : Type := (List (Option Bool) × List ℕ) × ℕ

private def encRoundCtx : RoundCtx ↪ List Bool :=
  encPair (encPair (encList (encOption encBool)) (encList encNat)) encUnary

private def collapseBranchEntry (K1 : ℕ) (ctx : RoundCtx) (q : Clause × CNF) :
    PartitionTree CNF :=
  let ρ := ctx.1.1
  let f := ctx.1.2
  let B := ctx.2
  let cube' := reindexClause f (applyRestToClause ρ q.1)
  if q.2.any (clauseFalsified ρ) then [(cube', [[]])]
  else
    let U := (((hittingVars (greedyDisjoint B q.2)).filter fun v =>
      (ρ.getD v (some false)).isNone).map f.idxOf).take K1
    branchOnVars U cube' (reindexCNF f (applyRestToCNF ρ q.2))

private theorem computableInPolyTime_collapseBranchEntry (K1 : ℕ) :
    ComputableInPolyTime
      (fun p : RoundCtx × (Clause × CNF) => collapseBranchEntry K1 p.1 p.2)
      (encPair encRoundCtx (encPair encClause encCNF)) (encPTree encCNF) := by
  unfold collapseBranchEntry
  have hctx := ComputableInPolyTime.fst encRoundCtx (encPair encClause encCNF)
  have hq := ComputableInPolyTime.snd encRoundCtx (encPair encClause encCNF)
  have hρf := (ComputableInPolyTime.fst (encPair (encList (encOption encBool)) (encList encNat))
    encUnary).comp hctx
  have hρ := (ComputableInPolyTime.fst (encList (encOption encBool)) (encList encNat)).comp hρf
  have hf := (ComputableInPolyTime.snd (encList (encOption encBool)) (encList encNat)).comp hρf
  have hB := (ComputableInPolyTime.snd (encPair (encList (encOption encBool)) (encList encNat))
    encUnary).comp hctx
  have hcube := (ComputableInPolyTime.fst encClause encCNF).comp hq
  have hφ := (ComputableInPolyTime.snd encClause encCNF).comp hq
  have hcube' := computableInPolyTime_reindexClause.comp
    (hf.prod (computableInPolyTime_applyRestToClause.comp (hρ.prod hcube)))
  have hfal := ComputableInPolyTime.anyWith computableInPolyTime_clauseFalsified hρ
    (by exact hφ)
  have hthen := (ComputableInPolyTime.cons (encPair encClause encCNF)).comp
    ((hcube'.prod (ComputableInPolyTime.const [[]])).prod (ComputableInPolyTime.const []))
  have hhit := computableInPolyTime_hittingVars.comp
    (computableInPolyTime_greedyDisjoint.comp (hB.prod hφ))
  have hUraw := ComputableInPolyTime.filterWith
    (computableInPolyTime_isNone.comp
      (ComputableInPolyTime.listGetD_binary
        (encA := encOption encBool) (encL := encList (encOption encBool)) (some false)
        (ComputableInPolyTime.fst (encList (encOption encBool)) encNat)
        (ComputableInPolyTime.snd (encList (encOption encBool)) encNat)))
    hρ hhit
  have hUfull := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.idxOf encNat))
    hf hUraw
  have hφ' := computableInPolyTime_reindexCNF.comp
    (hf.prod (computableInPolyTime_applyRestToCNF.comp (hρ.prod hφ)))
  have hinitBr := (ComputableInPolyTime.cons (encPair encClause encCNF)).comp
    ((hcube'.prod hφ').prod (ComputableInPolyTime.const []))
  have helse := (computableInPolyTime_foldBranchTake K1).comp (hUfull.prod hinitBr)
  exact (hfal.ite hthen helse).of_enc_eq fun _ => rfl

private def collapseOneTree (K1 : ℕ) (ctx : RoundCtx) (T : PartitionTree CNF) :
    PartitionTree CNF :=
  (T.filter fun q => !cubeFalsified ctx.1.1 q.1).flatMap (collapseBranchEntry K1 ctx)

private theorem computableInPolyTime_collapseOneTree (K1 : ℕ) :
    ComputableInPolyTime
      (fun p : RoundCtx × PartitionTree CNF => collapseOneTree K1 p.1 p.2)
      (encPair encRoundCtx (encPTree encCNF)) (encPTree encCNF) := by
  unfold collapseOneTree
  have hctx := ComputableInPolyTime.fst encRoundCtx (encList (encPair encClause encCNF))
  have hT := ComputableInPolyTime.snd encRoundCtx (encList (encPair encClause encCNF))
  have hρ := (ComputableInPolyTime.fst (encList (encOption encBool)) (encList encNat)).comp
    ((ComputableInPolyTime.fst (encPair (encList (encOption encBool)) (encList encNat))
      encUnary).comp hctx)
  have htest : ComputableInPolyTime
      (fun q : List (Option Bool) × (Clause × CNF) => !cubeFalsified q.1 q.2.1)
      (encPair (encList (encOption encBool)) (encPair encClause encCNF)) encBool :=
    ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_cubeFalsified.comp
        ((ComputableInPolyTime.fst (encList (encOption encBool)) (encPair encClause encCNF)).prod
          ((ComputableInPolyTime.fst encClause encCNF).comp
            (ComputableInPolyTime.snd (encList (encOption encBool)) (encPair encClause encCNF)))))
  have hfilt := ComputableInPolyTime.filterWith htest hρ hT
  have hcb : ComputableInPolyTime
      (fun p : RoundCtx × (Clause × CNF) => collapseBranchEntry K1 p.1 p.2)
      (encPair encRoundCtx (encPair encClause encCNF)) (encList (encPair encClause encCNF)) :=
    computableInPolyTime_collapseBranchEntry K1
  exact (ComputableInPolyTime.flatMapWith hcb hctx hfilt).of_enc_eq fun _ => rfl

/-- Polynomial-time certifiability of `collapseOneRound K K1`. -/
theorem computableInPolyTime_collapseOneRound (K K1 : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (Option Bool) × List (PartitionTree CNF)) =>
        collapseOneRound K K1 p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encUnary)
        (encPair (encList (encOption encBool)) (encList (encPTree encCNF))))
      (encPair (encList (encOption encBool)) (encList (encPTree encCNF))) := by
  set encPar := encPair encNat encUnary
  set encSt := encPair (encList (encOption encBool)) (encList (encPTree encCNF))
  have hQ := (ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.fst encPar encSt)
  have hB := (ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.fst encPar encSt)
  have hρt := (ComputableInPolyTime.fst (encList (encOption encBool))
    (encList (encPTree encCNF))).comp (ComputableInPolyTime.snd encPar encSt)
  have htrees := (ComputableInPolyTime.snd (encList (encOption encBool))
    (encList (encPTree encCNF))).comp (ComputableInPolyTime.snd encPar encSt)
  have hM := (ComputableInPolyTime.length_list encNat).comp (computableInPolyTime_freeVars.comp hρt)
  have hallCnfs : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (Option Bool) × List (PartitionTree CNF)) =>
        p.2.2.flatMap fun T => T.map Prod.snd)
      (encPair encPar encSt) (encList encCNF) := by
    have hmapT : ComputableInPolyTime (fun T : PartitionTree CNF => T.map Prod.snd)
        (encPTree encCNF) (encList encCNF) := by
      exact ComputableInPolyTime.mapWithInput .id'
        ((ComputableInPolyTime.snd encClause encCNF).comp
          (ComputableInPolyTime.snd (encList (encPair encClause encCNF))
            (encPair encClause encCNF)))
    exact ComputableInPolyTime.flatMapWithInput htrees
      (hmapT.comp (ComputableInPolyTime.snd (encPair encPar encSt) (encPTree encCNF)))
  have hρ := (computableInPolyTime_findRestriction K K1).comp ((hM.prod (hQ.prod hB)).prod hallCnfs)
  have hf := computableInPolyTime_freeVars.comp hρ
  have hctx : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (Option Bool) × List (PartitionTree CNF)) =>
        let ρ := findRestriction K K1 (freeVars p.2.1).length p.1.1 p.1.2
          (p.2.2.flatMap fun T => T.map Prod.snd)
        ((ρ, freeVars ρ), p.1.2))
      (encPair encPar encSt) encRoundCtx :=
    ((hρ.prod hf).prod hB).of_enc_eq fun _ => rfl
  have hnewTrees := ComputableInPolyTime.mapWith (computableInPolyTime_collapseOneTree K1)
    hctx htrees
  exact ((computableInPolyTime_composeRest.comp (hρt.prod hρ)).prod hnewTrees).of_enc_eq
    fun _ => rfl

/-- Polynomial-time certifiability of `collapseCNFs K K1` for fixed constants `K, K1`. -/
theorem computableInPolyTime_collapseCNFs (K K1 : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × List CNF => collapseCNFs K K1 p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair encNat encUnary)) (encList encCNF))
      (encPair (encList (encOption encBool)) (encList (encPTree encBool))) := by
  simp only [collapseCNFs_eq]
  set encP1 := encPair encUnary (encPair encNat encUnary)
  set encIn := encPair encP1 (encList encCNF)
  have hM := (ComputableInPolyTime.fst encUnary (encPair encNat encUnary)).comp
    (ComputableInPolyTime.fst encP1 (encList encCNF))
  have hQB := (ComputableInPolyTime.snd encUnary (encPair encNat encUnary)).comp
    (ComputableInPolyTime.fst encP1 (encList encCNF))
  have hcnfs := ComputableInPolyTime.snd encP1 (encList encCNF)
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × List CNF =>
        (List.replicate p.1.1 none, p.2.map fun φ => [([], φ)]))
      encIn (encPair (encList (encOption encBool)) (encList (encPTree encCNF))) := by
    refine (ComputableInPolyTime.replicate hM (ComputableInPolyTime.const none)).prod ?_
    refine ComputableInPolyTime.mapWithInput hcnfs ?_
    exact (ComputableInPolyTime.cons (encPair encClause encCNF)).comp
      (((ComputableInPolyTime.const []).prod (ComputableInPolyTime.snd encIn encCNF)).prod
        (ComputableInPolyTime.const []))
  have hiter : ∀ r : ℕ, ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × List CNF =>
        (collapseOneRound K K1 p.1.2.1 p.1.2.2)^[r]
          (List.replicate p.1.1 none, p.2.map fun φ => [([], φ)]))
      encIn (encPair (encList (encOption encBool)) (encList (encPTree encCNF))) := by
    intro r
    induction r with
    | zero => exact hinit
    | succ r ih =>
      have hnext := (computableInPolyTime_collapseOneRound K K1).comp (hQB.prod ih)
      exact hnext.of_enc_eq fun p => by simp [Function.iterate_succ_apply']
  have hfinal := hiter K
  have htreeFin : ComputableInPolyTime
      (fun T : PartitionTree CNF => T.map fun p => (p.1, !p.2.any List.isEmpty))
      (encPTree encCNF) (encPTree encBool) := by
    refine ComputableInPolyTime.mapWithInput .id' ?_
    have hq := ComputableInPolyTime.snd (encList (encPair encClause encCNF))
      (encPair encClause encCNF)
    have hcube := (ComputableInPolyTime.fst encClause encCNF).comp hq
    have hφ : ComputableInPolyTime
        (fun x : PartitionTree CNF × (Clause × CNF) => x.2.2)
        (encPair (encList (encPair encClause encCNF)) (encPair encClause encCNF))
        (encList encClause) :=
      (ComputableInPolyTime.snd encClause encCNF).comp hq
    have hbit := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.anyWith
        ((ComputableInPolyTime.listIsEmpty' encLit).comp
          (ComputableInPolyTime.snd encBool encClause))
        (ComputableInPolyTime.const false) hφ)
    exact (hcube.prod hbit).of_enc_eq fun _ => rfl
  exact (hfinal.fst'.prod (ComputableInPolyTime.mapWithInput hfinal.snd'
    (htreeFin.comp (ComputableInPolyTime.snd encIn (encPTree encCNF))))).of_enc_eq fun _ => rfl

end Papers.toc_v013a004
