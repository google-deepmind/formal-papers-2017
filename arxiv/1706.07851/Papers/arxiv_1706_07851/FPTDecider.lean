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

public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_1706_07851.FPTDeciderCore

import CslibFrontier.Computability.Complexity.FineGrained.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Padded Decider and FPT Membership for `k`-Flow Decomposition

This module proves `ComputableInPolyTime` for the executable Steinitz ILP solver (`solvePosILP`)
and the complete padded decider `kfdPadDecide`, and combines this with `kfdPadDecide_iff` and
`Cslib.Complexity.DecidableInExpTime.of_computableInPolyTime_pad` to establish Theorem 1 /
Theorem 7 (`KFD_decidableInExpTime_sq` and `KFD_mem_FPT`) on multi-tape Turing machines under
standard Lean axioms.

## Main results

* `computableInPolyTime_kfdPadDecide`: `kfdPadDecide` runs in polynomial time on `(x, cap)` with
  `cap` in unary.
* `KFD_decidableInExpTime_sq`: **Theorem 1 / Theorem 7** — `KFD` is decidable in time
  `2 ^ (δ * (k + 1) ^ 2) * poly(|x|)` for some `δ : ℝ`.
* `KFD_mem_FPT`: **Theorem 1** — `KFD ∈ FPT encKFD KFDInstance.k`.
-/

public section

namespace Papers.arxiv_1706_07851

open Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

/-! ### Polynomial-time ILP solver (`replaceCol`, `matVecMul`, `tubeBFS`, `solvePosILP`) -/

private lemma cpoly_replaceCol :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × List ℕ => replaceCol p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) encUnary) (encList encNat))
      (encList (encList encNat)) := by
  refine (?_ : ComputableInPolyTime
    (fun p : (List (List ℕ) × ℕ) × List ℕ =>
      (List.range p.1.1.length).map fun i =>
        let row := p.1.1.getD i []
        (List.range row.length).map fun c => if c == p.1.2 then p.2.getD i 0 else row.getD c 0)
    _ _).of_enc_eq fun _ => rfl
  let encP := encPair (encList (encList encNat)) encUnary
  let encIn := encPair encP (encList encNat)
  let encQ := encPair encIn encUnary
  refine mapWithInput (range.comp ((length_list (encList encNat)).comp (fst encP _).fst')) ?_
  have hrow : ComputableInPolyTime
      (fun q : ((List (List ℕ) × ℕ) × List ℕ) × ℕ => q.1.1.1.getD q.2 [])
      encQ (encList encNat) :=
    listGetDWithInput (fst encIn encUnary).fst'.fst' (snd encIn encUnary) []
  refine mapWithInput (range.comp ((length_list encNat).comp hrow)) ?_
  exact (cpoly_beq (snd encQ encUnary) (fst encQ encUnary).fst'.fst'.snd').ite
    (listGetDWithInput (fst encQ encUnary).fst'.snd' (fst encQ encUnary).snd' 0)
    (listGetDWithInput (hrow.comp (fst encQ encUnary)) (snd encQ encUnary) 0)

private lemma cpoly_matVecMul :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => matVecMul p.1 p.2)
      (encPair (encList (encList encNat)) (encList encNat)) (encList encNat) := by
  refine (?_ : ComputableInPolyTime
    (fun p : List (List ℕ) × List ℕ =>
      p.1.map fun row => ((List.range row.length).map fun j => row.getD j 0 * p.2.getD j 0).sum)
    _ _).of_enc_eq fun _ => rfl
  let encIn := encPair (encList (encList encNat)) (encList encNat)
  let encQ := encPair encIn (encList encNat)
  refine mapWithInput (fst (encList (encList encNat)) (encList encNat)) ?_
  refine binary_sum.comp
    (mapWithInput (range.comp ((length_list encNat).comp (snd encIn (encList encNat)))) ?_)
  exact binary_mul'
    (listGetDWithInput (fst encQ encUnary).snd' (snd encQ encUnary) 0)
    (listGetDWithInput (fst encQ encUnary).fst'.snd' (snd encQ encUnary) 0)

private lemma cpoly_inTubeGridBool :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × List ℕ => inTubeGridBool p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encUnary) (encList encNat)) encBool := by
  let encP := encPair (encList encNat) encUnary
  let encIn := encPair encP (encList encNat)
  have hb' : ComputableInPolyTime (fun p : (List ℕ × ℕ) × List ℕ => p.1.1)
      encIn (encList encNat) := (fst encP (encList encNat)).fst'
  have hM : ComputableInPolyTime (fun p : (List ℕ × ℕ) × List ℕ => p.1.2)
      encIn encUnary := (fst encP (encList encNat)).snd'
  have hs : ComputableInPolyTime (fun p : (List ℕ × ℕ) × List ℕ => p.2)
      encIn (encList encNat) := snd encP (encList encNat)
  have hr : ComputableInPolyTime (fun p : (List ℕ × ℕ) × List ℕ => p.1.1.length)
      encIn encUnary := (length_list encNat).comp hb'
  have hle : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × List ℕ =>
        (List.range p.1.1.length).all fun i => decide (p.2.getD i 0 ≤ p.1.1.getD i 0))
      encIn encBool :=
    allWithInput (range.comp hr)
      (binary_le' (listGetDWithInput (hs.comp (fst encIn encUnary)) (snd encIn encUnary) 0)
        (listGetDWithInput (hb'.comp (fst encIn encUnary)) (snd encIn encUnary) 0))
  have hany : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × List ℕ =>
        (List.range (p.1.2 + 1)).any fun t =>
          (List.range p.1.1.length).all fun i =>
            decide (absDiff (p.1.2 * p.2.getD i 0) (t * p.1.1.getD i 0) ≤
              (p.1.1.length + 1) * p.1.2))
      encIn encBool := by
    let encQ1 := encPair encIn encUnary
    refine anyWithInput (range.comp (unary_add' hM (const 1))) ?_
    refine allWithInput (range.comp (hr.comp (fst encIn encUnary))) ?_
    have hM_bin := unary_to_binary.comp ((hM.comp (fst encIn encUnary)).comp (fst encQ1 encUnary))
    have ht_bin := unary_to_binary.comp (fst encQ1 encUnary).snd'
    have hsi := listGetDWithInput
      ((hs.comp (fst encIn encUnary)).comp (fst encQ1 encUnary)) (snd encQ1 encUnary) 0
    have hbi := listGetDWithInput
      ((hb'.comp (fst encIn encUnary)).comp (fst encQ1 encUnary)) (snd encQ1 encUnary) 0
    have hr_bin := unary_to_binary.comp
      (unary_add' ((hr.comp (fst encIn encUnary)).comp (fst encQ1 encUnary)) (const 1))
    exact binary_le'
      (cpoly_absDiff.comp ((binary_mul' hM_bin hsi).prod (binary_mul' ht_bin hbi)))
      (binary_mul' hr_bin hM_bin)
  exact (bool_and' hle hany).of_enc_eq fun _ => rfl

private lemma cpoly_tubeBFS :
    ComputableInPolyTime
      (fun p : ((((List (List ℕ) × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        tubeBFS p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encList (encList encNat)) encUnary)
        (encList encNat)) encUnary) encUnary) encUnary) encBool := by
  let encPar := encPair (encPair (encPair (encPair (encList (encList encNat)) encUnary)
    (encList encNat)) encUnary) encUnary
  let encIn := encPair (encPair (encPair (encPair (encPair (encList (encList encNat)) encUnary)
    (encList encNat)) encUnary) encUnary) encUnary
  let encB := encList (encList encNat)
  have hpar : ComputableInPolyTime
      (fun p : ((((List (List ℕ) × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        ((((p.1.1.1.1.1, p.1.1.1.1.2), p.1.1.1.2), p.1.1.2), p.2))
      encIn encPar :=
    (fst (encPair (encPair (encPair (encPair (encList (encList encNat)) encUnary)
      (encList encNat)) encUnary) encUnary) encUnary).fst'.prod
      (snd (encPair (encPair (encPair (encPair (encList (encList encNat)) encUnary)
        (encList encNat)) encUnary) encUnary) encUnary)
  have hstep : ComputableInPolyTime
      (fun q : (((((List (List ℕ) × ℕ) × List ℕ) × ℕ) × ℕ) × List (List ℕ)) × ℕ =>
        let A := q.1.1.1.1.1.1
        let k := q.1.1.1.1.1.2
        let b' := q.1.1.1.1.2
        let M := q.1.1.1.2
        let maxS := q.1.1.2
        let cur := q.1.2
        let expanded := cur.flatMap fun s =>
          (List.range k).map fun j =>
            (List.range b'.length).map fun i => s.getD i 0 + (A.getD i []).getD j 0
        let filtered := expanded.filter (inTubeGridBool b' M)
        ((cur ++ filtered).eraseDupsBy fun u v => decide (u = v)).take maxS)
      (encPair (encPair encPar encB) encUnary) encB := by
    let encQ := encPair (encPair encPar encB) encUnary
    have hA := (fst (encPair encPar encB) encUnary).fst'.fst'.fst'.fst'.fst'
    have hk := (fst (encPair encPar encB) encUnary).fst'.fst'.fst'.fst'.snd'
    have hb' := (fst (encPair encPar encB) encUnary).fst'.fst'.fst'.snd'
    have hM := (fst (encPair encPar encB) encUnary).fst'.fst'.snd'
    have hmax := (fst (encPair encPar encB) encUnary).fst'.snd'
    have hcur := (fst (encPair encPar encB) encUnary).snd'
    have hexp : ComputableInPolyTime
        (fun q : (((((List (List ℕ) × ℕ) × List ℕ) × ℕ) × ℕ) × List (List ℕ)) × ℕ =>
          q.1.2.flatMap fun s =>
            (List.range q.1.1.1.1.1.2).map fun j =>
              (List.range q.1.1.1.1.2.length).map fun i =>
                s.getD i 0 + (q.1.1.1.1.1.1.getD i []).getD j 0)
        encQ encB := by
      refine flatMapWithInput hcur ?_
      let encQ1 := encPair encQ (encList encNat)
      let encQ2 := encPair encQ1 encUnary
      refine mapWithInput (range.comp (hk.comp (fst encQ (encList encNat)))) ?_
      refine mapWithInput
        (range.comp ((length_list encNat).comp
          ((hb'.comp (fst encQ (encList encNat))).comp (fst encQ1 encUnary)))) ?_
      exact binary_add'
        (listGetDWithInput (fst encQ2 encUnary).fst'.snd' (snd encQ2 encUnary) 0)
        (listGetDWithInput
          (listGetDWithInput
            (((hA.comp (fst encQ (encList encNat))).comp (fst encQ1 encUnary)).comp
              (fst encQ2 encUnary))
            (snd encQ2 encUnary) [])
          (fst encQ2 encUnary).snd' 0)
    have hpred : ComputableInPolyTime
        (fun r : ((((((List (List ℕ) × ℕ) × List ℕ) × ℕ) × ℕ) × List (List ℕ)) × ℕ) × List ℕ =>
          inTubeGridBool r.1.1.1.1.1.2 r.1.1.1.1.2 r.2)
        (encPair encQ (encList encNat)) encBool :=
      cpoly_inTubeGridBool.comp
        (((hb'.comp (fst encQ (encList encNat))).prod
          (hM.comp (fst encQ (encList encNat)))).prod (snd encQ (encList encNat)))
    have hfilt := filterWithInput
      (test := fun q s => inTubeGridBool q.1.1.1.1.2 q.1.1.1.2 s) hexp hpred
    have hded := eraseDupsByWithInput (r := fun _ u v => decide (u = v))
      ((listAppend (encList encNat)).comp (hcur.prod hfilt))
      (decide_eq' (fst (encPair encQ (encList encNat)) (encList encNat)).snd'
        (snd (encPair encQ (encList encNat)) (encList encNat)))
    exact listTakeWithInput hded hmax
  have hsize : PolyBounded (fun p : ((((List (List ℕ) × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        (encIn p).length)
      (fun p => ((encIn p).length + 1) * (2 * (encIn p).length + 1)) :=
    PolyBounded.mul (PolyBounded.add PolyBounded.self (PolyBounded.const 1))
      (PolyBounded.add (PolyBounded.mul (PolyBounded.const 2) PolyBounded.self)
        (PolyBounded.const 1))
  let encL0 := encPair (encPair (encPair (encPair (encList (encList encNat)) encUnary)
    (encList encNat)) encUnary) encUnary
  have hlist : ComputableInPolyTime
      (fun p : ((((List (List ℕ) × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => List.range p.1.2)
      encIn (encList encUnary) := range.comp (fst encL0 encUnary).snd'
  have hinit : ComputableInPolyTime
      (fun p : ((((List (List ℕ) × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        [List.replicate p.1.1.1.2.length 0])
      encIn encB :=
    (cons (encList encNat)).comp
      ((replicate ((length_list encNat).comp (fst encL0 encUnary).fst'.fst'.snd')
        (const 0)).prod (const []))
  have hfold := (foldlWith_spec (encA := encUnary) (encL := encList encUnary) (encB := encB)
    (par := fun p => ((((p.1.1.1.1.1, p.1.1.1.1.2), p.1.1.1.2), p.1.1.2), p.2))
    (list := fun p => List.range p.1.2)
    (init := fun p => [List.replicate p.1.1.1.2.length 0])
    (step := fun par cur _ =>
      let expanded := cur.flatMap fun s =>
        (List.range par.1.1.1.2).map fun j =>
          (List.range par.1.1.2.length).map fun i => s.getD i 0 + (par.1.1.1.1.getD i []).getD j 0
      let filtered := expanded.filter (inTubeGridBool par.1.1.2 par.1.2)
      ((cur ++ filtered).eraseDupsBy fun u v => decide (u = v)).take par.2)
    hpar hlist hinit
    hstep
    (fun p _ cur =>
      cur.length ≤ p.2 + 1 ∧
      ∀ s ∈ cur, s.length = p.1.1.1.2.length ∧
        ∀ i, s.getD i 0 ≤ p.1.1.1.2.getD i 0)
    (fun p => ⟨by simp, fun s hs => by
      simp only [List.mem_singleton] at hs; subst hs
      refine ⟨by simp, fun i => ?_⟩
      by_cases hi : i < p.1.1.1.2.length
      · rw [List.getD_eq_getElem _ 0 (by simpa using hi)]; simp
      · rw [List.getD_eq_default _ 0 (by simpa using Nat.le_of_not_lt hi)]; exact Nat.zero_le _⟩)
    (fun p _ cur _ _ ⟨_, hall⟩ => by
      refine ⟨(List.length_take_le _ _).trans (Nat.le_succ _), fun s hs => ?_⟩
      have hm := (List.eraseDupsBy_sublist _).subset (List.mem_of_mem_take hs)
      rcases List.mem_append.1 hm with h1 | h2
      · exact hall s h1
      · obtain ⟨hexp, hgrid⟩ := List.mem_filter.1 h2
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hexp
        obtain ⟨_, _, _, _, rfl⟩ := hexp
        refine ⟨by simp, fun i => ?_⟩
        by_cases hi : i < p.1.1.1.2.length
        · exact inTubeGridBool_le_of_true hgrid hi
        · rw [List.getD_eq_default _ 0 (by simpa using Nat.le_of_not_lt hi)]; exact Nat.zero_le _)
    hsize
    (fun p _ cur _ ⟨hlen, hall⟩ => by
      have hmax_le : p.2 ≤ (encIn p).length := by
        have h := length_le_encPair_right encL0 encUnary p
        simp only [encUnary_apply, List.length_replicate] at h
        exact h
      have hb'_le : (encList encNat p.1.1.1.2).length ≤ (encIn p).length :=
        (length_le_encPair_right (encPair (encList (encList encNat)) encUnary)
          (encList encNat) p.1.1.1).trans
          ((length_le_encPair_left _ encUnary p.1.1).trans
            ((length_le_encPair_left _ encUnary p.1).trans
              (length_le_encPair_left encL0 encUnary p)))
      refine (length_encList_le (encList encNat) cur (b := (encIn p).length) fun s hs => ?_).trans
        (Nat.mul_le_mul (by omega) le_rfl)
      obtain ⟨hsl, hsle⟩ := hall s hs
      refine (length_encList_encNat_mono hsl fun i hi => ?_).trans hb'_le
      have hle := hsle i
      rwa [List.getD_eq_getElem _ 0 hi, List.getD_eq_getElem _ 0 (by omega)] at hle)).1
  exact (cpoly_contains hfold (fst encL0 encUnary).fst'.fst'.snd').of_enc_eq fun _ => rfl

private lemma cpoly_foldl_max :
    ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encNat) encNat := by
  have hstep : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => max p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) encNat) encNat :=
    ((binary_le' (fst (encPair (encList encNat) encNat) encNat).snd'
        (snd (encPair (encList encNat) encNat) encNat)).ite
      (snd (encPair (encList encNat) encNat) encNat)
      (fst (encPair (encList encNat) encNat) encNat).snd').of_enc_eq fun p =>
        congrArg encNat (by
          by_cases h : p.1.2 ≤ p.2 <;> simp [h, Nat.le_of_not_le])
  refine foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat) (encB := encNat)
    (par := id) (list := id) (init := fun _ => 0) (step := fun _ a b => max a b)
    id' id' (const 0) hstep
    (growth := fun l => (encList encNat l).length) PolyBounded.self ?_
  intro l acc a ha
  dsimp only [id_eq] at ha ⊢
  by_cases h : acc ≤ a
  · rw [max_eq_right h]
    exact (length_le_encList_of_mem encNat ha).trans (Nat.le_add_left _ _)
  · rw [max_eq_left (Nat.le_of_not_le h)]
    exact Nat.le_add_right _ _

private def ilpPairs (k : ℕ) (subA : List (List ℕ)) (b : List ℕ)
    (perms : List (List ℕ × Bool)) (cols : List ℕ) : List (ℕ × ℕ) :=
  (List.range k).map fun j =>
    if cols.contains j then detPair (replaceCol subA (cols.idxOf j) b) perms else (0, 0)

private lemma cpoly_ilpPairs :
    ComputableInPolyTime
      (fun q : (((ℕ × List (List ℕ)) × List ℕ) × List (List ℕ × Bool)) × List ℕ =>
        ilpPairs q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encUnary (encList (encList encNat))) (encList encNat))
        (encList (encPair (encList encUnary) encBool))) (encList encUnary))
      (encList (encPair encNat encNat)) := by
  unfold ilpPairs
  let encPerms := encList (encPair (encList encUnary) encBool)
  let encL := encPair (encPair (encPair encUnary (encList (encList encNat))) (encList encNat))
    encPerms
  let encQ := encPair encL (encList encUnary)
  have hk := (fst encL (encList encUnary)).fst'.fst'.fst'
  have hsubA := (fst encL (encList encUnary)).fst'.fst'.snd'
  have hb := (fst encL (encList encUnary)).fst'.snd'
  have hperms := (fst encL (encList encUnary)).snd'
  have hcols := snd encL (encList encUnary)
  refine mapWithInput (range.comp hk) ?_
  exact (cpoly_contains (hcols.comp (fst encQ encUnary)) (snd encQ encUnary)).ite
    (cpoly_detPair.comp
      ((cpoly_replaceCol.comp
        (((hsubA.comp (fst encQ encUnary)).prod
          (idxOfWithInput (hcols.comp (fst encQ encUnary)) (snd encQ encUnary))).prod
          (hb.comp (fst encQ encUnary)))).prod (hperms.comp (fst encQ encUnary))))
    (const (0, 0))

private def ilpCheckTail (k cap r : ℕ) (A : List (List ℕ)) (b : List ℕ)
    (rFact B_bound : ℕ) (pD : ℕ × ℕ) (pairs : List (ℕ × ℕ)) : Bool :=
  if pD.1 == pD.2 then false
  else
    let D := absDiff pD.1 pD.2
    let signsOk := pairs.all fun q =>
      (decide (pD.2 < pD.1) && decide (q.2 ≤ q.1)) ||
      (decide (pD.1 < pD.2) && decide (q.1 ≤ q.2))
    let num := pairs.map fun q => absDiff q.1 q.2
    let cramerOk := matVecMul A num == b.map (D * ·)
    if !(signsOk && cramerOk) then false
    else
      let ell := num.map fun x => x / D - k * rFact
      let Aell := matVecMul A ell
      let leOk := (List.range r).all fun i => decide (Aell.getD i 0 ≤ b.getD i 0)
      if !leOk then false
      else
        let b' := (List.range r).map fun i => b.getD i 0 - Aell.getD i 0
        let bddOk := b'.all fun x => decide (x ≤ B_bound)
        if !bddOk then false
        else
          let M := min cap (max 1 (b'.foldl max 0))
          tubeBFS A k b' M (min cap B_bound) (cap * cap)

private def ilpBPrime (k r : ℕ) (A : List (List ℕ)) (b : List ℕ) (rFact D : ℕ)
    (num : List ℕ) : List ℕ :=
  let ell := num.map fun x => x / D - k * rFact
  let Aell := matVecMul A ell
  (List.range r).map fun i => b.getD i 0 - Aell.getD i 0

private lemma cpoly_ilpBPrime :
    ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List ℕ)) × List ℕ) × ℕ) × ℕ) × List ℕ =>
        ilpBPrime q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair (encPair encUnary encUnary)
        (encList (encList encNat))) (encList encNat)) encUnary) encNat) (encList encNat))
      (encList encNat) := by
  unfold ilpBPrime
  let encL := encPair (encPair (encPair (encPair (encPair encUnary encUnary)
    (encList (encList encNat))) (encList encNat)) encUnary) encNat
  let encQ := encPair encL (encList encNat)
  have hk := (fst encL (encList encNat)).fst'.fst'.fst'.fst'.fst'
  have hr := (fst encL (encList encNat)).fst'.fst'.fst'.fst'.snd'
  have hA := (fst encL (encList encNat)).fst'.fst'.fst'.snd'
  have hb := (fst encL (encList encNat)).fst'.fst'.snd'
  have hrFact := (fst encL (encList encNat)).fst'.snd'
  have hD := (fst encL (encList encNat)).snd'
  have hnum := snd encL (encList encNat)
  have hkr := binary_mul' (unary_to_binary.comp hk) (unary_to_binary.comp hrFact)
  have hell : ComputableInPolyTime (fun q => q.2.map fun x => x / q.1.2 - q.1.1.1.1.1.1 * q.1.1.2)
      encQ (encList encNat) :=
    mapWithInput hnum
      (binary_sub' (binary_div.comp ((snd encQ encNat).prod (hD.comp (fst encQ encNat))))
        (hkr.comp (fst encQ encNat)))
  have hAell : ComputableInPolyTime
      (fun q => matVecMul q.1.1.1.1.2 (q.2.map fun x => x / q.1.2 - q.1.1.1.1.1.1 * q.1.1.2))
      encQ (encList encNat) := cpoly_matVecMul.comp (hA.prod hell)
  exact mapWithInput (range.comp hr)
    (binary_sub' (listGetDWithInput (hb.comp (fst encQ encUnary)) (snd encQ encUnary) 0)
      (listGetDWithInput (hAell.comp (fst encQ encUnary)) (snd encQ encUnary) 0))

private lemma cpoly_ilpCheckTail :
    ComputableInPolyTime
      (fun q : (((((((ℕ × ℕ) × ℕ) × List (List ℕ)) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) ×
          List (ℕ × ℕ) =>
        ilpCheckTail q.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2
          q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair
        (encPair encUnary encUnary) encUnary) (encList (encList encNat))) (encList encNat))
        encUnary) encNat) (encPair encNat encNat)) (encList (encPair encNat encNat)))
      encBool := by
  unfold ilpCheckTail
  let encE := encPair encNat encNat
  let encL := encPair (encPair (encPair (encPair (encPair (encPair
    (encPair encUnary encUnary) encUnary) (encList (encList encNat))) (encList encNat))
    encUnary) encNat) encE
  let encQ := encPair encL (encList encE)
  have hk := (fst encL (encList encE)).fst'.fst'.fst'.fst'.fst'.fst'.fst'
  have hcap := (fst encL (encList encE)).fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have hr := (fst encL (encList encE)).fst'.fst'.fst'.fst'.fst'.snd'
  have hA := (fst encL (encList encE)).fst'.fst'.fst'.fst'.snd'
  have hb := (fst encL (encList encE)).fst'.fst'.fst'.snd'
  have hrFact := (fst encL (encList encE)).fst'.fst'.snd'
  have hB := (fst encL (encList encE)).fst'.snd'
  have hpD := (fst encL (encList encE)).snd'
  have hpairs := snd encL (encList encE)
  have hD : ComputableInPolyTime (fun q => absDiff q.1.2.1 q.1.2.2) encQ encNat :=
    cpoly_absDiff.comp hpD
  have hsigns : ComputableInPolyTime
      (fun q => q.2.all fun r =>
        (decide (q.1.2.2 < q.1.2.1) && decide (r.2 ≤ r.1)) ||
        (decide (q.1.2.1 < q.1.2.2) && decide (r.1 ≤ r.2)))
      encQ encBool :=
    allWithInput hpairs
      (bool_or'
        (bool_and' (binary_lt' (hpD.comp (fst encQ encE)).snd' (hpD.comp (fst encQ encE)).fst')
          (binary_le' (snd encQ encE).snd' (snd encQ encE).fst'))
        (bool_and' (binary_lt' (hpD.comp (fst encQ encE)).fst' (hpD.comp (fst encQ encE)).snd')
          (binary_le' (snd encQ encE).fst' (snd encQ encE).snd')))
  have hnum_e : ComputableInPolyTime (fun r : _ × (ℕ × ℕ) => absDiff r.2.1 r.2.2)
      (encPair encQ encE) encNat := cpoly_absDiff.comp (snd encQ encE)
  have hnum : ComputableInPolyTime (fun q => q.2.map fun r => absDiff r.1 r.2)
      encQ (encList encNat) := mapWithInput (f := fun _ r => absDiff r.1 r.2) hpairs hnum_e
  have hcramer : ComputableInPolyTime
      (fun q => matVecMul q.1.1.1.1.1.2 (q.2.map fun r => absDiff r.1 r.2) ==
        q.1.1.1.1.2.map (absDiff q.1.2.1 q.1.2.2 * ·))
      encQ encBool :=
    cpoly_beq (cpoly_matVecMul.comp (hA.prod hnum))
      (mapWithInput hb (binary_mul' (hD.comp (fst encQ encNat)) (snd encQ encNat)))
  have hkr := binary_mul' (unary_to_binary.comp hk) (unary_to_binary.comp hrFact)
  have hell : ComputableInPolyTime
      (fun q => (q.2.map fun r => absDiff r.1 r.2).map fun x =>
        x / absDiff q.1.2.1 q.1.2.2 - q.1.1.1.1.1.1.1.1 * q.1.1.1.2)
      encQ (encList encNat) :=
    mapWithInput hnum
      (binary_sub' (binary_div.comp ((snd encQ encNat).prod (hD.comp (fst encQ encNat))))
        (hkr.comp (fst encQ encNat)))
  have hAell : ComputableInPolyTime
      (fun q => matVecMul q.1.1.1.1.1.2 ((q.2.map fun r => absDiff r.1 r.2).map fun x =>
        x / absDiff q.1.2.1 q.1.2.2 - q.1.1.1.1.1.1.1.1 * q.1.1.1.2))
      encQ (encList encNat) := cpoly_matVecMul.comp (hA.prod hell)
  have hle : ComputableInPolyTime
      (fun q => (List.range q.1.1.1.1.1.1.2).all fun i =>
        decide ((matVecMul q.1.1.1.1.1.2 ((q.2.map fun r => absDiff r.1 r.2).map fun x =>
          x / absDiff q.1.2.1 q.1.2.2 - q.1.1.1.1.1.1.1.1 * q.1.1.1.2)).getD i 0 ≤
          q.1.1.1.1.2.getD i 0))
      encQ encBool :=
    allWithInput (range.comp hr)
      (binary_le' (listGetDWithInput (hAell.comp (fst encQ encUnary)) (snd encQ encUnary) 0)
        (listGetDWithInput (hb.comp (fst encQ encUnary)) (snd encQ encUnary) 0))
  have hb2 : ComputableInPolyTime
      (fun q => ilpBPrime q.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.1.2
        q.1.1.1.2 (absDiff q.1.2.1 q.1.2.2) (q.2.map fun r => absDiff r.1 r.2))
      encQ (encList encNat) :=
    cpoly_ilpBPrime.comp
      ((((((hk.prod hr).prod hA).prod hb).prod hrFact).prod hD).prod hnum)
  have hbdd := allWithInput (test := fun q x => decide (x ≤ q.1.1.2)) hb2
    (binary_le' (snd encQ encNat) (hB.comp (fst encQ encNat)))
  have hmax1 : ComputableInPolyTime
      (fun q => max 1 ((ilpBPrime q.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.1.2
        q.1.1.1.2 (absDiff q.1.2.1 q.1.2.2) (q.2.map fun r => absDiff r.1 r.2)).foldl max 0))
      encQ encNat := by
    have hf : ComputableInPolyTime
        (fun q => (ilpBPrime q.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.1.2
          q.1.1.1.2 (absDiff q.1.2.1 q.1.2.2) (q.2.map fun r => absDiff r.1 r.2)).foldl max 0)
        encQ encNat := cpoly_foldl_max.comp hb2
    exact ((binary_le' (const 1) hf).ite hf (const 1)).of_enc_eq fun q =>
      congrArg encNat (by
        by_cases h : 1 ≤ (ilpBPrime q.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.1.2
          q.1.1.1.2 (absDiff q.1.2.1 q.1.2.2) (q.2.map fun r => absDiff r.1 r.2)).foldl max 0 <;>
          simp [h, Nat.le_of_not_le])
  have hM := binary_min_unary' hcap hmax1
  have hsteps := binary_min_unary' hcap hB
  have hbfs := cpoly_tubeBFS.comp
    (((((hA.prod hk).prod hb2).prod hM).prod hsteps).prod (unary_mul' hcap hcap))
  exact ((cpoly_beq hpD.fst' hpD.snd').ite (const false)
    ((bool_not.comp (bool_and' hsigns hcramer)).ite (const false)
      ((bool_not.comp hle).ite (const false)
        ((bool_not.comp hbdd).ite (const false) hbfs)))).of_enc_eq fun q => by
    simp only [ilpBPrime]; rfl

private def ilpStep (k cap : ℕ) (L : List (ℕ × ℕ)) (cols : List ℕ) : Bool :=
  let A := L.map (coeffRow k)
  let b := L.map fun e => e.2 - popcount k e.1
  let perms := allPerms L.length cap
  ilpCheckTail k cap L.length A b perms.length (2 * k * k * perms.length)
    (detPair (extractCols A cols) perms)
    (ilpPairs k (extractCols A cols) b perms cols)

private lemma solvePosILP_eq_ilpStep (k cap : ℕ) (L : List (ℕ × ℕ)) :
    solvePosILP k cap L =
      if !(L.all fun e => decide (popcount k e.1 ≤ e.2)) then false
      else (masksOfSize k L.length cap).any fun cols => ilpStep k cap L cols := rfl

private lemma cpoly_ilpStep :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ => ilpStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encPair encNat encNat)))
        (encList encUnary))
      encBool := by
  unfold ilpStep
  let encE := encPair encNat encNat
  let encL := encList encE
  let encIn := encPair (encPair encUnary encUnary) encL
  let encQ := encPair encIn (encList encUnary)
  have hk' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ => q.1.1.1)
      encQ encUnary := (fst encIn (encList encUnary)).fst'.fst'
  have hcap' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ => q.1.1.2)
      encQ encUnary := (fst encIn (encList encUnary)).fst'.snd'
  have hL' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ => q.1.2)
      encQ encL := (fst encIn (encList encUnary)).snd'
  have hcols : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ => q.2)
      encQ (encList encUnary) := snd encIn (encList encUnary)
  have hr' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ => q.1.2.length)
      encQ encUnary := (length_list encE).comp hL'
  have hA' : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ => q.1.2.map (coeffRow q.1.1.1))
      encQ (encList (encList encNat)) := by
    have hf : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ) => coeffRow r.1.1.1.1 r.2)
        (encPair encQ encE) (encList encNat) :=
      cpoly_coeffRow.comp ((hk'.comp (fst encQ encE)).prod (snd encQ encE))
    exact mapWithInput (f := fun q e => coeffRow q.1.1.1 e) hL' hf
  have hb' : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ => q.1.2.map fun e => e.2 - popcount q.1.1.1 e.1)
      encQ (encList encNat) :=
    mapWithInput hL'
      (binary_sub' (snd encQ encE).snd'
        (unary_to_binary.comp
          (cpoly_popcount.comp ((hk'.comp (fst encQ encE)).prod (snd encQ encE).fst'))))
  have hperms' : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ => allPerms q.1.2.length q.1.1.2)
      encQ (encList (encPair (encList encUnary) encBool)) :=
    cpoly_allPerms.comp (hr'.prod hcap')
  have hrFact' : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ => (allPerms q.1.2.length q.1.1.2).length)
      encQ encUnary :=
    (length_list (encPair (encList encUnary) encBool)).comp hperms'
  have hB' : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ =>
        2 * q.1.1.1 * q.1.1.1 * (allPerms q.1.2.length q.1.1.2).length)
      encQ encNat :=
    binary_mul' (binary_mul' (binary_mul' (const 2) (unary_to_binary.comp hk'))
      (unary_to_binary.comp hk')) (unary_to_binary.comp hrFact')
  have hsubA : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ =>
      extractCols (q.1.2.map (coeffRow q.1.1.1)) q.2) encQ (encList (encList encNat)) :=
    cpoly_extractCols.comp (hA'.prod hcols)
  have hpD : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ =>
      detPair (extractCols (q.1.2.map (coeffRow q.1.1.1)) q.2) (allPerms q.1.2.length q.1.1.2))
      encQ encE := cpoly_detPair.comp (hsubA.prod hperms')
  have hpairs : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ =>
      ilpPairs q.1.1.1 (extractCols (q.1.2.map (coeffRow q.1.1.1)) q.2)
        (q.1.2.map fun e => e.2 - popcount q.1.1.1 e.1)
        (allPerms q.1.2.length q.1.1.2) q.2) encQ (encList encE) :=
    cpoly_ilpPairs.comp ((((hk'.prod hsubA).prod hb').prod hperms').prod hcols)
  exact comp_fn cpoly_ilpCheckTail
    ((((((((hk'.prod hcap').prod hr').prod hA').prod hb').prod hrFact').prod hB').prod
      hpD).prod hpairs)

private lemma cpoly_solvePosILP_notpop :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => !(p.2.all fun e => decide (popcount p.1.1 e.1 ≤ e.2)))
      (encPair (encPair encUnary encUnary) (encList (encPair encNat encNat))) encBool := by
  let encE := encPair encNat encNat
  let encL := encList encE
  let encIn := encPair (encPair encUnary encUnary) encL
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.1.1) encIn encUnary :=
    (fst (encPair encUnary encUnary) encL).fst'
  have hL : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.2) encIn encL :=
    snd (encPair encUnary encUnary) encL
  have htest : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => decide (popcount r.1.1.1 r.2.1 ≤ r.2.2))
      (encPair encIn encE) encBool :=
    binary_le'
      (unary_to_binary.comp
        (cpoly_popcount.comp ((hk.comp (fst encIn encE)).prod (snd encIn encE).fst')))
      (snd encIn encE).snd'
  have hpop : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.2.all fun e => decide (popcount p.1.1 e.1 ≤ e.2))
      encIn encBool :=
    allWithInput (test := fun p e => decide (popcount p.1.1 e.1 ≤ e.2)) hL htest
  exact bool_not.comp hpop

private lemma cpoly_solvePosILP_masks :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => masksOfSize p.1.1 p.2.length p.1.2)
      (encPair (encPair encUnary encUnary) (encList (encPair encNat encNat)))
      (encList (encList encUnary)) := by
  let encE := encPair encNat encNat
  let encL := encList encE
  let encIn := encPair (encPair encUnary encUnary) encL
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.1.1) encIn encUnary :=
    (fst (encPair encUnary encUnary) encL).fst'
  have hcap : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.1.2) encIn encUnary :=
    (fst (encPair encUnary encUnary) encL).snd'
  have hL : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.2) encIn encL :=
    snd (encPair encUnary encUnary) encL
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => p.2.length) encIn encUnary :=
    (length_list encE).comp hL
  exact comp_fn cpoly_masksOfSize ((hk.prod hr).prod hcap)

private lemma cpoly_solvePosILP_any :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
        (masksOfSize p.1.1 p.2.length p.1.2).any fun cols => ilpStep p.1.1 p.1.2 p.2 cols)
      (encPair (encPair encUnary encUnary) (encList (encPair encNat encNat))) encBool :=
  anyWithInput
    (encIn := encPair (encPair encUnary encUnary) (encList (encPair encNat encNat)))
    (encA := encList encUnary)
    (list := fun p : (ℕ × ℕ) × List (ℕ × ℕ) => masksOfSize p.1.1 p.2.length p.1.2)
    (test := fun p cols => ilpStep p.1.1 p.1.2 p.2 cols)
    cpoly_solvePosILP_masks cpoly_ilpStep

private lemma cpoly_solvePosILP :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => solvePosILP p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encPair encNat encNat))) encBool :=
  (cpoly_solvePosILP_notpop.ite (const false) cpoly_solvePosILP_any).of_enc_eq fun p =>
    congrArg encBool (solvePosILP_eq_ilpStep p.1.1 p.1.2 p.2)

/-! ### Main results: `computableInPolyTime_kfdPadDecide`, Theorem 1 / Theorem 7, and `KFD ∈ FPT` -/

/-- `kfdPadDecide` runs in polynomial time on `(x, cap)` with `cap` in unary. -/
theorem computableInPolyTime_kfdPadDecide :
    ComputableInPolyTime kfdPadDecide (encPair encKFD encUnary) encBool := by
  let encIn := encPair encKFD encUnary
  let encSt := encPair (encList encUnary) (encList (encPair encNat encNat))
  have hx : ComputableInPolyTime (fun p : KFDInstance × ℕ => p.1) encIn encKFD :=
    fst encKFD encUnary
  have hcap : ComputableInPolyTime (fun p : KFDInstance × ℕ => p.2) encIn encUnary :=
    snd encKFD encUnary
  have hdag : ComputableInPolyTime (fun p : KFDInstance × ℕ => p.1.dag) encIn encFlowDAG :=
    computableInPolyTime_KFD_dag.comp hx
  have hk : ComputableInPolyTime (fun p : KFDInstance × ℕ => p.1.k) encIn encNat :=
    computableInPolyTime_KFD_k.comp hx
  have harcs : ComputableInPolyTime (fun p : KFDInstance × ℕ => p.1.dag.arcs.length)
      encIn encUnary :=
    (length_list (encPair (encPair encNat encNat) encNat)).comp
      (computableInPolyTime_FlowDAG_arcs.comp hdag)
  have hval := computableInPolyTime_FlowDAG_isValidBool.comp hdag
  have hk0 := cpoly_beq hk (const 0)
  have hle := binary_le' (unary_to_binary.comp harcs) hk
  have hkEff : ComputableInPolyTime (fun p : KFDInstance × ℕ => min p.1.k p.1.dag.arcs.length)
      encIn encUnary :=
    (binary_min_unary' harcs hk).of_enc_eq fun p => congrArg encUnary (Nat.min_comm _ _)
  have hord := cpoly_kahnOrder.comp hdag
  have hsteps := unary_sub' (computableInPolyTime_FlowDAG_numVerts.comp hdag) (const 2)
  have hany : ComputableInPolyTime
      (fun p : KFDInstance × ℕ =>
        (List.range (min p.1.k p.1.dag.arcs.length)).any fun idx =>
          (dpTableExec p.1.dag (kahnOrder p.1.dag) (idx + 1) p.2 (p.1.dag.numVerts - 2)).any
            fun st => solvePosILP (idx + 1) p.2 st.2)
      encIn encBool := by
    refine anyWithInput (range.comp hkEff) ?_
    let encQ := encPair encIn encUnary
    have hk0' := unary_add' (snd encIn encUnary) (const 1)
    have htab := cpoly_dpTableExec.comp
      (((((hdag.comp (fst encIn encUnary)).prod (hord.comp (fst encIn encUnary))).prod hk0').prod
        (hcap.comp (fst encIn encUnary))).prod (hsteps.comp (fst encIn encUnary)))
    refine anyWithInput htab ?_
    exact cpoly_solvePosILP.comp
      ((((hk0'.comp (fst encQ encSt)).prod
        ((hcap.comp (fst encIn encUnary)).comp (fst encQ encSt)))).prod (snd encQ encSt).snd')
  exact ((bool_not.comp hval).ite (const false)
    (hk0.ite (const false) (hle.ite (const true) hany))).of_enc_eq fun p => by
      simp only [Function.comp_apply, decide_eq_true_eq]; rfl

/-- **Theorem 1 / Theorem 7 (Multi-Tape Exponential-Time Bound)**: `k`-Flow Decomposition is
decidable in time `2 ^ (δ * (k + 1) ^ 2) * poly(|x|)` on multi-tape Turing machines, for an
explicitly constructible constant `δ : ℝ` (matching `2 ^ O(k^2) · poly(|G|)`). -/
theorem KFD_decidableInExpTime_sq :
    ∃ δ : ℝ, Cslib.Complexity.DecidableInExpTime KFD encKFD (fun x => (x.k + 1) ^ 2) δ := by
  let ν : KFDInstance → ℕ := fun x => (min x.k x.dag.arcs.length + 1) ^ 2
  have hν : ComputableInPolyTime ν encKFD encUnary := by
    have harcs : ComputableInPolyTime (fun x : KFDInstance => x.dag.arcs.length)
        encKFD encUnary :=
      (length_list (encPair (encPair encNat encNat) encNat)).comp
        (computableInPolyTime_FlowDAG_arcs.comp computableInPolyTime_KFD_dag)
    have hkEff : ComputableInPolyTime (fun x : KFDInstance => min x.k x.dag.arcs.length)
        encKFD encUnary :=
      (binary_min_unary' harcs computableInPolyTime_KFD_k).of_enc_eq fun x =>
        congrArg encUnary (Nat.min_comm _ _)
    have hplus := unary_add' hkEff (const 1)
    exact (unary_mul' hplus hplus).of_enc_eq fun x =>
      congrArg encUnary (by simp only [ν, sq])
  exact Cslib.Complexity.DecidableInExpTime.of_computableInPolyTime_pad
    computableInPolyTime_kfdPadDecide hν
    (fun x => Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.min_le_left _ _) 1) 2)
    kfdPadDecide_iff

/-- **Theorem 1 (`KFD ∈ FPT`)**: `k`-Flow Decomposition parameterized by `k` is fixed-parameter
tractable on multi-tape Turing machines. -/
theorem KFD_mem_FPT : KFD ∈ Cslib.Complexity.FPT encKFD KFDInstance.k := by
  obtain ⟨δ, hδ⟩ := KFD_decidableInExpTime_sq
  exact Cslib.Complexity.FPT_subset_FPT_of_le_comp (h := fun k => (k + 1) ^ 2)
    (fun _ => le_rfl) hδ.mem_FPT

end Papers.arxiv_1706_07851
