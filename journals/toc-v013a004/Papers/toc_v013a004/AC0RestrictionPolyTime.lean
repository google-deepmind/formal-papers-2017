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

public import Papers.toc_v013a004.AC0RestrictionStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certification of `findRestriction` (Section 4.2)

Certifies that the pure-`ℕ` derandomized Ajtai–Wigderson restriction finder
`Papers.«toc-v013a004».findRestriction` runs in deterministic polynomial time for every fixed
width pair `(K, K1)`.

## Main results

* `Papers.«toc-v013a004».computableInPolyTime_greedyDisjoint`: greedy disjoint-clause extraction
  runs in polynomial time.
* `Papers.«toc-v013a004».computableInPolyTime_hittingVars`: hitting-set variable deduplication
  runs in polynomial time.
* `Papers.«toc-v013a004».computableInPolyTime_findRestriction`: `findRestriction K K1` runs in
  deterministic polynomial time.
-/

public section

namespace Papers.toc_v013a004

open Turing Turing.MultiTapeTM

private theorem length_encList_snoc {α : Type} (enc : α ↪ List Bool) (l : List α) (a : α) :
    (encList enc (l ++ [a])).length = (encList enc l).length + (2 * (enc a).length + 1) := by
  rw [encList_append, List.length_append, encList_cons, encList_nil, List.append_nil, length_frame]

private theorem length_encOption_le {α : Type} (enc : α ↪ List Bool) (o : Option α)
    (b : ℕ) (hb : ∀ a, o = some a → (enc a).length ≤ b) :
    (encOption enc o).length ≤ b + 1 := by
  cases o with
  | none => simp [encOption]
  | some a =>
    have h := hb a rfl
    simp only [encOption_some, List.length_cons]
    omega

private theorem computableInPolyTime_clausesDisjoint :
    ComputableInPolyTime (fun p : Clause × Clause => clausesDisjoint p.1 p.2)
      (encPair encClause encClause) encBool := by
  simp only [clausesDisjoint_eq]
  refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.fst encClause encClause) ?_
  refine ComputableInPolyTime.allWithInput
    ((ComputableInPolyTime.snd encClause encClause).comp (ComputableInPolyTime.fst _ _)) ?_
  have h1 : ComputableInPolyTime (fun q : ((Clause × Clause) × Lit) × Lit => q.1.2.1)
      (encPair (encPair (encPair encClause encClause) encLit) encLit) encNat :=
    (ComputableInPolyTime.fst encNat encBool).comp
      ((ComputableInPolyTime.snd _ encLit).comp (ComputableInPolyTime.fst _ encLit))
  have h2 : ComputableInPolyTime (fun q : ((Clause × Clause) × Lit) × Lit => q.2.1)
      (encPair (encPair (encPair encClause encClause) encLit) encLit) encNat :=
    (ComputableInPolyTime.fst encNat encBool).comp (ComputableInPolyTime.snd _ encLit)
  have hne := ComputableInPolyTime.bool_not.comp (h1.decide_eq' h2)
  convert hne using 1
  funext q; simp

/-- Polynomial-time certifiability of `greedyDisjoint`. -/
theorem computableInPolyTime_greedyDisjoint :
    ComputableInPolyTime (fun p : ℕ × CNF => greedyDisjoint p.1 p.2)
      (encPair encUnary encCNF) (encList encClause) := by
  simp only [greedyDisjoint_eq]
  have hpar := ComputableInPolyTime.fst encUnary (encList encClause)
  have hlist := ComputableInPolyTime.snd encUnary (encList encClause)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List Clause) × Clause =>
        if q.1.2.length < q.1.1 && q.1.2.all (clausesDisjoint q.2) then q.1.2 ++ [q.2] else q.1.2)
      (encPair (encPair encUnary (encList encClause)) encClause) (encList encClause) := by
    have hB : ComputableInPolyTime (fun q : (ℕ × List Clause) × Clause => q.1.1)
        (encPair (encPair encUnary (encList encClause)) encClause) encUnary :=
      (ComputableInPolyTime.fst encUnary (encList encClause)).comp (ComputableInPolyTime.fst _ _)
    have hD : ComputableInPolyTime (fun q : (ℕ × List Clause) × Clause => q.1.2)
        (encPair (encPair encUnary (encList encClause)) encClause) (encList encClause) :=
      (ComputableInPolyTime.snd encUnary (encList encClause)).comp (ComputableInPolyTime.fst _ _)
    have hc : ComputableInPolyTime (fun q : (ℕ × List Clause) × Clause => q.2)
        (encPair (encPair encUnary (encList encClause)) encClause) encClause :=
      ComputableInPolyTime.snd _ _
    have hlt : ComputableInPolyTime (fun q : (ℕ × List Clause) × Clause =>
        decide (q.1.2.length < q.1.1))
        (encPair (encPair encUnary (encList encClause)) encClause) encBool :=
      ComputableInPolyTime.unary_lt.comp
        (((ComputableInPolyTime.length_list encClause).comp hD).prod hB)
    have hall : ComputableInPolyTime (fun q : (ℕ × List Clause) × Clause =>
        q.1.2.all (clausesDisjoint q.2))
        (encPair (encPair encUnary (encList encClause)) encClause) encBool :=
      ComputableInPolyTime.allWithInput hD
        (computableInPolyTime_clausesDisjoint.comp
          ((hc.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
    have hcond := hlt.bool_and' hall
    have hsnoc : ComputableInPolyTime (fun q : (ℕ × List Clause) × Clause => q.1.2 ++ [q.2])
        (encPair (encPair encUnary (encList encClause)) encClause) (encList encClause) :=
      (ComputableInPolyTime.listAppend encClause).comp
        (hD.prod ((ComputableInPolyTime.cons encClause).comp
          (hc.prod (ComputableInPolyTime.const []))))
    exact (hcond.ite hsnoc hD).of_enc_eq fun q => by simp
  exact ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encClause) (encL := encList encClause) (encB := encList encClause) (encP := encUnary)
    (step := fun B D c => if D.length < B && D.all (clausesDisjoint c) then D ++ [c] else D)
    hpar hlist (ComputableInPolyTime.const []) hstep
    (growth := fun p => 2 * (encPair encUnary (encList encClause) p).length + 1)
    ((PolyBounded.const 2 |>.mul .self).add (.const 1))
    (fun p D c hc => by
      split_ifs
      · rw [length_encList_snoc]
        have h1 := length_le_encList_of_mem encClause hc
        have h2 : (encList encClause p.2).length ≤
            (encPair encUnary (encList encClause) p).length := by
          simp only [length_encPair]; omega
        omega
      · omega)

/-- Polynomial-time certifiability of `hittingVars`. -/
theorem computableInPolyTime_hittingVars :
    ComputableInPolyTime hittingVars (encList encClause) (encList encNat) := by
  rw [show hittingVars = _ from funext hittingVars_eq]
  have hflat : ComputableInPolyTime (fun D : List Clause => D.flatMap fun c => c.map Prod.fst)
      (encList encClause) (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput .id' ?_
    exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.fst encNat encBool).comp (ComputableInPolyTime.snd _ _))
  have hstep : ComputableInPolyTime
      (fun q : List ℕ × ℕ => if q.1.any (· == q.2) then q.1 else q.1 ++ [q.2])
      (encPair (encList encNat) encNat) (encList encNat) := by
    have hU := ComputableInPolyTime.fst (encList encNat) encNat
    have hv := ComputableInPolyTime.snd (encList encNat) encNat
    have hany : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.any (· == q.2))
        (encPair (encList encNat) encNat) encBool :=
      ComputableInPolyTime.anyWithInput hU
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
          (hv.comp (ComputableInPolyTime.fst _ _)))
    have hsnoc : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1 ++ [q.2])
        (encPair (encList encNat) encNat) (encList encNat) :=
      (ComputableInPolyTime.listAppend encNat).comp
        (hU.prod ((ComputableInPolyTime.cons encNat).comp
          (hv.prod (ComputableInPolyTime.const []))))
    exact hany.ite hU hsnoc
  exact ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encNat) (encL := encList encNat) (encB := encList encNat) (encP := encBool)
    (par := fun _ : List Clause => false)
    (step := fun _ U v => if U.any (· == v) then U else U ++ [v])
    (ComputableInPolyTime.const false) hflat (ComputableInPolyTime.const [])
    (hstep.comp (((ComputableInPolyTime.snd encBool (encList encNat)).comp
      (ComputableInPolyTime.fst (encPair encBool (encList encNat)) encNat)).prod
      (ComputableInPolyTime.snd (encPair encBool (encList encNat)) encNat)))
    (growth := fun D => 2 * (encList encClause D).length + 1)
    ((PolyBounded.const 2 |>.mul .self).add (.const 1))
    (fun D U v hv => by
      split_ifs
      · omega
      · rw [length_encList_snoc]
        simp only [List.mem_flatMap, List.mem_map] at hv
        rcases hv with ⟨c, hc, l, hl, rfl⟩
        have h1 : (encNat l.1).length ≤ (encLit l).length := by
          simp only [length_encPair]; omega
        have h2 := h1.trans (length_le_encList_of_mem encLit hl)
        have h3 := h2.trans (length_le_encList_of_mem encClause hc)
        omega)

private theorem computableInPolyTime_pascalRow (K1 : ℕ) :
    ComputableInPolyTime (pascalRow K1) encUnary (encList encNat) := by
  rw [show pascalRow K1 = _ from funext (pascalRow_eq K1)]
  have hstep : ComputableInPolyTime (pascalStep K1) (encList encNat) (encList encNat) := by
    rw [show pascalStep K1 = _ from funext (pascalStep_eq K1)]
    refine (ComputableInPolyTime.cons encNat).comp ((ComputableInPolyTime.const 1).prod ?_)
    refine ComputableInPolyTime.mapConst (List.range K1) fun j _ => ?_
    exact ComputableInPolyTime.binary_add'
      ((ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const j)))
      ((ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (j + 1))))
  refine (ComputableInPolyTime.iterate_spec .id'
    (ComputableInPolyTime.const (1 :: List.replicate K1 0)) hstep
    (fun _ i row => row.length = K1 + 1 ∧ ∀ x ∈ row, x ≤ 2 ^ i)
    (fun _ => ⟨by simp, fun x hx => by
      simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ <;> norm_num⟩)
    (fun _ i row _ ⟨hlen, hle⟩ => ⟨by simp [pascalStep_eq], fun x hx => by
      simp only [pascalStep_eq, List.mem_cons, List.mem_map, List.mem_range] at hx
      rcases hx with rfl | ⟨j, hj, rfl⟩
      · exact Nat.one_le_two_pow
      · have h1 : row.getD j 0 ≤ 2 ^ i := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact hle _ (List.getElem_mem _)
        have h2 : row.getD (j + 1) 0 ≤ 2 ^ i := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact hle _ (List.getElem_mem _)
        rw [pow_succ']; omega⟩)
    (size := fun n => (K1 + 1) * (2 * (n + 1) + 1))
    (by
      have hself : PolyBounded (fun n : ℕ => (encUnary n).length) id :=
        PolyBounded.of_forall_le 1 1 fun n => by simp [encUnary_apply]
      exact (PolyBounded.const (K1 + 1)).mul
        (((PolyBounded.const 2).mul (hself.add (.const 1))).add (.const 1)))
    (fun n i row hi ⟨hlen, hle⟩ => by
      have hle' : ∀ x ∈ row, (encNat x).length ≤ n + 1 := fun x hx => by
        rw [encNat_apply, Nat.size_eq_bits_len x]
        exact Nat.size_le.2 (lt_of_le_of_lt
          ((hle x hx).trans (Nat.pow_le_pow_right (by norm_num) hi))
          (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)))
      exact (length_encList_le encNat row hle').trans (by rw [hlen]))).1

private theorem computableInPolyTime_binomMoment (K1 : ℕ) :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => binomMoment p.1 K1 p.2.1 p.2.2)
      (encPair encNat (encPair encUnary encUnary)) encNat := by
  simp only [binomMoment_eq]
  have hQ := ComputableInPolyTime.fst encNat (encPair encUnary encUnary)
  have ha := (ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.snd encNat (encPair encUnary encUnary))
  have hr := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.snd encNat (encPair encUnary encUnary))
  have hrowA := (computableInPolyTime_pascalRow K1).comp ha
  have hrowR := (computableInPolyTime_pascalRow K1).comp hr
  refine ComputableInPolyTime.binary_sum.comp ?_
  refine ComputableInPolyTime.mapConst (List.range (K1 + 1)) fun j _ => ?_
  have hcA := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
    (hrowA.prod (ComputableInPolyTime.const (K1 - j)))
  have hcR := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
    (hrowR.prod (ComputableInPolyTime.const j))
  have hQp := ComputableInPolyTime.binary_pow' hQ (ComputableInPolyTime.const (K1 - j))
  exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' hcA hcR) hQp

private theorem computableInPolyTime_clauseSurvNum (K : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × List (Option Bool)) × Clause =>
        clauseSurvNum p.1.1 K p.1.2 p.2)
      (encPair (encPair encNat (encList (encOption encBool))) encClause) encNat := by
  simp only [clauseSurvNum_eq]
  set encIn := encPair (encPair encNat (encList (encOption encBool))) encClause
  have hQ : ComputableInPolyTime (fun p : (ℕ × List (Option Bool)) × Clause => p.1.1)
      encIn encNat :=
    (ComputableInPolyTime.fst encNat _).comp (ComputableInPolyTime.fst _ _)
  have hρ : ComputableInPolyTime (fun p : (ℕ × List (Option Bool)) × Clause => p.1.2)
      encIn (encList (encOption encBool)) :=
    (ComputableInPolyTime.snd encNat _).comp (ComputableInPolyTime.fst _ _)
  have hc : ComputableInPolyTime (fun p : (ℕ × List (Option Bool)) × Clause => p.2)
      encIn encClause := ComputableInPolyTime.snd _ _
  have h2Q : ComputableInPolyTime (fun p : (ℕ × List (Option Bool)) × Clause => 2 * p.1.1)
      encIn encNat := ComputableInPolyTime.binary_mul' (.const 2) hQ
  have h2QK : ComputableInPolyTime (fun p : (ℕ × List (Option Bool)) × Clause => (2 * p.1.1) ^ K)
      encIn encNat := ComputableInPolyTime.binary_pow' h2Q (.const K)
  have hlit : ComputableInPolyTime
      (fun q : ((ℕ × List (Option Bool)) × Clause) × Lit => litAliveOrSat q.1.1.2 q.2)
      (encPair encIn encLit) encBool := by
    simp only [litAliveOrSat_eq]
    have hρ' := hρ.comp (ComputableInPolyTime.fst encIn encLit)
    have hv' := (ComputableInPolyTime.fst encNat encBool).comp
      (ComputableInPolyTime.snd encIn encLit)
    have hb' := (ComputableInPolyTime.snd encNat encBool).comp
      (ComputableInPolyTime.snd encIn encLit)
    have hlen' : ComputableInPolyTime
        (fun q : ((ℕ × List (Option Bool)) × Clause) × Lit => q.1.1.2.length)
        (encPair encIn encLit) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list (encOption encBool)).comp hρ')
    have hlt := ComputableInPolyTime.binary_lt' hv' hlen'
    have hget : ComputableInPolyTime
        (fun q : ((ℕ × List (Option Bool)) × Clause) × Lit => q.1.1.2.getD q.2.1 none)
        (encPair encIn encLit) (encOption encBool) :=
      ComputableInPolyTime.listGetD_binary none hρ' hv'
    have hmatch : ComputableInPolyTime
        (fun p : Option Bool × Bool => match p.1 with | none => true | some b => b == p.2)
        (encPair (encOption encBool) encBool) encBool :=
      ComputableInPolyTime.of_finite _
    exact hlt.bool_and' (hmatch.comp (hget.prod hb'))
  have hany : ComputableInPolyTime
      (fun p : (ℕ × List (Option Bool)) × Clause => p.2.any (litAliveOrSat p.1.2))
      encIn encBool := ComputableInPolyTime.anyWithInput hc hlit
  have hu : ComputableInPolyTime
      (fun p : (ℕ × List (Option Bool)) × Clause =>
        p.2.countP fun l => decide (p.1.2.length ≤ l.1))
      encIn encUnary := by
    refine ComputableInPolyTime.countPWithInput hc ?_
    have hlen' : ComputableInPolyTime
        (fun q : ((ℕ × List (Option Bool)) × Clause) × Lit => q.1.1.2.length)
        (encPair encIn encLit) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list (encOption encBool)).comp
          (hρ.comp (ComputableInPolyTime.fst encIn encLit)))
    have hv' := (ComputableInPolyTime.fst encNat encBool).comp
      (ComputableInPolyTime.snd encIn encLit)
    exact ComputableInPolyTime.binary_le' hlen' hv'
  have hQ1 : ComputableInPolyTime (fun p : (ℕ × List (Option Bool)) × Clause => p.1.1 - 1)
      encIn encNat := ComputableInPolyTime.binary_sub' hQ (ComputableInPolyTime.const 1)
  have hKu : ComputableInPolyTime
      (fun p : (ℕ × List (Option Bool)) × Clause =>
        K - p.2.countP fun l => decide (p.1.2.length ≤ l.1))
      encIn encUnary :=
    ComputableInPolyTime.unary_sub.comp ((ComputableInPolyTime.const K).prod hu)
  have helse := ComputableInPolyTime.binary_sub' h2QK
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_pow' hQ1 hu)
      (ComputableInPolyTime.binary_pow' h2Q hKu))
  exact hany.ite h2QK helse

private theorem computableInPolyTime_bigNum (K : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × List (Option Bool)) × List Clause =>
        bigNum p.1.1 K p.1.2 p.2)
      (encPair (encPair encNat (encList (encOption encBool))) (encList encClause)) encNat := by
  simp only [bigNum_eq]
  set encPar := encPair encNat (encList (encOption encBool))
  set encIn := encPair encPar (encList encClause)
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List (Option Bool)) × ℕ) × Clause =>
        q.1.2 * clauseSurvNum q.1.1.1 K q.1.1.2 q.2)
      (encPair (encPair encPar encNat) encClause) encNat := by
    have hacc := (ComputableInPolyTime.snd encPar encNat).comp
      (ComputableInPolyTime.fst (encPair encPar encNat) encClause)
    have hpar := (ComputableInPolyTime.fst encPar encNat).comp
      (ComputableInPolyTime.fst (encPair encPar encNat) encClause)
    have hc := ComputableInPolyTime.snd (encPair encPar encNat) encClause
    exact ComputableInPolyTime.binary_mul' hacc
      ((computableInPolyTime_clauseSurvNum K).comp (hpar.prod hc))
  exact ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encClause) (encL := encList encClause) (encB := encNat) (encP := encPar)
    (step := fun p acc c => acc * clauseSurvNum p.1 K p.2 c)
    (ComputableInPolyTime.fst encPar (encList encClause))
    (ComputableInPolyTime.snd encPar (encList encClause))
    (ComputableInPolyTime.const 1) hstep
    (growth := fun p => K * ((encIn p).length + 2) + 1)
    (((PolyBounded.const K).mul (.add .self (.const 2))).add (.const 1))
    (fun p acc c _ => by
      have hsz (k : ℕ) : (encNat k).length = k.size := by
        rw [encNat_apply, Nat.size_eq_bits_len k]
      rw [hsz, hsz]
      have hmul := Nat.size_mul_le acc (clauseSurvNum p.1.1 K p.1.2 c)
      have hcs := Nat.size_le_size (clauseSurvNum_le p.1.1 K p.1.2 c)
      have hpow := Nat.size_pow_le (2 * p.1.1) K
      have h2Q : (2 * p.1.1).size ≤ p.1.1.size + 2 := by
        have h1 := Nat.size_mul_le 2 p.1.1
        have h2 : (2 : ℕ).size = 2 := by decide
        omega
      have hQp : p.1.1.size ≤ (encIn p).length := by
        rw [← hsz p.1.1]
        simp only [encIn, encPar, length_encPair]; omega
      have hKm : K * (2 * p.1.1).size ≤ K * ((encIn p).length + 2) :=
        Nat.mul_le_mul_left K (by omega)
      have hbound : (clauseSurvNum p.1.1 K p.1.2 c).size ≤ K * ((encIn p).length + 2) + 1 := by
        omega
      omega)

private def smallAliveTest (ρ : List (Option Bool)) (v : ℕ) : Bool :=
  decide (v < ρ.length) && (ρ.getD v (some false)).isNone

private def smallRemTest (ρ : List (Option Bool)) (v : ℕ) : Bool :=
  decide (ρ.length ≤ v)

private theorem computableInPolyTime_smallAliveTest :
    ComputableInPolyTime (fun q : List (Option Bool) × ℕ => smallAliveTest q.1 q.2)
      (encPair (encList (encOption encBool)) encNat) encBool := by
  unfold smallAliveTest
  have hρ := ComputableInPolyTime.fst (encList (encOption encBool)) encNat
  have hv := ComputableInPolyTime.snd (encList (encOption encBool)) encNat
  have hlen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list (encOption encBool)).comp hρ)
  have hlt := ComputableInPolyTime.binary_lt' hv hlen
  have hget := ComputableInPolyTime.listGetD_binary
    (encA := encOption encBool) (encL := encList (encOption encBool)) (some false) hρ hv
  have hisn : ComputableInPolyTime (Option.isNone : Option Bool → Bool)
      (encOption encBool) encBool := ComputableInPolyTime.of_finite _
  exact (hlt.bool_and' (hisn.comp hget)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_smallRemTest :
    ComputableInPolyTime (fun q : List (Option Bool) × ℕ => smallRemTest q.1 q.2)
      (encPair (encList (encOption encBool)) encNat) encBool := by
  unfold smallRemTest
  have hρ := ComputableInPolyTime.fst (encList (encOption encBool)) encNat
  have hv := ComputableInPolyTime.snd (encList (encOption encBool)) encNat
  have hlen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list (encOption encBool)).comp hρ)
  exact (ComputableInPolyTime.binary_le' hlen hv).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_smallNum (K1 : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × List (Option Bool)) × List ℕ =>
        smallNum p.1.1 K1 p.1.2 p.2)
      (encPair (encPair encNat (encList (encOption encBool))) (encList encNat)) encNat := by
  have hQ : ComputableInPolyTime (fun p : (ℕ × List (Option Bool)) × List ℕ => p.1.1)
      (encPair (encPair encNat (encList (encOption encBool))) (encList encNat)) encNat :=
    (ComputableInPolyTime.fst encNat (encList (encOption encBool))).comp
      (ComputableInPolyTime.fst (encPair encNat (encList (encOption encBool))) (encList encNat))
  have hρ : ComputableInPolyTime (fun p : (ℕ × List (Option Bool)) × List ℕ => p.1.2)
      (encPair (encPair encNat (encList (encOption encBool))) (encList encNat))
      (encList (encOption encBool)) :=
    (ComputableInPolyTime.snd encNat (encList (encOption encBool))).comp
      (ComputableInPolyTime.fst (encPair encNat (encList (encOption encBool))) (encList encNat))
  have hU : ComputableInPolyTime (fun p : (ℕ × List (Option Bool)) × List ℕ => p.2)
      (encPair (encPair encNat (encList (encOption encBool))) (encList encNat))
      (encList encNat) :=
    ComputableInPolyTime.snd (encPair encNat (encList (encOption encBool))) (encList encNat)
  have ha := ComputableInPolyTime.countPWith computableInPolyTime_smallAliveTest hρ hU
  have hr := ComputableInPolyTime.countPWith computableInPolyTime_smallRemTest hρ hU
  exact ((computableInPolyTime_binomMoment K1).comp (hQ.prod (ha.prod hr))).of_enc_eq fun p => by
    rfl

private abbrev StepPar : Type :=
  (((ℕ × ℕ) × (ℕ × ℕ)) × (List (List Clause) × List (List ℕ)))

private def encStepPar : StepPar ↪ List Bool :=
  encPair (encPair (encPair encUnary encNat) (encPair encNat encNat))
    (encPair (encList (encList encClause)) (encList (encList encNat)))

private theorem computableInPolyTime_restPotential (K K1 : ℕ) :
    ComputableInPolyTime (fun p : StepPar × List (Option Bool) =>
        restPotential K K1 p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2)
      (encPair encStepPar (encList (encOption encBool))) (encPair encNat encNat) := by
  simp only [restPotential_eq]
  set encIn := encPair encStepPar (encList (encOption encBool))
  have hP := ComputableInPolyTime.fst encStepPar (encList (encOption encBool))
  have hρ := ComputableInPolyTime.snd encStepPar (encList (encOption encBool))
  have hP1 := (ComputableInPolyTime.fst (encPair (encPair encUnary encNat) (encPair encNat encNat))
    (encPair (encList (encList encClause)) (encList (encList encNat)))).comp hP
  have hP2 := (ComputableInPolyTime.snd (encPair (encPair encUnary encNat) (encPair encNat encNat))
    (encPair (encList (encList encClause)) (encList (encList encNat)))).comp hP
  have hMu := (ComputableInPolyTime.fst encUnary encNat).comp
    ((ComputableInPolyTime.fst (encPair encUnary encNat) (encPair encNat encNat)).comp hP1)
  have hQ := (ComputableInPolyTime.snd encUnary encNat).comp
    ((ComputableInPolyTime.fst (encPair encUnary encNat) (encPair encNat encNat)).comp hP1)
  have hDb := (ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.snd (encPair encUnary encNat) (encPair encNat encNat)).comp hP1)
  have hDs := (ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.snd (encPair encUnary encNat) (encPair encNat encNat)).comp hP1)
  have hbigs := (ComputableInPolyTime.fst (encList (encList encClause))
    (encList (encList encNat))).comp hP2
  have hsmalls := (ComputableInPolyTime.snd (encList (encList encClause))
    (encList (encList encNat))).comp hP2
  have hMb := ComputableInPolyTime.unary_to_binary.comp hMu
  have hcnt := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.countWithInput hρ (ComputableInPolyTime.const none))
  have hrem := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_sub.comp
      (hMu.prod ((ComputableInPolyTime.length_list (encOption encBool)).comp hρ)))
  have hgood := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hQ hcnt) hrem) hDb) hDs
  have hbigSum := ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.mapWith (computableInPolyTime_bigNum K) (hQ.prod hρ) hbigs)
  have hsmallSum := ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.mapWith (computableInPolyTime_smallNum K1) (hQ.prod hρ) hsmalls)
  have hbad := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hMb) hQ)
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' hbigSum hDs)
      (ComputableInPolyTime.binary_mul' hsmallSum hDb))
  exact (hgood.prod hbad).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_greedyRestStep (K K1 : ℕ) :
    ComputableInPolyTime (fun p : StepPar × List (Option Bool) =>
        greedyRestStep K K1 p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2)
      (encPair encStepPar (encList (encOption encBool))) (encList (encOption encBool)) := by
  simp only [greedyRestStep_eq]
  set encIn := encPair encStepPar (encList (encOption encBool))
  have hP := ComputableInPolyTime.fst encStepPar (encList (encOption encBool))
  have hρ := ComputableInPolyTime.snd encStepPar (encList (encOption encBool))
  have hsnoc (opt : Option Bool) :
      ComputableInPolyTime (fun p : StepPar × List (Option Bool) => p.2 ++ [opt])
        encIn (encList (encOption encBool)) :=
    (ComputableInPolyTime.listAppend (encOption encBool)).comp
      (hρ.prod (ComputableInPolyTime.const [opt]))
  have hr0 := hsnoc none
  have hr1 := hsnoc (some false)
  have hr2 := hsnoc (some true)
  have hp0 := (computableInPolyTime_restPotential K K1).comp (hP.prod hr0)
  have hp1 := (computableInPolyTime_restPotential K K1).comp (hP.prod hr1)
  have hp2 := (computableInPolyTime_restPotential K K1).comp (hP.prod hr2)
  have hcmp01 := ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.binary_add' hp1.fst' hp0.snd')
    (ComputableInPolyTime.binary_add' hp0.fst' hp1.snd')
  have hbest01 := hcmp01.ite (hr0.prod hp0) (hr1.prod hp1)
  have hbest_r := hbest01.fst'
  have hbest_p := hbest01.snd'
  have hcmp12 := ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.binary_add' hp2.fst' hbest_p.snd')
    (ComputableInPolyTime.binary_add' hbest_p.fst' hp2.snd')
  refine (hcmp12.ite hbest_r hr2).of_enc_eq fun p => ?_
  dsimp only [Function.comp_apply]
  simp only [ge_iff_le, decide_eq_true_eq]

private def mkStepPar (K K1 : ℕ) (p : (ℕ × (ℕ × ℕ)) × List CNF) : StepPar :=
  let disjs := (p.2.filter fun φ => !φ.any List.isEmpty).map (greedyDisjoint p.1.2.2)
  (((p.1.1, p.1.2.1), ((2 * p.1.2.1) ^ (K * p.1.2.2), p.1.2.1 ^ K1)),
    (disjs.filter fun D => decide (D.length = p.1.2.2),
     (disjs.filter fun D => decide (D.length < p.1.2.2)).map hittingVars))

private theorem computableInPolyTime_mkStepPar (K K1 : ℕ) :
    ComputableInPolyTime (mkStepPar K K1)
      (encPair (encPair encUnary (encPair encNat encUnary)) (encList encCNF)) encStepPar := by
  set encIn := encPair (encPair encUnary (encPair encNat encUnary)) (encList encCNF)
  have hM : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × List CNF => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst _ _)
  have hQ : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × List CNF => p.1.2.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encUnary).comp
      ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst _ _))
  have hB : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × List CNF => p.1.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd encNat encUnary).comp
      ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst _ _))
  have hcnfs : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × List CNF => p.2)
      encIn (encList encCNF) := ComputableInPolyTime.snd _ _
  have hactive : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × List CNF =>
      p.2.filter fun φ => !φ.any List.isEmpty) encIn (encList encCNF) := by
    refine ComputableInPolyTime.filterWithInput hcnfs ?_
    refine ComputableInPolyTime.bool_not.comp ?_
    exact ComputableInPolyTime.anyWithInput (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.listIsEmpty' encLit).comp (ComputableInPolyTime.snd _ _))
  have hdisjs : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × List CNF =>
      (p.2.filter fun φ => !φ.any List.isEmpty).map (greedyDisjoint p.1.2.2))
      encIn (encList (encList encClause)) :=
    ComputableInPolyTime.mapWith computableInPolyTime_greedyDisjoint hB hactive
  have hbigs : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × List CNF =>
      ((p.2.filter fun φ => !φ.any List.isEmpty).map (greedyDisjoint p.1.2.2)).filter
        fun D => decide (D.length = p.1.2.2))
      encIn (encList (encList encClause)) := by
    refine ComputableInPolyTime.filterWithInput hdisjs ?_
    exact ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length_list encClause).comp (ComputableInPolyTime.snd _ _))
      (hB.comp (ComputableInPolyTime.fst _ _))
  have hsmalls : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × List CNF =>
      (((p.2.filter fun φ => !φ.any List.isEmpty).map (greedyDisjoint p.1.2.2)).filter
        fun D => decide (D.length < p.1.2.2)).map hittingVars)
      encIn (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput ?_
      (computableInPolyTime_hittingVars.comp (ComputableInPolyTime.snd _ _))
    refine ComputableInPolyTime.filterWithInput hdisjs ?_
    exact ComputableInPolyTime.unary_lt.comp
      (((ComputableInPolyTime.length_list encClause).comp (ComputableInPolyTime.snd _ _)).prod
        (hB.comp (ComputableInPolyTime.fst _ _)))
  have hDbig : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × List CNF =>
      (2 * p.1.2.1) ^ (K * p.1.2.2)) encIn encNat :=
    ComputableInPolyTime.binary_pow'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hQ)
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const K).prod hB))
  have hDsmall : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × List CNF => p.1.2.1 ^ K1)
      encIn encNat :=
    ComputableInPolyTime.binary_pow' hQ (ComputableInPolyTime.const K1)
  exact (((hM.prod hQ).prod (hDbig.prod hDsmall)).prod (hbigs.prod hsmalls)).of_enc_eq fun _ => rfl

/-- Polynomial-time certifiability of `findRestriction K K1` for fixed constants `K, K1`. -/
theorem computableInPolyTime_findRestriction (K K1 : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × List CNF => findRestriction K K1 p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair encNat encUnary)) (encList encCNF))
      (encList (encOption encBool)) := by
  set encIn := encPair (encPair encUnary (encPair encNat encUnary)) (encList encCNF)
  have hM : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × List CNF => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst _ _)
  have hrep : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × List CNF => List.replicate p.1.1 true) encIn encBits :=
    hM.of_enc_eq fun _ => rfl
  have hstep : ComputableInPolyTime
      (fun q : (StepPar × List (Option Bool)) × Bool =>
        greedyRestStep K K1 q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2
          q.1.1.2.1 q.1.1.2.2 q.1.2)
      (encPair (encPair encStepPar (encList (encOption encBool))) encBool)
      (encList (encOption encBool)) :=
    (computableInPolyTime_greedyRestStep K K1).comp (ComputableInPolyTime.fst _ _)
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encBool) (encL := encBits)
    (encB := encList (encOption encBool)) (encP := encStepPar)
    (step := fun q ρ _ =>
      greedyRestStep K K1 q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2 ρ)
    (computableInPolyTime_mkStepPar K K1) hrep (ComputableInPolyTime.const []) hstep
    (growth := fun _ => 6) (.const 6)
    (fun p ρ _ _ => by
      have hlen (o : Option Bool) : (encOption encBool o).length ≤ 2 := by
        cases o with
        | none => simp [encOption]
        | some b => simp [encOption_some, encBool_apply]
      simp only [greedyRestStep_eq]
      split_ifs <;>
        (rw [length_encList_snoc]
         have := hlen none
         have := hlen (some false)
         have := hlen (some true)
         omega))
  exact hfold.of_enc_eq fun p => rfl

end Papers.toc_v013a004
