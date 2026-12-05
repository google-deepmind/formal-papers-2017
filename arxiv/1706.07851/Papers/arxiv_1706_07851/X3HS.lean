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

public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_1706_07851.Instances

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Exact 3-Hitting Set (`X3HS`) NP-completeness and `KFWA` NP membership

This module establishes the complexity prerequisites for Section 6 of Kloster et al.
(`arXiv:1706.07851`):

* NP-completeness of `Exact 3-Hitting Set` (`X3HS`) via a polynomial-time reduction from
  `Cslib.Complexity.PositiveOneInExactThreeSAT`.
* NP membership of `$k$-Flow Weight Assignment` (`KFWA`).

## Main definitions

* `Papers.arxiv_1706_07851.x3hsSyntaxCheck`: polynomial-time syntax guard for `X3HS`.
* `Papers.arxiv_1706_07851.toX3HS`: polynomial-time reduction from
  `PositiveOneInExactThreeSAT` to `X3HS`.

## Main results

* `Papers.arxiv_1706_07851.X3HS_mem_NP`: `X3HS` belongs to `NP`.
* `Papers.arxiv_1706_07851.X3HS_npComplete`: `X3HS` is NP-complete.
* `Papers.arxiv_1706_07851.KFWA_mem_NP`: `KFWA` belongs to `NP`.
-/

public section

namespace Papers.arxiv_1706_07851

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Finset

/-! ### Helper: polynomial-time equality -/

open ComputableInPolyTime in
theorem cpoly_beq_nat {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => f x == g x) enc encBool :=
  (decide_eq' hf hg).of_enc_eq fun x => congrArg encBool (Bool.eq_iff_iff.2 (by simp))

open ComputableInPolyTime in
theorem cpoly_beq_unary {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => f x == g x) enc encBool :=
  (decide_eq' hf hg).of_enc_eq fun x => congrArg encBool (Bool.eq_iff_iff.2 (by simp))

/-! ### Exact 3-Hitting Set (`X3HS`) is NP-complete -/

/-- Syntax check for `X3HSInstance`: every triad consists of three distinct elements `< univSize`.
-/
@[expose] def x3hsSyntaxCheck (x : X3HSInstance) : Bool :=
  x.triads.all fun tr =>
    decide (tr.1.1 < x.univSize) && decide (tr.1.2 < x.univSize) &&
    decide (tr.2 < x.univSize) &&
    !(tr.1.1 == tr.1.2) && !(tr.1.1 == tr.2) && !(tr.1.2 == tr.2)

theorem x3hsSyntaxCheck_eq_true_iff (x : X3HSInstance) :
    x3hsSyntaxCheck x = true ↔
      ∀ tr ∈ x.triads,
        tr.1.1 < x.univSize ∧ tr.1.2 < x.univSize ∧ tr.2 < x.univSize ∧
        tr.1.1 ≠ tr.1.2 ∧ tr.1.1 ≠ tr.2 ∧ tr.1.2 ≠ tr.2 := by
  simp only [x3hsSyntaxCheck, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_eq_false_iff_ne, and_assoc]

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_x3hsSyntaxCheck :
    ComputableInPolyTime x3hsSyntaxCheck encX3HS encBool := by
  unfold x3hsSyntaxCheck
  let encTr := encPair (encPair encNat encNat) encNat
  let encP := encPair encX3HS encTr
  apply allWithInput computableInPolyTime_X3HS_triads
  have hx : ComputableInPolyTime (fun p : X3HSInstance × ((ℕ × ℕ) × ℕ) => p.1) encP encX3HS :=
    fst _ _
  have ht : ComputableInPolyTime (fun p : X3HSInstance × ((ℕ × ℕ) × ℕ) => p.2) encP encTr :=
    snd _ _
  have hn : ComputableInPolyTime (fun p : X3HSInstance × ((ℕ × ℕ) × ℕ) => p.1.univSize)
      encP encNat := unary_to_binary.comp (computableInPolyTime_X3HS_univSize.comp hx)
  have ha : ComputableInPolyTime (fun p : X3HSInstance × ((ℕ × ℕ) × ℕ) => p.2.1.1) encP encNat :=
    ht.fst'.fst'
  have hb : ComputableInPolyTime (fun p : X3HSInstance × ((ℕ × ℕ) × ℕ) => p.2.1.2) encP encNat :=
    ht.fst'.snd'
  have hc : ComputableInPolyTime (fun p : X3HSInstance × ((ℕ × ℕ) × ℕ) => p.2.2) encP encNat :=
    ht.snd'
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (binary_lt' ha hn) (binary_lt' hb hn)) (binary_lt' hc hn))
    (bool_not.comp (cpoly_beq_nat ha hb)))
    (bool_not.comp (cpoly_beq_nat ha hc)))
    (bool_not.comp (cpoly_beq_nat hb hc))

theorem card_triple_inter_eq_one_iff {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (X : Finset ℕ) :
    (({a, b, c} : Finset ℕ) ∩ X).card = 1 ↔
      ((decide (a ∈ X) && !decide (b ∈ X) && !decide (c ∈ X)) ||
       (!decide (a ∈ X) && decide (b ∈ X) && !decide (c ∈ X)) ||
       (!decide (a ∈ X) && !decide (b ∈ X) && decide (c ∈ X))) = true := by
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> by_cases hc : c ∈ X
  all_goals
    simp only [ha, hb, hc, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
      Bool.false_eq_true, iff_true, iff_false]
  · have hsub : ({a, b} : Finset ℕ) ⊆ {a, b, c} ∩ X := by
      intro u hu; simp only [mem_insert, mem_singleton, mem_inter] at hu ⊢
      rcases hu with rfl | rfl <;> simp [ha, hb]
    have hcard : 2 ≤ ({a, b, c} ∩ X).card := by
      have h2 : ({a, b} : Finset ℕ).card = 2 := card_pair hab
      exact h2 ▸ card_le_card hsub
    omega
  · have hsub : ({a, b} : Finset ℕ) ⊆ {a, b, c} ∩ X := by
      intro u hu; simp only [mem_insert, mem_singleton, mem_inter] at hu ⊢
      rcases hu with rfl | rfl <;> simp [ha, hb]
    have hcard : 2 ≤ ({a, b, c} ∩ X).card := by
      have h2 : ({a, b} : Finset ℕ).card = 2 := card_pair hab
      exact h2 ▸ card_le_card hsub
    omega
  · have hsub : ({a, c} : Finset ℕ) ⊆ {a, b, c} ∩ X := by
      intro u hu; simp only [mem_insert, mem_singleton, mem_inter] at hu ⊢
      rcases hu with rfl | rfl <;> simp [ha, hc]
    have hcard : 2 ≤ ({a, b, c} ∩ X).card := by
      have h2 : ({a, c} : Finset ℕ).card = 2 := card_pair hac
      exact h2 ▸ card_le_card hsub
    omega
  · have heq : ({a, b, c} : Finset ℕ) ∩ X = {a} := by
      ext u; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hu⟩
        · rfl
        · exact absurd hu hb
        · exact absurd hu hc
      · rintro rfl; exact ⟨Or.inl rfl, ha⟩
    simp [heq]
  · have hsub : ({b, c} : Finset ℕ) ⊆ {a, b, c} ∩ X := by
      intro u hu; simp only [mem_insert, mem_singleton, mem_inter] at hu ⊢
      rcases hu with rfl | rfl <;> simp [hb, hc]
    have hcard : 2 ≤ ({a, b, c} ∩ X).card := by
      have h2 : ({b, c} : Finset ℕ).card = 2 := card_pair hbc
      exact h2 ▸ card_le_card hsub
    omega
  · have heq : ({a, b, c} : Finset ℕ) ∩ X = {b} := by
      ext u; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hu⟩
        · exact absurd hu ha
        · rfl
        · exact absurd hu hc
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hb⟩
    simp [heq]
  · have heq : ({a, b, c} : Finset ℕ) ∩ X = {c} := by
      ext u; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hu⟩
        · exact absurd hu ha
        · exact absurd hu hb
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hc⟩
    simp [heq]
  · have heq : ({a, b, c} : Finset ℕ) ∩ X = ∅ := by
      ext u; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro (rfl | rfl | rfl) hu
      · exact ha hu
      · exact hb hu
      · exact hc hu
    simp [heq]

/-- Polynomial-time verifier for `X3HS`: interprets the certificate bits as the characteristic
vector of a hitting set `X ⊆ {0, ..., univSize - 1}`. -/
private def x3hsVerifier (p : X3HSInstance × List Bool) : Bool :=
  x3hsSyntaxCheck p.1 &&
    p.1.triads.all fun tr =>
      let b1 := p.2.getD (min p.1.univSize tr.1.1) false
      let b2 := p.2.getD (min p.1.univSize tr.1.2) false
      let b3 := p.2.getD (min p.1.univSize tr.2) false
      (b1 && !b2 && !b3) || (!b1 && b2 && !b3) || (!b1 && !b2 && b3)

open ComputableInPolyTime in
private theorem computableInPolyTime_x3hsVerifier :
    ComputableInPolyTime x3hsVerifier (encPair encX3HS encBits) encBool := by
  unfold x3hsVerifier
  let encIn := encPair encX3HS encBits
  let encTr := encPair (encPair encNat encNat) encNat
  let encQ := encPair encIn encTr
  apply bool_and' (computableInPolyTime_x3hsSyntaxCheck.comp (fst encX3HS encBits))
  apply allWithInput (computableInPolyTime_X3HS_triads.comp (fst encX3HS encBits))
  have h1 : ComputableInPolyTime (fun q : (X3HSInstance × List Bool) × ((ℕ × ℕ) × ℕ) => q.1)
      encQ encIn := fst _ _
  have h2 : ComputableInPolyTime (fun q : (X3HSInstance × List Bool) × ((ℕ × ℕ) × ℕ) => q.2)
      encQ encTr := snd _ _
  have hx : ComputableInPolyTime (fun q : (X3HSInstance × List Bool) × ((ℕ × ℕ) × ℕ) => q.1.1)
      encQ encX3HS := h1.fst'
  have hw : ComputableInPolyTime (fun q : (X3HSInstance × List Bool) × ((ℕ × ℕ) × ℕ) => q.1.2)
      encQ encBits := h1.snd'
  have hn : ComputableInPolyTime
      (fun q : (X3HSInstance × List Bool) × ((ℕ × ℕ) × ℕ) => q.1.1.univSize) encQ encUnary :=
    computableInPolyTime_X3HS_univSize.comp hx
  have hb1 : ComputableInPolyTime
      (fun q : (X3HSInstance × List Bool) × ((ℕ × ℕ) × ℕ) =>
        q.1.2.getD (min q.1.1.univSize q.2.1.1) false) encQ encBool :=
    bitsGetDWithInput hw (binary_min_unary' hn h2.fst'.fst') false
  have hb2 : ComputableInPolyTime
      (fun q : (X3HSInstance × List Bool) × ((ℕ × ℕ) × ℕ) =>
        q.1.2.getD (min q.1.1.univSize q.2.1.2) false) encQ encBool :=
    bitsGetDWithInput hw (binary_min_unary' hn h2.fst'.snd') false
  have hb3 : ComputableInPolyTime
      (fun q : (X3HSInstance × List Bool) × ((ℕ × ℕ) × ℕ) =>
        q.1.2.getD (min q.1.1.univSize q.2.2) false) encQ encBool :=
    bitsGetDWithInput hw (binary_min_unary' hn h2.snd') false
  have t1 := bool_and' (bool_and' hb1 (bool_not.comp hb2)) (bool_not.comp hb3)
  have t2 := bool_and' (bool_and' (bool_not.comp hb1) hb2) (bool_not.comp hb3)
  have t3 := bool_and' (bool_and' (bool_not.comp hb1) (bool_not.comp hb2)) hb3
  exact bool_or.comp ((bool_or.comp (t1.prod t2)).prod t3)

/-- `X3HS` belongs to `NP`. -/
theorem X3HS_mem_NP : X3HS ∈ NP encX3HS := by
  refine ⟨Polynomial.X, x3hsVerifier, computableInPolyTime_x3hsVerifier, ?_⟩
  refine IsVerifier.of_padding (fun x w _ h => ?_) (fun x hx => ?_)
  · simp only [x3hsVerifier, Bool.and_eq_true, x3hsSyntaxCheck_eq_true_iff,
      List.all_eq_true] at h
    rcases h with ⟨hsyn, htri⟩
    refine ⟨hsyn, (Finset.range x.univSize).filter (fun u => w.getD u false = true), ?_, ?_⟩
    · intro u hu; exact Finset.mem_range.1 (Finset.mem_filter.1 hu).1
    · intro tr htr
      obtain ⟨h1, h2, h3, h12, h13, h23⟩ := hsyn tr htr
      have hcard := (card_triple_inter_eq_one_iff h12 h13 h23
        ((Finset.range x.univSize).filter (fun u => w.getD u false = true))).2
      have hmem : ∀ u, u < x.univSize →
          decide (u ∈ (Finset.range x.univSize).filter (fun u => w.getD u false = true)) =
            w.getD (min x.univSize u) false := by
        intro u hu
        rw [Nat.min_eq_right hu.le]
        simp [hu]
      rw [hmem _ h1, hmem _ h2, hmem _ h3] at hcard
      exact hcard (htri tr htr)
  · rcases hx with ⟨hsyn, X, hXsub, hXhit⟩
    refine ⟨(List.range x.univSize).map (fun u => decide (u ∈ X)), ?_, fun pad => ?_⟩
    · simp only [List.length_map, List.length_range, Polynomial.eval_X, encX3HS_apply,
        encPair_apply, List.length_append, length_frame, encUnary_apply, List.length_replicate]
      omega
    · simp only [x3hsVerifier, Bool.and_eq_true, x3hsSyntaxCheck_eq_true_iff, List.all_eq_true]
      refine ⟨hsyn, fun tr htr => ?_⟩
      obtain ⟨h1, h2, h3, h12, h13, h23⟩ := hsyn tr htr
      have hget : ∀ u, u < x.univSize →
          (((List.range x.univSize).map (fun u => decide (u ∈ X)) ++
              List.replicate pad false).getD (min x.univSize u) false) = decide (u ∈ X) := by
        intro u hu
        rw [Nat.min_eq_right hu.le]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hu]
      rw [hget _ h1, hget _ h2, hget _ h3]
      exact (card_triple_inter_eq_one_iff h12 h13 h23 X).1 (hXhit tr htr)

/-- Polynomial-time reduction from `PositiveOneInExactThreeSAT` to `X3HS`
(Section 6, `main.tex:1071-1072`). -/
@[expose] def toX3HS (φ : CNF ℕ) : X3HSInstance :=
  if PositiveOneInExactThreeSAT.syntaxCheck φ then
    let vs := φ.distinctVars
    ⟨vs.length, φ.map fun c =>
      ((vs.idxOf ((c.map Prod.fst).getD 0 0),
        vs.idxOf ((c.map Prod.fst).getD 1 0)),
        vs.idxOf ((c.map Prod.fst).getD 2 0))⟩
  else
    ⟨0, [((0, 0), 0)]⟩

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_toX3HS :
    ComputableInPolyTime toX3HS encCNF encX3HS := by
  unfold toX3HS
  apply PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck.ite _ (.const _)
  apply computableInPolyTime_X3HS_mk
  · exact (length_list encNat).comp SAT.computableInPolyTime_distinctVars
  · let encCl := encList (encPair encNat encBool)
    let encP := encPair encCNF encCl
    apply mapWithInput (id'.of_enc_eq fun _ => rfl)
    have hvars : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.1.distinctVars)
        encP (encList encNat) := SAT.computableInPolyTime_distinctVars.comp (fst _ _)
    have hcv : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.map Prod.fst)
        encP (encList encNat) := by
      have h1 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2) encP encCl := snd _ _
      exact mapWithInput h1 (snd _ _).fst'
    have hidx (i : ℕ) : ComputableInPolyTime
        (fun p : CNF ℕ × Clause ℕ => p.1.distinctVars.idxOf ((p.2.map Prod.fst).getD i 0))
        encP encNat :=
      unary_to_binary.comp (idxOfWithInput hvars (listGetDWithInput hcv (.const i) 0))
    exact ((hidx 0).prod (hidx 1)).prod (hidx 2)

theorem mem_X3HS_toX3HS_iff (φ : CNF ℕ) :
    toX3HS φ ∈ X3HS ↔ φ ∈ PositiveOneInExactThreeSAT := by
  rw [PositiveOneInExactThreeSAT.mem_iff_syntaxCheck]
  by_cases hsyn : PositiveOneInExactThreeSAT.syntaxCheck φ = true
  · simp only [toX3HS, hsyn, ↓reduceIte, true_and, OneSAT, Set.mem_ofPred_eq]
    obtain ⟨hexact, hpos⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).1 hsyn
    rw [OneSAT.positiveCheck_iff] at hpos
    set vs := φ.distinctVars
    have hmem_vs : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ vs := fun c hc l hl =>
      CNF.mem_distinctVars.2 (CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩)
    have htri_ok : ∀ tr ∈ φ.map (fun c =>
        ((vs.idxOf ((c.map Prod.fst).getD 0 0),
          vs.idxOf ((c.map Prod.fst).getD 1 0)),
          vs.idxOf ((c.map Prod.fst).getD 2 0))),
        tr.1.1 < vs.length ∧ tr.1.2 < vs.length ∧ tr.2 < vs.length ∧
        tr.1.1 ≠ tr.1.2 ∧ tr.1.1 ≠ tr.2 ∧ tr.1.2 ≠ tr.2 := by
      intro tr htr
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 htr
      obtain ⟨hlen, hnd⟩ := hexact c hc
      rcases c with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
      have h0 : l0.1 ∈ vs := hmem_vs _ hc l0 (by simp)
      have h1 : l1.1 ∈ vs := hmem_vs _ hc l1 (by simp)
      have h2 : l2.1 ∈ vs := hmem_vs _ hc l2 (by simp)
      refine ⟨List.idxOf_lt_length_of_mem h0, List.idxOf_lt_length_of_mem h1,
        List.idxOf_lt_length_of_mem h2, ?_, ?_, ?_⟩
      · intro h; exact hnd.1.1 ((List.idxOf_inj h0).1 h)
      · intro h; exact hnd.1.2 ((List.idxOf_inj h0).1 h)
      · intro h; exact hnd.2.1 ((List.idxOf_inj h1).1 h)
    constructor
    · rintro ⟨_, X, _, hXhit⟩
      refine ⟨fun v => decide (vs.idxOf v ∈ X), ?_⟩
      rw [CNF.evalOne_eq_true_iff]
      intro c hc
      obtain ⟨hlen, hnd⟩ := hexact c hc
      have htr := hXhit _ (List.mem_map.2 ⟨c, hc, rfl⟩)
      have hok := htri_ok _ (List.mem_map.2 ⟨c, hc, rfl⟩)
      rcases c with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
      have hp0 : l0.2 = true := hpos _ hc l0 (by simp)
      have hp1 : l1.2 = true := hpos _ hc l1 (by simp)
      have hp2 : l2.2 = true := hpos _ hc l2 (by simp)
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at htr hok
      have hbool := (card_triple_inter_eq_one_iff hok.2.2.2.1 hok.2.2.2.2.1 hok.2.2.2.2.2 X).1 htr
      rw [Clause.evalOne_eq_true_iff]
      simp only [List.countP_cons, List.countP_nil, Literal.eval, hp0, hp1, hp2, beq_true]
      by_cases b0 : vs.idxOf l0.1 ∈ X <;>
        by_cases b1 : vs.idxOf l1.1 ∈ X <;>
        by_cases b2 : vs.idxOf l2.1 ∈ X <;>
        simp [b0, b1, b2] at hbool ⊢
    · rintro ⟨σ, hσ⟩
      rw [CNF.evalOne_eq_true_iff] at hσ
      refine ⟨htri_ok, (Finset.range vs.length).filter (fun i => σ (vs.getD i 0) = true),
        fun u hu => Finset.mem_range.1 (Finset.mem_filter.1 hu).1, ?_⟩
      intro tr htr
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 htr
      have hok := htri_ok _ (List.mem_map.2 ⟨c, hc, rfl⟩)
      obtain ⟨hlen, _⟩ := hexact c hc
      have hcσ := (Clause.evalOne_eq_true_iff σ c).1 (hσ c hc)
      rcases c with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
      have hp0 : l0.2 = true := hpos _ hc l0 (by simp)
      have hp1 : l1.2 = true := hpos _ hc l1 (by simp)
      have hp2 : l2.2 = true := hpos _ hc l2 (by simp)
      have hm0 : l0.1 ∈ vs := hmem_vs _ hc l0 (by simp)
      have hm1 : l1.1 ∈ vs := hmem_vs _ hc l1 (by simp)
      have hm2 : l2.1 ∈ vs := hmem_vs _ hc l2 (by simp)
      have hget : ∀ v ∈ vs, vs.getD (vs.idxOf v) 0 = v := fun v hv => by
        rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hv), List.getElem_idxOf]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at hok ⊢
      refine (card_triple_inter_eq_one_iff hok.2.2.2.1 hok.2.2.2.2.1 hok.2.2.2.2.2 _).2 ?_
      simp only [Finset.mem_filter, Finset.mem_range, List.idxOf_lt_length_of_mem hm0,
        List.idxOf_lt_length_of_mem hm1, List.idxOf_lt_length_of_mem hm2, true_and,
        hget _ hm0, hget _ hm1, hget _ hm2]
      simp only [List.countP_cons, List.countP_nil, Literal.eval, hp0, hp1, hp2, beq_true] at hcσ
      cases h0 : σ l0.1 <;> cases h1 : σ l1.1 <;> cases h2 : σ l2.1 <;>
        simp [h0, h1, h2] at hcσ ⊢
  · have hsf : PositiveOneInExactThreeSAT.syntaxCheck φ = false := Bool.eq_false_iff.2 hsyn
    simp only [toX3HS, hsf, Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
    rintro ⟨htri, _⟩
    have := htri ((0, 0), 0) (by simp)
    simp at this

theorem polyTimeReducible_PositiveOneInExactThreeSAT_X3HS :
    PolyTimeReducible encCNF encX3HS PositiveOneInExactThreeSAT X3HS :=
  ⟨toX3HS, computableInPolyTime_toX3HS, fun φ => (mem_X3HS_toX3HS_iff φ).symm⟩

theorem X3HS_npHard : NPHard encX3HS X3HS :=
  PositiveOneInExactThreeSAT_npHard.trans polyTimeReducible_PositiveOneInExactThreeSAT_X3HS

/-- `Exact 3-Hitting Set` (`X3HS`) is NP-complete. -/
theorem X3HS_npComplete : NPComplete encX3HS X3HS :=
  ⟨X3HS_mem_NP, X3HS_npHard⟩

/-! ### `$k$-Flow Weight Assignment` (`KFWA`) belongs to `NP` -/

/-- Witness check for `KFWA`: given `(x, ws)`, verifies that `x.dag` is valid, `x.paths` is
nonempty, `ws` has length `x.paths.length` with positive entries, every entry of `x.paths` is an
`s`-`t`-path in `x.dag`, and the arc flow sums match `x.dag`. -/
private def kfwaCheck (p : KFWAInstance × List ℕ) : Bool :=
  let x := p.1
  let ws := p.2
  let m := x.dag.arcs.length
  let k := x.paths.length
  x.dag.isValidBool &&
  !x.paths.isEmpty &&
  (ws.length == k) &&
  (ws.all fun w => !(w == 0)) &&
  (x.paths.all fun path =>
    !path.isEmpty &&
    (path.all fun e => decide (e < m)) &&
    ((x.dag.arcs.getD (path.headD 0) ((0, 0), 0)).1.1 == x.dag.source) &&
    ((x.dag.arcs.getD (path.getD (path.length - 1) 0) ((0, 0), 0)).1.2 == x.dag.sink) &&
    ((path.zip path.tail).all fun pr =>
      (x.dag.arcs.getD pr.1 ((0, 0), 0)).1.2 == (x.dag.arcs.getD pr.2 ((0, 0), 0)).1.1)) &&
  ((x.dag.arcs.zipIdx).all fun ea =>
    (((x.paths.zip ws).filter fun pw => decide (ea.2 ∈ pw.1)).map Prod.snd).sum == ea.1.2)

open ComputableInPolyTime in
private theorem computableInPolyTime_kfwaCheck :
    ComputableInPolyTime kfwaCheck (encPair encKFWA (encList encNat)) encBool := by
  unfold kfwaCheck
  let encW := encList encNat
  let encIn := encPair encKFWA encW
  let encArc := encPair (encPair encNat encNat) encNat
  have h1 : ComputableInPolyTime (fun p : KFWAInstance × List ℕ => p.1) encIn encKFWA := fst _ _
  have h2 : ComputableInPolyTime (fun p : KFWAInstance × List ℕ => p.2) encIn encW := snd _ _
  have hdag : ComputableInPolyTime (fun p : KFWAInstance × List ℕ => p.1.dag) encIn encFlowDAG :=
    computableInPolyTime_KFWA_dag.comp h1
  have hpaths : ComputableInPolyTime (fun p : KFWAInstance × List ℕ => p.1.paths) encIn
      (encList (encList encNat)) := computableInPolyTime_KFWA_paths.comp h1
  have harcs : ComputableInPolyTime (fun p : KFWAInstance × List ℕ => p.1.dag.arcs) encIn
      (encList encArc) := computableInPolyTime_FlowDAG_arcs.comp hdag
  have hvalid : ComputableInPolyTime (fun p : KFWAInstance × List ℕ => p.1.dag.isValidBool)
      encIn encBool := computableInPolyTime_FlowDAG_isValidBool.comp hdag
  have hne : ComputableInPolyTime (fun p : KFWAInstance × List ℕ => !p.1.paths.isEmpty)
      encIn encBool := bool_not.comp ((listIsEmpty' (encList encNat)).comp hpaths)
  have hlen : ComputableInPolyTime (fun p : KFWAInstance × List ℕ => p.2.length == p.1.paths.length)
      encIn encBool :=
    cpoly_beq_unary ((length_list encNat).comp h2) ((length_list (encList encNat)).comp hpaths)
  have hpos : ComputableInPolyTime (fun p : KFWAInstance × List ℕ => p.2.all fun w => !(w == 0))
      encIn encBool :=
    allWithInput h2 (bool_not.comp (cpoly_beq_nat (snd _ _) (.const 0)))
  have hpathChk : ComputableInPolyTime
      (fun p : KFWAInstance × List ℕ =>
        p.1.paths.all fun path =>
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
    have hq1 : ComputableInPolyTime (fun q : (KFWAInstance × List ℕ) × List ℕ => q.1) encQ encIn :=
      fst _ _
    have hq2 : ComputableInPolyTime (fun q : (KFWAInstance × List ℕ) × List ℕ => q.2)
        encQ (encList encNat) := snd _ _
    have hqdag := hdag.comp hq1
    have hqarcs := harcs.comp hq1
    have hpne : ComputableInPolyTime (fun q : (KFWAInstance × List ℕ) × List ℕ => !q.2.isEmpty)
        encQ encBool := bool_not.comp ((listIsEmpty' encNat).comp hq2)
    have hpbd : ComputableInPolyTime
        (fun q : (KFWAInstance × List ℕ) × List ℕ =>
          q.2.all fun e => decide (e < q.1.1.dag.arcs.length))
        encQ encBool := by
      apply allWithInput hq2
      exact binary_lt' (snd _ _)
        (unary_to_binary.comp ((length_list encArc).comp (hqarcs.comp (fst _ _))))
    have hhd : ComputableInPolyTime
        (fun q : (KFWAInstance × List ℕ) × List ℕ =>
          (q.1.1.dag.arcs.getD (q.2.headD 0) ((0, 0), 0)).1.1 == q.1.1.dag.source)
        encQ encBool := by
      have hidx : ComputableInPolyTime (fun q : (KFWAInstance × List ℕ) × List ℕ => q.2.headD 0)
          encQ encNat := listHeadDWithInput hq2 (.const 0)
      have ha := listGetD_binary (encA := encArc) ((0, 0), 0) hqarcs hidx
      exact cpoly_beq_nat ha.fst'.fst' (computableInPolyTime_FlowDAG_source.comp hqdag)
    have hlast : ComputableInPolyTime
        (fun q : (KFWAInstance × List ℕ) × List ℕ =>
          (q.1.1.dag.arcs.getD (q.2.getD (q.2.length - 1) 0) ((0, 0), 0)).1.2 == q.1.1.dag.sink)
        encQ encBool := by
      have hposIdx : ComputableInPolyTime
          (fun q : (KFWAInstance × List ℕ) × List ℕ => q.2.length - 1) encQ encUnary :=
        unary_sub.comp (((length_list encNat).comp hq2).prod (.const 1))
      have hidx : ComputableInPolyTime
          (fun q : (KFWAInstance × List ℕ) × List ℕ => q.2.getD (q.2.length - 1) 0) encQ encNat :=
        listGetDWithInput hq2 hposIdx 0
      have ha := listGetD_binary (encA := encArc) ((0, 0), 0) hqarcs hidx
      exact cpoly_beq_nat ha.fst'.snd' (computableInPolyTime_FlowDAG_sink.comp hqdag)
    have hchain : ComputableInPolyTime
        (fun q : (KFWAInstance × List ℕ) × List ℕ =>
          (q.2.zip q.2.tail).all fun pr =>
            (q.1.1.dag.arcs.getD pr.1 ((0, 0), 0)).1.2 ==
              (q.1.1.dag.arcs.getD pr.2 ((0, 0), 0)).1.1)
        encQ encBool := by
      have hzip : ComputableInPolyTime
          (fun q : (KFWAInstance × List ℕ) × List ℕ => q.2.zip q.2.tail)
          encQ (encList (encPair encNat encNat)) :=
        (zip encNat encNat).comp (hq2.prod ((listTail encNat).comp hq2))
      apply allWithInput hzip
      let encR := encPair encQ (encPair encNat encNat)
      have hra : ComputableInPolyTime
          (fun r : ((KFWAInstance × List ℕ) × List ℕ) × (ℕ × ℕ) => r.1.1.1.dag.arcs)
          encR (encList encArc) := hqarcs.comp (fst encQ (encPair encNat encNat))
      have ha1 := listGetD_binary (encA := encArc) ((0, 0), 0) hra
        (snd encQ (encPair encNat encNat)).fst'
      have ha2 := listGetD_binary (encA := encArc) ((0, 0), 0) hra
        (snd encQ (encPair encNat encNat)).snd'
      exact cpoly_beq_nat ha1.fst'.snd' ha2.fst'.fst'
    exact bool_and' (bool_and' (bool_and' (bool_and' hpne hpbd) hhd) hlast) hchain
  have hflowChk : ComputableInPolyTime
      (fun p : KFWAInstance × List ℕ =>
        (p.1.dag.arcs.zipIdx).all fun ea =>
          (((p.1.paths.zip p.2).filter fun pw => decide (ea.2 ∈ pw.1)).map Prod.snd).sum ==
            ea.1.2)
      encIn encBool := by
    let encEA := encPair encArc encUnary
    let encQ := encPair encIn encEA
    apply allWithInput ((zipIdx encArc).comp harcs)
    have hq1 : ComputableInPolyTime
        (fun q : (KFWAInstance × List ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) => q.1) encQ encIn := fst _ _
    have hq2 : ComputableInPolyTime
        (fun q : (KFWAInstance × List ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) => q.2) encQ encEA := snd _ _
    have hpw : ComputableInPolyTime
        (fun q : (KFWAInstance × List ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) => q.1.1.paths.zip q.1.2)
        encQ (encList (encPair (encList encNat) encNat)) :=
      (zip (encList encNat) encNat).comp ((hpaths.comp hq1).prod (h2.comp hq1))
    have hfilt : ComputableInPolyTime
        (fun q : (KFWAInstance × List ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) =>
          (q.1.1.paths.zip q.1.2).filter fun pw => decide (q.2.2 ∈ pw.1))
        encQ (encList (encPair (encList encNat) encNat)) := by
      apply filterWithInput hpw
      have he : ComputableInPolyTime
          (fun r : ((KFWAInstance × List ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)) × (List ℕ × ℕ) => r.1.2.2)
          (encPair encQ (encPair (encList encNat) encNat)) encNat :=
        unary_to_binary.comp (hq2.snd'.comp (fst _ _))
      exact decide_mem (snd _ _).fst' he
    have hsum : ComputableInPolyTime
        (fun q : (KFWAInstance × List ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) =>
          (((q.1.1.paths.zip q.1.2).filter fun pw => decide (q.2.2 ∈ pw.1)).map Prod.snd).sum)
        encQ encNat :=
      binary_sum.comp (mapWithInput hfilt (snd _ _).snd')
    exact cpoly_beq_nat hsum hq2.fst'.snd'
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' hvalid hne) hlen) hpos) hpathChk)
    hflowChk

private lemma kfwa_list_filter_sum_eq_fin_sum {k : ℕ} (P : Fin k → List ℕ) (w : Fin k → ℕ)
    (e : ℕ) :
    ((((List.ofFn P).zip (List.ofFn w)).filter fun pw => decide (e ∈ pw.1)).map Prod.snd).sum =
      ∑ j : Fin k, if e ∈ P j then w j else 0 := by
  have hzip : (List.ofFn P).zip (List.ofFn w) = List.ofFn (fun j : Fin k => (P j, w j)) := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp
  rw [hzip]
  have hsum_map : ∀ {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ),
      ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
    intro α l p f
    induction l with
    | nil => simp
    | cons a l ih =>
      cases h : p a <;> simp [h, ih]
  rw [hsum_map, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hm : e ∈ P j <;> simp [hm]

private lemma length_encNat_le_encKFWA (x : KFWAInstance) (a : (ℕ × ℕ) × ℕ)
    (ha : a ∈ x.dag.arcs) : (encNat a.2).length ≤ (encKFWA x).length := by
  have h1 : (encNat a.2).length ≤
      (encPair (encPair encNat encNat) encNat a).length := by
    simp only [encPair_apply, List.length_append, length_frame]; omega
  have h2 : (encPair (encPair encNat encNat) encNat a).length ≤
      (encList (encPair (encPair encNat encNat) encNat) x.dag.arcs).length :=
    SizedListEncoding.length_elem_le _ a ha
  have h3 : (encList (encPair (encPair encNat encNat) encNat) x.dag.arcs).length ≤
      (encFlowDAG x.dag).length := by
    simp only [encFlowDAG_apply, encPair_apply, List.length_append, length_frame]; omega
  have h4 : (encFlowDAG x.dag).length ≤ (encKFWA x).length := by
    simp only [encKFWA_apply, encPair_apply, List.length_append, length_frame]; omega
  omega

/-- `$k$-Flow Weight Assignment` (`KFWA`) belongs to `NP`. -/
theorem KFWA_mem_NP : KFWA ∈ NP encKFWA := by
  refine mem_NP_of_check (Decoder.list .nat) (p := 2 * Polynomial.X ^ 2 + Polynomial.X)
    computableInPolyTime_kfwaCheck ?_ ?_
  · -- Soundness
    intro x ws hchk
    simp only [kfwaCheck, Bool.and_eq_true, FlowDAG.isValidBool_eq_true_iff,
      Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq, List.all_eq_true,
      beq_eq_false_iff_ne, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hval, hne⟩, hlen⟩, hpos⟩, hpaths⟩, hflow⟩
    have hkpos : 0 < x.paths.length := List.length_pos_of_ne_nil hne
    have hP_ex : ∀ j : Fin x.paths.length,
        ∃ p : StPath (x.dag.toStDAG hval), p.arcs.map Fin.val = x.paths[j.val] := by
      intro j
      have hmem : x.paths[j.val] ∈ x.paths := List.getElem_mem j.2
      obtain ⟨⟨⟨⟨hpne, hpbd⟩, hphd⟩, hplast⟩, hpch⟩ := hpaths _ hmem
      have hlen_p : 0 < x.paths[j.val].length := List.length_pos_of_ne_nil hpne
      let arcsFin : List (Fin x.dag.arcs.length) :=
        x.paths[j.val].attach.map fun e => ⟨e.1, hpbd e.1 e.2⟩
      have hlen_eq : arcsFin.length = x.paths[j.val].length := by simp [arcsFin]
      have hget_fin : ∀ (i : ℕ) (hi : i < arcsFin.length),
          (arcsFin[i]'hi).val = x.paths[j.val][i]'(hlen_eq ▸ hi) := fun i hi => by
        simp [arcsFin]
      have hmap_eq : arcsFin.map Fin.val = x.paths[j.val] :=
        List.ext_getElem (by simp [hlen_eq]) fun i hi _ => by
          rw [List.getElem_map]; exact hget_fin i (by simp only [List.length_map] at hi; exact hi)
      have harcs_ne : arcsFin ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hhead_val : (arcsFin.head harcs_ne).val = x.paths[j.val].headD 0 := by
        rw [List.head_eq_getElem_zero, hget_fin 0 (by omega),
          List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem hlen_p]
        rfl
      have hlast_val : (arcsFin.getLast harcs_ne).val =
          x.paths[j.val].getD (x.paths[j.val].length - 1) 0 := by
        rw [List.getLast_eq_getElem, hget_fin (arcsFin.length - 1) (by omega),
          List.getD_eq_getElem _ _ (by omega)]
        simp [hlen_eq]
      refine ⟨⟨arcsFin, harcs_ne, ?_, ?_, ?_⟩, hmap_eq⟩
      · apply Fin.ext
        rw [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val]
        have hlt : x.paths[j.val].headD 0 < x.dag.arcs.length :=
          hhead_val ▸ (arcsFin.head harcs_ne).2
        have heq : x.dag.arcs[(arcsFin.head harcs_ne).val] =
            x.dag.arcs[x.paths[j.val].headD 0]'hlt := by
          congr 1
        rw [heq, ← List.getD_eq_getElem _ ((0, 0), 0) hlt]
        exact hphd
      · apply Fin.ext
        rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val]
        have hlt : x.paths[j.val].getD (x.paths[j.val].length - 1) 0 < x.dag.arcs.length :=
          hlast_val ▸ (arcsFin.getLast harcs_ne).2
        have heq : x.dag.arcs[(arcsFin.getLast harcs_ne).val] =
            x.dag.arcs[x.paths[j.val].getD (x.paths[j.val].length - 1) 0]'hlt := by
          congr 1
        rw [heq, ← List.getD_eq_getElem _ ((0, 0), 0) hlt]
        exact hplast
      · rw [List.isChain_iff_getElem]
        intro i hi
        have hi' : i + 1 < x.paths[j.val].length := by omega
        have hzip_mem : (x.paths[j.val][i], x.paths[j.val][i + 1]) ∈
            x.paths[j.val].zip x.paths[j.val].tail := by
          rw [List.mem_iff_getElem]
          refine ⟨i, by simp; omega, ?_⟩
          simp [List.getElem_zip, List.getElem_tail]
        have hpr := hpch _ hzip_mem
        have hv1 : (arcsFin[i]'(by omega)).val = x.paths[j.val][i] := hget_fin i (by omega)
        have hv2 : (arcsFin[i + 1]'hi).val = x.paths[j.val][i + 1] := hget_fin (i + 1) hi
        have hlt1 : x.paths[j.val][i] < x.dag.arcs.length := hv1 ▸ (arcsFin[i]'(by omega)).2
        have hlt2 : x.paths[j.val][i + 1] < x.dag.arcs.length := hv2 ▸ (arcsFin[i + 1]'hi).2
        rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2] at hpr
        apply Fin.ext
        rw [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val]
        simpa [hv1, hv2] using hpr
    choose P hP using hP_ex
    refine ⟨hval, hkpos, P, hP, fun j => ws[j.val]'(by omega), ?_, ?_⟩
    · intro j
      exact Nat.pos_of_ne_zero (hpos (ws[j.val]'(by omega)) (List.getElem_mem (by omega)))
    · intro a
      have hmem_ea : (x.dag.arcs[a.val], a.val) ∈ x.dag.arcs.zipIdx := by
        rw [List.mem_iff_getElem]
        exact ⟨a.val, by simp, by simp⟩
      have hfl := hflow _ hmem_ea
      have hpaths_eq : x.paths = List.ofFn (fun j : Fin x.paths.length => (P j).arcs.map Fin.val) :=
        List.ext_getElem (by simp) fun i hi _ => by simp [hP ⟨i, hi⟩]
      have hws_eq : ws = List.ofFn (fun j : Fin x.paths.length => ws[j.val]'(by omega)) :=
        List.ext_getElem (by simp [hlen]) fun i hi _ => by simp
      rw [hpaths_eq, hws_eq, kfwa_list_filter_sum_eq_fin_sum] at hfl
      rw [FlowDAG.toStFlow_val, ← hfl]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : a.val ∈ (P j).arcs.map Fin.val ↔ a ∈ (P j).arcs := by
        constructor
        · intro h; obtain ⟨b, hb, hba⟩ := List.mem_map.1 h; exact (Fin.ext hba) ▸ hb
        · intro h; exact List.mem_map.2 ⟨a, h, rfl⟩
      simp [hiff]
  · -- Completeness
    rintro x ⟨hval, hkpos, P, hP, w, hwpos, hdec⟩
    refine ⟨List.ofFn w, ?_, ?_⟩
    · simp only [kfwaCheck, Bool.and_eq_true, FlowDAG.isValidBool_eq_true_iff,
        Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq, List.all_eq_true,
        beq_eq_false_iff_ne, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨hval, List.ne_nil_of_length_pos hkpos⟩, by simp⟩, ?_⟩, ?_⟩, ?_⟩
      · intro v hv
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
        exact (hwpos j).ne'
      · intro path hpath
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpath
        let j : Fin x.paths.length := ⟨i, hi⟩
        have hPj : (P j).arcs.map Fin.val = x.paths[i] := hP j
        have hlen_p : 0 < x.paths[i].length := by
          rw [← hPj, List.length_map]; exact List.length_pos_of_ne_nil (P j).ne_nil
        refine ⟨⟨⟨⟨List.ne_nil_of_length_pos hlen_p, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · intro e he
          rw [← hPj] at he
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 he
          exact a.2
        · have hhd : x.paths[i].headD 0 = ((P j).arcs.head (P j).ne_nil).val := by
            rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem hlen_p]
            have h0 : ((P j).arcs.map Fin.val)[0]'(by rw [hPj]; exact hlen_p) =
                ((P j).arcs[0]'(List.length_pos_of_ne_nil (P j).ne_nil)).val := List.getElem_map ..
            rw [List.head_eq_getElem_zero]
            simpa [hPj] using h0
          rw [hhd, List.getD_eq_getElem _ _ ((P j).arcs.head (P j).ne_nil).2]
          simpa [FlowDAG.toStDAG_src_val, FlowDAG.toStDAG_s_val] using
            congrArg Fin.val (P j).head_src
        · have hlast : x.paths[i].getD (x.paths[i].length - 1) 0 =
              ((P j).arcs.getLast (P j).ne_nil).val := by
            rw [← hPj, List.length_map, List.getD_eq_getElem _ _ (by
              have := List.length_pos_of_ne_nil (P j).ne_nil; simp; omega),
              List.getElem_map, List.getLast_eq_getElem]
          rw [hlast, List.getD_eq_getElem _ _ ((P j).arcs.getLast (P j).ne_nil).2]
          simpa [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_t_val] using
            congrArg Fin.val (P j).last_tgt
        · intro pr hpr
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hpr
          simp only [List.length_zip, List.length_tail, lt_min_iff] at hidx
          have hidx' : idx + 1 < (P j).arcs.length := by
            have := congrArg List.length hPj; rw [List.length_map] at this; omega
          have hpr_eq : pr = (((P j).arcs[idx]'(by omega)).val,
              ((P j).arcs[idx + 1]'hidx').val) := by
            rw [← hget]
            simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq]
            constructor
            · have h1 : ((P j).arcs.map Fin.val)[idx]'(by simp; omega) =
                  ((P j).arcs[idx]'(by omega)).val := List.getElem_map ..
              simpa [hPj] using h1
            · have h2 : ((P j).arcs.map Fin.val)[idx + 1]'(by
                  simp only [List.length_map]; exact hidx') =
                  ((P j).arcs[idx + 1]'hidx').val := List.getElem_map ..
              simpa [hPj] using h2
          rw [hpr_eq, List.getD_eq_getElem _ _ ((P j).arcs[idx]'(by omega)).2,
            List.getD_eq_getElem _ _ ((P j).arcs[idx + 1]'hidx').2]
          simpa [FlowDAG.toStDAG_tgt_val, FlowDAG.toStDAG_src_val] using
            congrArg Fin.val (List.isChain_iff_getElem.1 (P j).chained idx hidx')
      · intro ea hea
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hea
        simp only [List.length_zipIdx] at hidx
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        rw [← hget]
        let a : Fin x.dag.arcs.length := ⟨idx, hidx⟩
        have hpaths_eq : x.paths = List.ofFn (fun j : Fin x.paths.length =>
            (P j).arcs.map Fin.val) :=
          List.ext_getElem (by simp) fun i hi _ => by simp [hP ⟨i, hi⟩]
        rw [show x.paths.zip (List.ofFn w) =
            (List.ofFn (fun j : Fin x.paths.length => (P j).arcs.map Fin.val)).zip (List.ofFn w)
          from congrArg (fun L => L.zip (List.ofFn w)) hpaths_eq, kfwa_list_filter_sum_eq_fin_sum]
        have hda := hdec a
        rw [FlowDAG.toStFlow_val] at hda
        rw [hda]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : idx ∈ (P j).arcs.map Fin.val ↔ a ∈ (P j).arcs := by
          constructor
          · intro h; obtain ⟨b, hb, hba⟩ := List.mem_map.1 h; exact (Fin.ext hba : b = a) ▸ hb
          · intro h; exact List.mem_map.2 ⟨a, h, rfl⟩
        simp [hiff]
    · -- Witness encoding length ≤ 2 * |encKFWA x|^2 + |encKFWA x|
      have hw_le : ∀ v ∈ List.ofFn w, (encNat v).length ≤ (encKFWA x).length := by
        intro v hv
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
        let a0 : Fin x.dag.arcs.length := (P j).arcs.head (P j).ne_nil
        have hmem_a0 : a0 ∈ (P j).arcs := List.head_mem (P j).ne_nil
        have hwj_le : w j ≤ x.dag.arcs[a0.val].2 := by
          have hda := hdec a0
          rw [FlowDAG.toStFlow_val] at hda
          rw [hda]
          have hsingle := Finset.single_le_sum
            (f := fun i : Fin x.paths.length => if a0 ∈ (P i).arcs then w i else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          simpa [hmem_a0] using hsingle
        have hsize : (encNat (w j)).length ≤ (encNat x.dag.arcs[a0.val].2).length := by
          simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hwj_le
        exact hsize.trans (length_encNat_le_encKFWA x _ (List.getElem_mem a0.2))
      have hlen_le : x.paths.length ≤ (encKFWA x).length := by
        have h1 : x.paths.length ≤ (encList (encList encNat) x.paths).length :=
          SizedListEncoding.length_le (encA := encList encNat) (encL := encList (encList encNat))
            x.paths
        have h2 : (encList (encList encNat) x.paths).length ≤ (encKFWA x).length := by
          simp only [encKFWA_apply, encPair_apply, List.length_append, length_frame]; omega
        omega
      have hbound := length_encList_le encNat (List.ofFn w) hw_le
      simp only [List.length_ofFn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_ofNat, Polynomial.eval_X] at hbound ⊢
      nlinarith

end Papers.arxiv_1706_07851
