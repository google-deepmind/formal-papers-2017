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

public import Papers.arxiv_1706_07851.FPTExecILP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Subroutines for the FPT Dynamic Programming Algorithm

This module establishes `ComputableInPolyTime` for the core executable subroutines of the
`k`-Flow Decomposition FPT algorithm: Kahn topological ordering (`kahnOrder`), permutation and
determinant evaluation (`allPerms`, `detPair`), binary linear-algebra rank/basis updates
(`hasFullRowRank`, `addEq`, `addEqs`, `sameSolSet`), and the dynamic programming table
(`dpInitExec`, `dpStepExec`, `dpTableExec`).

## Main results

* `cpoly_kahnOrder`: Kahn topological order is computable in polynomial time.
* `cpoly_allPerms`, `cpoly_detPair`, `cpoly_masksOfSize`, `cpoly_coeffRow`, `cpoly_extractCols`:
  polynomial-time linear algebra and combinatorics primitives.
* `cpoly_dpTableExec`: the executable dynamic programming table runs in polynomial time in the
  input size and unary capacity parameter `cap`.
-/

public section

namespace Papers.arxiv_1706_07851

open Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

/-! ### Encoding size helper lemmas -/

lemma length_encNat_mono {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.2 (h.trans_lt (Nat.lt_size_self b))

lemma length_encList_encNat_mono : ∀ {s b : List ℕ} (hlen : s.length = b.length),
    (∀ i (hi : i < s.length), s[i] ≤ b[i]'(by omega)) →
    (encList encNat s).length ≤ (encList encNat b).length
  | [], [], _, _ => le_rfl
  | a :: s, c :: b, hlen, hle => by
    simp only [encList_cons, List.length_append, length_frame]
    have h0 : a ≤ c := hle 0 (by simp)
    have hrest := length_encList_encNat_mono (s := s) (b := b) (by simpa using hlen)
      (fun i hi => hle (i + 1) (by simpa using hi))
    have hsz := length_encNat_mono h0
    omega

private lemma length_encNat_lor_le (a b : ℕ) :
    (encNat (a ||| b)).length ≤ max (encNat a).length (encNat b).length := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  refine Nat.size_le.2 ?_
  have ha : a < 2 ^ max a.size b.size :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb : b < 2 ^ max a.size b.size :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  exact Nat.or_lt_two_pow ha hb

private lemma length_encNat_two_pow_le (j : ℕ) :
    (encNat (2 ^ j)).length ≤ j + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.2 (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self j))

private lemma length_encNat_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    (encNat n).length ≤ k := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.2 h

private lemma length_encList_arcs_le_encFlowDAG (D : FlowDAG) :
    (encList (encPair (encPair encNat encNat) encNat) D.arcs).length ≤ (encFlowDAG D).length := by
  let encArc := encPair (encPair encNat encNat) encNat
  change (encList encArc D.arcs).length ≤
    (encPair encUnary (encPair encNat (encPair encNat (encList encArc)))
      (D.numVerts, (D.source, (D.sink, D.arcs)))).length
  exact (length_le_encPair_right encNat (encList encArc) (D.sink, D.arcs)).trans
    ((length_le_encPair_right encNat (encPair encNat (encList encArc))
      (D.source, (D.sink, D.arcs))).trans
      (length_le_encPair_right encUnary (encPair encNat (encPair encNat (encList encArc)))
        (D.numVerts, (D.source, (D.sink, D.arcs)))))

private lemma length_encNat_arc_snd_le {D : FlowDAG} {a : ℕ} :
    (encNat (D.arcs.getD a ((0, 0), 0)).2).length ≤ (encFlowDAG D).length := by
  by_cases ha : a < D.arcs.length
  · rw [List.getD_eq_getElem _ _ ha]
    have hmem : D.arcs[a] ∈ D.arcs := List.getElem_mem ha
    have h1 := length_le_encPair_right (encPair encNat encNat) encNat D.arcs[a]
    have h2 := length_le_encList_of_mem (encPair (encPair encNat encNat) encNat) hmem
    exact h1.trans (h2.trans (length_encList_arcs_le_encFlowDAG D))
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [encNat_apply]

private lemma length_arcs_le_encFlowDAG (D : FlowDAG) :
    D.arcs.length ≤ (encFlowDAG D).length := by
  have h1 := SizedListEncoding.length_le (encA := encPair (encPair encNat encNat) encNat)
    (encL := encList (encPair (encPair encNat encNat) encNat)) D.arcs
  exact h1.trans (length_encList_arcs_le_encFlowDAG D)

/-! ### Elementary `ComputableInPolyTime` combinators -/

lemma comp_fn {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : β → γ} {g : α → β}
    (hf : ComputableInPolyTime f encB encC) (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun x => f (g x)) encA encC :=
  hf.comp hg

lemma cpoly_beq {α γ : Type} [BEq α] [LawfulBEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {f g : γ → α}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encA) :
    ComputableInPolyTime (fun x => f x == g x) encIn encBool := by
  classical
  exact (decide_eq' hf hg).of_enc_eq fun x => congrArg encBool (Bool.eq_iff_iff.2 (by simp))

lemma cpoly_contains {α γ : Type} [BEq α] [LawfulBEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {l : γ → List α} {a : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (ha : ComputableInPolyTime a encIn encA) :
    ComputableInPolyTime (fun x => (l x).contains (a x)) encIn encBool := by
  classical
  exact (decide_mem hl ha).of_enc_eq fun x =>
    congrArg encBool (by simp only [List.contains_eq_mem])

lemma cpoly_absDiff :
    ComputableInPolyTime (fun p : ℕ × ℕ => absDiff p.1 p.2) (encPair encNat encNat) encNat := by
  exact ((binary_le' (snd encNat encNat) (fst encNat encNat)).ite
    (binary_sub' (fst encNat encNat) (snd encNat encNat))
    (binary_sub' (snd encNat encNat) (fst encNat encNat))).of_enc_eq fun p => by
      rw [absDiff_eq_ite]; simp

lemma cpoly_maskOfList :
    ComputableInPolyTime maskOfList (encList encUnary) encNat := by
  have hstep : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2 ||| 2 ^ p.2)
      (encPair (encPair (encList encUnary) encNat) encUnary) encNat :=
    binary_or' (fst (encPair (encList encUnary) encNat) encUnary).snd'
      (binary_two_pow.comp (snd (encPair (encList encUnary) encNat) encUnary))
  refine (foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encNat) (par := id) (list := id) (init := fun _ => 0)
    (step := fun _ acc j => acc ||| 2 ^ j)
    id' id' (const 0) hstep
    (growth := fun l => (encList encUnary l).length + 1)
    (PolyBounded.add PolyBounded.self (PolyBounded.const 1)) ?_).of_enc_eq fun _ => rfl
  intro l acc j hj
  have h1 := length_encNat_lor_le acc (2 ^ j)
  have h2 := length_encNat_two_pow_le j
  have h3 := length_le_encList_of_mem encUnary hj
  simp only [id_eq, encUnary_apply, List.length_replicate] at h3
  omega

lemma cpoly_popcount :
    ComputableInPolyTime (fun p : ℕ × ℕ => popcount p.1 p.2)
      (encPair encUnary encNat) encUnary := by
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).filter fun j => p.2.testBit j)
      (encPair encUnary encNat) (encList encUnary) :=
    filterWithInput (range.comp (fst encUnary encNat))
      (binary_testBit (fst (encPair encUnary encNat) encUnary).snd'
        (snd (encPair encUnary encNat) encUnary))
  exact ((length_list encUnary).comp hfilt).of_enc_eq fun _ => rfl

lemma cpoly_masksOfSize :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => masksOfSize p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encList encUnary)) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary :=
    (fst (encPair encUnary encUnary) encUnary).fst'
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (fst (encPair encUnary encUnary) encUnary).snd'
  have hcap : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encUnary :=
    snd (encPair encUnary encUnary) encUnary
  have hlim : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => min p.2 (2 ^ p.1.1))
      encIn encUnary :=
    binary_min_unary' hcap (binary_two_pow.comp hm)
  have hfilt : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        (List.range (min p.2 (2 ^ p.1.1))).filter fun mask => popcount p.1.1 mask == p.1.2)
      encIn (encList encUnary) :=
    filterWithInput (range.comp hlim)
      (cpoly_beq
        (cpoly_popcount.comp
          ((hm.comp (fst encIn encUnary)).prod (unary_to_binary.comp (snd encIn encUnary))))
        (hr.comp (fst encIn encUnary)))
  let encQ := encPair encIn encUnary
  exact (mapWithInput hfilt
    (filterWithInput (range.comp (hm.comp (fst encIn encUnary)))
      (binary_testBit (unary_to_binary.comp (fst encQ encUnary).snd')
        (snd encQ encUnary)))).of_enc_eq fun _ => rfl

lemma cpoly_allTuples :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => allTuples p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) encUnary) encUnary) (encList (encList encUnary)) := by
  let encP := encPair (encList encUnary) encUnary
  let encIn := encPair encP encUnary
  let encB := encList (encList encUnary)
  have hpar : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => (p.1.1, p.2)) encIn encP :=
    ((fst encP encUnary).fst').prod (snd encP encUnary)
  have hstep : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ =>
        (q.1.2.flatMap fun t => q.1.1.1.map fun a => t ++ [a]).take q.1.1.2)
      (encPair (encPair encP encB) encUnary) encB := by
    let encQ := encPair (encPair encP encB) encUnary
    have hflat : ComputableInPolyTime
        (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ =>
          q.1.2.flatMap fun t => q.1.1.1.map fun a => t ++ [a])
        encQ encB := by
      refine flatMapWithInput (fst (encPair encP encB) encUnary).snd' ?_
      let encQ1 := encPair encQ (encList encUnary)
      refine mapWithInput ((fst encQ (encList encUnary)).fst'.fst'.fst') ?_
      exact (listAppend encUnary).comp
        (((fst encQ1 encUnary).snd').prod
          ((cons encUnary).comp ((snd encQ1 encUnary).prod (const []))))
    exact listTakeWithInput hflat (fst (encPair encP encB) encUnary).fst'.snd'
  have hsize : PolyBounded (fun p : (List ℕ × ℕ) × ℕ => (encIn p).length)
      (fun p =>
        ((encIn p).length + 1) * (2 * ((encIn p).length * (2 * (encIn p).length + 1)) + 1)) :=
    PolyBounded.mul (PolyBounded.add PolyBounded.self (PolyBounded.const 1))
      (PolyBounded.add
        (PolyBounded.mul (PolyBounded.const 2)
          (PolyBounded.mul PolyBounded.self
            (PolyBounded.add (PolyBounded.mul (PolyBounded.const 2) PolyBounded.self)
              (PolyBounded.const 1))))
        (PolyBounded.const 1))
  have hlist : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => List.range p.1.2)
      encIn (encList encUnary) := range.comp (fst encP encUnary).snd'
  exact ((foldlWith_spec (encA := encUnary) (encL := encList encUnary) (encB := encB)
    (par := fun p => (p.1.1, p.2)) (list := fun p => List.range p.1.2) (init := fun _ => [[]])
    (step := fun pc acc _ => (acc.flatMap fun t => pc.1.map fun a => t ++ [a]).take pc.2)
    hpar hlist (const [[]]) hstep
    (fun p consumed acc =>
      acc.length ≤ p.2 + 1 ∧ ∀ t ∈ acc, t.length ≤ consumed.length ∧ ∀ a ∈ t, a ∈ p.1.1)
    (fun _ => ⟨by simp, fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht; simp⟩)
    (fun p consumed acc _ _ ⟨_, hall⟩ => by
      refine ⟨(List.length_take_le _ _).trans (Nat.le_succ _), fun t ht => ?_⟩
      have hm := List.mem_of_mem_take ht
      simp only [List.mem_flatMap, List.mem_map] at hm
      obtain ⟨t', ht', a, ha, rfl⟩ := hm
      obtain ⟨ht'l, ht'a⟩ := hall t' ht'
      refine ⟨by simp; omega, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with h1 | h2
      · exact ht'a x h1
      · simp only [List.mem_singleton] at h2; subst h2; exact ha)
    hsize
    (fun p consumed acc hpref ⟨halen, hall⟩ => by
      have hcap_le : p.2 ≤ (encIn p).length := by
        have h := length_le_encPair_right encP encUnary p
        simp only [encUnary_apply, List.length_replicate] at h
        exact h
      have hlen_le : p.1.2 ≤ (encIn p).length := by
        have h1 := length_le_encPair_right (encList encUnary) encUnary p.1
        have h2 := length_le_encPair_left encP encUnary p
        have h3 := h1.trans h2
        simp only [encUnary_apply, List.length_replicate] at h3
        exact h3
      have hxs_le : (encList encUnary p.1.1).length ≤ (encIn p).length :=
        (length_le_encPair_left (encList encUnary) encUnary p.1).trans
          (length_le_encPair_left encP encUnary p)
      have hc_le : consumed.length ≤ p.1.2 := by
        simpa using hpref.length_le
      refine (length_encList_le (encList encUnary) acc
        (b := (encIn p).length * (2 * (encIn p).length + 1)) fun t ht => ?_).trans
        (Nat.mul_le_mul (by omega) le_rfl)
      obtain ⟨htl, hta⟩ := hall t ht
      refine (length_encList_le encUnary t (b := (encIn p).length) fun a ha => ?_).trans
        (Nat.mul_le_mul (by omega) le_rfl)
      exact (length_le_encList_of_mem encUnary (hta a ha)).trans hxs_le)).1).of_enc_eq fun _ => rfl

/-! ### Polynomial-time Kahn topological ordering -/

private lemma cpoly_kahnNext :
    ComputableInPolyTime (fun p : FlowDAG × List ℕ => kahnNext p.1 p.2)
      (encPair encFlowDAG (encList encNat)) (encOption encNat) := by
  let encIn := encPair encFlowDAG (encList encNat)
  have hrange : ComputableInPolyTime (fun p : FlowDAG × List ℕ => List.range p.1.numVerts)
      encIn (encList encNat) := by
    have h1 : ComputableInPolyTime (fun p : FlowDAG × List ℕ => List.range p.1.numVerts)
        encIn (encList encUnary) :=
      range.comp (computableInPolyTime_FlowDAG_numVerts.comp (fst encFlowDAG (encList encNat)))
    have h2 : ComputableInPolyTime (fun q : (FlowDAG × List ℕ) × ℕ => q.2)
        (encPair encIn encUnary) encNat := unary_to_binary.comp (snd encIn encUnary)
    exact (mapWithInput (f := fun _ n => n) h1 h2).of_enc_eq fun p => by
      simp only [List.map_id']
  let encQ := encPair encIn encNat
  have h1 : ComputableInPolyTime (fun q : (FlowDAG × List ℕ) × ℕ => !(q.2 == q.1.1.sink))
      encQ encBool :=
    bool_not.comp
      (cpoly_beq (snd encIn encNat)
        (computableInPolyTime_FlowDAG_sink.comp (fst encIn encNat).fst'))
  have h2 : ComputableInPolyTime (fun q : (FlowDAG × List ℕ) × ℕ => !q.1.2.contains q.2)
      encQ encBool :=
    bool_not.comp (cpoly_contains (fst encIn encNat).snd' (snd encIn encNat))
  have h3 : ComputableInPolyTime
      (fun q : (FlowDAG × List ℕ) × ℕ =>
        q.1.1.arcs.all fun e => !(e.1.2 == q.2) || q.1.2.contains e.1.1)
      encQ encBool := by
    let encArc := encPair (encPair encNat encNat) encNat
    refine allWithInput (computableInPolyTime_FlowDAG_arcs.comp (fst encIn encNat).fst') ?_
    exact bool_or'
      (bool_not.comp (cpoly_beq (snd encQ encArc).fst'.snd' (fst encQ encArc).snd'))
      (cpoly_contains (fst encQ encArc).fst'.snd' (snd encQ encArc).fst'.fst')
  exact (findWithInput hrange (bool_and' (bool_and' h1 h2) h3)).of_enc_eq fun _ => rfl

lemma cpoly_kahnOrder :
    ComputableInPolyTime kahnOrder encFlowDAG (encList encNat) := by
  let encS := encPair encFlowDAG (encList encNat)
  let encQ := encPair encS encUnary
  have hstep : ComputableInPolyTime
      (fun q : (FlowDAG × List ℕ) × ℕ =>
        match kahnNext q.1.1 q.1.2 with | some v => q.1.2 ++ [v] | none => q.1.2)
      encQ (encList encNat) := by
    have hbody : ComputableInPolyTime (fun r : ((FlowDAG × List ℕ) × ℕ) × ℕ => r.1.1.2 ++ [r.2])
        (encPair encQ encNat) (encList encNat) :=
      (listAppend encNat).comp
        (((fst encQ encNat).fst'.snd').prod
          ((cons encNat).comp ((snd encQ encNat).prod (const []))))
    have helim := optionElimWithInput (body := fun a v => a.1.2 ++ [v])
      (cpoly_kahnNext.comp (fst encS encUnary)) (fst encS encUnary).snd' hbody
    exact helim.of_enc_eq fun q => by
      simp only [Function.comp_apply]
      cases kahnNext q.1.1 q.1.2 <;> rfl
  have hpref : ComputableInPolyTime
      (fun D : FlowDAG => (List.range (D.numVerts - 1)).foldl
        (fun ord _ => match kahnNext D ord with | some v => ord ++ [v] | none => ord) [])
      encFlowDAG (encList encNat) := by
    refine foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
      (encB := encList encNat) (par := id) (list := fun D => List.range (D.numVerts - 1))
      (init := fun _ => [])
      (step := fun D ord _ => match kahnNext D ord with | some v => ord ++ [v] | none => ord)
      id' (range.comp (unary_sub' computableInPolyTime_FlowDAG_numVerts (const 1)))
      (const []) hstep
      (growth := fun D => 2 * (encFlowDAG D).length + 1)
      (PolyBounded.add (PolyBounded.mul (PolyBounded.const 2) PolyBounded.self)
        (PolyBounded.const 1)) ?_
    intro D ord _ _
    cases hk : kahnNext D ord with
    | none =>
      simp only [id_eq, hk]
      omega
    | some v =>
      have hv_lt : v < D.numVerts := by
        have hmem := List.mem_of_find?_eq_some hk
        exact List.mem_range.1 hmem
      have hnv : D.numVerts ≤ (encFlowDAG D).length := by
        let encArc := encPair (encPair encNat encNat) encNat
        have h := length_le_encPair_left encUnary
          (encPair encNat (encPair encNat (encList encArc)))
          (D.numVerts, (D.source, (D.sink, D.arcs)))
        simp only [encUnary_apply, List.length_replicate] at h
        exact h
      have hv_sz : (encNat v).length ≤ (encFlowDAG D).length := by
        have h1 : v.size ≤ v := Nat.size_le_self v
        simp only [encNat_apply, Nat.size_eq_bits_len]
        omega
      simp only [id_eq, hk]
      rw [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
        length_frame]
      omega
  exact ((listAppend encNat).comp
    (hpref.prod ((cons encNat).comp
      (computableInPolyTime_FlowDAG_sink.prod (const []))))).of_enc_eq fun _ => rfl

/-! ### Polynomial-time permutations and determinants -/

private lemma cpoly_insertAt :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => insertAt p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) encUnary) encUnary) (encList encUnary) := by
  have hl := (fst (encPair (encList encUnary) encUnary) encUnary).fst'
  have hpos := (fst (encPair (encList encUnary) encUnary) encUnary).snd'
  have hx := snd (encPair (encList encUnary) encUnary) encUnary
  exact ((listAppend encUnary).comp
    (((listAppend encUnary).comp
      ((listTakeWithInput hl hpos).prod ((cons encUnary).comp (hx.prod (const []))))).prod
      (listDropWithInput hl hpos))).of_enc_eq fun _ => rfl

lemma cpoly_allPerms :
    ComputableInPolyTime (fun p : ℕ × ℕ => allPerms p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair (encList encUnary) encBool)) := by
  let encE := encPair (encList encUnary) encBool
  let encB := encList encE
  let encQ := encPair (encPair encUnary encB) encUnary
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ × Bool)) × ℕ =>
        (q.1.2.flatMap fun p =>
          (List.range (q.2 + 1)).map fun pos =>
            (insertAt p.1 pos q.2, if (q.2 - pos) % 2 == 0 then p.2 else !p.2)).take q.1.1)
      encQ encB := by
    have hflat : ComputableInPolyTime
        (fun q : (ℕ × List (List ℕ × Bool)) × ℕ =>
          q.1.2.flatMap fun p =>
            (List.range (q.2 + 1)).map fun pos =>
              (insertAt p.1 pos q.2, if (q.2 - pos) % 2 == 0 then p.2 else !p.2))
        encQ encB := by
      refine flatMapWithInput (fst (encPair encUnary encB) encUnary).snd' ?_
      let encQ1 := encPair encQ encE
      let encQ2 := encPair encQ1 encUnary
      refine mapWithInput (range.comp (unary_add' (fst encQ encE).snd' (const 1))) ?_
      have hi : ComputableInPolyTime
          (fun r : (((ℕ × List (List ℕ × Bool)) × ℕ) × (List ℕ × Bool)) × ℕ => r.1.1.2)
          encQ2 encUnary := (fst encQ1 encUnary).fst'.snd'
      have hpos : ComputableInPolyTime
          (fun r : (((ℕ × List (List ℕ × Bool)) × ℕ) × (List ℕ × Bool)) × ℕ => r.2)
          encQ2 encUnary := snd encQ1 encUnary
      have hp1 : ComputableInPolyTime
          (fun r : (((ℕ × List (List ℕ × Bool)) × ℕ) × (List ℕ × Bool)) × ℕ => r.1.2.1)
          encQ2 (encList encUnary) := (fst encQ1 encUnary).snd'.fst'
      have hp2 : ComputableInPolyTime
          (fun r : (((ℕ × List (List ℕ × Bool)) × ℕ) × (List ℕ × Bool)) × ℕ => r.1.2.2)
          encQ2 encBool := (fst encQ1 encUnary).snd'.snd'
      have hpar : ComputableInPolyTime
          (fun r : (((ℕ × List (List ℕ × Bool)) × ℕ) × (List ℕ × Bool)) × ℕ =>
            if (r.1.1.2 - r.2) % 2 == 0 then r.1.2.2 else !r.1.2.2)
          encQ2 encBool :=
        (cpoly_beq
          (binary_mod.comp ((unary_to_binary.comp (unary_sub' hi hpos)).prod (const 2)))
          (const 0)).ite hp2 (bool_not.comp hp2)
      exact (cpoly_insertAt.comp ((hp1.prod hpos).prod hi)).prod hpar
    exact listTakeWithInput hflat (fst (encPair encUnary encB) encUnary).fst'
  have hsize : PolyBounded (fun p : ℕ × ℕ => (encPair encUnary encUnary p).length)
      (fun p =>
        let L := (encPair encUnary encUnary p).length
        (L + 1) * (2 * (2 * (L * (2 * L + 1)) + 2) + 1)) :=
    PolyBounded.mul (PolyBounded.add PolyBounded.self (PolyBounded.const 1))
      (PolyBounded.add
        (PolyBounded.mul (PolyBounded.const 2)
          (PolyBounded.add
            (PolyBounded.mul (PolyBounded.const 2)
              (PolyBounded.mul PolyBounded.self
                (PolyBounded.add (PolyBounded.mul (PolyBounded.const 2) PolyBounded.self)
                  (PolyBounded.const 1))))
            (PolyBounded.const 2)))
        (PolyBounded.const 1))
  exact ((foldlWith_spec (encA := encUnary) (encL := encList encUnary) (encB := encB)
    (par := Prod.snd) (list := fun p => List.range p.1) (init := fun _ => [([], true)])
    (step := fun cap acc i =>
      (acc.flatMap fun p =>
        (List.range (i + 1)).map fun pos =>
          (insertAt p.1 pos i, if (i - pos) % 2 == 0 then p.2 else !p.2)).take cap)
    (snd encUnary encUnary) (range.comp (fst encUnary encUnary)) (const [([], true)]) hstep
    (fun p consumed acc =>
      acc.length ≤ p.2 + 1 ∧ ∀ x ∈ acc, x.1.length ≤ consumed.length ∧ ∀ a ∈ x.1, a < p.1)
    (fun _ => ⟨by simp, fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; simp⟩)
    (fun p consumed acc i hpref ⟨_, hall⟩ => by
      have hi_lt : i < p.1 := List.mem_range.1 (hpref.subset (by simp))
      refine ⟨(List.length_take_le _ _).trans (Nat.le_succ _), fun x hx => ?_⟩
      have hm := List.mem_of_mem_take hx
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hm
      obtain ⟨y, hy, pos, _, rfl⟩ := hm
      obtain ⟨hyl, hya⟩ := hall y hy
      refine ⟨by rw [insertAt_length, List.length_append, List.length_singleton]; omega,
        fun a ha => ?_⟩
      rcases (mem_insertAt_iff _ _ _ _).1 ha with rfl | h
      · exact hi_lt
      · exact hya a h)
    hsize
    (fun p consumed acc hpref ⟨halen, hall⟩ => by
      have hd_le : p.1 ≤ (encPair encUnary encUnary p).length := by
        have h := length_le_encPair_left encUnary encUnary p
        simp only [encUnary_apply, List.length_replicate] at h
        exact h
      have hcap_le : p.2 ≤ (encPair encUnary encUnary p).length := by
        have h := length_le_encPair_right encUnary encUnary p
        simp only [encUnary_apply, List.length_replicate] at h
        exact h
      have hc_le : consumed.length ≤ p.1 := by simpa using hpref.length_le
      refine (length_encList_le encE acc
        (b := 2 * ((encPair encUnary encUnary p).length *
          (2 * (encPair encUnary encUnary p).length + 1)) + 2) fun x hx => ?_).trans
        (Nat.mul_le_mul (by omega) le_rfl)
      obtain ⟨hxl, hxa⟩ := hall x hx
      have h1 : (encList encUnary x.1).length ≤
          (encPair encUnary encUnary p).length *
            (2 * (encPair encUnary encUnary p).length + 1) := by
        refine (length_encList_le encUnary x.1
          (b := (encPair encUnary encUnary p).length) fun a ha => ?_).trans
          (Nat.mul_le_mul (by omega) le_rfl)
        have := hxa a ha
        simp only [encUnary_apply, List.length_replicate]
        omega
      rw [length_encPair]
      have hb : (encBool x.2).length = 1 := by cases x.2 <;> rfl
      omega)).1).of_enc_eq fun _ => rfl

private lemma cpoly_permProd :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => permProd p.1 p.2)
      (encPair (encList (encList encNat)) (encList encUnary)) encNat := by
  let encIn := encPair (encList (encList encNat)) (encList encUnary)
  have hstep : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
        q.1.2 * (q.1.1.1.getD q.2 []).getD (q.1.1.2.getD q.2 0) 0)
      (encPair (encPair encIn encNat) encUnary) encNat :=
    binary_mul' (fst (encPair encIn encNat) encUnary).snd'
      (listGetDWithInput
        (listGetDWithInput (fst (encPair encIn encNat) encUnary).fst'.fst'
          (snd (encPair encIn encNat) encUnary) [])
        (listGetDWithInput (fst (encPair encIn encNat) encUnary).fst'.snd'
          (snd (encPair encIn encNat) encUnary) 0) 0)
  have hlist : ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => List.range p.1.length)
      encIn (encList encUnary) :=
    range.comp ((length_list (encList encNat)).comp
      (fst (encList (encList encNat)) (encList encUnary)))
  refine (foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encNat) (par := id) (list := fun p => List.range p.1.length) (init := fun _ => 1)
    (step := fun p acc r => acc * (p.1.getD r []).getD (p.2.getD r 0) 0)
    id' hlist (const 1) hstep
    (growth := fun p => (encIn p).length + 1)
    (PolyBounded.add PolyBounded.self (PolyBounded.const 1)) ?_).of_enc_eq fun _ => rfl
  intro p acc r _
  set entry := (p.1.getD r []).getD (p.2.getD r 0) 0
  have hentry : (encNat entry).length ≤ (encIn p).length := by
    by_cases hr : r < p.1.length
    · have hrow : p.1.getD r [] = p.1[r] := List.getD_eq_getElem _ _ hr
      by_cases hc : p.2.getD r 0 < p.1[r].length
      · have he : entry = p.1[r][p.2.getD r 0] := by
          simp only [entry, hrow]; exact List.getD_eq_getElem _ _ hc
        rw [he]
        exact (length_le_encList_of_mem encNat (List.getElem_mem hc)).trans
          ((length_le_encList_of_mem (encList encNat) (List.getElem_mem hr)).trans
            (length_le_encPair_left (encList (encList encNat)) (encList encUnary) p))
      · have he : entry = 0 := by
          simp only [entry, hrow]; exact List.getD_eq_default _ _ (by omega)
        simp [he, encNat_apply]
    · have hrow : p.1.getD r [] = [] := List.getD_eq_default _ _ (by omega)
      have he : entry = 0 := by simp only [entry, hrow]; rfl
      simp [he, encNat_apply]
  dsimp only [id_eq]
  change (encNat (acc * entry)).length ≤ (encNat acc).length + ((encIn p).length + 1)
  simp only [encNat_apply, Nat.size_eq_bits_len] at hentry ⊢
  have hmul := Nat.size_mul_le acc entry
  omega

lemma cpoly_detPair :
    ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ × Bool) => detPair p.1 p.2)
      (encPair (encList (encList encNat)) (encList (encPair (encList encUnary) encBool)))
      (encPair encNat encNat) := by
  let encP := encPair (encList encUnary) encBool
  let encIn := encPair (encList (encList encNat)) (encList encP)
  have hpos : ComputableInPolyTime
      (fun p : List (List ℕ) × List (List ℕ × Bool) =>
        ((p.2.filter Prod.snd).map fun q => permProd p.1 q.1).sum)
      encIn encNat :=
    binary_sum.comp (mapWithInput
      ((filter (snd (encList encUnary) encBool)).comp
        (snd (encList (encList encNat)) (encList encP)))
      (comp_fn cpoly_permProd ((fst encIn encP).fst'.prod (snd encIn encP).fst')))
  have hneg : ComputableInPolyTime
      (fun p : List (List ℕ) × List (List ℕ × Bool) =>
        ((p.2.filter fun q => !q.2).map fun q => permProd p.1 q.1).sum)
      encIn encNat :=
    binary_sum.comp (mapWithInput
      ((filter (bool_not.comp (snd (encList encUnary) encBool))).comp
        (snd (encList (encList encNat)) (encList encP)))
      (comp_fn cpoly_permProd ((fst encIn encP).fst'.prod (snd encIn encP).fst')))
  exact (hpos.prod hneg).of_enc_eq fun _ => rfl

/-! ### Polynomial-time linear algebra (`hasFullRowRank`, `addEq`, `addEqs`, `sameSolSet`) -/

lemma cpoly_coeffRow :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => coeffRow p.1 p.2)
      (encPair encUnary (encPair encNat encNat)) (encList encNat) := by
  let encIn := encPair encUnary (encPair encNat encNat)
  exact (mapWithInput (range.comp (fst encUnary (encPair encNat encNat)))
    ((binary_testBit (fst encIn encUnary).snd'.fst' (snd encIn encUnary)).ite
      (const 1) (const 0))).of_enc_eq fun _ => rfl

private lemma cpoly_augRow :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => augRow p.1 p.2)
      (encPair encUnary (encPair encNat encNat)) (encList encNat) := by
  exact ((listAppend encNat).comp
    (cpoly_coeffRow.prod
      ((cons encNat).comp
        ((snd encUnary (encPair encNat encNat)).snd'.prod (const []))))).of_enc_eq fun _ => rfl

lemma cpoly_extractCols :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => extractCols p.1 p.2)
      (encPair (encList (encList encNat)) (encList encUnary)) (encList (encList encNat)) := by
  let encIn := encPair (encList (encList encNat)) (encList encUnary)
  let encQ1 := encPair encIn (encList encNat)
  exact (mapWithInput (fst (encList (encList encNat)) (encList encUnary))
    (mapWithInput (fst encIn (encList encNat)).snd'
      (listGetDWithInput (fst encQ1 encUnary).snd' (snd encQ1 encUnary) 0))).of_enc_eq fun _ => rfl

private lemma cpoly_hasFullRowRank :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => hasFullRowRank p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encBool := by
  let encIn := encPair (encPair (encList (encList encNat)) encUnary) encUnary
  have hrows : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => p.1.1)
      encIn (encList (encList encNat)) :=
    (fst (encPair (encList (encList encNat)) encUnary) encUnary).fst'
  have hnc : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => p.1.2)
      encIn encUnary := (fst (encPair (encList (encList encNat)) encUnary) encUnary).snd'
  have hcap : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => p.2)
      encIn encUnary := snd (encPair (encList (encList encNat)) encUnary) encUnary
  have hr : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => p.1.1.length)
      encIn encUnary := (length_list (encList encNat)).comp hrows
  have hperms : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ => allPerms p.1.1.length p.2)
      encIn (encList (encPair (encList encUnary) encBool)) :=
    cpoly_allPerms.comp (hr.prod hcap)
  have hmasks : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ => masksOfSize p.1.2 p.1.1.length p.2)
      encIn (encList (encList encUnary)) :=
    cpoly_masksOfSize.comp ((hnc.prod hr).prod hcap)
  have hdp := cpoly_detPair.comp
    ((cpoly_extractCols.comp
        ((hrows.comp (fst encIn (encList encUnary))).prod (snd encIn (encList encUnary)))).prod
      (hperms.comp (fst encIn (encList encUnary))))
  exact (anyWithInput hmasks (bool_not.comp (cpoly_beq hdp.fst' hdp.snd'))).of_enc_eq fun _ => rfl

private lemma cpoly_addEq :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => addEq p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encPair encNat encNat)))
        (encPair encNat encNat))
      (encOption (encList (encPair encNat encNat))) := by
  let encE := encPair encNat encNat
  let encL := encList encE
  let encIn := encPair (encPair (encPair encUnary encUnary) encL) encE
  have hk : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.1)
      encIn encUnary := (fst (encPair (encPair encUnary encUnary) encL) encE).fst'.fst'
  have hcap : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.2)
      encIn encUnary := (fst (encPair (encPair encUnary encUnary) encL) encE).fst'.snd'
  have hL : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2)
      encIn encL := (fst (encPair (encPair encUnary encUnary) encL) encE).snd'
  have he : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => p.2)
      encIn encE := snd (encPair (encPair encUnary encUnary) encL) encE
  have hL' : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2 ++ [p.2]) encIn encL :=
    (listAppend encE).comp (hL.prod ((cons encE).comp (he.prod (const []))))
  have hcoeff : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => (p.1.2 ++ [p.2]).map (coeffRow p.1.1.1))
      encIn (encList (encList encNat)) :=
    mapWithInput hL' (cpoly_coeffRow.comp ((hk.comp (fst encIn encE)).prod (snd encIn encE)))
  have haug : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => (p.1.2 ++ [p.2]).map (augRow p.1.1.1))
      encIn (encList (encList encNat)) :=
    mapWithInput hL' (cpoly_augRow.comp ((hk.comp (fst encIn encE)).prod (snd encIn encE)))
  have hr1 := cpoly_hasFullRowRank.comp ((hcoeff.prod hk).prod hcap)
  have hr2 := bool_not.comp
    (cpoly_hasFullRowRank.comp ((haug.prod (unary_add' hk (const 1))).prod hcap))
  exact (hr1.ite ((optionSome encL).comp hL')
    (hr2.ite ((optionSome encL).comp hL) (const none))).of_enc_eq fun _ => rfl

private lemma cpoly_addEqs :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × List (ℕ × ℕ) => addEqs p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encPair encNat encNat)))
        (encList (encPair encNat encNat)))
      (encOption (encList (encPair encNat encNat))) := by
  let encE := encPair encNat encNat
  let encL := encList encE
  let encO := encOption encL
  let encIn := encPair (encPair (encPair encUnary encUnary) encL) encL
  let encQ := encPair (encPair (encPair encUnary encUnary) encO) encE
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × Option (List (ℕ × ℕ))) × (ℕ × ℕ) =>
        match q.1.2 with | none => none | some cur => addEq q.1.1.1 q.1.1.2 cur q.2)
      encQ encO := by
    have hbody : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × Option (List (ℕ × ℕ))) × (ℕ × ℕ)) × List (ℕ × ℕ) =>
          addEq r.1.1.1.1 r.1.1.1.2 r.2 r.1.2)
        (encPair encQ encL) encO :=
      cpoly_addEq.comp
        ((((fst encQ encL).fst'.fst').prod (snd encQ encL)).prod ((fst encQ encL).snd'))
    have helim := optionElimWithInput
      (body := fun q cur => addEq q.1.1.1 q.1.1.2 cur q.2)
      (fst (encPair (encPair encUnary encUnary) encO) encE).snd' (const none) hbody
    exact helim.of_enc_eq fun q => by cases q.1.2 <;> rfl
  have hinit : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × List (ℕ × ℕ) => some p.1.2) encIn encO :=
    (optionSome encL).comp (fst (encPair (encPair encUnary encUnary) encL) encL).snd'
  refine (foldlWith_of_bounded_growth (encA := encE) (encL := encL) (encB := encO)
    (par := fun p => p.1.1) (list := Prod.snd) (init := fun p => some p.1.2)
    (step := fun kc acc e => match acc with | none => none | some cur => addEq kc.1 kc.2 cur e)
    (fst (encPair (encPair encUnary encUnary) encL) encL).fst'
    (snd (encPair (encPair encUnary encUnary) encL) encL) hinit hstep
    (growth := fun p => 2 * (encIn p).length + 2)
    (PolyBounded.add (PolyBounded.mul (PolyBounded.const 2) PolyBounded.self)
      (PolyBounded.const 2)) ?_).of_enc_eq fun _ => rfl
  intro p acc e he
  cases acc with
  | none => simp
  | some cur =>
    dsimp only
    rw [addEq_eq_ite]
    split_ifs
    · dsimp only [encO, encL, encIn]
      simp only [encOption_some, List.length_cons]
      rw [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
        length_frame]
      have h1 := length_le_encList_of_mem encE he
      have h2 := length_le_encPair_right (encPair (encPair encUnary encUnary) encL) encL p
      dsimp only [encL] at h2
      omega
    · exact Nat.le_add_right _ _
    · dsimp only [encO]
      simp only [encOption_none, encOption_some, List.length_nil, List.length_cons]
      omega

private lemma cpoly_sameSolSet :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × List (ℕ × ℕ) => sameSolSet p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encPair encNat encNat)))
        (encList (encPair encNat encNat))) encBool := by
  let encE := encPair encNat encNat
  let encL := encList encE
  let encIn := encPair (encPair (encPair encUnary encUnary) encL) encL
  have hk := (fst (encPair (encPair encUnary encUnary) encL) encL).fst'.fst'
  have hcap := (fst (encPair (encPair encUnary encUnary) encL) encL).fst'.snd'
  have hL1 := (fst (encPair (encPair encUnary encUnary) encL) encL).snd'
  have hL2 := snd (encPair (encPair encUnary encUnary) encL) encL
  have hlen := cpoly_beq ((length_list encE).comp hL1) ((length_list encE).comp hL2)
  have hall : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × List (ℕ × ℕ) =>
        p.2.all fun e =>
          !hasFullRowRank ((p.1.2 ++ [e]).map (augRow p.1.1.1)) (p.1.1.1 + 1) p.1.1.2)
      encIn encBool := by
    refine allWithInput hL2 ?_
    let encQ := encPair encIn encE
    have hL1' := (listAppend encE).comp
      ((hL1.comp (fst encIn encE)).prod ((cons encE).comp ((snd encIn encE).prod (const []))))
    have hrow : ComputableInPolyTime
        (fun r : ((((ℕ × ℕ) × List (ℕ × ℕ)) × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          augRow r.1.1.1.1.1 r.2)
        (encPair encQ encE) (encList encNat) :=
      cpoly_augRow.comp (((hk.comp (fst encIn encE)).comp (fst encQ encE)).prod (snd encQ encE))
    have haug := mapWithInput (f := fun a e => augRow a.1.1.1.1 e) hL1' hrow
    exact bool_not.comp (cpoly_hasFullRowRank.comp
      ((haug.prod (unary_add' (hk.comp (fst encIn encE)) (const 1))).prod
        (hcap.comp (fst encIn encE))))
  exact (bool_and' hlen hall).of_enc_eq fun _ => rfl

/-! ### Polynomial-time DP table (`dpInitExec`, `dpStepExec`, `dpTableExec`) -/

private lemma cpoly_arcMask :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => arcMask p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encUnary) encNat := by
  let encIn := encPair (encPair encUnary (encList encUnary)) encUnary
  have hget : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × ℕ) × ℕ => (q.1.1.2[q.2]?).getD (q.1.2 + 1))
      (encPair encIn encUnary) encUnary :=
    optionGetDWithInput
      (getElem? (fst encIn encUnary).fst'.snd' (snd encIn encUnary))
      (unary_add' (fst encIn encUnary).snd' (const 1))
  have hget' : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × ℕ) × ℕ => q.1.1.2.getD q.2 (q.1.2 + 1))
      (encPair encIn encUnary) encUnary :=
    hget.of_enc_eq fun q => congrArg encUnary (List.getD_eq_getElem?_getD ..).symm
  exact (cpoly_maskOfList.comp
    (filterWithInput (range.comp (fst (encPair encUnary (encList encUnary)) encUnary).fst')
      (cpoly_beq hget' (fst encIn encUnary).snd'))).of_enc_eq fun _ => rfl

private lemma cpoly_sameState :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List ℕ × List (ℕ × ℕ))) × (List ℕ × List (ℕ × ℕ)) =>
        sameState p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary)
        (encPair (encList encUnary) (encList (encPair encNat encNat))))
        (encPair (encList encUnary) (encList (encPair encNat encNat)))) encBool := by
  let encE := encPair encNat encNat
  let encSt := encPair (encList encUnary) (encList encE)
  let encL := encPair (encPair encUnary encUnary) encSt
  exact (bool_and'
    (cpoly_beq (fst encL encSt).snd'.fst' (snd encL encSt).fst')
    (cpoly_sameSolSet.comp ((((fst encL encSt).fst').prod (fst encL encSt).snd'.snd').prod
      (snd encL encSt).snd'))).of_enc_eq fun _ => rfl

private lemma cpoly_dpInitExec :
    ComputableInPolyTime (fun p : (FlowDAG × ℕ) × ℕ => dpInitExec p.1.1 p.1.2 p.2)
      (encPair (encPair encFlowDAG encUnary) encUnary)
      (encList (encPair (encList encUnary) (encList (encPair encNat encNat)))) := by
  let encE := encPair encNat encNat
  let encSt := encPair (encList encUnary) (encList encE)
  let encIn := encPair (encPair encFlowDAG encUnary) encUnary
  have hD : ComputableInPolyTime (fun p : (FlowDAG × ℕ) × ℕ => p.1.1) encIn encFlowDAG :=
    (fst (encPair encFlowDAG encUnary) encUnary).fst'
  have hk : ComputableInPolyTime (fun p : (FlowDAG × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (fst (encPair encFlowDAG encUnary) encUnary).snd'
  have hcap : ComputableInPolyTime (fun p : (FlowDAG × ℕ) × ℕ => p.2) encIn encUnary :=
    snd (encPair encFlowDAG encUnary) encUnary
  have houtS : ComputableInPolyTime
      (fun p : (FlowDAG × ℕ) × ℕ =>
        (List.range p.1.1.arcs.length).filter fun a =>
          (p.1.1.arcs.getD a ((0, 0), 0)).1.1 == p.1.1.source)
      encIn (encList encUnary) :=
    filterWithInput
      (range.comp ((length_list (encPair (encPair encNat encNat) encNat)).comp
        (computableInPolyTime_FlowDAG_arcs.comp hD)))
      (cpoly_beq
        (listGetDWithInput (computableInPolyTime_FlowDAG_arcs.comp (hD.comp (fst encIn encUnary)))
          (snd encIn encUnary) ((0, 0), 0)).fst'.fst'
        (computableInPolyTime_FlowDAG_source.comp (hD.comp (fst encIn encUnary))))
  have hraw : ComputableInPolyTime
      (fun p : (FlowDAG × ℕ) × ℕ =>
        let outS := (List.range p.1.1.arcs.length).filter fun a =>
          (p.1.1.arcs.getD a ((0, 0), 0)).1.1 == p.1.1.source
        let initEq : ℕ × ℕ := (2 ^ p.1.2 - 1, p.1.1.totalFlowNat)
        (allTuples outS p.1.2 p.2).flatMap fun g =>
          if outS.all fun a => g.contains a then
            let eqs := outS.map fun a =>
              (arcMask p.1.2 g a, (p.1.1.arcs.getD a ((0, 0), 0)).2)
            match addEqs p.1.2 p.2 [initEq] eqs with
            | some L => [(g, L)]
            | none => []
          else [])
      encIn (encList encSt) := by
    refine flatMapWithInput (cpoly_allTuples.comp ((houtS.prod hk).prod hcap)) ?_
    let encQ := encPair encIn (encList encUnary)
    have hsurj : ComputableInPolyTime
        (fun q : ((FlowDAG × ℕ) × ℕ) × List ℕ =>
          ((List.range q.1.1.1.arcs.length).filter fun a =>
            (q.1.1.1.arcs.getD a ((0, 0), 0)).1.1 == q.1.1.1.source).all fun a =>
              q.2.contains a)
        encQ encBool :=
      allWithInput (houtS.comp (fst encIn (encList encUnary)))
        (cpoly_contains (fst encQ encUnary).snd' (snd encQ encUnary))
    have hinit : ComputableInPolyTime
        (fun q : ((FlowDAG × ℕ) × ℕ) × List ℕ =>
          [(2 ^ q.1.1.2 - 1, q.1.1.1.totalFlowNat)])
        encQ (encList encE) :=
      (cons encE).comp
        (((binary_sub' (binary_two_pow.comp (hk.comp (fst encIn (encList encUnary))))
            (const 1)).prod
          (computableInPolyTime_FlowDAG_totalFlowNat.comp
            (hD.comp (fst encIn (encList encUnary))))).prod (const []))
    have heqs : ComputableInPolyTime
        (fun q : ((FlowDAG × ℕ) × ℕ) × List ℕ =>
          ((List.range q.1.1.1.arcs.length).filter fun a =>
            (q.1.1.1.arcs.getD a ((0, 0), 0)).1.1 == q.1.1.1.source).map fun a =>
              (arcMask q.1.1.2 q.2 a, (q.1.1.1.arcs.getD a ((0, 0), 0)).2))
        encQ (encList encE) :=
      mapWithInput (houtS.comp (fst encIn (encList encUnary)))
        ((cpoly_arcMask.comp
          ((((hk.comp (fst encIn (encList encUnary))).comp (fst encQ encUnary)).prod
            ((fst encQ encUnary).snd')).prod (snd encQ encUnary))).prod
          (listGetDWithInput
            (computableInPolyTime_FlowDAG_arcs.comp
              ((hD.comp (fst encIn (encList encUnary))).comp (fst encQ encUnary)))
            (snd encQ encUnary) ((0, 0), 0)).snd')
    have hadd := comp_fn cpoly_addEqs
      ((((comp_fn hk (fst encIn (encList encUnary))).prod
          (comp_fn hcap (fst encIn (encList encUnary)))).prod hinit).prod heqs)
    have hsome : ComputableInPolyTime
        (fun r : (((FlowDAG × ℕ) × ℕ) × List ℕ) × List (ℕ × ℕ) => [(r.1.2, r.2)])
        (encPair encQ (encList encE)) (encList encSt) :=
      (cons encSt).comp
        ((((fst encQ (encList encE)).snd').prod (snd encQ (encList encE))).prod (const []))
    have hbranch : ComputableInPolyTime
        (fun q : ((FlowDAG × ℕ) × ℕ) × List ℕ =>
          match addEqs q.1.1.2 q.1.2 [(2 ^ q.1.1.2 - 1, q.1.1.1.totalFlowNat)]
            (((List.range q.1.1.1.arcs.length).filter fun a =>
              (q.1.1.1.arcs.getD a ((0, 0), 0)).1.1 == q.1.1.1.source).map fun a =>
                (arcMask q.1.1.2 q.2 a, (q.1.1.1.arcs.getD a ((0, 0), 0)).2)) with
          | some L => [(q.2, L)]
          | none => [])
        encQ (encList encSt) :=
      (optionElimWithInput hadd (const []) hsome).of_enc_eq fun q => by
        cases addEqs q.1.1.2 q.1.2 _ _ <;> rfl
    exact hsurj.ite hbranch (const [])
  have hrel : ComputableInPolyTime
      (fun r : (((FlowDAG × ℕ) × ℕ) × (List ℕ × List (ℕ × ℕ))) × (List ℕ × List (ℕ × ℕ)) =>
        sameState r.1.1.1.2 r.1.1.2 r.1.2 r.2)
      (encPair (encPair encIn encSt) encSt) encBool :=
    cpoly_sameState.comp
      ((((hk.comp (fst (encPair encIn encSt) encSt).fst').prod
          (hcap.comp (fst (encPair encIn encSt) encSt).fst')).prod
        (fst (encPair encIn encSt) encSt).snd').prod
        (snd (encPair encIn encSt) encSt))
  have hdedup := eraseDupsByWithInput (r := fun p s₁ s₂ => sameState p.1.2 p.2 s₁ s₂) hraw hrel
  exact ((unary_lt' hk ((length_list encUnary).comp houtS)).ite (const [])
    (listTakeWithInput hdedup (unary_mul' hcap hcap))).of_enc_eq fun p => by
      simp only [Function.comp_apply, decide_eq_true_eq]; rfl

private lemma cpoly_dpStepExec :
    ComputableInPolyTime
      (fun p : (((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ =>
        dpStepExec p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encFlowDAG encUnary) encUnary)
        (encList (encPair (encList encUnary) (encList (encPair encNat encNat))))) encNat)
      (encList (encPair (encList encUnary) (encList (encPair encNat encNat)))) := by
  let encE := encPair encNat encNat
  let encSt := encPair (encList encUnary) (encList encE)
  let encT := encList encSt
  let encA := encPair (encPair (encPair encFlowDAG encUnary) encUnary) encT
  let encIn := encPair encA encNat
  have hD : ComputableInPolyTime
      (fun p : (((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ => p.1.1.1.1)
      encIn encFlowDAG := (fst encA encNat).fst'.fst'.fst'
  have hk : ComputableInPolyTime
      (fun p : (((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ => p.1.1.1.2)
      encIn encUnary := (fst encA encNat).fst'.fst'.snd'
  have hcap : ComputableInPolyTime
      (fun p : (((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ => p.1.1.2)
      encIn encUnary := (fst encA encNat).fst'.snd'
  have hT : ComputableInPolyTime
      (fun p : (((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ => p.1.2)
      encIn encT := (fst encA encNat).snd'
  have hv : ComputableInPolyTime
      (fun p : (((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ => p.2)
      encIn encNat := snd encA encNat
  have harcsLen : ComputableInPolyTime
      (fun p : (((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ => p.1.1.1.1.arcs.length)
      encIn encUnary :=
    (length_list (encPair (encPair encNat encNat) encNat)).comp
      (computableInPolyTime_FlowDAG_arcs.comp hD)
  have hinV : ComputableInPolyTime
      (fun p : (((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ =>
        (List.range p.1.1.1.1.arcs.length).filter fun a =>
          (p.1.1.1.1.arcs.getD a ((0, 0), 0)).1.2 == p.2)
      encIn (encList encUnary) :=
    filterWithInput (range.comp harcsLen)
      (cpoly_beq
        (listGetDWithInput (computableInPolyTime_FlowDAG_arcs.comp (hD.comp (fst encIn encUnary)))
          (snd encIn encUnary) ((0, 0), 0)).fst'.snd'
        (hv.comp (fst encIn encUnary)))
  have houtV : ComputableInPolyTime
      (fun p : (((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ =>
        (List.range p.1.1.1.1.arcs.length).filter fun a =>
          (p.1.1.1.1.arcs.getD a ((0, 0), 0)).1.1 == p.2)
      encIn (encList encUnary) :=
    filterWithInput (range.comp harcsLen)
      (cpoly_beq
        (listGetDWithInput (computableInPolyTime_FlowDAG_arcs.comp (hD.comp (fst encIn encUnary)))
          (snd encIn encUnary) ((0, 0), 0)).fst'.fst'
        (hv.comp (fst encIn encUnary)))
  have hraw : ComputableInPolyTime
      (fun p : (((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ =>
        let inV := (List.range p.1.1.1.1.arcs.length).filter fun a =>
          (p.1.1.1.1.arcs.getD a ((0, 0), 0)).1.2 == p.2
        let outV := (List.range p.1.1.1.1.arcs.length).filter fun a =>
          (p.1.1.1.1.arcs.getD a ((0, 0), 0)).1.1 == p.2
        p.1.2.flatMap fun st =>
          let enterIdx := (List.range p.1.1.1.2).filter fun j =>
            inV.contains (st.1.getD j p.1.1.1.1.arcs.length)
          (allTuples outV enterIdx.length p.1.1.2).flatMap fun assign =>
            if outV.all fun a => assign.contains a then
              let g' := (List.range p.1.1.1.2).map fun j =>
                if enterIdx.contains j then assign.getD (enterIdx.idxOf j) 0 else st.1.getD j 0
              let eqs := outV.map fun a =>
                (arcMask p.1.1.1.2 g' a, (p.1.1.1.1.arcs.getD a ((0, 0), 0)).2)
              match addEqs p.1.1.1.2 p.1.1.2 st.2 eqs with
              | some L' => [(g', L')]
              | none => []
            else [])
      encIn encT := by
    refine flatMapWithInput hT ?_
    let encQ := encPair encIn encSt
    have hent : ComputableInPolyTime
        (fun q : ((((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ) ×
            (List ℕ × List (ℕ × ℕ)) =>
          (List.range q.1.1.1.1.2).filter fun j =>
            ((List.range q.1.1.1.1.1.arcs.length).filter fun a =>
              (q.1.1.1.1.1.arcs.getD a ((0, 0), 0)).1.2 == q.1.2).contains
              (q.2.1.getD j q.1.1.1.1.1.arcs.length))
        encQ (encList encUnary) := by
      refine filterWithInput (range.comp (hk.comp (fst encIn encSt))) ?_
      have hget := (optionGetDWithInput
        (getElem? (fst encQ encUnary).snd'.fst' (snd encQ encUnary))
        (harcsLen.comp (fst encQ encUnary).fst')).of_enc_eq fun r =>
          congrArg encUnary (List.getD_eq_getElem?_getD ..).symm
      exact cpoly_contains (hinV.comp (fst encQ encUnary).fst') hget
    refine flatMapWithInput
      (cpoly_allTuples.comp
        (((houtV.comp (fst encIn encSt)).prod ((length_list encUnary).comp hent)).prod
          (hcap.comp (fst encIn encSt)))) ?_
    let encR := encPair encQ (encList encUnary)
    have hsurj' : ComputableInPolyTime
        (fun r : (((((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ) ×
            (List ℕ × List (ℕ × ℕ))) × List ℕ =>
          ((List.range r.1.1.1.1.1.1.arcs.length).filter fun a =>
            (r.1.1.1.1.1.1.arcs.getD a ((0, 0), 0)).1.1 == r.1.1.2).all fun a =>
              r.2.contains a)
        encR encBool :=
      allWithInput (houtV.comp (fst encQ (encList encUnary)).fst')
        (cpoly_contains (fst encR encUnary).snd' (snd encR encUnary))
    have hg' : ComputableInPolyTime
        (fun r : (((((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ) ×
            (List ℕ × List (ℕ × ℕ))) × List ℕ =>
          let enterIdx := (List.range r.1.1.1.1.1.2).filter fun j =>
            ((List.range r.1.1.1.1.1.1.arcs.length).filter fun a =>
              (r.1.1.1.1.1.1.arcs.getD a ((0, 0), 0)).1.2 == r.1.1.2).contains
              (r.1.2.1.getD j r.1.1.1.1.1.1.arcs.length)
          (List.range r.1.1.1.1.1.2).map fun j =>
            if enterIdx.contains j then r.2.getD (enterIdx.idxOf j) 0 else r.1.2.1.getD j 0)
        encR (encList encUnary) := by
      refine mapWithInput (range.comp (hk.comp (fst encQ (encList encUnary)).fst')) ?_
      have hent_r := hent.comp (fst encR encUnary).fst'
      exact (cpoly_contains hent_r (snd encR encUnary)).ite
        (listGetDWithInput (fst encR encUnary).snd' (idxOfWithInput hent_r (snd encR encUnary)) 0)
        (listGetDWithInput (fst encR encUnary).fst'.snd'.fst' (snd encR encUnary) 0)
    have heqs : ComputableInPolyTime
        (fun r : (((((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ) ×
            (List ℕ × List (ℕ × ℕ))) × List ℕ =>
          let enterIdx := (List.range r.1.1.1.1.1.2).filter fun j =>
            ((List.range r.1.1.1.1.1.1.arcs.length).filter fun a =>
              (r.1.1.1.1.1.1.arcs.getD a ((0, 0), 0)).1.2 == r.1.1.2).contains
              (r.1.2.1.getD j r.1.1.1.1.1.1.arcs.length)
          let g' := (List.range r.1.1.1.1.1.2).map fun j =>
            if enterIdx.contains j then r.2.getD (enterIdx.idxOf j) 0 else r.1.2.1.getD j 0
          ((List.range r.1.1.1.1.1.1.arcs.length).filter fun a =>
            (r.1.1.1.1.1.1.arcs.getD a ((0, 0), 0)).1.1 == r.1.1.2).map fun a =>
              (arcMask r.1.1.1.1.1.2 g' a, (r.1.1.1.1.1.1.arcs.getD a ((0, 0), 0)).2))
        encR (encList encE) :=
      mapWithInput (houtV.comp (fst encQ (encList encUnary)).fst')
        ((cpoly_arcMask.comp
          ((((hk.comp (fst encQ (encList encUnary)).fst').comp (fst encR encUnary)).prod
            (hg'.comp (fst encR encUnary))).prod (snd encR encUnary))).prod
          (listGetDWithInput
            (computableInPolyTime_FlowDAG_arcs.comp
              ((hD.comp (fst encQ (encList encUnary)).fst').comp (fst encR encUnary)))
            (snd encR encUnary) ((0, 0), 0)).snd')
    have hadd := comp_fn cpoly_addEqs
      ((((comp_fn hk (fst encQ (encList encUnary)).fst').prod
          (comp_fn hcap (fst encQ (encList encUnary)).fst')).prod
        (fst encQ (encList encUnary)).snd'.snd').prod heqs)
    have hsome : ComputableInPolyTime
        (fun r : (((((((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ) ×
            (List ℕ × List (ℕ × ℕ))) × List ℕ) × List (ℕ × ℕ)) =>
          let enterIdx := (List.range r.1.1.1.1.1.1.2).filter fun j =>
            ((List.range r.1.1.1.1.1.1.1.arcs.length).filter fun a =>
              (r.1.1.1.1.1.1.1.arcs.getD a ((0, 0), 0)).1.2 == r.1.1.1.2).contains
              (r.1.1.2.1.getD j r.1.1.1.1.1.1.1.arcs.length)
          [((List.range r.1.1.1.1.1.1.2).map fun j =>
            if enterIdx.contains j then r.1.2.getD (enterIdx.idxOf j) 0 else r.1.1.2.1.getD j 0,
            r.2)])
        (encPair encR (encList encE)) (encList encSt) :=
      (cons encSt).comp
        (((hg'.comp (fst encR (encList encE))).prod (snd encR (encList encE))).prod (const []))
    have hbranch : ComputableInPolyTime
        (fun r : (((((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ) ×
            (List ℕ × List (ℕ × ℕ))) × List ℕ =>
          let enterIdx := (List.range r.1.1.1.1.1.2).filter fun j =>
            ((List.range r.1.1.1.1.1.1.arcs.length).filter fun a =>
              (r.1.1.1.1.1.1.arcs.getD a ((0, 0), 0)).1.2 == r.1.1.2).contains
              (r.1.2.1.getD j r.1.1.1.1.1.1.arcs.length)
          let g' := (List.range r.1.1.1.1.1.2).map fun j =>
            if enterIdx.contains j then r.2.getD (enterIdx.idxOf j) 0 else r.1.2.1.getD j 0
          let eqs := ((List.range r.1.1.1.1.1.1.arcs.length).filter fun a =>
            (r.1.1.1.1.1.1.arcs.getD a ((0, 0), 0)).1.1 == r.1.1.2).map fun a =>
              (arcMask r.1.1.1.1.1.2 g' a, (r.1.1.1.1.1.1.arcs.getD a ((0, 0), 0)).2)
          match addEqs r.1.1.1.1.1.2 r.1.1.1.1.2 r.1.2.2 eqs with
          | some L' => [(g', L')]
          | none => [])
        encR (encList encSt) :=
      (optionElimWithInput
        (body := fun r L' =>
          let enterIdx := (List.range r.1.1.1.1.1.2).filter fun j =>
            ((List.range r.1.1.1.1.1.1.arcs.length).filter fun a =>
              (r.1.1.1.1.1.1.arcs.getD a ((0, 0), 0)).1.2 == r.1.1.2).contains
              (r.1.2.1.getD j r.1.1.1.1.1.1.arcs.length)
          [((List.range r.1.1.1.1.1.2).map fun j =>
            if enterIdx.contains j then r.2.getD (enterIdx.idxOf j) 0 else r.1.2.1.getD j 0, L')])
        hadd (const []) hsome).of_enc_eq fun r => by
          dsimp only
          cases addEqs r.1.1.1.1.1.2 r.1.1.1.1.2 r.1.2.2 _ <;> rfl
    exact hsurj'.ite hbranch (const [])
  have hrel : ComputableInPolyTime
      (fun r : (((((FlowDAG × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ) ×
          (List ℕ × List (ℕ × ℕ))) × (List ℕ × List (ℕ × ℕ)) =>
        sameState r.1.1.1.1.1.2 r.1.1.1.1.2 r.1.2 r.2)
      (encPair (encPair encIn encSt) encSt) encBool :=
    cpoly_sameState.comp
      ((((hk.comp (fst (encPair encIn encSt) encSt).fst').prod
          (hcap.comp (fst (encPair encIn encSt) encSt).fst')).prod
        (fst (encPair encIn encSt) encSt).snd').prod
        (snd (encPair encIn encSt) encSt))
  have hdedup := eraseDupsByWithInput
    (r := fun p s₁ s₂ => sameState p.1.1.1.2 p.1.1.2 s₁ s₂) hraw hrel
  exact ((unary_lt' hk ((length_list encUnary).comp houtV)).ite (const [])
    (listTakeWithInput hdedup (unary_mul' hcap hcap))).of_enc_eq fun p => by
      simp only [Function.comp_apply, decide_eq_true_eq]; rfl

private lemma hasFullRowRank_false_of_gt {rows : List (List ℕ)} {k cap : ℕ}
    (hgt : k < rows.length) : hasFullRowRank rows k cap = false := by
  rw [hasFullRowRank_eq_any, masksOfSize_eq_map]
  have hnil : ((List.range (min cap (2 ^ k))).filter fun mask =>
      popcount k mask == rows.length) = [] := by
    rw [List.filter_eq_nil_iff]
    intro mask _
    simp only [beq_iff_eq]
    have hle : popcount k mask ≤ k := by
      rw [popcount_eq_length]
      exact (List.length_filter_le _ _).trans (by simp)
    omega
  simp [hnil]

private lemma addEqs_good {k cap B : ℕ} {L eqs : List (ℕ × ℕ)} {L' : List (ℕ × ℕ)}
    (hLlen : L.length ≤ max 1 k)
    (hL : ∀ e ∈ L, e.1 < 2 ^ k ∧ (encNat e.2).length ≤ B)
    (heqs : ∀ e ∈ eqs, e.1 < 2 ^ k ∧ (encNat e.2).length ≤ B)
    (hres : addEqs k cap L eqs = some L') :
    L'.length ≤ max 1 k ∧ ∀ e ∈ L', e.1 < 2 ^ k ∧ (encNat e.2).length ≤ B := by
  induction eqs generalizing L with
  | nil =>
    rw [addEqs_nil, Option.some.injEq] at hres
    subst hres; exact ⟨hLlen, hL⟩
  | cons e rest ih =>
    rw [addEqs_cons] at hres
    have he := heqs e (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.1 < 2 ^ k ∧ (encNat x.2).length ≤ B :=
      fun x hx => heqs x (List.mem_cons_of_mem _ hx)
    cases hadd : addEq k cap L e with
    | none => rw [hadd] at hres; cases hres
    | some L1 =>
      rw [hadd] at hres
      have hL1 : L1.length ≤ max 1 k ∧ ∀ x ∈ L1, x.1 < 2 ^ k ∧ (encNat x.2).length ≤ B := by
        rw [addEq_eq_ite] at hadd
        split_ifs at hadd with h1
        · cases hadd
          have hle_k : (L ++ [e]).length ≤ k := by
            by_contra hgt
            have hgt' : k < ((L ++ [e]).map (coeffRow k)).length := by
              simp only [List.length_map]; omega
            rw [hasFullRowRank_false_of_gt hgt'] at h1
            cases h1
          refine ⟨hle_k.trans (le_max_right 1 k), fun x hx => ?_⟩
          rcases List.mem_append.1 hx with h | h
          · exact hL x h
          · simp only [List.mem_singleton] at h; subst h; exact he
        · cases hadd; exact ⟨hLlen, hL⟩
      exact ih hL1.1 hL1.2 hrest hres

lemma cpoly_dpTableExec :
    ComputableInPolyTime
      (fun p : (((FlowDAG × List ℕ) × ℕ) × ℕ) × ℕ =>
        dpTableExec p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encFlowDAG (encList encNat)) encUnary) encUnary) encUnary)
      (encList (encPair (encList encUnary) (encList (encPair encNat encNat)))) := by
  let encE := encPair encNat encNat
  let encSt := encPair (encList encUnary) (encList encE)
  let encT := encList encSt
  let encP := encPair (encPair (encPair encFlowDAG (encList encNat)) encUnary) encUnary
  let encIn := encPair encP encUnary
  have hstep : ComputableInPolyTime
      (fun q : ((((FlowDAG × List ℕ) × ℕ) × ℕ) × List (List ℕ × List (ℕ × ℕ))) × ℕ =>
        dpStepExec q.1.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 (q.1.1.1.1.2.getD (q.2 + 1) 0))
      (encPair (encPair encP encT) encUnary) encT :=
    cpoly_dpStepExec.comp
      ((((((fst (encPair encP encT) encUnary).fst'.fst'.fst'.fst').prod
            (fst (encPair encP encT) encUnary).fst'.fst'.snd').prod
          (fst (encPair encP encT) encUnary).fst'.snd').prod
        (fst (encPair encP encT) encUnary).snd').prod
        (listGetDWithInput (fst (encPair encP encT) encUnary).fst'.fst'.fst'.snd'
          (unary_add' (snd (encPair encP encT) encUnary) (const 1)) 0))
  let GoodState (D : FlowDAG) (k : ℕ) (st : List ℕ × List (ℕ × ℕ)) : Prop :=
    st.1.length = k ∧ (∀ a ∈ st.1, a ≤ D.arcs.length) ∧
    st.2.length ≤ max 1 k ∧
    ∀ e ∈ st.2, e.1 < 2 ^ k ∧
      (encNat e.2).length ≤ (encNat D.totalFlowNat).length + (encFlowDAG D).length
  let GoodTable (D : FlowDAG) (k cap : ℕ) (T : List (List ℕ × List (ℕ × ℕ))) : Prop :=
    T.length ≤ cap * cap ∧ ∀ st ∈ T, GoodState D k st
  have htot_pb : PolyBounded (fun p : (((FlowDAG × List ℕ) × ℕ) × ℕ) × ℕ => (encIn p).length)
      (fun p => (encNat p.1.1.1.1.totalFlowNat).length) :=
    (computableInPolyTime_FlowDAG_totalFlowNat.comp
      (fst encP encUnary).fst'.fst'.fst').polyBounded_length
  have hsize : PolyBounded (fun p : (((FlowDAG × List ℕ) × ℕ) × ℕ) × ℕ => (encIn p).length)
      (fun p =>
        let L := (encIn p).length
        let B := (encNat p.1.1.1.1.totalFlowNat).length + L
        (L * L) * (2 * (2 * (L * (2 * L + 1)) + 1 + (L + 1) * (2 * (2 * L + 1 + B) + 1)) + 1)) := by
    have hL : PolyBounded (fun p : (((FlowDAG × List ℕ) × ℕ) × ℕ) × ℕ => (encIn p).length)
        (fun p => (encIn p).length) := PolyBounded.self
    have hB : PolyBounded (fun p : (((FlowDAG × List ℕ) × ℕ) × ℕ) × ℕ => (encIn p).length)
        (fun p => (encNat p.1.1.1.1.totalFlowNat).length + (encIn p).length) := htot_pb.add hL
    have h2 : PolyBounded (fun p : (((FlowDAG × List ℕ) × ℕ) × ℕ) × ℕ => (encIn p).length)
        (fun _ => 2) := PolyBounded.const 2
    have h1 : PolyBounded (fun p : (((FlowDAG × List ℕ) × ℕ) × ℕ) × ℕ => (encIn p).length)
        (fun _ => 1) := PolyBounded.const 1
    exact (hL.mul hL).mul
      ((h2.mul
        (((h2.mul (hL.mul ((h2.mul hL).add h1))).add h1).add
          ((hL.add h1).mul ((h2.mul (((h2.mul hL).add h1).add hB)).add h1)))).add h1)
  have hlist : ComputableInPolyTime
      (fun p : (((FlowDAG × List ℕ) × ℕ) × ℕ) × ℕ => List.range p.2)
      encIn (encList encUnary) := range.comp (snd encP encUnary)
  have hinit : ComputableInPolyTime
      (fun p : (((FlowDAG × List ℕ) × ℕ) × ℕ) × ℕ => dpInitExec p.1.1.1.1 p.1.1.2 p.1.2)
      encIn encT :=
    cpoly_dpInitExec.comp
      ((((fst encP encUnary).fst'.fst'.fst').prod (fst encP encUnary).fst'.snd').prod
        (fst encP encUnary).snd')
  exact ((foldlWith_spec (encA := encUnary) (encL := encList encUnary) (encB := encT)
    (par := Prod.fst) (list := fun p => List.range p.2)
    (init := fun p => dpInitExec p.1.1.1.1 p.1.1.2 p.1.2)
    (step := fun par T idx => dpStepExec par.1.1.1 par.1.2 par.2 T (par.1.1.2.getD (idx + 1) 0))
    (fst encP encUnary) hlist hinit
    hstep
    (fun p _ T => GoodTable p.1.1.1.1 p.1.1.2 p.1.2 T)
    (fun p => by
      set D := p.1.1.1.1; set k := p.1.1.2; set cap := p.1.2
      rw [dpInitExec_eq_ite]; dsimp only
      split_ifs
      · exact ⟨by simp, fun _ h => by cases h⟩
      · refine ⟨List.length_take_le _ _, fun st hst => ?_⟩
        have hm := (List.eraseDupsBy_sublist _).subset (List.mem_of_mem_take hst)
        simp only [List.mem_flatMap] at hm
        obtain ⟨g, hg, hst'⟩ := hm
        split_ifs at hst'
        · have hglen : g.length = k ∧ ∀ a ∈ g, a ≤ D.arcs.length := by
            have hgen : ∀ d (t : List ℕ), t ∈ allTuples
                ((List.range D.arcs.length).filter fun a =>
                  (D.arcs.getD a ((0, 0), 0)).1.1 == D.source) d cap →
                t.length = d ∧ ∀ a ∈ t, a ≤ D.arcs.length := by
              intro d; induction d with
              | zero =>
                intro t ht
                rw [allTuples_zero, List.mem_singleton] at ht
                subst ht; simp
              | succ d ih =>
                intro t ht
                rw [allTuples_succ] at ht
                have ht' := List.mem_of_mem_take ht
                simp only [List.mem_flatMap, List.mem_map] at ht'
                obtain ⟨t', ht', a, ha, rfl⟩ := ht'
                obtain ⟨ht'l, ht'a⟩ := ih t' ht'
                have ha_lt : a < D.arcs.length := List.mem_range.1 (List.mem_filter.1 ha).1
                refine ⟨by simp [ht'l], fun x hx => ?_⟩
                rcases List.mem_append.1 hx with h1 | h2
                · exact ht'a x h1
                · simp only [List.mem_singleton] at h2; subst h2; omega
            exact hgen k g hg
          cases hres : addEqs k cap [(2 ^ k - 1, D.totalFlowNat)] _ with
          | none => rw [hres] at hst'; simp at hst'
          | some L =>
            rw [hres] at hst'; simp only [List.mem_singleton] at hst'; subst hst'
            have hgood := addEqs_good (B := (encNat D.totalFlowNat).length + (encFlowDAG D).length)
              (by simp)
              (fun e he => by
                simp only [List.mem_singleton] at he; subst he
                exact ⟨Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos, Nat.le_add_right _ _⟩)
              (fun e he => by
                obtain ⟨a, _, rfl⟩ := List.mem_map.1 he
                refine ⟨maskOfList_lt_two_pow fun j hj =>
                  List.mem_range.1 (List.mem_filter.1 hj).1, ?_⟩
                exact length_encNat_arc_snd_le.trans (Nat.le_add_left _ _))
              hres
            exact ⟨hglen.1, hglen.2, hgood.1, hgood.2⟩
        · simp at hst')
    (fun p _ T idx _ ⟨_, hTall⟩ => by
      set D := p.1.1.1.1; set k := p.1.1.2; set cap := p.1.2
      rw [dpStepExec_eq_ite]; dsimp only
      split_ifs
      · exact ⟨by simp, fun _ h => by cases h⟩
      · refine ⟨List.length_take_le _ _, fun st' hst' => ?_⟩
        have hm := (List.eraseDupsBy_sublist _).subset (List.mem_of_mem_take hst')
        simp only [List.mem_flatMap] at hm
        obtain ⟨st, hstT, assign, hass, hst''⟩ := hm
        obtain ⟨hgl, hga, hLl, hLa⟩ := hTall st hstT
        have hass_le : ∀ a ∈ assign, a ≤ D.arcs.length := by
          have hgen : ∀ d (t : List ℕ), t ∈ allTuples
              ((List.range D.arcs.length).filter fun a =>
                (D.arcs.getD a ((0, 0), 0)).1.1 == p.1.1.1.2.getD (idx + 1) 0) d cap →
              ∀ a ∈ t, a ≤ D.arcs.length := by
            intro d; induction d with
            | zero =>
              intro t ht
              rw [allTuples_zero, List.mem_singleton] at ht
              subst ht; simp
            | succ d ih =>
              intro t ht
              rw [allTuples_succ] at ht
              have ht' := List.mem_of_mem_take ht
              simp only [List.mem_flatMap, List.mem_map] at ht'
              obtain ⟨t', ht', a, ha, rfl⟩ := ht'
              have ha_lt : a < D.arcs.length := List.mem_range.1 (List.mem_filter.1 ha).1
              intro x hx
              rcases List.mem_append.1 hx with h1 | h2
              · exact ih t' ht' x h1
              · simp only [List.mem_singleton] at h2; subst h2; omega
          exact hgen _ assign hass
        split_ifs at hst''
        · cases hres : addEqs k cap st.2 _ with
          | none => rw [hres] at hst''; simp at hst''
          | some L' =>
            rw [hres] at hst''; simp only [List.mem_singleton] at hst''; subst hst''
            set enterIdx := (List.range k).filter fun j =>
              ((List.range D.arcs.length).filter fun a =>
                (D.arcs.getD a ((0, 0), 0)).1.2 ==
                  p.1.1.1.2.getD (idx + 1) 0).contains (st.1.getD j D.arcs.length)
            have hg'a : ∀ a ∈ (List.range k).map (fun j =>
                if enterIdx.contains j then assign.getD (enterIdx.idxOf j) 0
                else st.1.getD j 0), a ≤ D.arcs.length := by
              intro a ha
              obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
              split_ifs
              · by_cases hi : enterIdx.idxOf j < assign.length
                · rw [List.getD_eq_getElem _ _ hi]; exact hass_le _ (List.getElem_mem hi)
                · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
              · by_cases hi : j < st.1.length
                · rw [List.getD_eq_getElem _ _ hi]; exact hga _ (List.getElem_mem hi)
                · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
            have hgood := addEqs_good (B := (encNat D.totalFlowNat).length + (encFlowDAG D).length)
              hLl hLa
              (fun e he => by
                obtain ⟨a, _, rfl⟩ := List.mem_map.1 he
                refine ⟨maskOfList_lt_two_pow fun j hj =>
                  List.mem_range.1 (List.mem_filter.1 hj).1, ?_⟩
                exact length_encNat_arc_snd_le.trans (Nat.le_add_left _ _))
              hres
            exact ⟨by simp, hg'a, hgood.1, hgood.2⟩
        · simp at hst'')
    hsize
    (fun p _ T _ ⟨hTlen, hTall⟩ => by
      set D := p.1.1.1.1; set k := p.1.1.2; set cap := p.1.2
      set L := (encIn p).length
      have hD_le : (encFlowDAG D).length ≤ L :=
        (length_le_encPair_left encFlowDAG (encList encNat) p.1.1.1).trans
          ((length_le_encPair_left (encPair encFlowDAG (encList encNat)) encUnary p.1.1).trans
            ((length_le_encPair_left _ encUnary p.1).trans
              (length_le_encPair_left encP encUnary p)))
      have hk_le : k ≤ L := by
        have h1 :=
          (length_le_encPair_right (encPair encFlowDAG (encList encNat)) encUnary p.1.1).trans
            ((length_le_encPair_left _ encUnary p.1).trans
              (length_le_encPair_left encP encUnary p))
        simp only [encUnary_apply, List.length_replicate] at h1
        exact h1
      have hcap_le : cap ≤ L := by
        have h1 := (length_le_encPair_right _ encUnary p.1).trans
          (length_le_encPair_left encP encUnary p)
        simp only [encUnary_apply, List.length_replicate] at h1
        exact h1
      have harcs_le : D.arcs.length ≤ L := (length_arcs_le_encFlowDAG D).trans hD_le
      set B := (encNat D.totalFlowNat).length + L
      refine (length_encList_le encSt T
        (b := 2 * (L * (2 * L + 1)) + 1 + (L + 1) * (2 * (2 * L + 1 + B) + 1))
        fun st hst => ?_).trans
        (Nat.mul_le_mul (hTlen.trans (Nat.mul_le_mul hcap_le hcap_le)) le_rfl)
      obtain ⟨hgl, hga, hLl, hLa⟩ := hTall st hst
      have hg_sz : (encList encUnary st.1).length ≤ L * (2 * L + 1) := by
        refine (length_encList_le encUnary st.1 (b := L) fun a ha => ?_).trans
          (Nat.mul_le_mul (by omega) le_rfl)
        have := hga a ha
        simp only [encUnary_apply, List.length_replicate]
        omega
      have hL_sz : (encList encE st.2).length ≤ (L + 1) * (2 * (2 * L + 1 + B) + 1) := by
        refine (length_encList_le encE st.2 (b := 2 * L + 1 + B) fun e he => ?_).trans
          (Nat.mul_le_mul (by omega) le_rfl)
        obtain ⟨he1, he2⟩ := hLa e he
        rw [length_encPair]
        have h1 := (length_encNat_lt_two_pow he1).trans hk_le
        have h2 : (encNat e.2).length ≤ B := he2.trans (Nat.add_le_add_left hD_le _)
        omega
      rw [length_encPair]
      omega)).1).of_enc_eq fun _ => rfl

end Papers.arxiv_1706_07851
