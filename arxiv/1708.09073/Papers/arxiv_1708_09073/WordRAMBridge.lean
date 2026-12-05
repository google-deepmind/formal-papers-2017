module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arlen Cox, Jason Leasure, "Model Checking
   Regular Language Constraints", arXiv:1708.09073, https://arxiv.org/abs/1708.09073. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1708_09073.WordRAMThompson
public import Papers.arxiv_1708_09073.WordRAMElimEps
public import Papers.arxiv_1708_09073.WordRAMEmit
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Algebraic RPN Bridges, Word-RAM Setup, and Atomic Token Handlers

This module supplies the algebraic RPN equivalence lemmas bridging `smtToTsFin d φ` with the
streaming Word-RAM output emitters (`formulaToRPN_bfaToTs_prop`, `formulaToRPN_smtToBfa_trans`,
`formulaToRPN_smtToTsFin_trans`), the initialization routine `setupCode`, and the atomic token
handlers (`stepZeroCode`, `stepEpsCode`, `stepCharCode`, `stepAndCode`, `stepOrCode`,
`stepNotCode`) for **Theorem 1 (`polynomial_time_encoding`)** of Cox and Leasure, *Model Checking
Regular Language Constraints* (`arXiv:1708.09073`).

## Main definitions

* `Papers.arxiv_1708_09073.smtNfaTrans`: block-diagonal transition matrix matching `smtToBfa`.
* `Papers.arxiv_1708_09073.NTransZeroFrom`: zero-initialized suffix invariant for `nfaTrans`.
* `Papers.arxiv_1708_09073.setupCode`, `Papers.arxiv_1708_09073.stepZeroCode`,
  `Papers.arxiv_1708_09073.stepEpsCode`, `Papers.arxiv_1708_09073.stepCharCode`,
  `Papers.arxiv_1708_09073.stepAndCode`, `Papers.arxiv_1708_09073.stepOrCode`,
  `Papers.arxiv_1708_09073.stepNotCode`.

## Main results

* `Papers.arxiv_1708_09073.formulaToRPN_bfaToTs_prop`,
  `Papers.arxiv_1708_09073.formulaToRPN_smtToTsFin_trans`.
* `Papers.arxiv_1708_09073.exec_setup`, `Papers.arxiv_1708_09073.exec_stepZero`,
  `Papers.arxiv_1708_09073.exec_stepEps`, `Papers.arxiv_1708_09073.exec_stepChar`,
  `Papers.arxiv_1708_09073.exec_stepAnd`, `Papers.arxiv_1708_09073.exec_stepOr`,
  `Papers.arxiv_1708_09073.exec_stepNot`.
-/

public section

namespace Papers.arxiv_1708_09073

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.WordRAM

/-! ### Algebraic RPN Bridge Lemmas -/

/-- Shifting input tokens commutes with `rpnOrChain`. -/
theorem rpnShift_rpnOrChain (off : ℕ) (ls : List (List ℕ)) :
    rpnShift off (rpnOrChain ls) = rpnOrChain (ls.map (rpnShift off)) := by
  cases ls with
  | nil => simp [rpnOrChain_nil, rpnShift_cons, rpnShift_nil]
  | cons a t =>
    simp only [rpnOrChain_cons, List.map_cons, rpnShift_append]
    congr 1
    induction t with
    | nil => rfl
    | cons b rest ih =>
      rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, rpnShift_append, ih,
        rpnShift_append]
      rfl

/-- Length of `formulaToRPN (smtToBfa φ).init` is at most `6 * φ.size`. -/
theorem formulaToRPN_smtToBfa_init_length_le {d : ℕ} (φ : SingleSmtFormula (Fin d)) :
    (formulaToRPN (smtToBfa φ).init).length ≤ 6 * φ.size := by
  induction φ with
  | mem r =>
    have h1 := formulaToRPN_orChain
      (((List.finRange (reToFinNFA r).stateCount).filter
        fun q => (reToFinNFA r).start q).map Formula.input)
    have hlen : (formulaToRPN (smtToBfa (.mem r)).init).length =
        (rpnOrChain ((((List.finRange (reToFinNFA r).stateCount).filter
          fun q => (reToFinNFA r).start q).map Formula.input).map formulaToRPN)).length :=
      congrArg List.length h1
    rw [hlen]
    have hle := rpnOrChain_length_le_of_le (B := 1)
      (ls := ((((List.finRange (reToFinNFA r).stateCount).filter
        fun q => (reToFinNFA r).start q).map Formula.input).map formulaToRPN)) (by
      intro x hx
      rw [List.mem_map] at hx; rcases hx with ⟨F, hF, rfl⟩
      rw [List.mem_map] at hF; rcases hF with ⟨q, _, rfl⟩
      simp [formulaToRPN_input])
    have hflt : ((List.finRange (reToFinNFA r).stateCount).filter
        fun q => (reToFinNFA r).start q).length ≤ (reToFinNFA r).stateCount :=
      (List.length_filter_le _ _).trans (by simp)
    have hsc := reToFinNFA_stateCount_le r
    simp only [List.length_map] at hle
    change _ ≤ 6 * (1 + regexSize r)
    omega
  | and φ ψ ih₁ ih₂ =>
    change (formulaToRPN ((smtToBfa φ).init.rename (Fin.castAdd (smtToBfa ψ).stateCount)) ++
      formulaToRPN ((smtToBfa ψ).init.rename (Fin.natAdd (smtToBfa φ).stateCount)) ++ [3]).length
      ≤ 6 * (1 + φ.size + ψ.size)
    rw [formulaToRPN_rename_castAdd, formulaToRPN_rename_natAdd]
    simp only [rpnShift_length, List.length_append, List.length_singleton]
    omega
  | or φ ψ ih₁ ih₂ =>
    change (formulaToRPN ((smtToBfa φ).init.rename (Fin.castAdd (smtToBfa ψ).stateCount)) ++
      formulaToRPN ((smtToBfa ψ).init.rename (Fin.natAdd (smtToBfa φ).stateCount)) ++ [4]).length
      ≤ 6 * (1 + φ.size + ψ.size)
    rw [formulaToRPN_rename_castAdd, formulaToRPN_rename_natAdd]
    simp only [rpnShift_length, List.length_append, List.length_singleton]
    omega
  | not φ ih =>
    change (formulaToRPN (smtToBfa φ).init ++ [2]).length ≤ 6 * (1 + φ.size)
    simp only [List.length_append, List.length_singleton]
    omega

/-- RPN encoding of the safety property formula of `bfaToTs` over `Fin d`. -/
theorem formulaToRPN_bfaToTs_prop (d : ℕ) (B : BFA (Fin d)) (acc : ℕ → Bool)
    (hacc : ∀ q : Fin B.stateCount, acc q.val = B.final q) :
    formulaToRPN (bfaToTs (List.finRange d) (Nat.clog 2 d) (finToBits d) B).prop =
      rpnOrChain ((List.range B.stateCount).map fun q =>
        if acc q then [5 + q, 2] else [5 + q]) := by
  change formulaToRPN (orChain ((List.finRange B.stateCount).map fun q =>
      if B.final q then (Formula.input q).not else Formula.input q)) = _
  rw [formulaToRPN_orChain, List.map_map]
  congr 1
  have h1 : ((List.finRange B.stateCount).map (formulaToRPN ∘ fun q : Fin B.stateCount =>
      if B.final q then (Formula.input q).not else Formula.input q)) =
      (List.finRange B.stateCount).map (fun q : Fin B.stateCount =>
        if acc q.val then [5 + q.val, 2] else [5 + q.val]) := by
    apply List.map_congr_left
    intro q _
    simp only [Function.comp_apply, hacc q]
    cases B.final q <;> simp [formulaToRPN_not, formulaToRPN_input]
  rw [h1]
  exact map_finRange_eq_map_range B.stateCount (fun q => if acc q then [5 + q, 2] else [5 + q])

/-- Block-diagonal transition bit-matrix corresponding to `smtToBfa φ`, matching the entries
written into `nfaTrans` by the Word-RAM compiler. -/
@[expose] def smtNfaTrans (d : ℕ) : SingleSmtFormula (Fin d) → ℕ → ℕ → ℕ → Bool
  | .mem r, q, a, q' =>
    if hq : q < (reToFinNFA r).stateCount then
      if ha : a < d then
        if hq' : q' < (reToFinNFA r).stateCount then
          (reToFinNFA r).step ⟨q, hq⟩ ⟨a, ha⟩ ⟨q', hq'⟩
        else false
      else false
    else false
  | .and φ ψ, q, a, q' =>
    let m₁ := (smtToBfa φ).stateCount
    if q < m₁ then
      if q' < m₁ then smtNfaTrans d φ q a q' else false
    else
      if m₁ ≤ q' then smtNfaTrans d ψ (q - m₁) a (q' - m₁) else false
  | .or φ ψ, q, a, q' =>
    let m₁ := (smtToBfa φ).stateCount
    if q < m₁ then
      if q' < m₁ then smtNfaTrans d φ q a q' else false
    else
      if m₁ ≤ q' then smtNfaTrans d ψ (q - m₁) a (q' - m₁) else false
  | .not φ, q, a, q' => smtNfaTrans d φ q a q'

/-- `smtNfaTrans` on a single membership atom. -/
theorem smtNfaTrans_mem (d : ℕ) (r : RegularExpression (Fin d)) (q a q' : ℕ) :
    smtNfaTrans d (.mem r) q a q' =
      if hq : q < (reToFinNFA r).stateCount then
        if ha : a < d then
          if hq' : q' < (reToFinNFA r).stateCount then
            (reToFinNFA r).step ⟨q, hq⟩ ⟨a, ha⟩ ⟨q', hq'⟩
          else false
        else false
      else false := rfl

/-- `smtNfaTrans` on a conjunction. -/
theorem smtNfaTrans_and (d : ℕ) (φ ψ : SingleSmtFormula (Fin d)) (q a q' : ℕ) :
    smtNfaTrans d (.and φ ψ) q a q' =
      let m₁ := (smtToBfa φ).stateCount
      if q < m₁ then
        if q' < m₁ then smtNfaTrans d φ q a q' else false
      else
        if m₁ ≤ q' then smtNfaTrans d ψ (q - m₁) a (q' - m₁) else false := rfl

/-- `smtNfaTrans` on a disjunction. -/
theorem smtNfaTrans_or (d : ℕ) (φ ψ : SingleSmtFormula (Fin d)) (q a q' : ℕ) :
    smtNfaTrans d (.or φ ψ) q a q' =
      let m₁ := (smtToBfa φ).stateCount
      if q < m₁ then
        if q' < m₁ then smtNfaTrans d φ q a q' else false
      else
        if m₁ ≤ q' then smtNfaTrans d ψ (q - m₁) a (q' - m₁) else false := rfl

/-- `smtNfaTrans` on a negation. -/
@[simp] theorem smtNfaTrans_not (d : ℕ) (φ : SingleSmtFormula (Fin d)) (q a q' : ℕ) :
    smtNfaTrans d (.not φ) q a q' = smtNfaTrans d φ q a q' := rfl

private theorem range_add_filter_lt {m₁ m₂ : ℕ} (p : ℕ → Bool)
    (hp : ∀ x, m₁ ≤ x → p x = false) :
    (List.range (m₁ + m₂)).filter p = (List.range m₁).filter p := by
  rw [List.range_add, List.filter_append]
  have hnil : ((List.range m₂).map (m₁ + ·)).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨y, _, rfl⟩
    simp [hp (m₁ + y) (by omega)]
  rw [hnil, List.append_nil]

private theorem range_add_filter_ge {m₁ m₂ : ℕ} (p : ℕ → Bool)
    (hp : ∀ x, x < m₁ → p x = false) :
    (List.range (m₁ + m₂)).filter p =
      ((List.range m₂).filter fun j => p (m₁ + j)).map (m₁ + ·) := by
  rw [List.range_add, List.filter_append]
  have hnil : (List.range m₁).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [List.mem_range] at hx
    simp [hp x hx]
  rw [hnil, List.nil_append, List.filter_map]
  rfl

/-- Every per-state transition formula of `smtToBfa φ` encodes in RPN as the `rpnOrChain` over
its row in `smtNfaTrans d φ`. -/
theorem formulaToRPN_smtToBfa_trans {d : ℕ} (φ : SingleSmtFormula (Fin d))
    (q : Fin (smtToBfa φ).stateCount) (a : Fin d) :
    formulaToRPN ((smtToBfa φ).trans q a) =
      rpnOrChain (((List.range (smtToBfa φ).stateCount).filter
        fun q' => smtNfaTrans d φ q.val a.val q').map fun q' => [5 + q']) := by
  induction φ with
  | mem r =>
    have hq : q.val < (reToFinNFA r).stateCount := q.isLt
    change formulaToRPN (orChain (((List.finRange (reToFinNFA r).stateCount).filter
        fun q' => (reToFinNFA r).step q a q').map Formula.input)) = _
    rw [formulaToRPN_orChain, List.map_map]
    congr 1
    have h1 : (((List.finRange (reToFinNFA r).stateCount).filter
        fun q' => (reToFinNFA r).step q a q').map (formulaToRPN ∘ Formula.input)) =
        (((List.finRange (reToFinNFA r).stateCount).filter
          fun q' => smtNfaTrans d (.mem r) q.val a.val q'.val).map fun q' => [5 + q'.val]) := by
      have hf : (fun q' : Fin (reToFinNFA r).stateCount => (reToFinNFA r).step q a q') =
          (fun q' : Fin (reToFinNFA r).stateCount =>
            smtNfaTrans d (.mem r) q.val a.val q'.val) := by
        funext q'
        simp only [smtNfaTrans, hq, a.isLt, q'.isLt, ↓reduceDIte]
        rfl
      rw [hf]
      apply List.map_congr_left
      intro q' _; rfl
    rw [h1]
    exact map_filter_finRange_eq (reToFinNFA r).stateCount
      (fun q' => smtNfaTrans d (.mem r) q.val a.val q') (fun q' => [5 + q'])
  | and φ ψ ih₁ ih₂ =>
    let m₁ := (smtToBfa φ).stateCount
    let m₂ := (smtToBfa ψ).stateCount
    refine Fin.addCases (motive := fun q : Fin (m₁ + m₂) =>
      formulaToRPN ((smtToBfa (.and φ ψ)).trans q a) =
        rpnOrChain (((List.range (m₁ + m₂)).filter
          fun q' => smtNfaTrans d (.and φ ψ) q.val a.val q').map fun q' => [5 + q'])) ?_ ?_ q
    · intro q₁
      change formulaToRPN (Fin.addCases
        (fun i => ((smtToBfa φ).trans i a).rename (Fin.castAdd m₂))
        (fun j => ((smtToBfa ψ).trans j a).rename (Fin.natAdd m₁))
        (Fin.castAdd m₂ q₁)) = _
      rw [Fin.addCases_left, formulaToRPN_rename_castAdd, ih₁ q₁]
      congr 1
      have hflt : (List.range (m₁ + m₂)).filter
          (fun q' => smtNfaTrans d (.and φ ψ) q₁.val a.val q') =
          (List.range m₁).filter (fun q' => smtNfaTrans d φ q₁.val a.val q') := by
        rw [range_add_filter_lt _ (fun x hx => by
          simp [smtNfaTrans, m₁, q₁.isLt, Nat.not_lt.mpr hx])]
        apply List.filter_congr
        intro x hx
        rw [List.mem_range] at hx
        simp [smtNfaTrans, m₁, q₁.isLt, hx]
      simp only [Fin.val_castAdd, hflt]
      rfl
    · intro q₂
      change formulaToRPN (Fin.addCases
        (fun i => ((smtToBfa φ).trans i a).rename (Fin.castAdd m₂))
        (fun j => ((smtToBfa ψ).trans j a).rename (Fin.natAdd m₁))
        (Fin.natAdd m₁ q₂)) = _
      rw [Fin.addCases_right, formulaToRPN_rename_natAdd, ih₂ q₂, rpnShift_rpnOrChain]
      congr 1
      have hflt : (List.range (m₁ + m₂)).filter
          (fun q' => smtNfaTrans d (.and φ ψ) (m₁ + q₂.val) a.val q') =
          ((List.range m₂).filter (fun j => smtNfaTrans d ψ q₂.val a.val j)).map (m₁ + ·) := by
        rw [range_add_filter_ge _ (fun x hx => by
          simp [smtNfaTrans, m₁, Nat.not_lt.mpr (Nat.le_add_right m₁ q₂.val),
            Nat.not_le.mpr hx])]
        congr 1
        apply List.filter_congr
        intro j _
        simp [smtNfaTrans, m₁, Nat.not_lt.mpr (Nat.le_add_right m₁ q₂.val)]
      simp only [Fin.val_natAdd, hflt, List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, rpnShift_cons, rpnShift_nil]
      have hlt : ¬ (5 + j < 5) := by omega
      simp only [hlt, ↓reduceIte]
      congr 1; omega
  | or φ ψ ih₁ ih₂ =>
    let m₁ := (smtToBfa φ).stateCount
    let m₂ := (smtToBfa ψ).stateCount
    refine Fin.addCases (motive := fun q : Fin (m₁ + m₂) =>
      formulaToRPN ((smtToBfa (.or φ ψ)).trans q a) =
        rpnOrChain (((List.range (m₁ + m₂)).filter
          fun q' => smtNfaTrans d (.or φ ψ) q.val a.val q').map fun q' => [5 + q'])) ?_ ?_ q
    · intro q₁
      change formulaToRPN (Fin.addCases
        (fun i => ((smtToBfa φ).trans i a).rename (Fin.castAdd m₂))
        (fun j => ((smtToBfa ψ).trans j a).rename (Fin.natAdd m₁))
        (Fin.castAdd m₂ q₁)) = _
      rw [Fin.addCases_left, formulaToRPN_rename_castAdd, ih₁ q₁]
      congr 1
      have hflt : (List.range (m₁ + m₂)).filter
          (fun q' => smtNfaTrans d (.or φ ψ) q₁.val a.val q') =
          (List.range m₁).filter (fun q' => smtNfaTrans d φ q₁.val a.val q') := by
        rw [range_add_filter_lt _ (fun x hx => by
          simp [smtNfaTrans, m₁, q₁.isLt, Nat.not_lt.mpr hx])]
        apply List.filter_congr
        intro x hx
        rw [List.mem_range] at hx
        simp [smtNfaTrans, m₁, q₁.isLt, hx]
      simp only [Fin.val_castAdd, hflt]
      rfl
    · intro q₂
      change formulaToRPN (Fin.addCases
        (fun i => ((smtToBfa φ).trans i a).rename (Fin.castAdd m₂))
        (fun j => ((smtToBfa ψ).trans j a).rename (Fin.natAdd m₁))
        (Fin.natAdd m₁ q₂)) = _
      rw [Fin.addCases_right, formulaToRPN_rename_natAdd, ih₂ q₂, rpnShift_rpnOrChain]
      congr 1
      have hflt : (List.range (m₁ + m₂)).filter
          (fun q' => smtNfaTrans d (.or φ ψ) (m₁ + q₂.val) a.val q') =
          ((List.range m₂).filter (fun j => smtNfaTrans d ψ q₂.val a.val j)).map (m₁ + ·) := by
        rw [range_add_filter_ge _ (fun x hx => by
          simp [smtNfaTrans, m₁, Nat.not_lt.mpr (Nat.le_add_right m₁ q₂.val),
            Nat.not_le.mpr hx])]
        congr 1
        apply List.filter_congr
        intro j _
        simp [smtNfaTrans, m₁, Nat.not_lt.mpr (Nat.le_add_right m₁ q₂.val)]
      simp only [Fin.val_natAdd, hflt, List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, rpnShift_cons, rpnShift_nil]
      have hlt : ¬ (5 + j < 5) := by omega
      simp only [hlt, ↓reduceIte]
      congr 1; omega
  | not φ ih => exact ih q

/-- RPN encoding of `(smtToTsFin d φ).trans` equals `transRPN d (smtToBfa φ).stateCount
(smtNfaTrans d φ)`. -/
theorem formulaToRPN_smtToTsFin_trans (d : ℕ) (φ : SingleSmtFormula (Fin d)) :
    formulaToRPN (smtToTsFin d φ).trans =
      transRPN d (smtToBfa φ).stateCount (smtNfaTrans d φ) := by
  let M := (smtToBfa φ).stateCount
  let k := Nat.clog 2 d
  change formulaToRPN (andChain ((List.finRange M).map fun q : Fin M =>
      formulaIff (Formula.input (currStateIdx M k q))
        (orChain ((List.finRange d).map fun a =>
          (symEqFormula M k (finToBits d) a).and
            (((smtToBfa φ).trans q a).rename (nextStateIdx M k)))))) = _
  rw [formulaToRPN_andChain, List.map_map, transRPN_eq_andChain]
  congr 1
  have h1 : (List.finRange M).map (formulaToRPN ∘ fun q : Fin M =>
      formulaIff (Formula.input (currStateIdx M k q))
        (orChain ((List.finRange d).map fun a =>
          (symEqFormula M k (finToBits d) a).and
            (((smtToBfa φ).trans q a).rename (nextStateIdx M k))))) =
      (List.finRange M).map fun q : Fin M =>
        rpnFormulaIff [5 + q.val] (transRhsRPN d M q.val (smtNfaTrans d φ)) := by
    apply List.map_congr_left
    intro q _
    simp only [Function.comp_apply, formulaToRPN_formulaIff]
    congr 1
    · simp only [formulaToRPN_orChain, List.map_map, transRhsRPN_eq_orChain]
      congr 1
      have h2 : (List.finRange d).map (formulaToRPN ∘ fun a : Fin d =>
          (symEqFormula M k (finToBits d) a).and
            (((smtToBfa φ).trans q a).rename (nextStateIdx M k))) =
          (List.finRange d).map fun a : Fin d =>
            rpnSymEq M k a.val ++
              rpnOrChain (((List.range M).filter fun q' =>
                smtNfaTrans d φ q.val a.val q').map fun q' => [5 + (M + k + q')]) ++ [3] := by
        apply List.map_congr_left
        intro a _
        change formulaToRPN (symEqFormula M k (finToBits d) a) ++
          formulaToRPN (((smtToBfa φ).trans q a).rename (nextStateIdx M k)) ++ [3] = _
        rw [formulaToRPN_symEqFormula, formulaToRPN_rename_val _ (M + k)
          (fun i => by rw [nextStateIdx_val, Nat.add_comm]),
          formulaToRPN_smtToBfa_trans φ q a, rpnShift_rpnOrChain, List.map_map]
        congr 2
        congr 1
        apply List.map_congr_left
        intro q' _
        simp only [Function.comp_apply, rpnShift_cons, rpnShift_nil]
        have hlt : ¬ (5 + q' < 5) := by omega
        simp only [hlt, ↓reduceIte]
        congr 1; omega
      rw [h2]
      exact map_finRange_eq_map_range d fun a =>
        rpnSymEq M k a ++
          rpnOrChain (((List.range M).filter fun q' =>
            smtNfaTrans d φ q.val a q').map fun q' => [5 + (M + k + q')]) ++ [3]
  rw [h1]
  exact map_finRange_eq_map_range M fun q =>
    rpnFormulaIff [5 + q] (transRhsRPN d M q (smtNfaTrans d φ))

/-- Unallocated `nfaTrans` rows/columns `≥ nextSt` are all zero. -/
@[expose] def NTransZeroFrom (d L nextSt : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ u a v, u < stride L → a < d → v < stride L → (nextSt ≤ u ∨ nextSt ≤ v) →
    mem (baseNTrans d L + (u * d + a) * stride L + v) = 0

/-! ### Setup Routine and Per-Token Word-RAM Programs -/

/-- Word-RAM initialization routine computing all fixed-stride base addresses in registers `0..15`
from input length `L = mem 0`. -/
def setupCode (d : ℕ) : Code .standard 26 :=
  ram[
    rT1 ← #0;
    rL ← *rT1;
    rS ← rL + rL;
    rT1 ← #1;
    rStkLo ← rL + rT1;
    rStkLen ← rS + rT1;
    rStart ← rStkLen + rL;
    rAcc ← rStart + rS;
    rEps ← rAcc + rS;
    rT2 ← rS * rS;
    rStep ← rEps + rT2;
    rT3 ← #d;
    rT3 ← rS * rT3;
    rT3 ← rT3 * rS;
    rReach ← rStep + rT3;
    rNStart ← rReach + rT2;
    rNTrans ← rNStart + rS;
    rOutBase ← rNTrans + rT3;
    rT1 ← #3;
    rOutPos ← rOutBase + rT1;
    rNextSt ← #0;
    rSp ← #0;
    rIdx ← #0
  ]

/-- Branch handler for token `0` (`RegularExpression.zero`). -/
def stepZeroCode : Code .standard 26 :=
  ram[
    rT1 ← #1;
    rT2 ← rStart + rNextSt;
    *rT2 ← rT1;
    rT2 ← rStkLo + rSp;
    *rT2 ← rNextSt;
    rT2 ← rStkLen + rSp;
    *rT2 ← rT1;
    rNextSt ← rNextSt + rT1;
    rSp ← rSp + rT1
  ]

/-- Branch handler for token `1` (`RegularExpression.epsilon`). -/
def stepEpsCode : Code .standard 26 :=
  ram[
    rT1 ← #1;
    rT2 ← rStart + rNextSt;
    *rT2 ← rT1;
    rT2 ← rAcc + rNextSt;
    *rT2 ← rT1;
    rT2 ← rStkLo + rSp;
    *rT2 ← rNextSt;
    rT2 ← rStkLen + rSp;
    *rT2 ← rT1;
    rNextSt ← rNextSt + rT1;
    rSp ← rSp + rT1
  ]

/-- Branch handler for token `9 + a` (`RegularExpression.char a`), entered with `rT1 = 9 + a`. -/
def stepCharCode (d : ℕ) : Code .standard 26 :=
  ram[
    rT2 ← #9;
    rK ← rT1 - rT2;
    rT1 ← #1;
    rT2 ← rStart + rNextSt;
    *rT2 ← rT1;
    rU ← rNextSt + rT1;
    rT2 ← rAcc + rU;
    *rT2 ← rT1;
    rT2 ← #d;
    rT2 ← rNextSt * rT2;
    rT2 ← rT2 + rK;
    rT2 ← rT2 * rS;
    rT2 ← rT2 + rU;
    rT2 ← rStep + rT2;
    *rT2 ← rT1;
    rT2 ← rStkLo + rSp;
    *rT2 ← rNextSt;
    rT2 ← rStkLen + rSp;
    rT3 ← #2;
    *rT2 ← rT3;
    rNextSt ← rNextSt + rT3;
    rSp ← rSp + rT1
  ]

/-- Branch handler for token `6` (`SingleSmtFormula.and`). -/
def stepAndCode : Code .standard 26 :=
  ram[
    rT1 ← #3;
    *rOutPos ← rT1;
    rT1 ← #1;
    rOutPos ← rOutPos + rT1
  ]

/-- Branch handler for token `7` (`SingleSmtFormula.or`). -/
def stepOrCode : Code .standard 26 :=
  ram[
    rT1 ← #4;
    *rOutPos ← rT1;
    rT1 ← #1;
    rOutPos ← rOutPos + rT1
  ]

/-- Branch handler for token `8` (`SingleSmtFormula.not`). -/
def stepNotCode : Code .standard 26 :=
  ram[
    rT1 ← #2;
    *rOutPos ← rT1;
    rT1 ← #1;
    rOutPos ← rOutPos + rT1
  ]

/-! ### Stack Address Helpers -/

/-- `baseStkLo L + sp < baseStkLen L` for `sp < L`. -/
theorem baseStkLo_lt_baseStkLen {L sp : ℕ} (hsp : sp < L) :
    baseStkLo L + sp < baseStkLen L := by
  rw [baseStkLo_eq_succ, baseStkLen_eq_two_mul_succ]; omega

/-- `baseStkLen L + sp < baseStart L` for `sp < L`. -/
theorem baseStkLen_lt_baseStart {L sp : ℕ} (hsp : sp < L) :
    baseStkLen L + sp < baseStart L := by
  rw [baseStkLen_eq_two_mul_succ, baseStart_eq_three_mul_succ]; omega

/-- `baseStkLo L + sp ≤ maxVal d L` for `sp < L`. -/
theorem addr_stkLo_le {d L sp : ℕ} (hL : 2 ≤ L) (hsp : sp < L) :
    baseStkLo L + sp ≤ maxVal d L := by
  have h1 := addr_start_le (d := d) hL (u := 0) (by rw [stride_eq_two_mul]; omega)
  have h2 := baseStkLo_lt_baseStkLen hsp
  have h3 := baseStkLen_lt_baseStart hsp
  omega

/-- `baseStkLen L + sp ≤ maxVal d L` for `sp < L`. -/
theorem addr_stkLen_le {d L sp : ℕ} (hL : 2 ≤ L) (hsp : sp < L) :
    baseStkLen L + sp ≤ maxVal d L := by
  have h1 := addr_start_le (d := d) hL (u := 0) (by rw [stride_eq_two_mul]; omega)
  have h2 := baseStkLen_lt_baseStart hsp
  omega

/-- `sp + 1 ≤ maxVal d L` for `sp < L`. -/
theorem sp_add_one_le_maxVal {d L sp : ℕ} (hL : 2 ≤ L) (hsp : sp < L) :
    sp + 1 ≤ maxVal d L := by
  have h1 := addr_stkLo_le (d := d) hL hsp
  rw [baseStkLo_eq_succ] at h1; omega

/-! ### Specifications of `setupCode` and Atomic Token Handlers -/

/-- Specification of `setupCode d` starting from `Data.init input` with `L = input.length ≥ 2`. -/
theorem exec_setup {d w : ℕ} {input : List ℕ} (hL : 2 ≤ input.length)
    (hfit : Fits w (maxVal d input.length)) :
    let L := input.length
    ∃ y, ExecWithin w (setupCode d) (Data.init input) y 25 ∧
      RegsOk d L y ∧ y.regs rOutPos = baseOut d L + 3 ∧
      y.regs rNextSt = 0 ∧ y.regs rSp = 0 ∧ y.regs rIdx = 0 ∧
      Block.HoldsList 1 input y.mem ∧
      EpsZeroFrom d L 0 y.mem ∧
      NTransZeroFrom d L 0 y.mem ∧
      y.mem = (Data.init input : Data 26).mem := by
  set L := input.length with hL_def
  have hbo := baseOut_le_maxVal d L hL
  obtain ⟨hS, hlo, hlen, hst, hba, hbe, hbs, hbr, hbn, hbt, hbo_eq⟩ := memLayout_eqs d L
  have hS_pos : 1 ≤ stride L := by omega
  have hmem0 : (Data.init input : Data 26).mem 0 = L := rfl
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by omega)
  have h3fit : Fits w 3 := fits_of_le_200 hfit (by omega)
  have hdfit : Fits w d := fits_of_le_maxVal hfit (by have := d_add_le_maxVal d L; omega)
  have hLL : L + L = stride L := by omega
  have hStkLen_eq : stride L + 1 = baseStkLen L := by omega
  have hStart_eq : baseStkLen L + L = baseStart L := by omega
  have hS_fit : Fits w (L + L) := fits_of_le_maxVal hfit (by omega)
  have hStkLo_fit : Fits w (L + 1) := fits_of_le_maxVal hfit (by omega)
  have hStkLen_fit : Fits w (stride L + 1) := fits_of_le_maxVal hfit (by omega)
  have hStart_fit : Fits w (baseStkLen L + L) := fits_of_le_maxVal hfit (by omega)
  have hAcc_fit : Fits w (baseStart L + stride L) := fits_of_le_maxVal hfit (by omega)
  have hEps_fit : Fits w (baseAcc L + stride L) := fits_of_le_maxVal hfit (by omega)
  have hSS_fit : Fits w (stride L * stride L) := fits_of_le_maxVal hfit (by omega)
  have hStep_fit : Fits w (baseEps L + stride L * stride L) := fits_of_le_maxVal hfit (by omega)
  have hSd_fit : Fits w (stride L * d) := fits_of_le_maxVal hfit (by
    have h1 : stride L * d * 1 ≤ stride L * d * stride L := Nat.mul_le_mul_left _ hS_pos
    omega)
  have hSdS_fit : Fits w (stride L * d * stride L) := fits_of_le_maxVal hfit (by omega)
  have hReach_fit : Fits w (baseStep L + stride L * d * stride L) :=
    fits_of_le_maxVal hfit (by omega)
  have hNStart_fit : Fits w (baseReach d L + stride L * stride L) :=
    fits_of_le_maxVal hfit (by omega)
  have hNTrans_fit : Fits w (baseNStart d L + stride L) := fits_of_le_maxVal hfit (by omega)
  have hOutBase_fit : Fits w (baseNTrans d L + stride L * d * stride L) :=
    fits_of_le_maxVal hfit (by omega)
  have hOutPos_fit : Fits w (baseOut d L + 3) := fits_of_le_maxVal hfit (by omega)
  have hAcc_eq : baseStart L + stride L = baseAcc L := rfl
  have hEps_eq : baseAcc L + stride L = baseEps L := rfl
  have hStep_eq : baseEps L + stride L * stride L = baseStep L := rfl
  have hReach_eq : baseStep L + stride L * d * stride L = baseReach d L := rfl
  have hNStart_eq : baseReach d L + stride L * stride L = baseNStart d L := rfl
  have hNTrans_eq : baseNStart d L + stride L = baseNTrans d L := rfl
  have hOutBase_eq : baseNTrans d L + stride L * d * stride L = baseOut d L := rfl
  have hZeroGt : ∀ a, L < a → (Data.init input : Data 26).mem a = 0 := by
    intro a ha
    cases a with
    | zero => omega
    | succ a' =>
      rw [Data.init_mem_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]
      rfl
  unfold setupCode
  wram_exec [hmem0, h1fit, h3fit, hdfit, hS_fit, hLL, hStkLo_fit, hStkLen_fit, hStkLen_eq,
    hStart_fit, hStart_eq, hAcc_fit, hAcc_eq, hEps_fit, hEps_eq, hSS_fit, hStep_fit, hStep_eq,
    hSd_fit, hSdS_fit, hReach_fit, hReach_eq, hNStart_fit, hNStart_eq, hNTrans_fit, hNTrans_eq,
    hOutBase_fit, hOutBase_eq, hOutPos_fit]
  wram_simp
  refine ⟨⟨by wram_simp, by wram_simp, by wram_simp [baseStkLo_eq_succ], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp⟩,
    Block.holdsList_init input, ?_, ?_⟩
  · refine ⟨fun u _ _ => hZeroGt _ (by omega),
      fun u _ _ => hZeroGt _ (by omega),
      fun u v _ _ _ => hZeroGt _ (by omega),
      fun u a v _ _ _ _ => hZeroGt _ (by omega)⟩
  · intro u a v _ _ _ _
    exact hZeroGt _ (by omega)

private lemma stk_base_bounds {L sp : ℕ} (hspL : sp < L) :
    baseStkLo L + sp < baseStkLen L ∧ baseStkLen L + sp < baseStart L ∧
    baseAcc L = baseStart L + stride L ∧ baseEps L = baseAcc L + stride L ∧
    baseStep L = baseEps L + stride L * stride L :=
  ⟨baseStkLo_lt_baseStkLen hspL, baseStkLen_lt_baseStart hspL, rfl, rfl, rfl⟩

/-- Specification of `stepZeroCode`: allocates `reToFinEpsNFA .zero` at `[lo, lo + 1)` and pushes
`(lo, 1)` onto the regex stack. -/
theorem exec_stepZero {d L w lo sp : ℕ} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hnext : x.regs rNextSt = lo) (hsp : x.regs rSp = sp)
    (hbound : lo + 1 ≤ stride L) (hspL : sp < L)
    (hzero : EpsZeroFrom d L lo x.mem) :
    ∃ y, ExecWithin w stepZeroCode x y 10 ∧
      RegsOk d L y ∧ y.regs rOutPos = x.regs rOutPos ∧
      y.regs rNextSt = lo + 1 ∧ y.regs rSp = sp + 1 ∧ y.regs rIdx = x.regs rIdx ∧
      y.mem (baseStkLo L + sp) = lo ∧ y.mem (baseStkLen L + sp) = 1 ∧
      HoldsEpsInterval d L lo y.mem (reToFinEpsNFA .zero) ∧
      EpsZeroFrom d L (lo + 1) y.mem ∧
      (∀ a, a ≠ baseStart L + lo → a ≠ baseStkLo L + sp → a ≠ baseStkLen L + sp →
        y.mem a = x.mem a) := by
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by omega)
  have hf_st : Fits w (baseStart L + lo) := fits_of_le_maxVal hfit (addr_start_le hL (by omega))
  have hf_sl : Fits w (baseStkLo L + sp) := fits_of_le_maxVal hfit (addr_stkLo_le hL hspL)
  have hf_sn : Fits w (baseStkLen L + sp) := fits_of_le_maxVal hfit (addr_stkLen_le hL hspL)
  have hf_lo1 : Fits w (lo + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL (by omega))
  have hf_sp1 : Fits w (sp + 1) := fits_of_le_maxVal hfit (sp_add_one_le_maxVal hL hspL)
  obtain ⟨hlt1, hlt2, hba, hbe, hbs⟩ := stk_base_bounds hspL
  unfold stepZeroCode
  wram_exec [hregs.hStart, hregs.hStkLo, hregs.hStkLen, hnext, hsp,
    h1fit, hf_st, hf_sl, hf_sn, hf_lo1, hf_sp1]
  have hfr : ∀ a, a ≠ baseStart L + lo → a ≠ baseStkLo L + sp → a ≠ baseStkLen L + sp →
      Function.update (Function.update (Function.update x.mem (baseStart L + lo) 1)
        (baseStkLo L + sp) lo) (baseStkLen L + sp) 1 a = x.mem a := by
    intro a h1 h2 h3
    rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
  refine ⟨hregs.of_preserves (fun r hr => by
      have h1 : r ≠ rNextSt := reg_ne_of_val_lt hr (by decide)
      have h2 : r ≠ rSp := reg_ne_of_val_lt hr (by decide)
      have h3 : r ≠ rT1 := reg_ne_of_val_lt hr (by decide)
      have h4 : r ≠ rT2 := reg_ne_of_val_lt hr (by decide)
      simp [h1, h2, h3, h4]),
    by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by simp only [Data.set_mem, Data.write_mem]
       rw [Function.update_of_ne (by omega), Function.update_self],
    by simp only [Data.set_mem, Data.write_mem]; rw [Function.update_self],
    ?_, ?_, fun a h1 h2 h3 => by simp only [Data.set_mem, Data.write_mem]; exact hfr a h1 h2 h3⟩
  · simp only [Data.set_mem, Data.write_mem]
    have hsc : (reToFinEpsNFA (α := Fin d) .zero).stateCount = 1 := rfl
    refine ⟨hbound, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have hi : i.val = 0 := by omega
      simp only [reToFinEpsNFA_zero_start, hi, Nat.add_zero, Bool.toNat_true]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    · intro i
      have hi : i.val = 0 := by omega
      simp only [reToFinEpsNFA_zero_accept, hi, Nat.add_zero, Bool.toNat_false]
      rw [hfr _ (by omega) (by omega) (by omega)]
      exact hzero.hacc lo le_rfl (by omega)
    · intro i j
      rw [hfr _ (by omega) (by omega) (by omega)]
      exact hzero.heps _ _ (by omega) (by omega) (.inl (by omega))
    · intro i a j
      rw [hfr _ (by omega) (by omega) (by omega)]
      exact hzero.hstep _ _ _ (by omega) a.isLt (by omega) (.inl (by omega))
    · intro u v hu hv h1 _
      exact ⟨by rw [hfr _ (by omega) (by omega) (by omega)]; exact hzero.heps u v hu hv (.inl h1.1),
        by rw [hfr _ (by omega) (by omega) (by omega)]; exact hzero.heps v u hv hu (.inr h1.1)⟩
    · intro u a v hu ha hv h1 _
      exact ⟨by rw [hfr _ (by omega) (by omega) (by omega)]
                exact hzero.hstep u a v hu ha hv (.inl h1.1),
        by rw [hfr _ (by omega) (by omega) (by omega)]
           exact hzero.hstep v a u hv ha hu (.inr h1.1)⟩
  · simp only [Data.set_mem, Data.write_mem]
    refine ⟨fun u hu1 hu2 => by rw [hfr _ (by omega) (by omega) (by omega)]
                                exact hzero.hstart u (by omega) hu2,
      fun u hu1 hu2 => by rw [hfr _ (by omega) (by omega) (by omega)]
                          exact hzero.hacc u (by omega) hu2,
      fun u v hu hv h => by rw [hfr _ (by omega) (by omega) (by omega)]
                            exact hzero.heps u v hu hv (by omega),
      fun u a v hu ha hv h => by rw [hfr _ (by omega) (by omega) (by omega)]
                                 exact hzero.hstep u a v hu ha hv (by omega)⟩

/-- Specification of `stepEpsCode`: allocates `reToFinEpsNFA .epsilon` at `[lo, lo + 1)` and
pushes `(lo, 1)` onto the regex stack. -/
theorem exec_stepEps {d L w lo sp : ℕ} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (hnext : x.regs rNextSt = lo) (hsp : x.regs rSp = sp)
    (hbound : lo + 1 ≤ stride L) (hspL : sp < L)
    (hzero : EpsZeroFrom d L lo x.mem) :
    ∃ y, ExecWithin w stepEpsCode x y 12 ∧
      RegsOk d L y ∧ y.regs rOutPos = x.regs rOutPos ∧
      y.regs rNextSt = lo + 1 ∧ y.regs rSp = sp + 1 ∧ y.regs rIdx = x.regs rIdx ∧
      y.mem (baseStkLo L + sp) = lo ∧ y.mem (baseStkLen L + sp) = 1 ∧
      HoldsEpsInterval d L lo y.mem (reToFinEpsNFA .epsilon) ∧
      EpsZeroFrom d L (lo + 1) y.mem ∧
      (∀ a, a ≠ baseStart L + lo → a ≠ baseAcc L + lo →
        a ≠ baseStkLo L + sp → a ≠ baseStkLen L + sp → y.mem a = x.mem a) := by
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by omega)
  have hf_st : Fits w (baseStart L + lo) := fits_of_le_maxVal hfit (addr_start_le hL (by omega))
  have hf_ac : Fits w (baseAcc L + lo) := fits_of_le_maxVal hfit (addr_acc_le hL (by omega))
  have hf_sl : Fits w (baseStkLo L + sp) := fits_of_le_maxVal hfit (addr_stkLo_le hL hspL)
  have hf_sn : Fits w (baseStkLen L + sp) := fits_of_le_maxVal hfit (addr_stkLen_le hL hspL)
  have hf_lo1 : Fits w (lo + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL (by omega))
  have hf_sp1 : Fits w (sp + 1) := fits_of_le_maxVal hfit (sp_add_one_le_maxVal hL hspL)
  obtain ⟨hlt1, hlt2, hba, hbe, hbs⟩ := stk_base_bounds hspL
  unfold stepEpsCode
  wram_exec [hregs.hStart, hregs.hAcc, hregs.hStkLo, hregs.hStkLen, hnext, hsp,
    h1fit, hf_st, hf_ac, hf_sl, hf_sn, hf_lo1, hf_sp1]
  have hfr : ∀ a, a ≠ baseStart L + lo → a ≠ baseAcc L + lo →
      a ≠ baseStkLo L + sp → a ≠ baseStkLen L + sp →
      Function.update (Function.update (Function.update (Function.update x.mem (baseStart L + lo) 1)
        (baseAcc L + lo) 1) (baseStkLo L + sp) lo) (baseStkLen L + sp) 1 a = x.mem a := by
    intro a h1 h2 h3 h4
    rw [Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2,
      Function.update_of_ne h1]
  refine ⟨hregs.of_preserves (fun r hr => by
      have h1 : r ≠ rNextSt := reg_ne_of_val_lt hr (by decide)
      have h2 : r ≠ rSp := reg_ne_of_val_lt hr (by decide)
      have h3 : r ≠ rT1 := reg_ne_of_val_lt hr (by decide)
      have h4 : r ≠ rT2 := reg_ne_of_val_lt hr (by decide)
      simp [h1, h2, h3, h4]),
    by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by simp only [Data.set_mem, Data.write_mem]
       rw [Function.update_of_ne (by omega), Function.update_self],
    by simp only [Data.set_mem, Data.write_mem]; rw [Function.update_self],
    ?_, ?_, fun a h1 h2 h3 h4 => by
      simp only [Data.set_mem, Data.write_mem]; exact hfr a h1 h2 h3 h4⟩
  · simp only [Data.set_mem, Data.write_mem]
    have hsc : (reToFinEpsNFA (α := Fin d) .epsilon).stateCount = 1 := rfl
    refine ⟨hbound, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have hi : i.val = 0 := by omega
      simp only [reToFinEpsNFA_epsilon_start, hi, Nat.add_zero, Bool.toNat_true]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    · intro i
      have hi : i.val = 0 := by omega
      simp only [reToFinEpsNFA_epsilon_accept, hi, Nat.add_zero, Bool.toNat_true]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    · intro i j
      rw [hfr _ (by omega) (by omega) (by omega) (by omega)]
      exact hzero.heps _ _ (by omega) (by omega) (.inl (by omega))
    · intro i a j
      rw [hfr _ (by omega) (by omega) (by omega) (by omega)]
      exact hzero.hstep _ _ _ (by omega) a.isLt (by omega) (.inl (by omega))
    · intro u v hu hv h1 _
      exact ⟨by rw [hfr _ (by omega) (by omega) (by omega) (by omega)]
                exact hzero.heps u v hu hv (.inl h1.1),
        by rw [hfr _ (by omega) (by omega) (by omega) (by omega)]
           exact hzero.heps v u hv hu (.inr h1.1)⟩
    · intro u a v hu ha hv h1 _
      exact ⟨by rw [hfr _ (by omega) (by omega) (by omega) (by omega)]
                exact hzero.hstep u a v hu ha hv (.inl h1.1),
        by rw [hfr _ (by omega) (by omega) (by omega) (by omega)]
           exact hzero.hstep v a u hv ha hu (.inr h1.1)⟩
  · simp only [Data.set_mem, Data.write_mem]
    refine ⟨fun u hu1 hu2 => by rw [hfr _ (by omega) (by omega) (by omega) (by omega)]
                                exact hzero.hstart u (by omega) hu2,
      fun u hu1 hu2 => by rw [hfr _ (by omega) (by omega) (by omega) (by omega)]
                          exact hzero.hacc u (by omega) hu2,
      fun u v hu hv h => by rw [hfr _ (by omega) (by omega) (by omega) (by omega)]
                            exact hzero.heps u v hu hv (by omega),
      fun u a v hu ha hv h => by rw [hfr _ (by omega) (by omega) (by omega) (by omega)]
                                 exact hzero.hstep u a v hu ha hv (by omega)⟩

/-- Specification of `stepCharCode d`: given `rT1 = 9 + a.val`, allocates `reToFinEpsNFA (.char a)`
at `[lo, lo + 2)` and pushes `(lo, 2)` onto the regex stack. -/
theorem exec_stepChar {d L w lo sp : ℕ} {a : Fin d} {x : Data 26}
    (hL : 2 ≤ L) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (ht1 : x.regs rT1 = 9 + a.val) (hnext : x.regs rNextSt = lo) (hsp : x.regs rSp = sp)
    (hbound : lo + 2 ≤ stride L) (hspL : sp < L)
    (hzero : EpsZeroFrom d L lo x.mem) :
    ∃ y, ExecWithin w (stepCharCode d) x y 24 ∧
      RegsOk d L y ∧ y.regs rOutPos = x.regs rOutPos ∧
      y.regs rNextSt = lo + 2 ∧ y.regs rSp = sp + 1 ∧ y.regs rIdx = x.regs rIdx ∧
      y.mem (baseStkLo L + sp) = lo ∧ y.mem (baseStkLen L + sp) = 2 ∧
      HoldsEpsInterval d L lo y.mem (reToFinEpsNFA (.char a)) ∧
      EpsZeroFrom d L (lo + 2) y.mem ∧
      (∀ addr, addr ≠ baseStart L + lo → addr ≠ baseAcc L + (lo + 1) →
        addr ≠ baseStep L + (lo * d + a.val) * stride L + (lo + 1) →
        addr ≠ baseStkLo L + sp → addr ≠ baseStkLen L + sp → y.mem addr = x.mem addr) := by
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by omega)
  have h2fit : Fits w 2 := fits_of_le_200 hfit (by omega)
  have h9fit : Fits w 9 := fits_of_le_200 hfit (by omega)
  have hdfit : Fits w d := fits_of_le_maxVal hfit (by have := d_add_le_maxVal d L; omega)
  have hafit : Fits w a.val := fits_of_le_maxVal hfit (by
    have := a.isLt; have := d_add_le_maxVal d L; omega)
  have hf_st : Fits w (baseStart L + lo) := fits_of_le_maxVal hfit (addr_start_le hL (by omega))
  have hf_lo1 : Fits w (lo + 1) := fits_of_le_maxVal hfit (u_add_one_le_maxVal hL (by omega))
  have hf_lo2 : Fits w (lo + 2) := fits_of_le_maxVal hfit (by
    have := u_add_one_le_maxVal (d := d) hL (u := lo + 1) (by omega); omega)
  have hf_ac : Fits w (baseAcc L + (lo + 1)) := fits_of_le_maxVal hfit (addr_acc_le hL (by omega))
  have hf_lod : Fits w (lo * d) := fits_of_le_maxVal hfit (by
    have := ud_add_a_le_maxVal hL (u := lo) (a := a.val) (by omega) a.isLt; omega)
  have hf_loda : Fits w (lo * d + a.val) :=
    fits_of_le_maxVal hfit (ud_add_a_le_maxVal hL (by omega) a.isLt)
  have hf_tr0 : Fits w ((lo * d + a.val) * stride L) := fits_of_le_maxVal hfit (by
    have := triple_le_maxVal hL (u := lo) (a := a.val) (v := lo + 1) (by omega) a.isLt (by omega)
    omega)
  have hf_tr : Fits w ((lo * d + a.val) * stride L + (lo + 1)) :=
    fits_of_le_maxVal hfit (triple_le_maxVal hL (by omega) a.isLt (by omega))
  have hf_stp : Fits w (baseStep L + ((lo * d + a.val) * stride L + (lo + 1))) :=
    fits_of_le_maxVal hfit (by
      have := addr_step_le hL (u := lo) (a := a.val) (v := lo + 1) (by omega) a.isLt (by omega)
      omega)
  have hf_sl : Fits w (baseStkLo L + sp) := fits_of_le_maxVal hfit (addr_stkLo_le hL hspL)
  have hf_sn : Fits w (baseStkLen L + sp) := fits_of_le_maxVal hfit (addr_stkLen_le hL hspL)
  have hf_sp1 : Fits w (sp + 1) := fits_of_le_maxVal hfit (sp_add_one_le_maxVal hL hspL)
  have hsub9 : 9 + a.val - 9 = a.val := by omega
  obtain ⟨hlt1, hlt2, hba, hbe, hbs⟩ := stk_base_bounds hspL
  have hst_assoc : baseStep L + ((lo * d + a.val) * stride L + (lo + 1)) =
      baseStep L + (lo * d + a.val) * stride L + (lo + 1) := by omega
  unfold stepCharCode
  wram_exec [hregs.hStart, hregs.hAcc, hregs.hStep, hregs.hS, hregs.hStkLo, hregs.hStkLen,
    ht1, hnext, hsp, h1fit, h2fit, h9fit, hdfit, hsub9, hafit, hf_st, hf_lo1, hf_lo2, hf_ac,
    hf_lod, hf_loda, hf_tr0, hf_tr, hf_stp, hf_sl, hf_sn, hf_sp1]
  set m := Function.update (Function.update (Function.update (Function.update
    (Function.update x.mem (baseStart L + lo) 1)
    (baseAcc L + (lo + 1)) 1)
    (baseStep L + (lo * d + a.val) * stride L + (lo + 1)) 1)
    (baseStkLo L + sp) lo) (baseStkLen L + sp) 2 with hm_def
  have hfr : ∀ addr, addr ≠ baseStart L + lo → addr ≠ baseAcc L + (lo + 1) →
      addr ≠ baseStep L + (lo * d + a.val) * stride L + (lo + 1) →
      addr ≠ baseStkLo L + sp → addr ≠ baseStkLen L + sp → m addr = x.mem addr := by
    intro addr h1 h2 h3 h4 h5
    simp only [m]
    rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3,
      Function.update_of_ne h2, Function.update_of_ne h1]
  refine ⟨hregs.of_preserves (fun r hr => by
      have h1 : r ≠ rNextSt := reg_ne_of_val_lt hr (by decide)
      have h2 : r ≠ rSp := reg_ne_of_val_lt hr (by decide)
      have h3 : r ≠ rU := reg_ne_of_val_lt hr (by decide)
      have h4 : r ≠ rK := reg_ne_of_val_lt hr (by decide)
      have h5 : r ≠ rT1 := reg_ne_of_val_lt hr (by decide)
      have h6 : r ≠ rT2 := reg_ne_of_val_lt hr (by decide)
      have h7 : r ≠ rT3 := reg_ne_of_val_lt hr (by decide)
      simp [h1, h2, h3, h4, h5, h6, h7]),
    by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by simp only [Data.set_mem, Data.write_mem, hst_assoc]
       rw [Function.update_of_ne (by omega), Function.update_self],
    by simp only [Data.set_mem, Data.write_mem, hst_assoc]; rw [Function.update_self],
    ?_, ?_, fun addr h1 h2 h3 h4 h5 => by
      simp only [Data.set_mem, Data.write_mem, hst_assoc]; exact hfr addr h1 h2 h3 h4 h5⟩
  · simp only [Data.set_mem, Data.write_mem, hst_assoc]
    change HoldsEpsInterval d L lo m (reToFinEpsNFA (.char a))
    have hsc : (reToFinEpsNFA (.char a)).stateCount = 2 := rfl
    refine ⟨hbound, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simp only [reToFinEpsNFA_char_start, Nat.add_zero, beq_self_eq_true, Bool.toNat_true, m]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
      · change m (baseStart L + (lo + 1)) = 0
        rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hzero.hstart (lo + 1) (by omega) (by omega)
    · intro i
      fin_cases i
      · change m (baseAcc L + (lo + 0)) = 0
        rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hzero.hacc lo le_rfl (by omega)
      · simp only [reToFinEpsNFA_char_accept, beq_self_eq_true, Bool.toNat_true, m]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
    · intro i j
      have hlt_s : baseEps L + (lo + i.val) * stride L + (lo + j.val) < baseStep L := by
        have h1 : (lo + i.val + 1) * stride L ≤ stride L * stride L :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (lo + i.val + 1) * stride L = (lo + i.val) * stride L + stride L := by ring
        omega
      rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hzero.heps _ _ (by omega) (by omega) (.inl (by omega))
    · intro i b j
      by_cases hhit : i.val = 0 ∧ b = a ∧ j.val = 1
      · rcases hhit with ⟨hi0, rfl, hj1⟩
        simp only [reToFinEpsNFA_char_step, hi0, hj1, Nat.add_zero, beq_self_eq_true, decide_true,
          Bool.and_self, Bool.toNat_true, m]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · have hne_tr : baseStep L + ((lo + i.val) * d + b.val) * stride L + (lo + j.val) ≠
            baseStep L + (lo * d + a.val) * stride L + (lo + 1) := by
          have hne3 : lo + i.val ≠ lo ∨ b.val ≠ a.val ∨ lo + j.val ≠ lo + 1 := by
            by_contra hall
            push Not at hall
            exact hhit ⟨by omega, Fin.ext hall.2.1, by omega⟩
          have hidx := idx3_ne b.isLt a.isLt (by omega : lo + j.val < stride L)
            (by omega : lo + 1 < stride L) hne3
          omega
        rw [hfr _ (by omega) (by omega) hne_tr (by omega) (by omega)]
        rw [hzero.hstep _ _ _ (by omega) b.isLt (by omega) (.inl (by omega))]
        have hfalse : ((i.val == 0) && decide (b = a) && (j.val == 1)) = false := by
          by_contra ht
          simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
          exact hhit ⟨ht.1.1, ht.1.2, ht.2⟩
        simp [reToFinEpsNFA_char_step, hfalse]
    · intro u v hu hv h1 _
      have hlt_s1 : baseEps L + u * stride L + v < baseStep L := by
        have : (u + 1) * stride L ≤ stride L * stride L := Nat.mul_le_mul_right _ hu
        have : (u + 1) * stride L = u * stride L + stride L := by ring
        omega
      have hlt_s2 : baseEps L + v * stride L + u < baseStep L := by
        have : (v + 1) * stride L ≤ stride L * stride L := Nat.mul_le_mul_right _ hv
        have : (v + 1) * stride L = v * stride L + stride L := by ring
        omega
      exact ⟨by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)]
                exact hzero.heps u v hu hv (.inl h1.1),
        by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)]
           exact hzero.heps v u hv hu (.inr h1.1)⟩
    · intro u b v hu hb hv h1 h2
      have hne1 : baseStep L + (u * d + b) * stride L + v ≠
          baseStep L + (lo * d + a.val) * stride L + (lo + 1) := by
        have := idx3_ne (u₁ := u) (u₂ := lo) hb a.isLt hv (by omega : lo + 1 < stride L)
          (.inr (.inr (by omega)))
        omega
      have hne2 : baseStep L + (v * d + b) * stride L + u ≠
          baseStep L + (lo * d + a.val) * stride L + (lo + 1) := by
        have := idx3_ne (u₁ := v) (u₂ := lo) hb a.isLt hu (by omega : lo + 1 < stride L)
          (.inl (by omega))
        omega
      exact ⟨by rw [hfr _ (by omega) (by omega) hne1 (by omega) (by omega)]
                exact hzero.hstep u b v hu hb hv (.inl h1.1),
        by rw [hfr _ (by omega) (by omega) hne2 (by omega) (by omega)]
           exact hzero.hstep v b u hv hb hu (.inr h1.1)⟩
  · simp only [Data.set_mem, Data.write_mem, hst_assoc]
    change EpsZeroFrom d L (lo + 2) m
    refine ⟨fun u hu1 hu2 => by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)]
                                exact hzero.hstart u (by omega) hu2,
      fun u hu1 hu2 => by rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)]
                          exact hzero.hacc u (by omega) hu2,
      fun u v hu hv h => by
        have hlt_s : baseEps L + u * stride L + v < baseStep L := by
          have : (u + 1) * stride L ≤ stride L * stride L := Nat.mul_le_mul_right _ hu
          have : (u + 1) * stride L = u * stride L + stride L := by ring
          omega
        rw [hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hzero.heps u v hu hv (by omega),
      fun u b v hu hb hv h => by
        have hne : baseStep L + (u * d + b) * stride L + v ≠
            baseStep L + (lo * d + a.val) * stride L + (lo + 1) := by
          have hne3 : u ≠ lo ∨ b ≠ a.val ∨ v ≠ lo + 1 := by omega
          have := idx3_ne hb a.isLt hv (by omega : lo + 1 < stride L) hne3
          omega
        rw [hfr _ (by omega) (by omega) hne (by omega) (by omega)]
        exact hzero.hstep u b v hu hb hv (by omega)⟩

private theorem exec_emitConstToken {d L w outBase0 tok : ℕ} {pref : List ℕ} {x : Data 26}
    (htok : tok ≤ 200) (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (houtPos : x.regs rOutPos = outBase0 + pref.length)
    (houtFit : outBase0 + pref.length + 1 ≤ maxVal d L)
    (hpref : Block.HoldsList outBase0 pref x.mem) :
    ∃ y, ExecWithin w
        (ram[rT1 ← #tok; *rOutPos ← rT1; rT1 ← #1; rOutPos ← rOutPos + rT1]) x y 5 ∧
      RegsOk d L y ∧ PreservesExceptOutPos x y ∧
      y.regs rOutPos = outBase0 + (pref ++ [tok]).length ∧
      Block.HoldsList outBase0 (pref ++ [tok]) y.mem ∧
      (∀ a, a ≠ outBase0 + pref.length → y.mem a = x.mem a) := by
  have h1fit : Fits w 1 := fits_of_le_200 hfit (by omega)
  have htfit : Fits w tok := fits_of_le_200 hfit htok
  have hofit : Fits w (outBase0 + pref.length + 1) := fits_of_le_maxVal hfit houtFit
  wram_exec [houtPos, h1fit, htfit, hofit]
  refine ⟨hregs.of_preserves (fun r hr => by
      have h1 : r ≠ rOutPos := reg_ne_of_val_lt hr (by decide)
      have h2 : r ≠ rT1 := reg_ne_of_val_lt hr (by decide)
      simp [h1, h2]),
    fun r hr hne => by
      have h1 : r ≠ rT1 := reg_ne_of_lt hr (by decide)
      simp [h1, hne],
    by wram_simp; simp [List.length_append]; omega,
    by simpa only [Data.set_mem, Data.write_mem] using hpref.append_one tok,
    fun a ha => by simp only [Data.set_mem, Data.write_mem]; exact Function.update_of_ne ha _ _⟩

/-- Specification of `stepAndCode`: appends `[3]` at `rOutPos`. -/
theorem exec_stepAnd {d L w outBase0 : ℕ} {pref : List ℕ} {x : Data 26}
    (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (houtPos : x.regs rOutPos = outBase0 + pref.length)
    (houtFit : outBase0 + pref.length + 1 ≤ maxVal d L)
    (hpref : Block.HoldsList outBase0 pref x.mem) :
    ∃ y, ExecWithin w stepAndCode x y 5 ∧
      RegsOk d L y ∧ PreservesExceptOutPos x y ∧
      y.regs rOutPos = outBase0 + (pref ++ [3]).length ∧
      Block.HoldsList outBase0 (pref ++ [3]) y.mem ∧
      (∀ a, a ≠ outBase0 + pref.length → y.mem a = x.mem a) :=
  exec_emitConstToken (tok := 3) (by omega) hfit hregs houtPos houtFit hpref

/-- Specification of `stepOrCode`: appends `[4]` at `rOutPos`. -/
theorem exec_stepOr {d L w outBase0 : ℕ} {pref : List ℕ} {x : Data 26}
    (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (houtPos : x.regs rOutPos = outBase0 + pref.length)
    (houtFit : outBase0 + pref.length + 1 ≤ maxVal d L)
    (hpref : Block.HoldsList outBase0 pref x.mem) :
    ∃ y, ExecWithin w stepOrCode x y 5 ∧
      RegsOk d L y ∧ PreservesExceptOutPos x y ∧
      y.regs rOutPos = outBase0 + (pref ++ [4]).length ∧
      Block.HoldsList outBase0 (pref ++ [4]) y.mem ∧
      (∀ a, a ≠ outBase0 + pref.length → y.mem a = x.mem a) :=
  exec_emitConstToken (tok := 4) (by omega) hfit hregs houtPos houtFit hpref

/-- Specification of `stepNotCode`: appends `[2]` at `rOutPos`. -/
theorem exec_stepNot {d L w outBase0 : ℕ} {pref : List ℕ} {x : Data 26}
    (hfit : Fits w (maxVal d L)) (hregs : RegsOk d L x)
    (houtPos : x.regs rOutPos = outBase0 + pref.length)
    (houtFit : outBase0 + pref.length + 1 ≤ maxVal d L)
    (hpref : Block.HoldsList outBase0 pref x.mem) :
    ∃ y, ExecWithin w stepNotCode x y 5 ∧
      RegsOk d L y ∧ PreservesExceptOutPos x y ∧
      y.regs rOutPos = outBase0 + (pref ++ [2]).length ∧
      Block.HoldsList outBase0 (pref ++ [2]) y.mem ∧
      (∀ a, a ≠ outBase0 + pref.length → y.mem a = x.mem a) :=
  exec_emitConstToken (tok := 2) (by omega) hfit hregs houtPos houtFit hpref

end Papers.arxiv_1708_09073
