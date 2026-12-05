module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, "A Duality Between
   Depth-Three Formulas and Approximation by Depth-Two", arXiv:1705.03588,
   https://arxiv.org/abs/1705.03588. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Flip
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Computability.Circuit.DepthThree
public import Papers.arxiv_1705_03588.Defs
import CslibFrontier.Logics.Propositional.CNF.Coding
import CslibFrontier.Logics.Propositional.CNF.Parity
import CslibFrontier.Logics.Propositional.Parity.DepthThree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1705_03588.Duality

/-!
# Satisfiability Coding with Width Reduction and Depth-Three Parity Bounds (Sections 1 & 6)

Formalizes Section 6 and the Section 1 circuit-vs.-formula separation corollary of Shuichi
Hirahara, "A Duality Between Depth-Three Formulas and Approximation by Depth-Two"
(`arXiv:1705.03588`):

- `lemma_sat_coding` (`lemma:sat`): Paturi–Pudlák–Zane Satisfiability Coding Lemma (recalled from
  `CslibFrontier.Logics.Propositional.CNF.Coding`).
- `thm_isolated_solutions_bound` (`thm:isolated`): any CNF formula of size at most `2^s` on `n`
  variables has at most `2^{n - n / (s + 2) + 1}` isolated solutions.
- `cor_parity_approx` (`cor:parityapprox`): tight lower and upper bounds
  `2^{n / (k + 1) - 3} ≤ s ≤ k' 2^{⌈n / k'⌉ - 1}` for one-sided-error CNF approximation of `PAR_n`
  with error at most `ε ∈ [0, 1/2)` and `k = log₂(2 / (1 - 2ε))`, `k' = ⌊k⌋`.
- `thm_parity_depthThree_formula` (`thm:paritymain`): `2^{2√n - 5} ≤ L₃(PAR_n) ≤ 2^{2√n} √n` for
  all `n ≥ 1`.
- `cor_parity_circuit_vs_formula_separation` (Section 1 `Corollary*`): the minimum depth-three
  circuit size `s` for `PAR_n` satisfies `s = Θ(n^{1/4} 2^{√n})` and
  `L₃(PAR_n) ≥ (1 / 5184) · s^2 / log₂ s` for all `n ≥ 4`.
-/

public section

namespace Papers.arxiv_1705_03588

open Finset Cslib Cslib.Logic.PL PaperLib.Circuit

/-! ### Lemma 18: Satisfiability Coding Lemma (PPZ99) -/

/-- **Lemma 18 (`lemma:sat`, Paturi–Pudlák–Zane 1999)**: A `k`-CNF formula (`k ≥ 1`) on `n`
variables has at most `2^{n - n / k}` isolated solutions. Recalled from
`Cslib.Logic.PL.CNF.card_isolatedInputs_mul_two_rpow_le`. -/
theorem lemma_sat_coding {n k : ℕ} (hk : 1 ≤ k) {φ : CNF (Fin n)}
    (hwidth : ∀ c ∈ φ, c.length ≤ k) :
    (#(BitString.isolatedInputs φ.eval true) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (k : ℝ)) := by
  have h := CNF.card_isolatedInputs_mul_two_rpow_le hk hwidth
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
    le_div_iff₀ (by positivity)]
  exact h

/-! ### Theorem 19: Satisfiability Coding Lemma with Width Reduction -/

/-- Check if a clause contains both `(v, true)` and `(v, false)` for some variable `v`. -/
private def isTaut {n : ℕ} (c : Clause (Fin n)) : Bool :=
  (List.finRange n).any fun v ↦ c.contains (v, true) && c.contains (v, false)

private theorem eval_of_isTaut_eq_true {n : ℕ} {c : Clause (Fin n)} (ht : isTaut c = true)
    (x : BitString n) : c.eval x = true := by
  simp only [isTaut, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    List.contains_iff_mem] at ht
  obtain ⟨v, ht1, hf1⟩ := ht
  rw [Clause.eval_eq_true_iff]
  cases hxv : x v
  · exact ⟨(v, false), hf1, hxv⟩
  · exact ⟨(v, true), ht1, hxv⟩

/-- Deduplicate a non-tautological clause so each variable appears at most once. -/
private def cleanClause {n : ℕ} (c : Clause (Fin n)) : Clause (Fin n) :=
  (List.finRange n).filterMap fun v ↦
    if (v, true) ∈ c then some (v, true)
    else if (v, false) ∈ c then some (v, false)
    else none

private theorem nodup_vars_cleanClause {n : ℕ} (c : Clause (Fin n)) :
    ((cleanClause c).map Prod.fst).Nodup := by
  have hsub : ((cleanClause c).map Prod.fst).Sublist (List.finRange n) := by
    dsimp only [cleanClause]
    have haux : ∀ L : List (Fin n),
        ((L.filterMap fun v ↦
          if (v, true) ∈ c then some (v, true)
          else if (v, false) ∈ c then some (v, false)
          else none).map Prod.fst).Sublist L := by
      intro L
      induction L with
      | nil => exact List.Sublist.slnil
      | cons v tl ih =>
        dsimp only [List.filterMap_cons]
        split_ifs
        · simpa using List.Sublist.cons_cons v ih
        · simpa using List.Sublist.cons_cons v ih
        · exact List.Sublist.cons v ih
    exact haux (List.finRange n)
  exact (List.nodup_finRange n).sublist hsub

private theorem eval_cleanClause {n : ℕ} {c : Clause (Fin n)} (hnt : isTaut c = false)
    (x : BitString n) : (cleanClause c).eval x = c.eval x := by
  have hnotBoth : ∀ v : Fin n, ¬((v, true) ∈ c ∧ (v, false) ∈ c) := by
    intro v ⟨h1, h2⟩
    have ht : isTaut c = true := by
      simp only [isTaut, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        List.contains_iff_mem]
      exact ⟨v, h1, h2⟩
    exact Bool.noConfusion (ht.symm.trans hnt)
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hlx⟩
    obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp hl
    by_cases h1 : (v, true) ∈ c
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hv
      subst hv; exact ⟨(v, true), h1, hlx⟩
    · by_cases h2 : (v, false) ∈ c
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hv
        subst hv; exact ⟨(v, false), h2, hlx⟩
      · simp [h1, h2] at hv
  · rintro ⟨⟨v, b⟩, hl, hxv⟩
    refine ⟨(v, b), List.mem_filterMap.mpr ⟨v, List.mem_finRange v, ?_⟩, hxv⟩
    cases b
    · have hnotT : (v, true) ∉ c := fun ht ↦ hnotBoth v ⟨ht, hl⟩
      simp [hnotT, hl]
    · simp [hl]

/-- Clean a CNF formula by dropping tautological clauses and deduplicating variables per clause. -/
private def cleanCNF {n : ℕ} (φ : CNF (Fin n)) : CNF (Fin n) :=
  (φ.filter fun c ↦ !isTaut c).map cleanClause

private theorem length_cleanCNF_le {n : ℕ} (φ : CNF (Fin n)) :
    (cleanCNF φ).length ≤ φ.length := by
  simp only [cleanCNF, List.length_map]
  exact List.length_filter_le _ _

private theorem nodup_vars_cleanCNF {n : ℕ} {φ : CNF (Fin n)} {c : Clause (Fin n)}
    (hc : c ∈ cleanCNF φ) : (c.map Prod.fst).Nodup := by
  obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
  exact nodup_vars_cleanClause c₀

private theorem eval_cleanCNF {n : ℕ} (φ : CNF (Fin n)) (x : BitString n) :
    (cleanCNF φ).eval x = φ.eval x := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [cleanCNF, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · intro h c hc
    cases ht : isTaut c
    · have h1 := h (cleanClause c) ⟨c, ⟨hc, ht⟩, rfl⟩
      rwa [eval_cleanClause ht] at h1
    · exact eval_of_isTaut_eq_true ht x
  · rintro h _ ⟨c, ⟨hc, hnt⟩, rfl⟩
    rw [eval_cleanClause hnt]
    exact h c hc

/-- **Theorem 19 (`thm:isolated`)**: Let `φ` be a CNF formula of size at most `2^s` on `n`
variables. Then the number of isolated solutions of `φ` is at most `2^{n - n / (s + 2) + 1}`. -/
theorem thm_isolated_solutions_bound {n s : ℕ} {φ : CNF (Fin n)} (hsz : φ.length ≤ 2 ^ s) :
    (#(BitString.isolatedInputs φ.eval true) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / ((s : ℝ) + 2) + 1) := by
  classical
  set k : ℕ := s + 2
  have hk1 : 1 ≤ k := by omega
  have hkPosR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hkCast : (k : ℝ) = (s : ℝ) + 2 := by push_cast [k]; ring
  rw [← hkCast]
  -- Prove by strong induction on `n` for all `φ : CNF (Fin n)` with `φ.length ≤ 2 ^ s`.
  revert φ
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro φ hsz
    let ψ : CNF (Fin n) := cleanCNF φ
    have hψev : ∀ x, ψ.eval x = φ.eval x := eval_cleanCNF φ
    have hψlen : ψ.length ≤ 2 ^ s := (length_cleanCNF_le φ).trans hsz
    have hψnodup : ∀ c ∈ ψ, (c.map Prod.fst).Nodup := fun c hc ↦ nodup_vars_cleanCNF hc
    have hisoEq : BitString.isolatedInputs φ.eval true = BitString.isolatedInputs ψ.eval true := by
      ext x; simp [BitString.mem_isolatedInputs, hψev]
    rw [hisoEq]
    let ψT : CNF (Fin n) := ψ.map (List.take k)
    have hψTwidth : ∀ c ∈ ψT, c.length ≤ k := by
      intro c hc
      obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
      exact List.length_take_le k c₀
    set T := BitString.isolatedInputs ψ.eval true
    let T₀ := T.filter fun x ↦ ψT.eval x = true
    let T₁ := T.filter fun x ↦ ψT.eval x = false
    have hTsplit : (#T : ℝ) = (#T₀ : ℝ) + (#T₁ : ℝ) := by
      have h1 := card_filter_add_card_filter_not (s := T) (fun x ↦ ψT.eval x = true)
      have hEq : T₁ = T.filter fun x ↦ ¬ψT.eval x = true := by ext x; simp [T₁]
      rw [← hEq] at h1
      exact_mod_cast h1.symm
    -- Part 1: `T₀ ⊆ isolatedInputs ψT.eval true`, so PPZ gives `|T₀| ≤ 2^{n - n / k}`.
    have hT₀sub : T₀ ⊆ BitString.isolatedInputs ψT.eval true := by
      intro x hx
      obtain ⟨hxT, hxψT⟩ := mem_filter.mp hx
      obtain ⟨_, hiso⟩ := BitString.mem_isolatedInputs.mp hxT
      refine BitString.mem_isolatedInputs.mpr ⟨hxψT, fun i ↦ ?_⟩
      by_contra htrue
      have hTtrue : ψT.eval (Function.update x i (!x i)) = true :=
        Bool.eq_true_of_not_eq_false htrue
      have hψtrue : ψ.eval (Function.update x i (!x i)) = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        have hct : Clause.eval (Function.update x i (!x i)) (c.take k) = true :=
          (CNF.eval_eq_true_iff _ ψT).mp hTtrue (c.take k) (List.mem_map.mpr ⟨c, hc, rfl⟩)
        obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff _ _).mp hct
        exact (Clause.eval_eq_true_iff _ c).mpr ⟨l, List.mem_of_mem_take hl, hlx⟩
      exact Bool.noConfusion (hψtrue.symm.trans (hiso i))
    have hT₀bound : (#T₀ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (k : ℝ)) :=
      (Nat.cast_le.mpr (card_le_card hT₀sub)).trans (lemma_sat_coding hk1 hψTwidth)
    -- Part 2: Every `x ∈ T₁` falsifies `c.take k` for some clause `c ∈ ψ` of length `> k`.
    let F (idx : Fin ψ.length) : Finset (BitString n) :=
      T₁.filter fun x ↦ Clause.eval x (ψ[idx.val].take k) = false
    have hT₁cover : T₁ ⊆ (univ : Finset (Fin ψ.length)).biUnion F := by
      intro x hx
      have hψTfalse : ψT.eval x = false := (mem_filter.mp hx).2
      have hex : ∃ c ∈ ψ, Clause.eval x (c.take k) = false := by
        by_contra hall
        push Not at hall
        have htrue : ψT.eval x = true := by
          rw [CNF.eval_eq_true_iff]
          intro ct hct
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hct
          exact Bool.eq_true_of_not_eq_false (hall c hc)
        exact Bool.noConfusion (htrue.symm.trans hψTfalse)
      obtain ⟨c, hc, hcf⟩ := hex
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact mem_biUnion.mpr ⟨⟨i, hi⟩, mem_univ _, mem_filter.mpr ⟨hx, hcf⟩⟩
    have hFbound : ∀ idx : Fin ψ.length,
        (#(F idx) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (s : ℝ) - (n : ℝ) / (k : ℝ)) := by
      intro idx
      rcases (F idx).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
      · rw [hemp, card_empty, Nat.cast_zero]; positivity
      -- Since `x₀ ∈ T` satisfies `ψ[idx]` but falsifies `ψ[idx].take k`, we have `k <
      -- ψ[idx].length`.
      set c := ψ[idx.val]
      set ct : Clause (Fin n) := c.take k
      have hcMem : c ∈ ψ := List.getElem_mem idx.isLt
      have hctFalse : Clause.eval x₀ ct = false := (mem_filter.mp hx₀).2
      have hcTrue : Clause.eval x₀ c = true :=
        (CNF.eval_eq_true_iff x₀ ψ).mp
          (BitString.mem_isolatedInputs.mp (mem_filter.mp (mem_filter.mp hx₀).1).1).1 c hcMem
      have hclenGt : k < c.length := by
        by_contra hle
        push Not at hle
        dsimp only [ct] at hctFalse
        rw [List.take_of_length_le hle] at hctFalse
        exact Bool.noConfusion (hcTrue.symm.trans hctFalse)
      have hctLen : ct.length = k := List.length_take_of_le (by omega)
      have hctNodup : (ct.map Prod.fst).Nodup :=
        (hψnodup c hcMem).sublist ((List.take_sublist k c).map Prod.fst)
      set V : Finset (Fin n) := (ct.map Prod.fst).toFinset
      have hVcard : #V = k := by
        rw [List.toFinset_card_of_nodup hctNodup, List.length_map, hctLen]
      have hkLeN : k ≤ n := by
        rw [← hVcard]
        exact (card_le_univ V).trans_eq (Fintype.card_fin n)
      -- Every `x ∈ F idx` is fixed on `V` to match `x₀` (namely `x v = !b` when `(v, b) ∈ ct`).
      have hagreeV : ∀ x ∈ F idx, ∀ v ∈ V, x v = x₀ v := by
        intro x hx v hv
        have hxf : Clause.eval x ct = false := (mem_filter.mp hx).2
        obtain ⟨⟨v', b⟩, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
        have hne1 : x v' ≠ b := fun heq ↦
          Bool.false_ne_true (hxf.symm.trans ((Clause.eval_eq_true_iff x ct).mpr ⟨(v', b), hl,
            heq⟩))
        have hne2 : x₀ v' ≠ b := fun heq ↦
          Bool.false_ne_true (hctFalse.symm.trans
            ((Clause.eval_eq_true_iff x₀ ct).mpr ⟨(v', b), hl, heq⟩))
        cases hx1 : x v' <;> cases hx2 : x₀ v' <;> cases b <;> simp_all
      -- Restrict `ψ` to the `n - k` remaining coordinates `Vᶜ`.
      set Vc : Finset (Fin n) := univ \ V
      have hVcCard : #Vc = n - k := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hVcard]
      let e : Fin (n - k) ≃ Vc := (Fintype.equivFinOfCardEq (by simp [hVcCard])).symm
      let extend (y : BitString (n - k)) : BitString n := fun v ↦
        if hv : v ∈ Vc then y (e.symm ⟨v, hv⟩) else x₀ v
      let restrict (x : BitString n) : BitString (n - k) := fun j ↦ x (e j).1
      have hextendRestrict : ∀ x ∈ F idx, extend (restrict x) = x := by
        intro x hx
        funext v
        dsimp only [extend, restrict]
        split_ifs with hv
        · simp
        · have hvV : v ∈ V := by
            by_contra hnotV
            exact hv (mem_sdiff.mpr ⟨mem_univ _, hnotV⟩)
          exact (hagreeV x hx v hvV).symm
      have hextendUpdate : ∀ (y : BitString (n - k)) (j : Fin (n - k)),
          extend (Function.update y j (!y j)) =
            Function.update (extend y) (e j).1 (!(extend y) (e j).1) := by
        intro y j
        funext v
        dsimp only [extend]
        by_cases hve : v = (e j).1
        · subst hve
          have hvVc : (e j).1 ∈ Vc := (e j).2
          simp [hvVc]
        · rw [Function.update_of_ne hve]
          split_ifs with hv
          · have hne : e.symm ⟨v, hv⟩ ≠ j := fun heq ↦ by
              have := congrArg e heq
              rw [Equiv.apply_symm_apply] at this
              exact hve (congrArg Subtype.val this)
            rw [Function.update_of_ne hne]
          · rfl
      -- Build the restricted CNF `ψ'` on `Fin (n - k)` of length `≤ ψ.length ≤ 2^s`.
      let clauseSatisfiedByV (d : Clause (Fin n)) : Bool :=
        d.any fun l ↦ decide (l.1 ∈ V) && decide (x₀ l.1 = l.2)
      let restrictClause (d : Clause (Fin n)) : Clause (Fin (n - k)) :=
        d.filterMap fun l ↦
          if hv : l.1 ∈ Vc then some (e.symm ⟨l.1, hv⟩, l.2) else none
      let ψ' : CNF (Fin (n - k)) :=
        (ψ.filter fun d ↦ !clauseSatisfiedByV d).map restrictClause
      have hψ'len : ψ'.length ≤ 2 ^ s := by
        simp only [ψ', List.length_map]
        exact (List.length_filter_le _ _).trans hψlen
      have hψ'ev : ∀ y : BitString (n - k), ψ'.eval y = ψ.eval (extend y) := by
        intro y
        rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
        simp only [ψ', List.mem_map, List.mem_filter, Bool.not_eq_true']
        constructor
        · intro h d hd
          cases hsat : clauseSatisfiedByV d
          · have h1 := h (restrictClause d) ⟨d, ⟨hd, hsat⟩, rfl⟩
            obtain ⟨⟨j, b⟩, hl, hjy⟩ := (Clause.eval_eq_true_iff y _).mp h1
            obtain ⟨⟨v, b'⟩, hld, hv⟩ := List.mem_filterMap.mp hl
            by_cases hvVc : v ∈ Vc
            · simp only [hvVc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hv
              obtain ⟨rfl, rfl⟩ := hv
              refine (Clause.eval_eq_true_iff (extend y) d).mpr ⟨(v, b'), hld, ?_⟩
              simp [extend, hvVc, hjy]
            · simp [hvVc] at hv
          · simp only [clauseSatisfiedByV, List.any_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at hsat
            obtain ⟨⟨v, b⟩, hld, hvV, hx₀v⟩ := hsat
            have hvNotVc : v ∉ Vc := fun hm ↦ (mem_sdiff.mp hm).2 hvV
            refine (Clause.eval_eq_true_iff (extend y) d).mpr ⟨(v, b), hld, ?_⟩
            simp [extend, hvNotVc, hx₀v]
        · rintro h _ ⟨d, ⟨hd, hnsat⟩, rfl⟩
          obtain ⟨⟨v, b⟩, hld, hvy⟩ := (Clause.eval_eq_true_iff (extend y) d).mp (h d hd)
          by_cases hvVc : v ∈ Vc
          · refine (Clause.eval_eq_true_iff y _).mpr ⟨(e.symm ⟨v, hvVc⟩, b), ?_, ?_⟩
            · exact List.mem_filterMap.mpr ⟨(v, b), hld, by simp [hvVc]⟩
            · simpa [extend, hvVc] using hvy
          · exfalso
            have hvV : v ∈ V := by
              by_contra hnotV
              exact hvVc (mem_sdiff.mpr ⟨mem_univ _, hnotV⟩)
            have hx₀v : x₀ v = b := by simpa [extend, hvVc] using hvy
            have hsat : clauseSatisfiedByV d = true := by
              simp only [clauseSatisfiedByV, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨(v, b), hld, hvV, hx₀v⟩
            exact Bool.noConfusion (hsat.symm.trans hnsat)
      have hcardLe : #(F idx) ≤ #(BitString.isolatedInputs ψ'.eval true) := by
        refine card_le_card_of_injOn restrict ?_ ?_
        · intro x hx
          have hxT : x ∈ T := (mem_filter.mp (mem_filter.mp hx).1).1
          obtain ⟨hxψ, hxiso⟩ := BitString.mem_isolatedInputs.mp hxT
          refine BitString.mem_isolatedInputs.mpr ⟨?_, fun j ↦ ?_⟩
          · rw [hψ'ev, hextendRestrict x hx, hxψ]
          · rw [hψ'ev, hextendUpdate, hextendRestrict x hx]
            exact hxiso (e j).1
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [← hextendRestrict x₁ hx₁, ← hextendRestrict x₂ hx₂, heq]
      have hlt : n - k < n := by omega
      have hih := ih (n - k) hlt hψ'len
      have hexpEq : ((n - k : ℕ) : ℝ) - ((n - k : ℕ) : ℝ) / (k : ℝ) + 1 =
          (n : ℝ) - (s : ℝ) - (n : ℝ) / (k : ℝ) := by
        rw [Nat.cast_sub hkLeN]
        have hkCast' : (k : ℝ) = (s : ℝ) + 2 := by push_cast [k]; ring
        field_simp
        rw [hkCast']
        ring
      rw [hexpEq] at hih
      exact (Nat.cast_le.mpr hcardLe).trans hih
    have hT₁bound : (#T₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (k : ℝ)) := by
      have h1 : #T₁ ≤ ∑ idx : Fin ψ.length, #(F idx) :=
        (card_le_card hT₁cover).trans card_biUnion_le
      have h1R : (#T₁ : ℝ) ≤ ∑ idx : Fin ψ.length, (#(F idx) : ℝ) := by exact_mod_cast h1
      have hψlenR : (ψ.length : ℝ) ≤ (2 : ℝ) ^ (s : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hψlen
      calc (#T₁ : ℝ)
          ≤ ∑ _idx : Fin ψ.length, (2 : ℝ) ^ ((n : ℝ) - (s : ℝ) - (n : ℝ) / (k : ℝ)) :=
            h1R.trans (sum_le_sum fun idx _ ↦ hFbound idx)
        _ = (ψ.length : ℝ) * (2 : ℝ) ^ ((n : ℝ) - (s : ℝ) - (n : ℝ) / (k : ℝ)) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ (s : ℝ) * (2 : ℝ) ^ ((n : ℝ) - (s : ℝ) - (n : ℝ) / (k : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ ((s : ℝ) + ((n : ℝ) - (s : ℝ) - (n : ℝ) / (k : ℝ))) :=
            (Real.rpow_add (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (k : ℝ)) := by congr 1; ring
    have hadd2 : (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (k : ℝ)) +
        (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (k : ℝ)) =
        (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (k : ℝ) + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    linarith

/-! ### Exact clause count of `CNF.parityOnEq` and block-parity constructions -/

/-- Exact clause count of `CNF.parityOnEq B c` when `B` is nonempty: `2 ^ (#B - 1)`. -/
private theorem length_parityOnEq_eq_two_pow_sub_one {ι : Type*} [DecidableEq ι]
    {B : Finset ι} (hB : B.Nonempty) (c : Bool) :
    (CNF.parityOnEq B c).length = 2 ^ (#B - 1) := by
  classical
  obtain ⟨a, haB⟩ := hB
  rw [CNF.parityOnEq, List.length_map, length_toList]
  let P₁ := B.powerset.filter fun A ↦ parityOn B (fun i ↦ decide (i ∈ A)) ≠ c
  let P₂ := B.powerset.filter fun A ↦ parityOn B (fun i ↦ decide (i ∈ A)) = c
  -- Toggling membership of `a` gives a bijection between `P₁` and `P₂`.
  let toggle (A : Finset ι) : Finset ι := if a ∈ A then A.erase a else insert a A
  have htoggleInv : ∀ A, toggle (toggle A) = A := by
    intro A
    dsimp only [toggle]
    by_cases ha : a ∈ A
    · simp [ha, insert_erase ha]
    · simp [ha, erase_insert ha]
  have htogglePar : ∀ A ∈ B.powerset,
      parityOn B (fun i ↦ decide (i ∈ toggle A)) = !parityOn B (fun i ↦ decide (i ∈ A)) := by
    intro A _
    have hfun : (fun i ↦ decide (i ∈ toggle A)) =
        Function.update (fun i ↦ decide (i ∈ A)) a (!decide (a ∈ A)) := by
      funext i
      by_cases hi : i = a
      · subst hi
        dsimp only [toggle]
        by_cases hiA : i ∈ A
        · simp [hiA]
        · simp [hiA]
      · rw [Function.update_of_ne hi]
        dsimp only [toggle]
        by_cases ha : a ∈ A
        · simp [ha, hi]
        · simp [ha, hi]
    rw [hfun, parityOn_update_not haB]
  have hbi : #P₁ = #P₂ := by
    refine card_nbij toggle ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAsub, hApar⟩ := mem_filter.mp hA
      have hsub : toggle A ∈ B.powerset := by
        rw [mem_powerset] at hAsub ⊢
        dsimp only [toggle]
        split_ifs
        · exact (erase_subset _ _).trans hAsub
        · exact insert_subset haB hAsub
      refine mem_filter.mpr ⟨hsub, ?_⟩
      rw [htogglePar A hAsub]
      cases hp : parityOn B (fun i ↦ decide (i ∈ A)) <;> cases c <;> simp_all
    · intro A₁ _ A₂ _ heq
      rw [← htoggleInv A₁, ← htoggleInv A₂, heq]
    · intro A hA
      obtain ⟨hAsub, hApar⟩ := mem_filter.mp hA
      have hsub : toggle A ∈ B.powerset := by
        rw [mem_powerset] at hAsub ⊢
        dsimp only [toggle]
        split_ifs
        · exact (erase_subset _ _).trans hAsub
        · exact insert_subset haB hAsub
      refine ⟨toggle A, mem_filter.mpr ⟨hsub, ?_⟩, htoggleInv A⟩
      rw [htogglePar A hAsub, hApar]
      exact Bool.not_ne_self c
  have hsum : #P₁ + #P₂ = 2 ^ #B := by
    have h1 := card_filter_add_card_filter_not (s := B.powerset)
      (fun A ↦ parityOn B (fun i ↦ decide (i ∈ A)) ≠ c)
    have hEq : P₂ = B.powerset.filter fun A ↦ ¬(parityOn B (fun i ↦ decide (i ∈ A)) ≠ c) := by
      ext A; simp [P₂]
    rw [← hEq, card_powerset] at h1
    exact h1
  have hpow : 2 ^ #B = 2 * 2 ^ (#B - 1) := by
    rw [← pow_succ']
    congr 1
    have : 1 ≤ #B := card_pos.mpr ⟨a, haB⟩
    omega
  change #P₁ = 2 ^ (#B - 1)
  omega

/-- Partition `Fin n` into `m` balanced blocks (`1 ≤ m ≤ n`), each nonempty and of size at most
`⌈n / m⌉ = (n + m - 1) / m`. -/
private def balancedBlock (n m : ℕ) (j : Fin m) : Finset (Fin n) :=
  univ.filter fun i : Fin n ↦ i.val % m = j.val

private theorem balancedBlock_nonempty {n m : ℕ} (hmn : m ≤ n) (j : Fin m) :
    (balancedBlock n m j).Nonempty := by
  refine ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, Nat.mod_eq_of_lt j.isLt⟩⟩

private theorem balancedBlock_pairwiseDisjoint (n m : ℕ) :
    ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (balancedBlock n m) := by
  intro j₁ _ j₂ _ hne
  rw [Function.onFun, disjoint_left]
  intro i hi₁ hi₂
  exact hne (Fin.ext ((mem_filter.mp hi₁).2.symm.trans (mem_filter.mp hi₂).2))

private theorem balancedBlock_biUnion {n m : ℕ} (hm : 1 ≤ m) :
    (univ : Finset (Fin m)).biUnion (balancedBlock n m) = univ := by
  ext i
  simp only [mem_biUnion, mem_univ, true_and, balancedBlock, mem_filter, iff_true]
  exact ⟨⟨i.val % m, Nat.mod_lt _ (by omega)⟩, rfl⟩

private theorem card_balancedBlock_le {n m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    #(balancedBlock n m j) ≤ (n + m - 1) / m := by
  have h1 : #(balancedBlock n m j) ≤ #(univ : Finset (Fin ((n + m - 1) / m))) := by
    refine card_le_card_of_injOn (fun i ↦ ⟨i.val / m, ?_⟩) (fun _ _ ↦ mem_univ _) ?_
    · have hlt : i.val < n := i.isLt
      have hdiv : i.val / m * m ≤ i.val := Nat.div_mul_le_self i.val m
      have hlt2 : i.val / m * m < n := lt_of_le_of_lt hdiv hlt
      have hle : (i.val / m + 1) * m ≤ n + m - 1 := by
        have : (i.val / m) * m + m ≤ n + m - 1 := by omega
        linarith
      have hdivLe := Nat.div_le_div_right (c := m) hle
      rw [Nat.mul_div_cancel _ (by omega)] at hdivLe
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      have hq : i₁.val / m = i₂.val / m := congrArg Fin.val heq
      have hr : i₁.val % m = i₂.val % m := (mem_filter.mp hi₁).2.trans (mem_filter.mp hi₂).2.symm
      apply Fin.ext
      have h1 := Nat.div_add_mod i₁.val m
      have h2 := Nat.div_add_mod i₂.val m
      rw [← h1, ← h2, hq, hr]
  simpa using h1

/-- Shared helper: for any one-sided approximator `φ ≤ PAR_n`, the number of errors plus the
number of accepted inputs equals `2 ^ (n - 1)`. -/
private theorem card_parity_err_add_ones {n : ℕ} (hn : 1 ≤ n) {φ : CNF (Fin n)}
    (hφsub : OneSidedSub φ.eval (parity n)) :
    #(univ.filter fun x : BitString n ↦ φ.eval x ≠ parity n x) + #(ones φ.eval) = 2 ^ (n - 1) := by
  classical
  have hsub : ones φ.eval ⊆ ones (parity n) := fun x hx ↦
    mem_ones.mpr (hφsub x (mem_ones.mp hx))
  have hdiff : (univ.filter fun x : BitString n ↦ φ.eval x ≠ parity n x) =
      ones (parity n) \ ones φ.eval := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_ones]
    constructor
    · intro hne
      cases hp : parity n x
      · exfalso
        have hφf : φ.eval x = false := by
          by_contra ht
          exact Bool.noConfusion ((hφsub x (Bool.eq_true_of_not_eq_false ht)).symm.trans hp)
        exact hne (hφf.trans hp.symm)
      · exact ⟨rfl, fun ht ↦ hne (ht.trans hp.symm)⟩
    · rintro ⟨hp, hφ⟩
      intro heq; exact hφ (heq.trans hp)
  rw [hdiff, card_sdiff_add_card_eq_card hsub, ones_eq_filter]
  exact card_filter_parity_eq_true hn

/-- Shared helper: `Nat.clog 2 s ≤ Real.logb 2 s + 1` for every `s ≥ 1`. -/
private theorem clog_two_le_logb_add_one {s : ℕ} (hs : 1 ≤ s) :
    (Nat.clog 2 s : ℝ) ≤ Real.logb 2 (s : ℝ) + 1 := by
  by_cases hs1 : s = 1
  · simp [hs1]
  · have hmpos : 1 ≤ Nat.clog 2 s := by
      by_contra hm0
      have hmEq : Nat.clog 2 s = 0 := by omega
      have := Nat.le_pow_clog (by norm_num : 1 < 2) s
      rw [hmEq] at this
      omega
    have hlt : 2 ^ (Nat.clog 2 s - 1) < s := by
      by_contra hle
      have hclog := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (not_lt.mp hle)
      omega
    have hltR : (2 : ℝ) ^ ((Nat.clog 2 s - 1 : ℕ) : ℝ) < (s : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hlt
    have hsPosR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hlogGt : ((Nat.clog 2 s - 1 : ℕ) : ℝ) < Real.logb 2 (s : ℝ) :=
      (Real.lt_logb_iff_rpow_lt (by norm_num) hsPosR).mpr hltR
    rw [Nat.cast_sub hmpos, Nat.cast_one] at hlogGt
    linarith

/-- Shared helper: every satisfying assignment of a CNF `φ ≤ PAR_n` is isolated. -/
private theorem ones_subset_isolatedInputs_of_parity {n : ℕ} {φ : CNF (Fin n)}
    (hφsub : OneSidedSub φ.eval (parity n)) :
    ones φ.eval ⊆ BitString.isolatedInputs φ.eval true := by
  intro x hx
  have hφx : φ.eval x = true := mem_ones.mp hx
  refine BitString.mem_isolatedInputs.mpr ⟨hφx, fun i ↦ ?_⟩
  by_contra htrue
  have hφy : φ.eval (Function.update x i (!x i)) = true := Bool.eq_true_of_not_eq_false htrue
  have hpar1 : parity n x = true := hφsub x hφx
  have hpar2 : parity n (Function.update x i (!x i)) = true := hφsub _ hφy
  have hflip : parity n (Function.update x i (!x i)) = !parity n x := parity_update_not x i
  rw [hpar1] at hflip
  exact Bool.noConfusion (hpar2.symm.trans hflip)

/-- Number of `x : BitString n` whose block parities equal a prescribed `z : BitString m` is
exactly `2 ^ (n - m)` (for `1 ≤ m ≤ n`). -/
private theorem card_blockParity_eq {n m : ℕ} (_hm : 1 ≤ m) (hmn : m ≤ n) (z : BitString m) :
    #(univ.filter fun x : BitString n ↦ ∀ j : Fin m, parityOn (balancedBlock n m j) x = z j) =
      2 ^ (n - m) := by
  classical
  -- Bijection with `({i : Fin n | m ≤ i.val} → Bool)`: the first `m` bits `0..m-1` are uniquely
  -- determined from the remaining `n - m` bits to hit parity `z j` on block `j`!
  let tail : Finset (Fin n) := univ.filter fun i : Fin n ↦ m ≤ i.val
  have htailCard : #tail = n - m := by
    have hbi : #tail = #(univ : Finset (Fin (n - m))) := by
      refine (card_nbij (fun k : Fin (n - m) ↦ (⟨m + k.val, by omega⟩ : Fin n)) ?_ ?_ ?_).symm
      · intro k _; exact mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
      · intro k₁ _ k₂ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega
      · intro i hi
        have him : m ≤ i.val := (mem_filter.mp hi).2
        exact ⟨⟨i.val - m, by omega⟩, mem_univ _, Fin.ext (by dsimp only; omega)⟩
    simpa using hbi
  have hbi : #(univ.filter fun x : BitString n ↦
        ∀ j : Fin m, parityOn (balancedBlock n m j) x = z j) =
      #(univ : Finset (tail → Bool)) := by
    refine card_nbij (fun x (i : tail) ↦ x i.1) (fun _ _ ↦ mem_univ _) ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      funext i
      by_cases him : m ≤ i.val
      · exact congrFun heq ⟨i, mem_filter.mpr ⟨mem_univ _, him⟩⟩
      · -- `i.val < m`: `i` is the unique element `< m` in `balancedBlock n m ⟨i.val, _⟩`.
        let j : Fin m := ⟨i.val, by omega⟩
        have hiB : i ∈ balancedBlock n m j :=
          mem_filter.mpr ⟨mem_univ _, Nat.mod_eq_of_lt j.isLt⟩
        have hrest : ∀ k ∈ (balancedBlock n m j).erase i, x₁ k = x₂ k := by
          intro k hk
          obtain ⟨hkne, hkB⟩ := mem_erase.mp hk
          have hkm : m ≤ k.val := by
            by_contra hlt
            have hmod : k.val % m = k.val := Nat.mod_eq_of_lt (by omega)
            have hkeq : k.val = j.val := hmod.symm.trans (mem_filter.mp hkB).2
            exact hkne (Fin.ext hkeq)
          exact congrFun heq ⟨k, mem_filter.mpr ⟨mem_univ _, hkm⟩⟩
        have hp1 : parityOn (balancedBlock n m j) x₁ = z j := (mem_filter.mp hx₁).2 j
        have hp2 : parityOn (balancedBlock n m j) x₂ = z j := (mem_filter.mp hx₂).2 j
        have heqRest : parityOn ((balancedBlock n m j).erase i) x₁ =
            parityOn ((balancedBlock n m j).erase i) x₂ := parityOn_congr hrest
        rw [parityOn_eq_xor_erase hiB x₁] at hp1
        rw [parityOn_eq_xor_erase hiB x₂, ← heqRest] at hp2
        have hxor := hp1.trans hp2.symm
        cases hx1 : x₁ i <;> cases hx2 : x₂ i <;>
          cases hr : parityOn ((balancedBlock n m j).erase i) x₁ <;> simp_all
    · intro g _
      let x : BitString n := fun i ↦
        if hi : m ≤ i.val then g ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
        else
          let j : Fin m := ⟨i.val, by omega⟩
          xor (z j) (parityOn ((balancedBlock n m j).erase i)
            (fun k ↦ if hk : m ≤ k.val then g ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩ else false))
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, fun j ↦ ?_⟩, ?_⟩
      · let i₀ : Fin n := ⟨j.val, by omega⟩
        have hi₀B : i₀ ∈ balancedBlock n m j :=
          mem_filter.mpr ⟨mem_univ _, Nat.mod_eq_of_lt j.isLt⟩
        have hi₀lt : ¬(m ≤ i₀.val) := by dsimp only [i₀]; omega
        have hrest : ∀ k ∈ (balancedBlock n m j).erase i₀,
            x k = (if hk : m ≤ k.val then g ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩ else false) := by
          intro k hk
          obtain ⟨hkne, hkB⟩ := mem_erase.mp hk
          have hkm : m ≤ k.val := by
            by_contra hlt
            have hmod : k.val % m = k.val := Nat.mod_eq_of_lt (by omega)
            exact hkne (Fin.ext (hmod.symm.trans (mem_filter.mp hkB).2))
          simp [x, hkm]
        rw [parityOn_eq_xor_erase hi₀B x, parityOn_congr hrest]
        simp only [x, hi₀lt, ↓reduceDIte]
        set r := parityOn ((balancedBlock n m j).erase i₀)
          (fun k ↦ if hk : m ≤ k.val then g ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩ else false)
        cases z j <;> cases r <;> decide
      · funext ⟨i, hi⟩
        have him : m ≤ i.val := (mem_filter.mp hi).2
        simp [x, him]
  rw [hbi, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, htailCard]

/-! ### Corollary 20: One-sided-error CNF approximation of `PAR_n` -/

/-- Minimum size of a CNF formula approximating `PAR_n` with one-sided error
(`φ⁻¹(1) ⊆ PAR_n⁻¹(1)`) and total error fraction at most `ε`. -/
noncomputable def minParityApproxCNFSize (n : ℕ) (ε : ℝ) : ℕ :=
  sInf {s : ℕ | ∃ φ : CNF (Fin n), φ.length = s ∧ OneSidedSub φ.eval (parity n) ∧
    (#(univ.filter fun x : BitString n ↦ φ.eval x ≠ parity n x) : ℝ) / (2 : ℝ) ^ n ≤ ε}

/-- **Corollary 20 (`cor:parityapprox`)**: For every `n ≥ 1` and `0 ≤ ε < 1 / 2`, setting
`k := log₂(2 / (1 - 2ε))` and `k' := ⌊k⌋`, the minimum size `s` of a CNF formula computing `PAR_n`
on all but at most an `ε` fraction of inputs with one-sided error satisfies
`2^{n / (k + 1) - 3} ≤ s ≤ k' · 2^{⌈n / k'⌉ - 1}`. -/
theorem cor_parity_approx {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hεHalf : ε < 1 / 2) :
    let k : ℝ := Real.logb 2 (2 / (1 - 2 * ε))
    let k' : ℕ := Nat.floor k
    (2 : ℝ) ^ ((n : ℝ) / (k + 1) - 3) ≤ (minParityApproxCNFSize n ε : ℝ) ∧
      (minParityApproxCNFSize n ε : ℝ) ≤
        (k' : ℝ) * (2 : ℝ) ^ ((Nat.ceil ((n : ℝ) / (k' : ℝ)) - 1 : ℕ)) := by
  classical
  intro k k'
  have h1m2pos : 0 < 1 - 2 * ε := by linarith
  have h2divGe2 : (2 : ℝ) ≤ 2 / (1 - 2 * ε) := by
    rw [le_div_iff₀ h1m2pos]; linarith
  have hkGe1 : 1 ≤ k := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 (2 / (1 - 2 * ε)) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2divGe2
  have hk'Ge1 : 1 ≤ k' := by
    dsimp only [k']
    exact Nat.le_floor (by exact_mod_cast hkGe1)
  have hk'LeK : (k' : ℝ) ≤ k := Nat.floor_le (by linarith)
  have h2powK : (2 : ℝ) ^ (-k) = (1 - 2 * ε) / 2 := by
    dsimp only [k]
    rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    field_simp
  -- First construct the upper bound witness CNF `φ_up` of size `≤ k' * 2^{⌈n/k'⌉ - 1}`!
  have hupper : ∃ φ : CNF (Fin n),
      φ.length ≤ k' * 2 ^ (Nat.ceil ((n : ℝ) / (k' : ℝ)) - 1) ∧
      OneSidedSub φ.eval (parity n) ∧
      (#(univ.filter fun x : BitString n ↦ φ.eval x ≠ parity n x) : ℝ) / (2 : ℝ) ^ n ≤ ε := by
    by_cases hk'leN : k' ≤ n
    · -- Partition `Fin n` into `k'` balanced blocks; enforce parity `true` on block `0`, `false`
      -- on others.
      let z : BitString k' := fun j ↦ decide (j.val = 0)
      let φ : CNF (Fin n) :=
        (List.finRange k').flatMap fun j ↦ CNF.parityOnEq (balancedBlock n k' j) (z j)
      have hφev : ∀ x : BitString n,
          φ.eval x = true ↔ ∀ j : Fin k', parityOn (balancedBlock n k' j) x = z j := by
        intro x
        simp only [φ, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_implies,
          CNF.eval_parityOnEq_eq_true_iff]
      have hφsub : OneSidedSub φ.eval (parity n) := by
        intro x hx
        have hall := (hφev x).mp hx
        change parityOn univ x = true
        rw [← balancedBlock_biUnion hk'Ge1, parityOn_biUnion (balancedBlock_pairwiseDisjoint n k')]
        have hEq : (fun j ↦ parityOn (balancedBlock n k' j) x) = z := funext hall
        rw [hEq]
        -- `parityOn univ z = true` since `z` has a single `true` at `j = 0`.
        let j₀ : Fin k' := ⟨0, by omega⟩
        rw [parityOn_eq_xor_erase (mem_univ j₀),
          parityOn_congr (y := fun _ ↦ false) (fun j hj ↦ by
            have hval : j.val ≠ 0 := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
            simp [z, hval]),
          parityOn_eq_sum]
        simp only [← Bool.zero_eq_false, sum_const_zero, z, j₀, decide_true]; rfl
      have hceilGe : (n + k' - 1) / k' ≤ Nat.ceil ((n : ℝ) / (k' : ℝ)) := by
        set q := Nat.ceil ((n : ℝ) / (k' : ℝ))
        have hk'Pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'Ge1
        have hleR : (n : ℝ) ≤ (q : ℝ) * (k' : ℝ) :=
          (div_le_iff₀ hk'Pos).mp (Nat.le_ceil _)
        have hleN : n ≤ q * k' := by exact_mod_cast hleR
        have hle2 : n + k' ≤ k' * (q + 1) := by nlinarith
        have hdiv := Nat.div_lt_of_lt_mul (by omega : n + k' - 1 < k' * (q + 1))
        omega
      have hφlen : φ.length ≤ k' * 2 ^ (Nat.ceil ((n : ℝ) / (k' : ℝ)) - 1) := by
        rw [List.length_flatMap]
        have hterm : ∀ j ∈ List.finRange k',
            (CNF.parityOnEq (balancedBlock n k' j) (z j)).length ≤
              2 ^ (Nat.ceil ((n : ℝ) / (k' : ℝ)) - 1) := by
          intro j _
          rw [length_parityOnEq_eq_two_pow_sub_one (balancedBlock_nonempty hk'leN j)]
          exact Nat.pow_le_pow_right (by norm_num)
            (Nat.sub_le_sub_right ((card_balancedBlock_le hk'Ge1 j).trans hceilGe) 1)
        have hsum : ∀ L : List (Fin k'),
            (∀ j ∈ L, (CNF.parityOnEq (balancedBlock n k' j) (z j)).length ≤
              2 ^ (Nat.ceil ((n : ℝ) / (k' : ℝ)) - 1)) →
            (L.map fun j ↦ (CNF.parityOnEq (balancedBlock n k' j) (z j)).length).sum ≤
              L.length * 2 ^ (Nat.ceil ((n : ℝ) / (k' : ℝ)) - 1) := by
          intro L hL
          induction L with
          | nil => simp
          | cons j tl ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 := hL j List.mem_cons_self
            have h2 := ih fun j' hj' ↦ hL j' (List.mem_cons_of_mem _ hj')
            nlinarith
        simpa using hsum (List.finRange k') hterm
      have honesCard : #(ones φ.eval) = 2 ^ (n - k') := by
        have hEq : ones φ.eval = univ.filter fun x : BitString n ↦
            ∀ j : Fin k', parityOn (balancedBlock n k' j) x = z j := by
          ext x; simp [hφev]
        rw [hEq]
        exact card_blockParity_eq hk'Ge1 hk'leN z
      have herrCard := card_parity_err_add_ones hn hφsub
      have herrLe : (#(univ.filter fun x : BitString n ↦ φ.eval x ≠ parity n x) : ℝ) /
          (2 : ℝ) ^ n ≤ ε := by
        have hR : (#(univ.filter fun x : BitString n ↦ φ.eval x ≠ parity n x) : ℝ) =
            (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (n - k') := by
          have h1 : (#(univ.filter fun x : BitString n ↦ φ.eval x ≠ parity n x) : ℝ) +
              (#(ones φ.eval) : ℝ) = (2 : ℝ) ^ (n - 1) := by exact_mod_cast herrCard
          rw [honesCard, Nat.cast_pow, Nat.cast_ofNat] at h1
          linarith
        rw [hR, sub_div]
        have h1 : (2 : ℝ) ^ (n - 1) / (2 : ℝ) ^ n = 1 / 2 := by
          rw [show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) by
            rw [← pow_succ', Nat.sub_add_cancel hn]]
          field_simp
        have h2 : (2 : ℝ) ^ (n - k') / (2 : ℝ) ^ n = (2 : ℝ) ^ (-(k' : ℝ)) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, div_eq_iff (by positivity),
            inv_mul_eq_div, eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hk'leN]
        rw [h1, h2]
        have hpowGe : (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-(k' : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [h2powK] at hpowGe
        linarith
      exact ⟨φ, hφlen, hφsub, herrLe⟩
    · -- `n < k'`: pick the single odd-parity string `x₀ = (true, false, ..., false)` via `n` unit
      -- clauses.
      push Not at hk'leN
      let x₀ : BitString n := fun i ↦ decide (i.val = 0)
      let φ : CNF (Fin n) := (List.finRange n).map fun i ↦ [(i, x₀ i)]
      have hφev : ∀ x : BitString n, φ.eval x = true ↔ x = x₀ := by
        intro x
        rw [CNF.eval_eq_true_iff, funext_iff]
        simp only [φ, List.mem_map, List.mem_finRange, true_and]
        constructor
        · intro h i
          simpa [Clause.eval_eq_true_iff] using h [(i, x₀ i)] ⟨i, rfl⟩
        · rintro h _ ⟨i, rfl⟩
          simpa [Clause.eval_eq_true_iff] using h i
      have hx₀par : parity n x₀ = true := by
        let i₀ : Fin n := ⟨0, by omega⟩
        change parityOn univ x₀ = true
        rw [parityOn_eq_xor_erase (mem_univ i₀),
          parityOn_congr (y := fun _ ↦ false) (fun i hi ↦ by
            have hval : i.val ≠ 0 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
            simp [x₀, hval]),
          parityOn_eq_sum]
        simp only [← Bool.zero_eq_false, sum_const_zero, x₀, i₀, decide_true]; rfl
      have hφsub : OneSidedSub φ.eval (parity n) := by
        intro x hx
        rw [(hφev x).mp hx, hx₀par]
      have hφlen : φ.length ≤ k' * 2 ^ (Nat.ceil ((n : ℝ) / (k' : ℝ)) - 1) := by
        have h1 : φ.length = n := by simp [φ]
        have hpow : 1 ≤ 2 ^ (Nat.ceil ((n : ℝ) / (k' : ℝ)) - 1) :=
          Nat.one_le_pow _ 2 (by norm_num)
        rw [h1]
        calc n ≤ k' := by omega
          _ = k' * 1 := (mul_one k').symm
          _ ≤ k' * 2 ^ (Nat.ceil ((n : ℝ) / (k' : ℝ)) - 1) := Nat.mul_le_mul_left k' hpow
      have honesCard : #(ones φ.eval) = 1 := by
        have hEq : ones φ.eval = {x₀} := by ext x; simp [hφev]
        rw [hEq, card_singleton]
      have herrCard : #(univ.filter fun x : BitString n ↦ φ.eval x ≠ parity n x) + 1 =
          2 ^ (n - 1) := honesCard ▸ card_parity_err_add_ones hn hφsub
      have herrLe : (#(univ.filter fun x : BitString n ↦ φ.eval x ≠ parity n x) : ℝ) /
          (2 : ℝ) ^ n ≤ ε := by
        have hR : (#(univ.filter fun x : BitString n ↦ φ.eval x ≠ parity n x) : ℝ) =
            (2 : ℝ) ^ (n - 1) - 1 := by
          have h1 : (#(univ.filter fun x : BitString n ↦ φ.eval x ≠ parity n x) : ℝ) + 1 =
              (2 : ℝ) ^ (n - 1) := by exact_mod_cast herrCard
          linarith
        rw [hR, sub_div]
        have h1 : (2 : ℝ) ^ (n - 1) / (2 : ℝ) ^ n = 1 / 2 := by
          rw [show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) by
            rw [← pow_succ', Nat.sub_add_cancel hn]]
          field_simp
        have h2 : (1 : ℝ) / (2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
        rw [h1, h2]
        have hnLeK : (n : ℝ) ≤ k := (by exact_mod_cast hk'leN.le : (n : ℝ) ≤ (k' : ℝ)).trans hk'LeK
        have hpowGe : (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-(n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [h2powK] at hpowGe
        linarith
      exact ⟨φ, hφlen, hφsub, herrLe⟩
  obtain ⟨φ_up, hupLen, hupSub, hupErr⟩ := hupper
  have hSnonempty : ({s : ℕ | ∃ φ : CNF (Fin n), φ.length = s ∧ OneSidedSub φ.eval (parity n) ∧
      (#(univ.filter fun x : BitString n ↦ φ.eval x ≠ parity n x) : ℝ) / (2 : ℝ) ^ n ≤
        ε}).Nonempty :=
    ⟨φ_up.length, φ_up, rfl, hupSub, hupErr⟩
  have hminLeUp : minParityApproxCNFSize n ε ≤ k' * 2 ^ (Nat.ceil ((n : ℝ) / (k' : ℝ)) - 1) := by
    rw [minParityApproxCNFSize]
    refine (Nat.sInf_le ?_).trans hupLen
    exact ⟨φ_up, rfl, hupSub, hupErr⟩
  -- Lower bound: extract attaining `φ` of size `s = minParityApproxCNFSize n ε`.
  obtain ⟨φ, hφlen, hφsub, hφerr⟩ := Nat.sInf_mem hSnonempty
  set s := minParityApproxCNFSize n ε
  have hφlenS : φ.length = s := hφlen
  have hsPos : 1 ≤ s := by
    by_contra h0
    have hnil : φ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hparFalse : parity n (fun _ ↦ false) = false := by
      change parityOn univ (fun _ ↦ false) = false
      simp [parityOn]
    have hparTrue : parity n (fun _ ↦ false) = true := hφsub (fun _ ↦ false) (by simp [hnil])
    exact Bool.noConfusion (hparTrue.symm.trans hparFalse)
  have hsPosR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsPos
  have honesIso := ones_subset_isolatedInputs_of_parity hφsub
  -- Apply `thm_isolated_solutions_bound` with `m := Nat.clog 2 s`.
  set m := Nat.clog 2 s
  have hφle2m : φ.length ≤ 2 ^ m := by
    rw [hφlenS]
    exact Nat.le_pow_clog (by norm_num : 1 < 2) s
  have hmLeLog : (m : ℝ) ≤ Real.logb 2 (s : ℝ) + 1 := clog_two_le_logb_add_one hsPos
  have hlogNonneg : 0 ≤ Real.logb 2 (s : ℝ) := Real.logb_nonneg (by norm_num) hsPosR
  have hisoBound : (#(ones φ.eval) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / (Real.logb 2 (s : ℝ) + 3) + 1) := by
    have h1 := (Nat.cast_le.mpr (card_le_card honesIso)).trans (thm_isolated_solutions_bound hφle2m)
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hdivLe : (n : ℝ) / (Real.logb 2 (s : ℝ) + 3) ≤ (n : ℝ) / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
    linarith
  have herrCard := card_parity_err_add_ones hn hφsub
  have honesGe : (2 : ℝ) ^ ((n : ℝ) - k) ≤ (#(ones φ.eval) : ℝ) := by
    have h1 : (#(univ.filter fun x : BitString n ↦ φ.eval x ≠ parity n x) : ℝ) +
        (#(ones φ.eval) : ℝ) = (2 : ℝ) ^ (n - 1) := by exact_mod_cast herrCard
    have h2 : (#(univ.filter fun x : BitString n ↦ φ.eval x ≠ parity n x) : ℝ) ≤
        ε * (2 : ℝ) ^ n := (div_le_iff₀ (by positivity)).mp hφerr
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have h3 : ((1 - 2 * ε) / 2) * (2 : ℝ) ^ n ≤ (#(ones φ.eval) : ℝ) := by linarith
    rw [← h2powK, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)] at h3
    simpa [sub_eq_add_neg, add_comm] using h3
  have hexpCmp : (n : ℝ) - k ≤ (n : ℝ) - (n : ℝ) / (Real.logb 2 (s : ℝ) + 3) + 1 := by
    have hle := honesGe.trans hisoBound
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hle
  have hlogGe : (n : ℝ) / (k + 1) - 3 ≤ Real.logb 2 (s : ℝ) := by
    have h1 : (n : ℝ) / (Real.logb 2 (s : ℝ) + 3) ≤ k + 1 := by linarith
    have h2 : (n : ℝ) ≤ (k + 1) * (Real.logb 2 (s : ℝ) + 3) :=
      (div_le_iff₀ (by linarith)).mp h1
    have h3 : (n : ℝ) / (k + 1) ≤ Real.logb 2 (s : ℝ) + 3 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hlower : (2 : ℝ) ^ ((n : ℝ) / (k + 1) - 3) ≤ (s : ℝ) := by
    calc (2 : ℝ) ^ ((n : ℝ) / (k + 1) - 3)
        ≤ (2 : ℝ) ^ (Real.logb 2 (s : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlogGe
      _ = (s : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  exact ⟨hlower, by exact_mod_cast hminLeUp⟩

/-! ### Theorem 21: Depth-three formula complexity of `PAR_n` -/

/-- Block-parity depth-three formula for `PAR_n` using `m` balanced blocks (`1 ≤ m ≤ n`):
OR over all `2^{m-1}` odd-parity block-parity vectors `z : BitString m` of the CNF asserting that
each block `j` has parity `z j`. -/
private noncomputable def blockParityFormula (n m : ℕ) : DepthThreeFormula n :=
  (univ.filter fun z : BitString m ↦ parity m z = true).toList.map fun z ↦
    (List.finRange m).flatMap fun j ↦ CNF.parityOnEq (balancedBlock n m j) (z j)

private theorem blockParityFormula_eval {n m : ℕ} (hm : 1 ≤ m) (x : BitString n) :
    (blockParityFormula n m).eval x = parity n x := by
  classical
  rw [DepthThreeFormula.eval_eq_any, Bool.eq_iff_iff, List.any_eq_true]
  simp only [blockParityFormula, List.mem_map, mem_toList, mem_filter, mem_univ, true_and]
  change (∃ φ, (∃ z, parity m z = true ∧ _) ∧ _) ↔ parityOn univ x = true
  rw [← balancedBlock_biUnion hm, parityOn_biUnion (balancedBlock_pairwiseDisjoint n m)]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hall⟩
    simp only [CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_implies,
      CNF.eval_parityOnEq_eq_true_iff] at hall
    have hEq : (fun j ↦ parityOn (balancedBlock n m j) x) = z := funext hall
    rw [hEq]
    exact hz
  · intro hpar
    let z : BitString m := fun j ↦ parityOn (balancedBlock n m j) x
    refine ⟨_, ⟨z, hpar, rfl⟩, ?_⟩
    simp only [CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_implies,
      CNF.eval_parityOnEq_eq_true_iff]
    intro j
    rfl

private theorem blockParityFormula_size_le {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (blockParityFormula n m).size ≤ 2 ^ (m - 1) * (m * 2 ^ ((n + m - 1) / m - 1)) := by
  classical
  rw [DepthThreeFormula.size_eq_sum_map_length, blockParityFormula]
  have hsingle : ∀ z : BitString m,
      ((List.finRange m).flatMap fun j ↦ CNF.parityOnEq (balancedBlock n m j) (z j)).length ≤
        m * 2 ^ ((n + m - 1) / m - 1) := by
    intro z
    rw [List.length_flatMap]
    have hterm : ∀ j ∈ List.finRange m,
        (CNF.parityOnEq (balancedBlock n m j) (z j)).length ≤ 2 ^ ((n + m - 1) / m - 1) := by
      intro j _
      rw [length_parityOnEq_eq_two_pow_sub_one (balancedBlock_nonempty hmn j)]
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.sub_le_sub_right (card_balancedBlock_le hm j) 1)
    have hsum : ∀ L : List (Fin m),
        (∀ j ∈ L, (CNF.parityOnEq (balancedBlock n m j) (z j)).length ≤
          2 ^ ((n + m - 1) / m - 1)) →
        (L.map fun j ↦ (CNF.parityOnEq (balancedBlock n m j) (z j)).length).sum ≤
          L.length * 2 ^ ((n + m - 1) / m - 1) := by
      intro L hL
      induction L with
      | nil => simp
      | cons j tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hL j List.mem_cons_self
        have h2 := ih fun j' hj' ↦ hL j' (List.mem_cons_of_mem _ hj')
        nlinarith
    simpa using hsum (List.finRange m) hterm
  have houter : ∀ L : List (BitString m),
      ((L.map fun z ↦
          (List.finRange m).flatMap fun j ↦
            CNF.parityOnEq (balancedBlock n m j) (z j)).map List.length).sum ≤
        L.length * (m * 2 ^ ((n + m - 1) / m - 1)) := by
    intro L
    induction L with
    | nil => simp
    | cons z tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hsingle z
      nlinarith
  have h1 := houter (univ.filter fun z : BitString m ↦ parity m z = true).toList
  rw [length_toList, card_filter_parity_eq_true hm] at h1
  exact h1

/-- **Theorem 21 (`thm:paritymain`)**: For every `n ≥ 1`, the minimum depth-three formula size of
`PAR_n` satisfies `2^{2√n - 5} ≤ L₃(PAR_n) ≤ 2^{2√n} · √n`. -/
theorem thm_parity_depthThree_formula {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ) - 5) ≤ (minDepthThreeSize (parity n) : ℝ) ∧
      (minDepthThreeSize (parity n) : ℝ) ≤
        (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
  classical
  -- Step 1: Lower bound via Duality + Theorem 19 (`thm_isolated_solutions_bound`) + AM-GM.
  have hparPos : 0 < minDepthThreeSize (parity n) := by
    rw [minDepthThreeSize_pos_iff]
    refine ⟨⟨fun i ↦ decide (i.val = 0), ?_⟩, ⟨fun _ ↦ false, ?_⟩⟩
    · let i₀ : Fin n := ⟨0, by omega⟩
      change parityOn univ (fun i : Fin n ↦ decide (i.val = 0)) = true
      rw [parityOn_eq_xor_erase (mem_univ i₀),
        parityOn_congr (y := fun _ ↦ false) (fun i hi ↦ by
          have hne : i.val ≠ 0 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
          simp [hne]),
        parityOn_eq_sum]
      simp only [← Bool.zero_eq_false, sum_const_zero, i₀, decide_true]; rfl
    · change parityOn univ (fun _ : Fin n ↦ false) = false
      simp [parityOn]
  have hadm := admissible_cnfClass hparPos
  have ⟨hdualLow, _⟩ := duality_cnf hparPos
  have hparOnesCard : #(ones (parity n)) = 2 ^ (n - 1) := by
    rw [ones_eq_filter]; exact card_filter_parity_eq_true hn
  have hparNe : (ones (parity n)).Nonempty :=
    card_pos.mp (hparOnesCard ▸ Nat.one_le_pow _ 2 (by norm_num))
  let μ := DistOn.uniform hparNe
  have hDle : cnfCorr (parity n) ≤ (2 : ℝ) ^ (5 - 2 * Real.sqrt (n : ℝ)) := by
    refine (hadm.maxOneSidedCorr_le_corrAtDist μ).trans (hadm.corrAtDist_le μ fun φ hφ ↦ ?_)
    rw [CircuitClass.corrPerSize_eq, cnfClass_eval, cnfClass_size, DistOn.probEvent_uniform hparNe]
    have hEq : (ones (parity n)).filter (fun x ↦ φ.eval x = true) = ones φ.eval := by
      ext x; simp only [mem_filter, mem_ones]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hφ.2 x h, h⟩⟩
    rw [hEq, hparOnesCard]
    by_cases hlen0 : φ.length = 0
    · rw [hlen0, Nat.cast_zero, div_zero]; positivity
    · have hsPos : 1 ≤ φ.length := Nat.pos_of_ne_zero hlen0
      have hsPosR : (1 : ℝ) ≤ (φ.length : ℝ) := by exact_mod_cast hsPos
      have honesIso := ones_subset_isolatedInputs_of_parity hφ.2
      set m := Nat.clog 2 φ.length
      have hφle2m : φ.length ≤ 2 ^ m := Nat.le_pow_clog (by norm_num : 1 < 2) φ.length
      have hmLeLog : (m : ℝ) ≤ Real.logb 2 (φ.length : ℝ) + 1 := clog_two_le_logb_add_one hsPos
      have hlogNonneg : 0 ≤ Real.logb 2 (φ.length : ℝ) := Real.logb_nonneg (by norm_num) hsPosR
      set L := Real.logb 2 (φ.length : ℝ) + 3
      have hLpos : 0 < L := by linarith
      have hisoBound : (#(ones φ.eval) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / L + 1) := by
        have h1 := (Nat.cast_le.mpr (card_le_card honesIso)).trans
          (thm_isolated_solutions_bound hφle2m)
        refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        have hdivLe : (n : ℝ) / L ≤ (n : ℝ) / ((m : ℝ) + 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
            (by dsimp only [L]; linarith)
        linarith
      have hφeqPow : (φ.length : ℝ) = (2 : ℝ) ^ (L - 3) := by
        dsimp only [L]
        rw [add_sub_cancel_right]
        exact (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      have hamgm : 2 * Real.sqrt (n : ℝ) ≤ (n : ℝ) / L + L := by
        have hsq : 0 ≤ (Real.sqrt (n : ℝ) - L) ^ 2 := sq_nonneg _
        have hmul : 2 * Real.sqrt (n : ℝ) * L ≤ (n : ℝ) + L ^ 2 := by
          have : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
          nlinarith
        have h1 : (2 * Real.sqrt (n : ℝ) - L) * L ≤ (n : ℝ) := by nlinarith
        have h2 : 2 * Real.sqrt (n : ℝ) - L ≤ (n : ℝ) / L := (le_div_iff₀ hLpos).mpr h1
        linarith
      have h2nm1 : ((2 ^ (n - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℝ) - 1) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
      rw [div_div, h2nm1, hφeqPow, ← Real.rpow_add (by norm_num)]
      calc (#(ones φ.eval) : ℝ) / (2 : ℝ) ^ ((n : ℝ) - 1 + (L - 3))
          ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) / L + 1) / (2 : ℝ) ^ ((n : ℝ) - 1 + (L - 3)) := by gcongr
        _ = (2 : ℝ) ^ (((n : ℝ) - (n : ℝ) / L + 1) - ((n : ℝ) - 1 + (L - 3))) :=
            (Real.rpow_sub (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ (5 - ((n : ℝ) / L + L)) := by congr 1; ring
        _ ≤ (2 : ℝ) ^ (5 - 2 * Real.sqrt (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlower : (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ) - 5) ≤ (minDepthThreeSize (parity n) : ℝ) := by
    have hDpos : 0 < cnfCorr (parity n) := hadm.maxOneSidedCorr_pos
    have hinvGe : (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ) - 5) ≤ (cnfCorr (parity n))⁻¹ := by
      have hneg : (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ) - 5) =
          ((2 : ℝ) ^ (5 - 2 * Real.sqrt (n : ℝ)))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
      rw [hneg]
      exact inv_anti₀ hDpos hDle
    exact hinvGe.trans hdualLow
  -- Step 2: Upper bound via `blockParityFormula n m` with `m = ⌊√n⌋` or `⌊√n⌋ + 1`.
  set r : ℕ := Nat.sqrt n
  have hr1 : 1 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hrSqLe : r * r ≤ n := Nat.sqrt_le n
  have hnLtSucc : n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt n
  have hrLeSqrt : (r : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg r) (Nat.cast_nonneg n)]
    exact_mod_cast (by simpa [sq] using hrSqLe : r ^ 2 ≤ n)
  have hupper : (minDepthThreeSize (parity n) : ℝ) ≤
      (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
    by_cases hcase : n ≤ r * r + r
    · -- Case A: `m = r`, `⌈n / r⌉ ≤ r + 1`.
      have hmn : r ≤ n := by nlinarith
      have hqLe : (n + r - 1) / r ≤ r + 1 := by
        have h1 : n + r ≤ r * (r + 2) := by nlinarith
        have h2 := Nat.div_lt_of_lt_mul (by omega : n + r - 1 < r * (r + 2))
        omega
      have hsz := (minDepthThreeSize_le (blockParityFormula_eval hr1)).trans
        (blockParityFormula_size_le hr1 hmn)
      have hsz2 : minDepthThreeSize (parity n) ≤ r * 2 ^ (2 * r - 1) := by
        have h1 : 2 ^ (r - 1) * (r * 2 ^ ((n + r - 1) / r - 1)) ≤ r * 2 ^ (2 * r - 1) := by
          have hpow : 2 ^ ((n + r - 1) / r - 1) ≤ 2 ^ r :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          calc 2 ^ (r - 1) * (r * 2 ^ ((n + r - 1) / r - 1))
              ≤ 2 ^ (r - 1) * (r * 2 ^ r) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left r hpow)
            _ = r * (2 ^ (r - 1) * 2 ^ r) := by ring
            _ = r * 2 ^ (2 * r - 1) := by rw [← pow_add]; congr 2; omega
        exact hsz.trans h1
      have hszR : (minDepthThreeSize (parity n) : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ (2 * r - 1) := by
        exact_mod_cast hsz2
      have hpowLe : (2 : ℝ) ^ (2 * r - 1) ≤ (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ)) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        linarith
      calc (minDepthThreeSize (parity n) : ℝ)
          ≤ (r : ℝ) * (2 : ℝ) ^ (2 * r - 1) := hszR
        _ ≤ Real.sqrt (n : ℝ) * (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := mul_comm _ _
    · -- Case B: `r^2 + r < n`, so `m = r + 1 ≤ n`, `⌈n / (r + 1)⌉ ≤ r + 1`, and `2r ≤ 2√n - 1`.
      push Not at hcase
      have hm1 : 1 ≤ r + 1 := by omega
      have hmn : r + 1 ≤ n := by nlinarith
      have hqLe : (n + (r + 1) - 1) / (r + 1) ≤ r + 1 := by
        have h1 : n + (r + 1) ≤ (r + 1) * (r + 2) := by nlinarith
        have h2 := Nat.div_lt_of_lt_mul (by omega : n + (r + 1) - 1 < (r + 1) * (r + 2))
        omega
      have hsz := (minDepthThreeSize_le (blockParityFormula_eval hm1)).trans
        (blockParityFormula_size_le hm1 hmn)
      have hsz2 : minDepthThreeSize (parity n) ≤ (r + 1) * 2 ^ (2 * r) := by
        have h1 : 2 ^ ((r + 1) - 1) * ((r + 1) * 2 ^ ((n + (r + 1) - 1) / (r + 1) - 1)) ≤
            (r + 1) * 2 ^ (2 * r) := by
          have hpow : 2 ^ ((n + (r + 1) - 1) / (r + 1) - 1) ≤ 2 ^ r :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          calc 2 ^ ((r + 1) - 1) * ((r + 1) * 2 ^ ((n + (r + 1) - 1) / (r + 1) - 1))
              ≤ 2 ^ r * ((r + 1) * 2 ^ r) := by
                simpa using Nat.mul_le_mul_left (2 ^ r) (Nat.mul_le_mul_left (r + 1) hpow)
            _ = (r + 1) * (2 ^ r * 2 ^ r) := by ring
            _ = (r + 1) * 2 ^ (2 * r) := by rw [← pow_add, two_mul]
        exact hsz.trans h1
      have hszR : (minDepthThreeSize (parity n) : ℝ) ≤ ((r : ℝ) + 1) * (2 : ℝ) ^ (2 * r) := by
        exact_mod_cast hsz2
      have h2rLe : (2 : ℝ) * (r : ℝ) ≤ 2 * Real.sqrt (n : ℝ) - 1 := by
        have hsq : ((r : ℝ) + 1 / 2) ^ 2 ≤ (n : ℝ) := by
          have hnatR : ((r : ℝ) * (r : ℝ) + (r : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hcase
          nlinarith
        have hhalf : (r : ℝ) + 1 / 2 ≤ Real.sqrt (n : ℝ) :=
          (Real.le_sqrt (by positivity) (Nat.cast_nonneg n)).mpr hsq
        linarith
      have hpowLe : (2 : ℝ) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ) - 1) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast; linarith
      have hr1Le : (r : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) := by
        have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        linarith
      calc (minDepthThreeSize (parity n) : ℝ)
          ≤ ((r : ℝ) + 1) * (2 : ℝ) ^ (2 * r) := hszR
        _ ≤ (2 * Real.sqrt (n : ℝ)) * (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ) - 1) := by gcongr
        _ = (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
            rw [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
  exact ⟨hlower, hupper⟩

/-! ### Section 1 `Corollary*`: Quadratic Separation Between Depth-Three Circuits and Formulas -/

/-- Upper bound on the shared-clause depth-three circuit size of `blockParityFormula n m`:
at most `2^{m - 1} + m · 2^{⌈n / m⌉}` gates. -/
private theorem depthThreeCircuitSize_blockParityFormula_le {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    depthThreeCircuitSize (blockParityFormula n m) ≤
      2 ^ (m - 1) + m * 2 ^ ((n + m - 1) / m) := by
  classical
  rw [depthThreeCircuitSize_eq, blockParityFormula]
  have hlen : ((univ.filter fun z : BitString m ↦ parity m z = true).toList.map fun z ↦
      (List.finRange m).flatMap fun j ↦ CNF.parityOnEq (balancedBlock n m j) (z j)).length =
      2 ^ (m - 1) := by
    rw [List.length_map, length_toList, card_filter_parity_eq_true hm]
  rw [hlen]
  apply Nat.add_le_add_left
  -- Every bottom clause belongs to `CNF.parityOnEq (balancedBlock n m j) b` for some `j : Fin m`,
  -- `b : Bool`.
  let allClauses : Finset (Finset (Literal (Fin n))) :=
    (univ : Finset (Fin m × Bool)).biUnion fun jb ↦
      ((CNF.parityOnEq (balancedBlock n m jb.1) jb.2).map List.toFinset).toFinset
  have hsub : (((univ.filter fun z : BitString m ↦ parity m z = true).toList.map fun z ↦
      (List.finRange m).flatMap fun j ↦
        CNF.parityOnEq (balancedBlock n m j) (z j)).flatten.map List.toFinset).toFinset ⊆
      allClauses := by
    intro C hC
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hC)
    obtain ⟨φ, hφ, hcφ⟩ := List.mem_flatten.mp hc
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hφ
    obtain ⟨j, _, hcj⟩ := List.mem_flatMap.mp hcφ
    exact mem_biUnion.mpr ⟨(j, z j), mem_univ _,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hcj, rfl⟩)⟩
  have hcardAll : #allClauses ≤ m * 2 ^ ((n + m - 1) / m) := by
    calc #allClauses
        ≤ ∑ jb : Fin m × Bool,
            #(((CNF.parityOnEq (balancedBlock n m jb.1) jb.2).map List.toFinset).toFinset) :=
          card_biUnion_le
      _ ≤ ∑ jb : Fin m × Bool, 2 ^ ((n + m - 1) / m - 1) := by
          refine sum_le_sum fun jb _ ↦ ?_
          calc #(((CNF.parityOnEq (balancedBlock n m jb.1) jb.2).map List.toFinset).toFinset)
              ≤ (CNF.parityOnEq (balancedBlock n m jb.1) jb.2).length :=
                (List.toFinset_card_le _).trans_eq (List.length_map _)
            _ = 2 ^ (#(balancedBlock n m jb.1) - 1) :=
                length_parityOnEq_eq_two_pow_sub_one (balancedBlock_nonempty hmn jb.1) jb.2
            _ ≤ 2 ^ ((n + m - 1) / m - 1) :=
                Nat.pow_le_pow_right (by norm_num)
                  (Nat.sub_le_sub_right (card_balancedBlock_le hm jb.1) 1)
      _ = (Fintype.card (Fin m × Bool)) * 2 ^ ((n + m - 1) / m - 1) := by
          rw [sum_const, card_univ, smul_eq_mul]
      _ = m * (2 * 2 ^ ((n + m - 1) / m - 1)) := by
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
      _ = m * 2 ^ ((n + m - 1) / m) := by
          congr 1
          rw [← pow_succ']
          congr 1
          have hqPos : 1 ≤ (n + m - 1) / m := by
            have := Nat.div_le_div_right (c := m) (show m ≤ n + m - 1 by omega)
            rw [Nat.div_self (by omega)] at this
            exact this
          omega
  exact (card_le_card hsub).trans hcardAll

/-- **Section 1 `Corollary*` (`depth3.tex:493`)**: For every `n ≥ 4`, let
`s := minDepthThreeCircuitSize (parity n)` be the minimum depth-three circuit size (with shared
bottom clauses) computing `PAR_n`. Then:
1. `n^{1/4} · 2^{√n - 1} ≤ s ≤ 9 · n^{1/4} · 2^{√n}` (that is, `s = Θ(n^{1/4} 2^{√n})`), and
2. `(1 / 5184) · s^2 / log₂ s ≤ L₃(PAR_n)` (that is, `L₃(PAR_n) = Ω(s^2 / log s)`),
establishing an almost-optimal quadratic separation between depth-three circuits and depth-three
formulas. -/
theorem cor_parity_circuit_vs_formula_separation {n : ℕ} (hn : 4 ≤ n) :
    let s : ℕ := minDepthThreeCircuitSize (parity n)
    ((n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (Real.sqrt (n : ℝ) - 1) ≤ (s : ℝ) ∧
      (s : ℝ) ≤ 9 * (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (Real.sqrt (n : ℝ))) ∧
    (1 / 5184 : ℝ) * ((s : ℝ) ^ 2 / Real.logb 2 (s : ℝ)) ≤
      (minDepthThreeSize (parity n) : ℝ) := by
  classical
  intro s
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrtGe2 : 2 ≤ Real.sqrt (n : ℝ) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have hquarterSq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hquarterPos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  -- Part 1a: Lower bound `n^{1/4} 2^{√n - 1} ≤ s` via `CslibFrontier` PPZ Theorem 6.
  have hsLow : (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (Real.sqrt (n : ℝ) - 1) ≤ (s : ℝ) := by
    obtain ⟨Fs, hFsev, hFssz⟩ := exists_of_minDepthThreeCircuitSize (parity n)
    have hppz := CNF.rpow_mul_two_rpow_sqrt_sub_one_le_of_any_eval_eq_parity hn
      (fun x ↦ (DepthThreeFormula.eval_eq_any Fs x).symm.trans (hFsev x))
    have hEq : (s : ℝ) = (Fs.length : ℝ) + (#(Fs.flatten.map List.toFinset).toFinset : ℝ) := by
      change (minDepthThreeCircuitSize (parity n) : ℝ) = _
      rw [← hFssz, depthThreeCircuitSize_eq]
      push_cast; rfl
    linarith
  -- Part 1b: Upper bound `s ≤ 9 · n^{1/4} 2^{√n}` via `blockParityFormula n m`.
  set b : ℝ := Real.logb 2 (n : ℝ) / 4
  have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2GtHalf : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2Lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hbNonneg : 0 ≤ b := by
    dsimp only [b]
    exact div_nonneg (Real.logb_nonneg (by norm_num) (by linarith)) (by norm_num)
  have hbGeHalf : (1 / 2 : ℝ) ≤ b := by
    dsimp only [b]
    have hlogGe2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hnPos]
      norm_num; linarith
    linarith
  have h2powB : (2 : ℝ) ^ b = (n : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp only [b]
    rw [div_eq_mul_inv, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hnPos]
    norm_num
  -- Key bound: `b ≤ n^{1/4}` (so `b^2 ≤ √n`) and `b + 1 ≤ √n`.
  have hbLeQuarter : b ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hlogQ : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (x := (n : ℝ) ^ (1 / 4 : ℝ) / 2) (by positivity)
      rw [Real.log_div hquarterPos.ne' (by norm_num)] at h1
      linarith
    have hlogN : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hEq : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) = (1 / 4 : ℝ) * Real.log (n : ℝ) :=
        Real.log_rpow hnPos (1 / 4 : ℝ)
      linarith
    dsimp only [b]
    rw [Real.logb, div_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hbSqLeSqrt : b ^ 2 ≤ Real.sqrt (n : ℝ) := by
    calc b ^ 2 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
      _ = Real.sqrt (n : ℝ) := hquarterSq
  have hbAdd1LeSqrt : b + 1 ≤ Real.sqrt (n : ℝ) := by
    have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_sqrt (by positivity)] at h1
    dsimp only [b]
    rw [Real.logb, div_div]
    have h2 : Real.log (n : ℝ) / (4 * Real.log 2) ≤ Real.sqrt (n : ℝ) - 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [mul_comm (Real.log 2) 4]
    linarith
  set x : ℝ := Real.sqrt (n : ℝ) + b
  set m : ℕ := Nat.ceil x
  have hxLeM : x ≤ (m : ℝ) := Nat.le_ceil x
  have hmLt : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hmn : m ≤ n := by
    have hxLe : x ≤ (n : ℝ) - 1 := by
      dsimp only [x]
      have hsqrtHalf : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by nlinarith
      linarith
    have hmLeR : (m : ℝ) ≤ (n : ℝ) := by
      have hceil : m ≤ n - 1 := Nat.ceil_le.mpr (by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith)
      have : m ≤ n := by omega
      exact_mod_cast this
    exact_mod_cast hmLeR
  have hqLe : (((n + m - 1) / m : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) - b + 2 := by
    have hnat : (n + m - 1) / m * m ≤ n + m - 1 := Nat.div_mul_le_self (n + m - 1) m
    have hR : (((n + m - 1) / m : ℕ) : ℝ) * (m : ℝ) ≤ (n : ℝ) + (m : ℝ) - 1 := by
      have h1 : (n + m - 1) / m * m + 1 ≤ n + m := by omega
      have h1R : (((n + m - 1) / m : ℕ) : ℝ) * (m : ℝ) + 1 ≤ (n : ℝ) + (m : ℝ) := by
        exact_mod_cast h1
      linarith
    have hmPosR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hdiv : (((n + m - 1) / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) + 1 := by
      have : (((n + m - 1) / m : ℕ) : ℝ) ≤ ((n : ℝ) + (m : ℝ) - 1) / (m : ℝ) :=
        (le_div_iff₀ hmPosR).mpr hR
      have h2 : ((n : ℝ) + (m : ℝ) - 1) / (m : ℝ) ≤ (n : ℝ) / (m : ℝ) + 1 := by
        rw [div_le_iff₀ hmPosR]
        have : ((n : ℝ) / (m : ℝ) + 1) * (m : ℝ) = (n : ℝ) + (m : ℝ) := by field_simp
        linarith
      linarith
    have hnx : (n : ℝ) / (m : ℝ) ≤ (n : ℝ) / x := by gcongr
    have hxEst : (n : ℝ) / x ≤ Real.sqrt (n : ℝ) - b + 1 := by
      rw [div_le_iff₀ (by positivity)]
      dsimp only [x]
      nlinarith
    linarith
  have hsUp : (s : ℝ) ≤ 9 * (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (Real.sqrt (n : ℝ)) := by
    have hminLe : s ≤ depthThreeCircuitSize (blockParityFormula n m) :=
      minDepthThreeCircuitSize_le (blockParityFormula_eval hm1)
    have hcircLe := hminLe.trans (depthThreeCircuitSize_blockParityFormula_le hm1 hmn)
    have hR : (s : ℝ) ≤ (2 : ℝ) ^ (m - 1) + (m : ℝ) * (2 : ℝ) ^ ((n + m - 1) / m) := by
      exact_mod_cast hcircLe
    have hterm1 : (2 : ℝ) ^ (m - 1) ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (Real.sqrt (n : ℝ)) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hm1, Nat.cast_one]
      calc (2 : ℝ) ^ ((m : ℝ) - 1)
          ≤ (2 : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (2 : ℝ) ^ (Real.sqrt (n : ℝ)) * (2 : ℝ) ^ b := Real.rpow_add (by norm_num) _ _
        _ = (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (Real.sqrt (n : ℝ)) := by rw [h2powB, mul_comm]
    have hterm2 : (m : ℝ) * (2 : ℝ) ^ ((n + m - 1) / m) ≤
        8 * (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (Real.sqrt (n : ℝ)) := by
      have hmLe2Sqrt : (m : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by dsimp only [x] at hmLt; linarith
      have h2q : (2 : ℝ) ^ ((n + m - 1) / m) ≤
          4 * (2 : ℝ) ^ (Real.sqrt (n : ℝ)) / (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast]
        calc (2 : ℝ) ^ (((n + m - 1) / m : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ (Real.sqrt (n : ℝ) - b + 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hqLe
          _ = (2 : ℝ) ^ (Real.sqrt (n : ℝ) - b) * (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_add (by norm_num) _ _
          _ = ((2 : ℝ) ^ (Real.sqrt (n : ℝ)) / (2 : ℝ) ^ b) * 4 := by
              rw [Real.rpow_sub (by norm_num)]; norm_num
          _ = 4 * (2 : ℝ) ^ (Real.sqrt (n : ℝ)) / (n : ℝ) ^ (1 / 4 : ℝ) := by
              rw [h2powB]; ring
      calc (m : ℝ) * (2 : ℝ) ^ ((n + m - 1) / m)
          ≤ (2 * Real.sqrt (n : ℝ)) *
              (4 * (2 : ℝ) ^ (Real.sqrt (n : ℝ)) / (n : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
        _ = 8 * (((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ)) *
              (2 : ℝ) ^ (Real.sqrt (n : ℝ)) := by rw [hquarterSq]; ring
        _ = 8 * (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (Real.sqrt (n : ℝ)) := by field_simp
    linarith
  -- Part 2: Quadratic separation `(1 / 5184) · s^2 / log₂ s ≤ L₃(PAR_n)`.
  have hsep : (1 / 5184 : ℝ) * ((s : ℝ) ^ 2 / Real.logb 2 (s : ℝ)) ≤
      (minDepthThreeSize (parity n) : ℝ) := by
    have hsPos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hsLow
    have hlogSGe : Real.sqrt (n : ℝ) / 2 ≤ Real.logb 2 (s : ℝ) := by
      have hpowEq : (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (Real.sqrt (n : ℝ) - 1) =
          (2 : ℝ) ^ (b + Real.sqrt (n : ℝ) - 1) := by
        rw [← h2powB, ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have h1 : (2 : ℝ) ^ (Real.sqrt (n : ℝ) / 2) ≤ (s : ℝ) := by
        calc (2 : ℝ) ^ (Real.sqrt (n : ℝ) / 2)
            ≤ (2 : ℝ) ^ (b + Real.sqrt (n : ℝ) - 1) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (Real.sqrt (n : ℝ) - 1) := hpowEq.symm
          _ ≤ (s : ℝ) := hsLow
      exact (Real.le_logb_iff_rpow_le (by norm_num) hsPos).mpr h1
    have hlogSPos : 0 < Real.logb 2 (s : ℝ) := by linarith
    have hsSqLe : (s : ℝ) ^ 2 ≤ 81 * Real.sqrt (n : ℝ) * (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ)) := by
      have h1 : (s : ℝ) ^ 2 ≤
          (9 * (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (Real.sqrt (n : ℝ))) ^ 2 := by
        nlinarith [hsUp, hsPos]
      have h2 : (9 * (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (Real.sqrt (n : ℝ))) ^ 2 =
          81 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * ((2 : ℝ) ^ (Real.sqrt (n : ℝ))) ^ 2 := by ring
      have h3 : ((2 : ℝ) ^ (Real.sqrt (n : ℝ))) ^ 2 = (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ)) := by
        rw [sq, ← Real.rpow_add (by norm_num), two_mul]
      rw [hquarterSq, h3] at h2
      linarith
    have hratio : (s : ℝ) ^ 2 / Real.logb 2 (s : ℝ) ≤
        162 * (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ)) := by
      calc (s : ℝ) ^ 2 / Real.logb 2 (s : ℝ)
          ≤ (81 * Real.sqrt (n : ℝ) * (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ))) /
              (Real.sqrt (n : ℝ) / 2) := by gcongr
        _ = 162 * (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ)) := by
            have hsqPos : Real.sqrt (n : ℝ) ≠ 0 := by linarith
            field_simp; ring
    have hL3 := (thm_parity_depthThree_formula (by omega : 1 ≤ n)).1
    have h5 : (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ)) = 32 * (2 : ℝ) ^ (2 * Real.sqrt (n : ℝ) - 5) := by
      rw [Real.rpow_sub (by norm_num)]; norm_num; ring
    linarith
  exact ⟨⟨hsLow, hsUp⟩, hsep⟩

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witness -/

/-- Unconditional non-degenerate witness showing that `cnfClass 2` is admissible for `parity 2`
(a non-constant Boolean function on `2` bits), establishing joint non-vacuity of
`CircuitClass.duality`, `duality_cnf`, and `exists_invariant_hardest_dist`. -/
theorem witness_admissible_cnfClass_parity_two :
    (cnfClass 2).Admissible (parity 2) ∧ 2 ≤ (ones (parity 2)).card := by
  have hcard : (ones (parity 2)).card = 2 := by
    rw [ones_eq_filter]
    exact card_filter_parity_eq_true (n := 2) (by norm_num)
  have hpos : 0 < minDepthThreeSize (parity 2) := by
    rw [minDepthThreeSize_pos_iff]
    refine ⟨⟨fun i ↦ decide (i.val = 0), ?_⟩, ⟨fun _ ↦ false, ?_⟩⟩
    · decide
    · decide
  exact ⟨admissible_cnfClass hpos, by omega⟩

end Papers.arxiv_1705_03588
