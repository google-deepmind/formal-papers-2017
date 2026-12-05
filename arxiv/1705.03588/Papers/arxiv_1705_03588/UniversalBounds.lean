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
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Probability.PMF.Uniform
public import PaperLib.Computability.Circuit.DepthThree
public import Papers.arxiv_1705_03588.Defs
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1705_03588.Duality

/-!
# Universal Bounds on Depth-Three Formulas and Depth-Two Approximation (Section 5)

Formalizes Section 5 of Shuichi Hirahara, "A Duality Between Depth-Three Formulas and
Approximation by Depth-Two" (`arXiv:1705.03588`):

- `fact_cover_by_sphere` (`fact:coverbysphere`): partition of `{0,1}^D` (`D = 2^d`) into unit
  Hamming spheres centered at the extended Hamming code `A_D`, with `|A_D| * D = 2^D`.
- `fact_sphere_cnf_size`: each unit Hamming sphere `S_a` is computed by a CNF of size `≤ D^2`.
- `fact_clause_in_sphere` (`fact:clauseinsphere`): any function restricted to `S_a` agrees with a
  single clause.
- `lemma_universal_bound` (`lemma:universalbound`): `L₃(f) ≤ 2^{n+3} / n` for every `f` and
  `n ≥ 1`.
- `remark_universal_bound_tight`: counting lower bound showing `L₃(f) ≥ 2^n / (4n)` for some `f`.
- `claim_random_func_approx_prob`: tail bound `2^{-ε 2^{n-4}}` on a random function being
  approximated with advantage `ε` by a fixed CNF `φ` (via Hoeffding's inequality).
- `thm_universal_approximator` (`thm:universalapproximator`): tight universal upper (`ε 2^{n+3}/n`)
  and existential lower (`ε 2^{n-7}/n`) bounds on one-sided-error CNF approximation.
-/

public section

namespace Papers.arxiv_1705_03588

open Finset Cslib Cslib.Logic.PL PaperLib.Circuit

/-! ### Unit Hamming spheres and the Hamming-code partition -/

/-- The unit Hamming sphere `S_a ⊆ {0,1}^D` of strings differing from `a` in exactly one bit. -/
def unitSphere {D : ℕ} (a : BitString D) : Finset (BitString D) :=
  univ.filter fun y ↦ #{i : Fin D | y i ≠ a i} = 1

/-- `y ∈ unitSphere a` iff `y` is obtained from `a` by flipping a single coordinate. -/
theorem mem_unitSphere_iff {D : ℕ} {a y : BitString D} :
    y ∈ unitSphere a ↔ ∃ i : Fin D, y = Function.update a i (!a i) := by
  classical
  simp only [unitSphere, mem_filter, mem_univ, true_and, card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, funext fun k ↦ ?_⟩
    by_cases hki : k = i
    · subst hki
      have hkMem : k ∈ univ.filter fun j ↦ y j ≠ a j := by rw [hi]; exact mem_singleton_self k
      have hne : y k ≠ a k := (mem_filter.mp hkMem).2
      rw [Function.update_self]
      cases hy : y k <;> cases ha : a k <;> simp_all
    · rw [Function.update_of_ne hki]
      by_contra hne
      have hk : k ∈ (univ.filter fun j ↦ y j ≠ a j) := mem_filter.mpr ⟨mem_univ _, hne⟩
      rw [hi, mem_singleton] at hk
      exact hki hk
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]

/-- Every unit Hamming sphere `unitSphere a` in `{0,1}^D` has cardinality `D`. -/
theorem card_unitSphere {D : ℕ} (a : BitString D) : #(unitSphere a) = D := by
  classical
  have hbi : #(unitSphere a) = #(univ : Finset (Fin D)) := by
    refine (card_nbij (fun i : Fin D ↦ Function.update a i (!a i)) ?_ ?_ ?_).symm
    · intro i _; exact mem_unitSphere_iff.mpr ⟨i, rfl⟩
    · intro i _ j _ h
      by_contra hne
      have := congrFun h i
      dsimp only at this
      rw [Function.update_self, Function.update_of_ne hne] at this
      exact Bool.not_ne_self (a i) this
    · intro y hy
      obtain ⟨i, rfl⟩ := mem_unitSphere_iff.mp hy
      exact ⟨i, mem_univ _, rfl⟩
  simpa using hbi

/-- Parity-check syndrome `H : {0,1}^{2^d} → {0,1}^d` whose `i`-th column is the binary
representation of `i ∈ {0, ..., 2^d - 1}`. -/
private def hammingSyndrome (d : ℕ) (y : BitString (2 ^ d)) : BitString d :=
  fun j ↦ parityOn (univ.filter fun i : Fin (2 ^ d) ↦ i.val.testBit j.val = true) y

private theorem hammingSyndrome_update (d : ℕ) (y : BitString (2 ^ d)) (i : Fin (2 ^ d))
    (j : Fin d) :
    hammingSyndrome d (Function.update y i (!y i)) j =
      xor (hammingSyndrome d y j) (i.val.testBit j.val) := by
  dsimp only [hammingSyndrome]
  by_cases h : i.val.testBit j.val = true
  · have hi : i ∈ univ.filter fun i : Fin (2 ^ d) ↦ i.val.testBit j.val = true :=
      mem_filter.mpr ⟨mem_univ _, h⟩
    rw [parityOn_update_not hi, h, Bool.xor_true]
  · have hfalse : i.val.testBit j.val = false := Bool.eq_false_iff.mpr h
    have hi : i ∉ univ.filter fun i : Fin (2 ^ d) ↦ i.val.testBit j.val = true := by
      simp [h]
    rw [parityOn_update_of_notMem hi, hfalse, Bool.xor_false]

private theorem sum_toNat_mul_two_pow_lt (d : ℕ) (b : BitString d) :
    ∑ j : Fin d, (b j).toNat * 2 ^ j.val < 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun j : Fin d ↦ b j.castSucc)
    have h2 : (b (Fin.last d)).toNat * 2 ^ d ≤ 2 ^ d := by
      cases b (Fin.last d) <;> simp
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

private theorem testBit_sum_toNat_mul_two_pow (d : ℕ) (b : BitString d) (k : ℕ) :
    (∑ j : Fin d, (b j).toNat * 2 ^ j.val).testBit k =
      if h : k < d then b ⟨k, h⟩ else false := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set S := ∑ j : Fin d, (b j.castSucc).toNat * 2 ^ j.val
    have hSlt : S < 2 ^ d := sum_toNat_mul_two_pow_lt d (fun j ↦ b j.castSucc)
    have hadd : (S + (b (Fin.last d)).toNat * 2 ^ d).testBit k =
        if k < d then S.testBit k else
          if k = d then b (Fin.last d) else false := by
      have hdiv : (S + (b (Fin.last d)).toNat * 2 ^ d) =
          (b (Fin.last d)).toNat * 2 ^ d + S := add_comm _ _
      rw [hdiv]
      cases hlast : b (Fin.last d)
      · simp only [Bool.toNat_false, zero_mul, zero_add]
        by_cases hk : k < d
        · simp [hk]
        · have hge : d ≤ k := Nat.le_of_not_lt hk
          have hlt2 : S < 2 ^ k := hSlt.trans_le (Nat.pow_le_pow_right (by norm_num) hge)
          simp [hk, Nat.testBit_lt_two_pow hlt2]
      · simp only [Bool.toNat_true, one_mul]
        by_cases hk : k < d
        · simp only [hk, ↓reduceIte]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ d = 2 ^ k * 2 ^ (d - k) := by rw [← pow_add, Nat.add_sub_cancel' hk.le]
          rw [hpow, Nat.mul_add_div (Nat.two_pow_pos k)]
          have h2dvd : 2 ∣ 2 ^ (d - k) := dvd_pow_self 2 (by omega)
          obtain ⟨q, hq⟩ := h2dvd
          rw [hq]
          simp [Nat.add_mod]
        · by_cases hkd : k = d
          · subst hkd
            simp only [lt_irrefl, ↓reduceIte]
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hdiv1 : (2 ^ k + S) / 2 ^ k = 1 := by
              calc (2 ^ k + S) / 2 ^ k = (2 ^ k * 1 + S) / 2 ^ k := by rw [mul_one]
                _ = 1 + S / 2 ^ k := Nat.mul_add_div (Nat.two_pow_pos k) 1 S
                _ = 1 := by rw [Nat.div_eq_of_lt hSlt]
            rw [hdiv1]; rfl
          · have hgt : d < k := by omega
            simp only [hk, hkd, ↓reduceIte]
            have h1 : 2 ^ d + S < 2 ^ (d + 1) := by rw [pow_succ]; omega
            exact Nat.testBit_lt_two_pow
              (h1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hadd]
    by_cases hk : k < d
    · have hk1 : k < d + 1 := by omega
      simp only [hk, hk1, ↓reduceIte, ↓reduceDIte]
      rw [ih (fun j ↦ b j.castSucc) k]; simp only [hk, ↓reduceDIte]; rfl
    · by_cases hkd : k = d
      · subst hkd; have hk1 : k < k + 1 := by omega
        simp only [lt_irrefl, hk1, ↓reduceIte, ↓reduceDIte]; rfl
      · have hk1 : ¬(k < d + 1) := by omega
        simp only [hk, hkd, hk1, ↓reduceIte, ↓reduceDIte]

/-- **Fact 15 (`fact:coverbysphere`)**: For `D = 2^d`, there exists `A_D ⊆ {0,1}^D` (the kernel of
the parity-check matrix `H`) such that the unit Hamming spheres `{S_a | a ∈ A_D}` partition
`{0,1}^D`, and `|A_D| * D = 2^D`. -/
theorem fact_cover_by_sphere (d : ℕ) :
    ∃ A : Finset (BitString (2 ^ d)),
      (∀ y : BitString (2 ^ d), ∃! a ∈ A, y ∈ unitSphere a) ∧
      #A * 2 ^ d = 2 ^ (2 ^ d) := by
  classical
  let A : Finset (BitString (2 ^ d)) :=
    univ.filter fun a ↦ ∀ j : Fin d, hammingSyndrome d a j = false
  have hpart : ∀ y : BitString (2 ^ d), ∃! a ∈ A, y ∈ unitSphere a := by
    intro y
    let idx : Fin (2 ^ d) :=
      ⟨∑ j : Fin d, (hammingSyndrome d y j).toNat * 2 ^ j.val, sum_toNat_mul_two_pow_lt d _⟩
    let a₀ : BitString (2 ^ d) := Function.update y idx (!y idx)
    have ha₀A : a₀ ∈ A := by
      refine mem_filter.mpr ⟨mem_univ _, fun j ↦ ?_⟩
      rw [hammingSyndrome_update]
      have htb : idx.val.testBit j.val = hammingSyndrome d y j := by
        simpa [idx, j.isLt] using testBit_sum_toNat_mul_two_pow d (hammingSyndrome d y) j.val
      rw [htb, Bool.xor_self]
    have hyIn : y ∈ unitSphere a₀ := by
      rw [mem_unitSphere_iff]
      refine ⟨idx, funext fun k ↦ ?_⟩
      by_cases hk : k = idx
      · subst hk; simp [a₀]
      · simp [a₀, Function.update_of_ne hk]
    refine ⟨a₀, ⟨ha₀A, hyIn⟩, ?_⟩
    rintro a ⟨haA, hya⟩
    obtain ⟨i, rfl_y⟩ := mem_unitSphere_iff.mp hya
    have haEq : a = Function.update y i (!y i) := by
      funext k
      by_cases hk : k = i
      · subst hk; rw [Function.update_self, rfl_y, Function.update_self, Bool.not_not]
      · rw [Function.update_of_ne hk, rfl_y, Function.update_of_ne hk]
    have hiEq : i = idx := by
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < d
      · have h1 : hammingSyndrome d a ⟨k, hk⟩ = false := (mem_filter.mp haA).2 ⟨k, hk⟩
        rw [haEq, hammingSyndrome_update] at h1
        have htb1 : i.val.testBit k = hammingSyndrome d y ⟨k, hk⟩ := by
          revert h1
          cases hammingSyndrome d y ⟨k, hk⟩ <;> cases i.val.testBit k <;> decide
        have htb2 : idx.val.testBit k = hammingSyndrome d y ⟨k, hk⟩ := by
          simpa [idx, hk] using testBit_sum_toNat_mul_two_pow d (hammingSyndrome d y) k
        exact htb1.trans htb2.symm
      · have hge : d ≤ k := Nat.le_of_not_lt hk
        have h1 : i.val < 2 ^ k := i.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) hge)
        have h2 : idx.val < 2 ^ k := idx.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) hge)
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
    rw [haEq, hiEq]
  refine ⟨A, hpart, ?_⟩
  have hdisj : (A : Set (BitString (2 ^ d))).PairwiseDisjoint unitSphere := by
    intro a₁ ha₁ a₂ ha₂ hne
    rw [Function.onFun, disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨aStar, _, huniq⟩ := hpart y
    exact hne ((huniq a₁ ⟨ha₁, hy₁⟩).trans (huniq a₂ ⟨ha₂, hy₂⟩).symm)
  have hunion : A.biUnion unitSphere = univ := by
    ext y
    simp only [mem_biUnion, mem_univ, iff_true]
    obtain ⟨a, ⟨ha, hy⟩, _⟩ := hpart y
    exact ⟨a, ha, hy⟩
  have hcard : #(A.biUnion unitSphere) = ∑ a ∈ A, #(unitSphere a) := card_biUnion hdisj
  rw [hunion, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  rw [sum_congr rfl (fun a _ ↦ card_unitSphere a), sum_const, smul_eq_mul] at hcard
  exact hcard.symm

/-- **Fact 16 (`depth3.tex:1246`)**: For `D ≥ 1` and any `a ∈ {0,1}^D`, the characteristic
function of the unit sphere `S_a` is computed by a CNF formula `φ_a` of size at most `D^2`. -/
theorem fact_sphere_cnf_size {D : ℕ} (hD : 1 ≤ D) (a : BitString D) :
    ∃ φ : CNF (Fin D), φ.length ≤ D ^ 2 ∧
      ∀ y : BitString D, φ.eval y = true ↔ y ∈ unitSphere a := by
  classical
  let c₀ : Clause (Fin D) := (List.finRange D).map fun i ↦ (i, !a i)
  let pairClauses : CNF (Fin D) :=
    (List.finRange D).flatMap fun i ↦
      ((List.finRange D).filter fun j ↦ decide (i.val < j.val)).map fun j ↦ [(i, a i), (j, a j)]
  let φ : CNF (Fin D) := c₀ :: pairClauses
  refine ⟨φ, ?_, ?_⟩
  · have hpairLen : pairClauses.length ≤ D * (D - 1) := by
      rw [List.length_flatMap]
      have hle : ∀ i ∈ List.finRange D,
          (((List.finRange D).filter fun j ↦ decide (i.val < j.val)).map
            fun j ↦ [(i, a i), (j, a j)]).length ≤ D - 1 := by
        intro i _
        rw [List.length_map]
        have hlt : ((List.finRange D).filter fun j ↦ decide (i.val < j.val)).length < D := by
          have hsub : ((List.finRange D).filter fun j ↦ decide (i.val < j.val)).toFinset ⊂
              (univ : Finset (Fin D)) := by
            rw [ssubset_iff_subset_ne]
            refine ⟨subset_univ _, fun heq ↦ ?_⟩
            have hi : i ∈ ((List.finRange D).filter fun j ↦ decide (i.val < j.val)).toFinset := by
              rw [heq]; exact mem_univ i
            simp at hi
          have hnodup : ((List.finRange D).filter fun j ↦ decide (i.val < j.val)).Nodup :=
            (List.nodup_finRange D).filter _
          rw [← List.toFinset_card_of_nodup hnodup]
          simpa using card_lt_card hsub
        omega
      have hsum : ∀ L : List (Fin D),
          (∀ i ∈ L, (((List.finRange D).filter fun j ↦ decide (i.val < j.val)).map
            fun j ↦ [(i, a i), (j, a j)]).length ≤ D - 1) →
          (L.map fun i ↦ (((List.finRange D).filter fun j ↦ decide (i.val < j.val)).map
            fun j ↦ [(i, a i), (j, a j)]).length).sum ≤ L.length * (D - 1) := by
        intro L hL
        induction L with
        | nil => simp
        | cons i tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hL i List.mem_cons_self
          have h2 := ih fun j hj ↦ hL j (List.mem_cons_of_mem _ hj)
          nlinarith
      simpa using hsum (List.finRange D) hle
    have hsq : 1 + D * (D - 1) ≤ D ^ 2 := by
      cases D with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, sq]
        nlinarith
    simp only [φ, List.length_cons]
    omega
  · intro y
    rw [CNF.eval_eq_true_iff, mem_unitSphere_iff]
    constructor
    · intro h
      have hc₀ := (Clause.eval_eq_true_iff y c₀).mp (h c₀ List.mem_cons_self)
      obtain ⟨l, hl, hly⟩ := hc₀
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      refine ⟨i, funext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simpa using hly
      · rw [Function.update_of_ne hji]
        by_contra hne
        have hltOrGt : i.val < j.val ∨ j.val < i.val := by
          have : i.val ≠ j.val := fun heq ↦ hji (Fin.ext heq.symm)
          omega
        rcases hltOrGt with hlt | hgt
        · have hmem : [(i, a i), (j, a j)] ∈ φ := by
            refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
            exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hlt]⟩,
              rfl⟩
          have hev := (Clause.eval_eq_true_iff y _).mp (h _ hmem)
          obtain ⟨l', hl', hl'y⟩ := hev
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
          rcases hl' with rfl | rfl
          · exact Bool.not_ne_self (a i) (hly.symm.trans hl'y)
          · exact hne hl'y
        · have hmem : [(j, a j), (i, a i)] ∈ φ := by
            refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩)
            exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hgt]⟩,
              rfl⟩
          have hev := (Clause.eval_eq_true_iff y _).mp (h _ hmem)
          obtain ⟨l', hl', hl'y⟩ := hev
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
          rcases hl' with rfl | rfl
          · exact hne hl'y
          · exact Bool.not_ne_self (a i) (hly.symm.trans hl'y)
    · rintro ⟨i₀, rfl⟩ c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · refine (Clause.eval_eq_true_iff _ c₀).mpr ⟨(i₀, !a i₀), ?_, by simp⟩
        exact List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩
      · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc'
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
        have hlt : i.val < j.val := by simpa using (List.mem_filter.mp hj).2
        rw [Clause.eval_eq_true_iff]
        by_cases hii₀ : i = i₀
        · have hji₀ : j ≠ i₀ := fun h ↦ by subst h; subst hii₀; omega
          exact ⟨(j, a j), List.mem_cons_of_mem _ List.mem_cons_self, by
            simp [Function.update_of_ne hji₀]⟩
        · exact ⟨(i, a i), List.mem_cons_self, by simp [Function.update_of_ne hii₀]⟩

/-- **Fact 17 (`fact:clauseinsphere`)**: For any `g : {0,1}^D → {0,1}` and `a ∈ {0,1}^D`, there
exists a single clause `C_a^g` that agrees with `g` on every `y ∈ unitSphere a`. -/
theorem fact_clause_in_sphere {D : ℕ} (g : BooleanFunction D) (a : BitString D) :
    ∃ c : Clause (Fin D), ∀ y ∈ unitSphere a, c.eval y = g y := by
  let c : Clause (Fin D) :=
    ((List.finRange D).filter fun i ↦ g (Function.update a i (!a i))).map fun i ↦ (i, !a i)
  refine ⟨c, fun y hy ↦ ?_⟩
  obtain ⟨i₀, rfl⟩ := mem_unitSphere_iff.mp hy
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hly⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have hgi : g (Function.update a i (!a i)) = true := (List.mem_filter.mp hi).2
    have hiEq : i = i₀ := by
      by_contra hne
      rw [Function.update_of_ne hne] at hly
      exact Bool.not_ne_self (a i) hly.symm
    exact hiEq ▸ hgi
  · intro hg
    refine ⟨(i₀, !a i₀), List.mem_map.mpr ⟨i₀, List.mem_filter.mpr ⟨List.mem_finRange i₀, hg⟩, rfl⟩,
      by simp⟩

/-! ### Lemma 14: Universal depth-three formula upper bound `L₃(f) ≤ 2^{n+3} / n` -/

private theorem sq_le_two_pow_succ (m : ℕ) : m ^ 2 ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    match k with
    | 0 => norm_num
    | 1 => norm_num
    | 2 => norm_num
    | k' + 3 =>
      have hstep : (k' + 4) ^ 2 ≤ 2 * (k' + 3) ^ 2 := by
        calc (k' + 4) ^ 2 = k' ^ 2 + 8 * k' + 16 := by ring
          _ ≤ 2 * (k' ^ 2 + 6 * k' + 9) := by nlinarith
          _ = 2 * (k' + 3) ^ 2 := by ring
      calc (k' + 3 + 1) ^ 2 = (k' + 4) ^ 2 := by ring
        _ ≤ 2 * (k' + 3) ^ 2 := hstep
        _ ≤ 2 * 2 ^ (k' + 3 + 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k' + 3 + 1 + 1) := by ring

private theorem clause_eval_append {V : Type*} (x : V → Bool) (c₁ c₂ : Clause V) :
    Clause.eval x (c₁ ++ c₂) = (Clause.eval x c₁ || Clause.eval x c₂) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff,
    Clause.eval_eq_true_iff]
  simp only [List.mem_append]
  exact ⟨fun ⟨l, hl, h⟩ ↦ hl.elim (fun h1 ↦ Or.inl ⟨l, h1, h⟩) (fun h2 ↦ Or.inr ⟨l, h2, h⟩),
    fun h ↦ h.elim (fun ⟨l, h1, h⟩ ↦ ⟨l, Or.inl h1, h⟩) (fun ⟨l, h2, h⟩ ↦ ⟨l, Or.inr h2, h⟩)⟩

/-- **Lemma 14 (`lemma:universalbound`)**: Every Boolean function `f : {0,1}^n → {0,1}` (`n ≥ 1`)
admits a depth-three formula of size at most `2^{n+3} / n`. -/
theorem lemma_universal_bound {n : ℕ} (hn : 1 ≤ n) (f : BooleanFunction n) :
    (minDepthThreeSize f : ℝ) ≤ (2 : ℝ) ^ (n + 3) / (n : ℝ) := by
  classical
  by_cases hn1 : n = 1
  · subst hn1
    -- Any 1-bit Boolean function has a CNF of size `≤ 2`, hence depth-3 size `≤ 2 ≤ 16`.
    let φ : CNF (Fin 1) :=
      (univ.filter fun y : BitString 1 ↦ f y = false).toList.map fun y ↦ [(0, !y 0)]
    have hφev : ∀ x, φ.eval x = f x := by
      intro x
      rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff]
      simp only [φ, List.mem_map, mem_toList, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        by_contra hne
        have hfx : f x = false := Bool.eq_false_iff.mpr hne
        have h1 := (Clause.eval_eq_true_iff x [(0, !x 0)]).mp (h _ ⟨x, hfx, rfl⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        obtain ⟨_, rfl, hx⟩ := h1
        simp at hx
      · rintro hfx _ ⟨y, hfy, rfl⟩
        rw [Clause.eval_eq_true_iff]
        have hxy : x ≠ y := fun heq ↦ Bool.noConfusion (hfx.symm.trans (heq ▸ hfy))
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
        rw [Subsingleton.elim i 0] at hi
        refine ⟨(0, !y 0), List.mem_cons_self, ?_⟩
        cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp_all
    have hle : minDepthThreeSize f ≤ 2 := by
      have h1 : minDepthThreeSize f ≤ DepthThreeFormula.size [φ] :=
        minDepthThreeSize_le (F := [φ]) fun x ↦ by simp [DepthThreeFormula.eval_cons, hφev x]
      have hlen : φ.length ≤ 2 := by
        simp only [φ, List.length_map, length_toList]
        exact (card_le_univ _).trans_eq (by simp)
      rw [DepthThreeFormula.size_cons, DepthThreeFormula.size_nil, add_zero] at h1
      exact h1.trans hlen
    have hR : (minDepthThreeSize f : ℝ) ≤ 2 := by exact_mod_cast hle
    norm_num
    linarith
  · have hn2 : 2 ≤ n := by omega
    set d : ℕ := Nat.log 2 (n / 2)
    set D : ℕ := 2 ^ d
    have hDpos : 1 ≤ D := Nat.one_le_pow d 2 (by norm_num)
    have hDle : D ≤ n / 2 := Nat.pow_log_le_self 2 (by omega : n / 2 ≠ 0)
    have hDlt : n / 2 < 2 * D := by
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / 2)
      change n / 2 < 2 ^ (d + 1) at hlt
      rw [pow_succ, mul_comm] at hlt
      exact hlt
    have hnLe4D : n ≤ 4 * D := by omega
    have hDleN : D ≤ n := by omega
    obtain ⟨A, hApart, hAcard⟩ := fact_cover_by_sphere d
    let splitLeft (x : BitString n) : BitString D := fun i ↦ x ⟨i.val, by omega⟩
    let splitRight (x : BitString n) : BitString (n - D) := fun j ↦ x ⟨D + j.val, by omega⟩
    let joinVec (y : BitString D) (z : BitString (n - D)) : BitString n := fun k ↦
      if h : k.val < D then y ⟨k.val, h⟩ else z ⟨k.val - D, by omega⟩
    have hjoinSplit : ∀ x : BitString n, joinVec (splitLeft x) (splitRight x) = x := by
      intro x
      funext k
      dsimp only [joinVec, splitLeft, splitRight]
      split_ifs with h
      · rfl
      · congr 1; apply Fin.ext; dsimp only; omega
    have hsplitLeftJoin : ∀ y z, splitLeft (joinVec y z) = y := by
      intro y z
      funext i
      simp [splitLeft, joinVec, i.isLt]
    have hsplitRightJoin : ∀ y z, splitRight (joinVec y z) = z := by
      intro y z
      funext j
      have hnot : ¬(D + j.val < D) := by omega
      simp only [splitRight, joinVec, hnot, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    let liftClauseLeft (c : Clause (Fin D)) : Clause (Fin n) :=
      c.map fun l ↦ (⟨l.1.val, by omega⟩, l.2)
    have hliftLeftEval : ∀ (c : Clause (Fin D)) (x : BitString n),
        (liftClauseLeft c).eval x = c.eval (splitLeft x) := by
      intro c x
      rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
      simp only [liftClauseLeft, List.mem_map, splitLeft]
      constructor
      · rintro ⟨_, ⟨l, hl, rfl⟩, hlx⟩; exact ⟨l, hl, hlx⟩
      · rintro ⟨l, hl, hlx⟩; exact ⟨(⟨l.1.val, by omega⟩, l.2), ⟨l, hl, rfl⟩, hlx⟩
    let rightExcl (w : BitString (n - D)) : Clause (Fin n) :=
      (List.finRange (n - D)).map fun j ↦ (⟨D + j.val, by omega⟩, !w j)
    have hrightExclEval : ∀ (w : BitString (n - D)) (x : BitString n),
        (rightExcl w).eval x = true ↔ splitRight x ≠ w := by
      intro w x
      rw [Clause.eval_eq_true_iff, Function.ne_iff]
      simp only [rightExcl, List.mem_map, List.mem_finRange, true_and, splitRight]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, hxj⟩
        exact ⟨j, by simpa [Bool.eq_not_iff] using hxj⟩
      · rintro ⟨j, hne⟩
        exact ⟨(⟨D + j.val, by omega⟩, !w j), ⟨j, rfl⟩, by simpa [Bool.eq_not_iff] using hne⟩
    -- Build CNF `ψ a` for each `a ∈ A`.
    have hφEx (a : BitString D) := fact_sphere_cnf_size hDpos a
    choose φSphere hφLen hφEv using hφEx
    have hcEx (a : BitString D) (w : BitString (n - D)) :=
      fact_clause_in_sphere (fun y ↦ f (joinVec y w)) a
    choose clSphere hclEv using hcEx
    let ψ (a : BitString D) : CNF (Fin n) :=
      ((φSphere a).map liftClauseLeft) ++
        ((univ : Finset (BitString (n - D))).toList.map fun w ↦
          liftClauseLeft (clSphere a w) ++ rightExcl w)
    have hψLen : ∀ a : BitString D, (ψ a).length ≤ D ^ 2 + 2 ^ (n - D) := by
      intro a
      simp only [ψ, List.length_append, List.length_map, length_toList, card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.add_le_add_right (hφLen a) _
    have hψEv : ∀ (a : BitString D) (x : BitString n),
        (ψ a).eval x = true ↔ splitLeft x ∈ unitSphere a ∧ f x = true := by
      intro a x
      rw [CNF.eval_eq_true_iff]
      simp only [ψ, List.mem_append, List.mem_map, mem_toList, mem_univ, true_and]
      constructor
      · intro h
        have hS : splitLeft x ∈ unitSphere a := by
          rw [← hφEv a (splitLeft x), CNF.eval_eq_true_iff]
          intro c hc
          have h1 := h (liftClauseLeft c) (Or.inl ⟨c, hc, rfl⟩)
          rwa [hliftLeftEval] at h1
        refine ⟨hS, ?_⟩
        have h2 := h (liftClauseLeft (clSphere a (splitRight x)) ++ rightExcl (splitRight x))
          (Or.inr ⟨splitRight x, rfl⟩)
        rw [clause_eval_append, Bool.or_eq_true, hliftLeftEval, hclEv a (splitRight x) _ hS,
          hjoinSplit x, hrightExclEval] at h2
        exact h2.resolve_right (not_not.mpr rfl)
      · rintro ⟨hS, hfx⟩ c (⟨c₀, hc₀, rfl⟩ | ⟨w, rfl⟩)
        · rw [hliftLeftEval]
          exact (CNF.eval_eq_true_iff _ _).mp ((hφEv a _).mpr hS) c₀ hc₀
        · rw [clause_eval_append, Bool.or_eq_true, hliftLeftEval, hrightExclEval]
          by_cases hwx : splitRight x = w
          · left
            rw [hclEv a w _ hS, ← hwx, hjoinSplit x, hfx]
          · right; exact hwx
    let Fs : DepthThreeFormula n := A.toList.map ψ
    have hFsEv : ∀ x : BitString n, Fs.eval x = f x := by
      intro x
      rw [DepthThreeFormula.eval_eq_any, Bool.eq_iff_iff, List.any_eq_true]
      simp only [Fs, List.mem_map, mem_toList]
      constructor
      · rintro ⟨_, ⟨a, _, rfl⟩, hsat⟩
        exact ((hψEv a x).mp hsat).2
      · intro hfx
        obtain ⟨a, ⟨haA, hyIn⟩, _⟩ := hApart (splitLeft x)
        exact ⟨ψ a, ⟨a, haA, rfl⟩, (hψEv a x).mpr ⟨hyIn, hfx⟩⟩
    have hFsSize : Fs.size ≤ #A * (D ^ 2 + 2 ^ (n - D)) := by
      rw [DepthThreeFormula.size_eq_sum_map_length]
      have hsum : ∀ L : List (BitString D),
          ((L.map ψ).map List.length).sum ≤ L.length * (D ^ 2 + 2 ^ (n - D)) := by
        intro L
        induction L with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hψLen a
          nlinarith
      simpa [Fs] using hsum A.toList
    have hminLe : minDepthThreeSize f ≤ #A * (D ^ 2 + 2 ^ (n - D)) :=
      (minDepthThreeSize_le hFsEv).trans hFsSize
    -- Convert to `ℝ`: `#A * (D^2 + 2^{n-D}) = 2^D * D + 2^n / D ≤ 2^{n+3} / n`.
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
    have hnPosR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hAcardR : (#A : ℝ) * (D : ℝ) = (2 : ℝ) ^ D := by exact_mod_cast hAcard
    have hsplitR : ((#A * (D ^ 2 + 2 ^ (n - D)) : ℕ) : ℝ) =
        (2 : ℝ) ^ D * (D : ℝ) + (2 : ℝ) ^ n / (D : ℝ) := by
      push_cast
      have h1 : (#A : ℝ) * (D : ℝ) ^ 2 = (2 : ℝ) ^ D * (D : ℝ) := by
        calc (#A : ℝ) * (D : ℝ) ^ 2 = ((#A : ℝ) * (D : ℝ)) * (D : ℝ) := by ring
          _ = (2 : ℝ) ^ D * (D : ℝ) := by rw [hAcardR]
      have h2 : (#A : ℝ) * (2 : ℝ) ^ (n - D) = (2 : ℝ) ^ n / (D : ℝ) := by
        rw [eq_div_iff hDposR.ne']
        calc (#A : ℝ) * (2 : ℝ) ^ (n - D) * (D : ℝ)
            = ((#A : ℝ) * (D : ℝ)) * (2 : ℝ) ^ (n - D) := by ring
          _ = (2 : ℝ) ^ D * (2 : ℝ) ^ (n - D) := by rw [hAcardR]
          _ = (2 : ℝ) ^ (D + (n - D)) := (pow_add 2 D (n - D)).symm
          _ = (2 : ℝ) ^ n := by rw [Nat.add_sub_cancel' hDleN]
      linarith
    have hterm1 : (2 : ℝ) ^ D * (D : ℝ) ≤ (2 : ℝ) ^ (n + 2) / (n : ℝ) := by
      rw [le_div_iff₀ hnPosR]
      set m : ℕ := n - D
      have hDm : D ≤ m := by omega
      have hn2m : n ≤ 2 * m := by omega
      have hnat : n * D * 2 ^ D ≤ 2 ^ (n + 2) := by
        have hsq := sq_le_two_pow_succ m
        have h1 : n * D ≤ 2 * m ^ 2 := by
          calc n * D ≤ (2 * m) * m := Nat.mul_le_mul hn2m hDm
            _ = 2 * m ^ 2 := by ring
        calc n * D * 2 ^ D ≤ (2 * m ^ 2) * 2 ^ D := Nat.mul_le_mul_right _ h1
          _ ≤ (2 * 2 ^ (m + 1)) * 2 ^ D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hsq)
          _ = 2 ^ (m + D + 2) := by
              rw [show 2 * 2 ^ (m + 1) * 2 ^ D = 2 ^ (1 + (m + 1) + D) by simp [pow_add]]
              congr 1; omega
          _ = 2 ^ (n + 2) := by congr 1; omega
      have hR : (n : ℝ) * (D : ℝ) * (2 : ℝ) ^ D ≤ (2 : ℝ) ^ (n + 2) := by exact_mod_cast hnat
      linarith
    have hterm2 : (2 : ℝ) ^ n / (D : ℝ) ≤ (2 : ℝ) ^ (n + 2) / (n : ℝ) := by
      rw [div_le_div_iff₀ hDposR hnPosR]
      have hn4 : (n : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast hnLe4D
      have hpow : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by rw [pow_add]; norm_num; ring
      rw [hpow]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
    have hminR : (minDepthThreeSize f : ℝ) ≤ ((#A * (D ^ 2 + 2 ^ (n - D)) : ℕ) : ℝ) := by
      exact_mod_cast hminLe
    have hsum2 : (2 : ℝ) ^ (n + 2) / (n : ℝ) + (2 : ℝ) ^ (n + 2) / (n : ℝ) =
        (2 : ℝ) ^ (n + 3) / (n : ℝ) := by
      rw [← add_div, pow_succ (2 : ℝ) (n + 2)]; ring
    linarith

/-! ### Canonical clauses and the Remark (counting tightness of Lemma 14) -/

/-- Semantics of a canonical non-tautological clause represented as a map `Fin n → Option Bool`:
`some b` requires `x i = b`, while `none` omits variable `i`. -/
private def evalCanonClause {n : ℕ} (c : Fin n → Option Bool) (x : BitString n) : Bool :=
  decide (∃ i : Fin n, c i = some (x i))

/-- A clause `c` is *tautological* if it contains both `(i, true)` and `(i, false)` for some `i`. -/
private def IsTautClause {n : ℕ} (c : Clause (Fin n)) : Prop :=
  ∃ i : Fin n, (i, true) ∈ c ∧ (i, false) ∈ c

private instance instDecidableIsTautClause {n : ℕ} (c : Clause (Fin n)) :
    Decidable (IsTautClause c) :=
  inferInstanceAs (Decidable (∃ i : Fin n, (i, true) ∈ c ∧ (i, false) ∈ c))

private theorem eval_of_isTautClause {n : ℕ} {c : Clause (Fin n)} (ht : IsTautClause c)
    (x : BitString n) : c.eval x = true := by
  obtain ⟨i, ht1, hf1⟩ := ht
  rw [Clause.eval_eq_true_iff]
  cases hxi : x i
  · exact ⟨(i, false), hf1, hxi⟩
  · exact ⟨(i, true), ht1, hxi⟩

/-- Convert any non-tautological clause to its canonical `Fin n → Option Bool` form. -/
private def toCanonClause {n : ℕ} (c : Clause (Fin n)) : Fin n → Option Bool :=
  fun i ↦ if (i, true) ∈ c then some true else if (i, false) ∈ c then some false else none

private theorem evalCanonClause_toCanonClause {n : ℕ} {c : Clause (Fin n)} (hnt : ¬IsTautClause c)
    (x : BitString n) : evalCanonClause (toCanonClause c) x = c.eval x := by
  rw [Bool.eq_iff_iff, evalCanonClause, decide_eq_true_eq, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨i, hi⟩
    dsimp only [toCanonClause] at hi
    by_cases h1 : (i, true) ∈ c
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hi
      exact ⟨(i, true), h1, hi.symm⟩
    · by_cases h2 : (i, false) ∈ c
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hi
        exact ⟨(i, false), h2, hi.symm⟩
      · simp [h1, h2] at hi
  · rintro ⟨⟨i, b⟩, hl, hxi⟩
    refine ⟨i, ?_⟩
    dsimp only [toCanonClause]
    cases b
    · have hnotT : (i, true) ∉ c := fun ht ↦ hnt ⟨i, ht, hl⟩
      simp [hnotT, hl, hxi]
    · simp [hl, hxi]

/-- Semantics of a fixed-length canonical CNF of `s` clauses. -/
private def evalCanonCNF {n s : ℕ} (φ : Fin s → Fin n → Option Bool) (x : BitString n) : Bool :=
  decide (∀ j : Fin s, evalCanonClause (φ j) x = true)

/-- Every CNF `φ` of length `≤ s` that rejects at least one input is semantically equivalent to a
canonical CNF of length `s` (`Fin s → Fin n → Option Bool`). -/
private theorem exists_canonCNF_eval_eq {n s : ℕ} {φ : CNF (Fin n)} (hlen : φ.length ≤ s)
    (hfalse : ∃ x : BitString n, φ.eval x = false) :
    ∃ ψ : Fin s → Fin n → Option Bool, ∀ x, evalCanonCNF ψ x = φ.eval x := by
  classical
  let L : CNF (Fin n) := φ.filter fun c ↦ !decide (IsTautClause c)
  have hLlen : L.length ≤ s := (List.length_filter_le _ _).trans hlen
  have hLne : L ≠ [] := by
    intro hemp
    obtain ⟨x, hfx⟩ := hfalse
    have htrue : φ.eval x = true := by
      rw [CNF.eval_eq_true_iff]
      intro c hc
      have ht : IsTautClause c := by
        by_contra hnt
        have hmem : c ∈ L := List.mem_filter.mpr ⟨hc, by simp [hnt]⟩
        rw [hemp] at hmem
        exact List.not_mem_nil hmem
      exact eval_of_isTautClause ht x
    exact Bool.noConfusion (htrue.symm.trans hfx)
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
  let ψ : Fin s → Fin n → Option Bool := fun j ↦
    if h : j.val < L.length then toCanonClause (L[j.val]'h)
    else toCanonClause (L[0]'hLpos)
  refine ⟨ψ, fun x ↦ ?_⟩
  rw [Bool.eq_iff_iff, evalCanonCNF, decide_eq_true_eq, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    by_cases ht : IsTautClause c
    · exact eval_of_isTautClause ht x
    · have hcL : c ∈ L := List.mem_filter.mpr ⟨hc, by simp [ht]⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcL
      have h1 := h ⟨j, hj.trans_le hLlen⟩
      simp only [ψ, hj, ↓reduceDIte] at h1
      rwa [evalCanonClause_toCanonClause ht] at h1
  · intro h j
    dsimp only [ψ]
    split_ifs with hj
    · have hmem : L[j.val] ∈ L := List.getElem_mem hj
      obtain ⟨hcφ, hnt⟩ := List.mem_filter.mp hmem
      have hnt' : ¬IsTautClause L[j.val] := by simpa using hnt
      rw [evalCanonClause_toCanonClause hnt']
      exact h _ hcφ
    · have hmem : L[0] ∈ L := List.getElem_mem hLpos
      obtain ⟨hcφ, hnt⟩ := List.mem_filter.mp hmem
      have hnt' : ¬IsTautClause L[0] := by simpa using hnt
      rw [evalCanonClause_toCanonClause hnt']
      exact h _ hcφ

/-- **Remark (`depth3.tex:1297`)**: Lemma 14 is tight up to a constant factor: for every `n ≥ 4`,
there exists a Boolean function `f : {0,1}^n → {0,1}` with `L₃(f) ≥ 2^n / (4 n)`. -/
theorem remark_universal_bound_tight {n : ℕ} (hn : 4 ≤ n) :
    ∃ f : BooleanFunction n, (2 : ℝ) ^ n / (4 * (n : ℝ)) ≤ (minDepthThreeSize f : ℝ) := by
  classical
  -- Encode any non-`const true` depth-3 formula of size `≤ s` as `Fin s → (Option (Fin n → Option
  -- Bool) × Bool)`.
  set s : ℕ := 2 ^ n / (4 * n)
  let Code := Fin s → Option (Fin n → Option Bool) × Bool
  -- Decode a code word by partitioning `Fin s` into contiguous runs of non-`none` entries broken
  -- at `isNew = true`, and evaluating the `OR` over runs of the `AND` over clauses.
  let step (entry : Option (Fin n → Option Bool) × Bool)
      (acc : List (Fin n → Option Bool) × List (List (Fin n → Option Bool))) :
      List (Fin n → Option Bool) × List (List (Fin n → Option Bool)) :=
    match entry with
    | (none, _) => acc
    | (some c, true) => ([], (c :: acc.1) :: acc.2)
    | (some c, false) => (c :: acc.1, acc.2)
  let decodeList (l : List (Option (Fin n → Option Bool) × Bool)) :
      List (List (Fin n → Option Bool)) :=
    (l.foldr step ([], [])).2
  let evalDecoded (w : Code) (x : BitString n) : Bool :=
    (decodeList ((List.finRange s).map w)).any fun φ ↦
      φ.all fun c ↦ evalCanonClause c x
  have hdecodeAppend : ∀ (L : List (List (Fin n → Option Bool))),
      (∀ φ ∈ L, φ ≠ []) →
      (L.map List.length).sum ≤ s →
      ∃ w : Code, decodeList ((List.finRange s).map w) = L := by
    intro L hne hsum
    let tagCNF (φ : List (Fin n → Option Bool)) : List (Option (Fin n → Option Bool) × Bool) :=
      match φ with
      | [] => []
      | c :: tl => (some c, true) :: tl.map fun c' ↦ (some c', false)
    let flat := L.flatMap tagCNF
    have htagLen : ∀ φ : List (Fin n → Option Bool), (tagCNF φ).length = φ.length := by
      intro φ; cases φ <;> simp [tagCNF]
    have hflatLen : flat.length ≤ s := by
      rw [List.length_flatMap]; simpa [htagLen] using hsum
    let padded : List (Option (Fin n → Option Bool) × Bool) :=
      flat ++ List.replicate (s - flat.length) (none, false)
    have hpadLen : padded.length = s := by simp [padded]; omega
    let w : Code := fun i ↦ padded[i.val]'(by omega)
    have hmapW : (List.finRange s).map w = padded := by
      apply List.ext_getElem (by simp [hpadLen])
      intro i _ _; simp [w]
    refine ⟨w, ?_⟩
    rw [hmapW]
    have hfoldPad : ∀ (l : List (Option (Fin n → Option Bool) × Bool)) (k : ℕ),
        (l ++ List.replicate k (none, false)).foldr step ([], []) = l.foldr step ([], []) := by
      intro l k
      rw [List.foldr_append]
      congr 1
      induction k with
      | zero => rfl
      | succ m ih => simpa [List.replicate_succ, step] using ih
    have hfoldTag : ∀ (φ : List (Fin n → Option Bool)) (rest : List (List (Fin n → Option Bool))),
        φ ≠ [] → (tagCNF φ).foldr step ([], rest) = ([], φ :: rest) := by
      intro φ rest hφne
      cases φ with
      | nil => exact (hφne rfl).elim
      | cons c tl =>
        simp only [tagCNF, List.foldr_cons]
        have htl : (tl.map fun c' ↦ (some c', false)).foldr step ([], rest) = (tl, rest) := by
          induction tl with
          | nil => rfl
          | cons d ds ih => simp [step, ih]
        rw [htl]
    have hfoldL : ∀ M : List (List (Fin n → Option Bool)), (∀ φ ∈ M, φ ≠ []) →
        (M.flatMap tagCNF).foldr step ([], []) = ([], M) := by
      intro M hM
      induction M with
      | nil => rfl
      | cons φ tl ih =>
        rw [List.flatMap_cons, List.foldr_append, ih (fun ψ hψ ↦ hM ψ (List.mem_cons_of_mem _ hψ)),
          hfoldTag φ tl (hM φ List.mem_cons_self)]
    simp only [decodeList, padded, hfoldPad, flat, hfoldL L hne]
  -- Every `f ≠ const true` with `minDepthThreeSize f ≤ s` is in `univ.image evalDecoded`.
  let covered : Finset (BooleanFunction n) := insert (fun _ ↦ true) (univ.image evalDecoded)
  have hcovCard : #covered < Fintype.card (BooleanFunction n) := by
    have hcodeCard : Fintype.card Code = (2 * (3 ^ n + 1)) ^ s := by
      simp only [Code, Fintype.card_fun, Fintype.card_prod, Fintype.card_option,
        Fintype.card_bool, Fintype.card_fin]
      ring
    have h3le : 2 * (3 ^ n + 1) ≤ 2 ^ (2 * n + 1) := by
      have h3pow : 3 ^ n + 1 ≤ 4 ^ n := by
        have h1 : 3 ^ n < 4 ^ n := Nat.pow_lt_pow_left (by norm_num) (by omega)
        omega
      calc 2 * (3 ^ n + 1) ≤ 2 * 4 ^ n := Nat.mul_le_mul_left 2 h3pow
        _ = 2 ^ (2 * n + 1) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ, mul_comm]
    have hexp : (2 * n + 1) * s < 2 ^ n := by
      have hsLe : s * (4 * n) ≤ 2 ^ n := Nat.div_mul_le_self (2 ^ n) (4 * n)
      have h2n : 2 ^ n ≥ 16 := by
        calc 2 ^ n ≥ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hn
          _ = 16 := by norm_num
      nlinarith
    have hpowLt : (2 * (3 ^ n + 1)) ^ s < 2 ^ (2 ^ n) - 1 := by
      have h1 : (2 * (3 ^ n + 1)) ^ s ≤ 2 ^ ((2 * n + 1) * s) := by
        calc (2 * (3 ^ n + 1)) ^ s ≤ (2 ^ (2 * n + 1)) ^ s := Nat.pow_le_pow_left h3le s
          _ = 2 ^ ((2 * n + 1) * s) := (pow_mul 2 _ _).symm
      have h2 : 2 ^ ((2 * n + 1) * s) ≤ 2 ^ (2 ^ n - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (2 ^ n - 1) + 1 < 2 ^ (2 ^ n) := by
        have hge2 : 2 ≤ 2 ^ n :=
          le_trans (by norm_num : 2 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) hn)
        have hhalf : 2 ^ (2 ^ n) = 2 ^ (2 ^ n - 1) + 2 ^ (2 ^ n - 1) := by
          rw [← two_mul, ← pow_succ']; congr 1; omega
        have hpos2 : 2 ≤ 2 ^ (2 ^ n - 1) :=
          le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      omega
    have hle1 : #covered ≤ 1 + Fintype.card Code := by
      calc #covered ≤ #(univ.image evalDecoded) + 1 := card_insert_le _ _
        _ ≤ #(univ : Finset Code) + 1 := Nat.add_le_add_right card_image_le 1
        _ = 1 + Fintype.card Code := by rw [card_univ, add_comm]
    rw [hcodeCard] at hle1
    rw [card_booleanFunction]
    omega
  have hneUniv : covered ≠ univ := fun heq ↦ by
    rw [heq, card_univ] at hcovCard
    exact lt_irrefl _ hcovCard
  obtain ⟨f, -, hfNot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by simpa [card_univ] using hcovCard : #covered < #(univ : Finset (BooleanFunction n)))
  refine ⟨f, ?_⟩
  have hgt : s < minDepthThreeSize f := by
    by_contra hle
    push Not at hle
    have hfNeTrue : f ≠ fun _ ↦ true := fun heq ↦ hfNot (heq ▸ mem_insert_self _ _)
    obtain ⟨Fs, hFsev, hFssz⟩ := exists_depthThree_of_minDepthThreeSize f
    -- Filter out tautological clauses inside each CNF `φ ∈ Fs`.
    let cleanCNF (φ : CNF (Fin n)) : List (Fin n → Option Bool) :=
      (φ.filter fun c ↦ !decide (IsTautClause c)).map toCanonClause
    have hcleanNe : ∀ φ ∈ Fs, cleanCNF φ ≠ [] := by
      intro φ hφ hemp
      -- If `cleanCNF φ = []`, then all clauses of `φ` are tautological, so `φ.eval = const true`,
      -- forcing `f = const true`, contradiction!
      apply hfNeTrue
      funext x
      rw [← hFsev x, DepthThreeFormula.eval_eq_any, List.any_eq_true]
      refine ⟨φ, hφ, (CNF.eval_eq_true_iff x φ).mpr fun c hc ↦ ?_⟩
      by_contra hfalse
      have hnt : ¬IsTautClause c := fun ht ↦ hfalse (eval_of_isTautClause ht x)
      have hmem : toCanonClause c ∈ cleanCNF φ :=
        List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hnt]⟩, rfl⟩
      rw [hemp] at hmem
      exact List.not_mem_nil hmem
    have hcleanEv : ∀ φ ∈ Fs, ∀ x,
        ((cleanCNF φ).all fun c ↦ evalCanonClause c x) = φ.eval x := by
      intro φ _ x
      rw [Bool.eq_iff_iff, List.all_eq_true, CNF.eval_eq_true_iff]
      simp only [cleanCNF, List.mem_map, List.mem_filter]
      constructor
      · intro h c hc
        by_cases ht : IsTautClause c
        · exact eval_of_isTautClause ht x
        · have h1 := h (toCanonClause c) ⟨c, ⟨hc, by simp [ht]⟩, rfl⟩
          rwa [evalCanonClause_toCanonClause ht] at h1
      · rintro h _ ⟨c, ⟨hc, hnt⟩, rfl⟩
        have hnt' : ¬IsTautClause c := by simpa using hnt
        rw [evalCanonClause_toCanonClause hnt']
        exact h c hc
    let L := Fs.map cleanCNF
    have hLne : ∀ ψ ∈ L, ψ ≠ [] := by
      intro ψ hψ
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
      exact hcleanNe φ hφ
    have hLsum : (L.map List.length).sum ≤ s := by
      have h1 : (L.map List.length).sum ≤ Fs.size := by
        rw [DepthThreeFormula.size_eq_sum_map_length]
        have haux : ∀ M : List (CNF (Fin n)),
            ((M.map cleanCNF).map List.length).sum ≤ (M.map List.length).sum := by
          intro M
          induction M with
          | nil => simp
          | cons φ tl ih =>
            simp only [List.map_cons, List.sum_cons]
            have hcl : (cleanCNF φ).length ≤ φ.length := by
              simp only [cleanCNF, List.length_map]
              exact List.length_filter_le (fun c ↦ !decide (IsTautClause c)) φ
            omega
        exact haux Fs
      omega
    obtain ⟨w, hw⟩ := hdecodeAppend L hLne hLsum
    have hevW : evalDecoded w = f := by
      funext x
      dsimp only [evalDecoded]
      rw [hw, ← hFsev x, DepthThreeFormula.eval_eq_any, Bool.eq_iff_iff,
        List.any_eq_true, List.any_eq_true]
      simp only [L, List.mem_map]
      constructor
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, hsat⟩
        exact ⟨φ, hφ, (hcleanEv φ hφ x) ▸ hsat⟩
      · rintro ⟨φ, hφ, hsat⟩
        exact ⟨cleanCNF φ, ⟨φ, hφ, rfl⟩, (hcleanEv φ hφ x).trans hsat⟩
    exact hfNot (mem_insert_of_mem (mem_image.mpr ⟨w, mem_univ _, hevW⟩))
  have hgtR : (s : ℝ) + 1 ≤ (minDepthThreeSize f : ℝ) := by exact_mod_cast hgt
  have hdivLe : (2 : ℝ) ^ n / (4 * (n : ℝ)) ≤ (s : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    have hnat : 2 ^ n < (s + 1) * (4 * n) := by
      have hrem : 4 * n * s + 2 ^ n % (4 * n) = 2 ^ n := Nat.div_add_mod (2 ^ n) (4 * n)
      have hmod := Nat.mod_lt (2 ^ n) (by omega : 0 < 4 * n)
      nlinarith
    have hR : (2 : ℝ) ^ n < ((s : ℝ) + 1) * (4 * (n : ℝ)) := by exact_mod_cast hnat
    linarith
  linarith

/-! ### Claim (`depth3.tex:1326`) and Theorem 13 (`thm:universalapproximator`) -/

/-- One-sided-error approximation of `f` by `φ` with advantage `ε` under the uniform distribution
on `f⁻¹(1)`: `φ⁻¹(1) ⊆ f⁻¹(1)` and `Pr_{x ∼ f⁻¹(1)}[φ(x) = 1] ≥ ε`. -/
def OneSidedApprox {n : ℕ} (φ : CNF (Fin n)) (f : BooleanFunction n) (ε : ℝ) : Prop :=
  OneSidedSub φ.eval f ∧ ∃ h : (ones f).Nonempty, ε ≤ (DistOn.uniform h).probEvent φ.eval

private theorem oneSidedApprox_iff_card {n : ℕ} (φ : CNF (Fin n)) (f : BooleanFunction n) (ε : ℝ) :
    OneSidedApprox φ f ε ↔
      OneSidedSub φ.eval f ∧ (ones f).Nonempty ∧
        ε * ((ones f).card : ℝ) ≤ ((ones φ.eval).card : ℝ) := by
  classical
  constructor
  · rintro ⟨hsub, hne, hprob⟩
    refine ⟨hsub, hne, ?_⟩
    rw [DistOn.probEvent_uniform hne, le_div_iff₀ (Nat.cast_pos.mpr hne.card_pos)] at hprob
    have hEq : (ones f).filter (fun x ↦ φ.eval x = true) = ones φ.eval := by
      ext x
      simp only [mem_filter, mem_ones]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub x h, h⟩⟩
    rwa [hEq] at hprob
  · rintro ⟨hsub, hne, hcard⟩
    refine ⟨hsub, hne, ?_⟩
    rw [DistOn.probEvent_uniform hne, le_div_iff₀ (Nat.cast_pos.mpr hne.card_pos)]
    have hEq : (ones f).filter (fun x ↦ φ.eval x = true) = ones φ.eval := by
      ext x
      simp only [mem_filter, mem_ones]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub x h, h⟩⟩
    rwa [hEq]

/-- **Claim (`depth3.tex:1326`)**: For any `n ≥ 4`, any fixed CNF formula `φ`, and any
`ε ∈ (0, 1]`, the probability over a uniformly random Boolean function `f : {0,1}^n → {0,1}` that
`φ` approximates `f` with one-sided error and advantage `ε` is at most `2^{-ε · 2^{n-4}}`. -/
theorem claim_random_func_approx_prob {n : ℕ} (hn : 4 ≤ n) (φ : CNF (Fin n))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (((Cslib.Probability.PMF.uniformOfFintype (BooleanFunction n)).toOuterMeasure
      {f | OneSidedApprox φ f ε}).toReal) ≤ (2 : ℝ) ^ (-ε * (2 : ℝ) ^ (n - 4)) := by
  classical
  have hcardAll : (Fintype.card (BooleanFunction n) : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    rw [card_booleanFunction]; norm_cast
  have hprobEq : (((Cslib.Probability.PMF.uniformOfFintype (BooleanFunction n)).toOuterMeasure
      {f | OneSidedApprox φ f ε}).toReal) =
      (#(univ.filter fun f : BooleanFunction n ↦ OneSidedApprox φ f ε) : ℝ) /
        (2 : ℝ) ^ (2 ^ n) := by
    have h := Cslib.Probability.PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype
      (α := BooleanFunction n) (fun f ↦ OneSidedApprox φ f ε)
    rw [hcardAll] at h
    exact (eq_div_iff (by positivity)).mpr (by linarith)
  by_cases hlarge : ε * (2 : ℝ) ^ (n - 2) < ((ones φ.eval).card : ℝ)
  · -- Case 1: `|φ⁻¹(1)| > ε · 2^{n-2}`, so `Pr_f [φ ≤ f] = 2^{-|φ⁻¹(1)|} ≤ 2^{-ε 2^{n-4}}`.
    have hsub : #(univ.filter fun f : BooleanFunction n ↦ OneSidedApprox φ f ε) ≤
        2 ^ (2 ^ n - (ones φ.eval).card) := by
      have h1 : #(univ.filter fun f : BooleanFunction n ↦ OneSidedApprox φ f ε) ≤
          #(univ.filter fun f : BooleanFunction n ↦ OneSidedSub φ.eval f) :=
        card_le_card fun f hf ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.1⟩
      -- Count `f` with `OneSidedSub φ.eval f`: bijection with `({x | φ.eval x = false} → Bool)`.
      let S := univ.filter fun x : BitString n ↦ φ.eval x = false
      have hScard : #S = 2 ^ n - (ones φ.eval).card := by
        have hsp := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
          (fun x ↦ φ.eval x = true)
        have hEq : S = univ.filter fun x ↦ ¬φ.eval x = true := by ext x; simp [S]
        have hcardU : #(univ : Finset (BitString n)) = 2 ^ n := by simp
        rw [← hEq, ← ones_eq_filter, hcardU] at hsp
        rw [← hsp, Nat.add_sub_cancel_left]
      have hbi : #(univ.filter fun f : BooleanFunction n ↦ OneSidedSub φ.eval f) =
          Fintype.card (S → Bool) := by
        rw [← card_univ]
        refine card_nbij (fun f (x : S) ↦ f x.1) (fun _ _ ↦ mem_univ _) ?_ ?_
        · intro f₁ h₁ f₂ h₂ heq
          funext x
          by_cases hx : φ.eval x = true
          · rw [(mem_filter.mp h₁).2 x hx, (mem_filter.mp h₂).2 x hx]
          · have hxS : x ∈ S := mem_filter.mpr ⟨mem_univ _, Bool.eq_false_iff.mpr hx⟩
            exact congrFun heq ⟨x, hxS⟩
        · intro g _
          let f : BooleanFunction n := fun x ↦ if hx : x ∈ S then g ⟨x, hx⟩ else true
          refine ⟨f, mem_filter.mpr ⟨mem_univ _, fun x hx ↦ ?_⟩, ?_⟩
          · have hxNot : x ∉ S := fun hm ↦ Bool.noConfusion (hx.symm.trans (mem_filter.mp hm).2)
            simp [f, hxNot]
          · funext ⟨x, hx⟩; simp [f, hx]
      rw [hbi, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hScard] at h1
      exact h1
    rw [hprobEq]
    have hcast : (#(univ.filter fun f : BooleanFunction n ↦ OneSidedApprox φ f ε) : ℝ) ≤
        (2 : ℝ) ^ (2 ^ n - (ones φ.eval).card) := by exact_mod_cast hsub
    have hcardLe : (ones φ.eval).card ≤ 2 ^ n := by
      simpa [Fintype.card_fun] using card_le_univ (ones φ.eval)
    have hratio : (2 : ℝ) ^ (2 ^ n - (ones φ.eval).card) / (2 : ℝ) ^ (2 ^ n) =
        (2 : ℝ) ^ (-((ones φ.eval).card : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div,
        div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
        Nat.sub_add_cancel hcardLe]
    have hexpLe : -((ones φ.eval).card : ℝ) ≤ -ε * (2 : ℝ) ^ (n - 4) := by
      have hpow : (2 : ℝ) ^ (n - 4) ≤ (2 : ℝ) ^ (n - 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    calc (#(univ.filter fun f : BooleanFunction n ↦ OneSidedApprox φ f ε) : ℝ) / (2 : ℝ) ^ (2 ^ n)
        ≤ (2 : ℝ) ^ (2 ^ n - (ones φ.eval).card) / (2 : ℝ) ^ (2 ^ n) := by gcongr
      _ = (2 : ℝ) ^ (-((ones φ.eval).card : ℝ)) := hratio
      _ ≤ (2 : ℝ) ^ (-ε * (2 : ℝ) ^ (n - 4)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexpLe
  · -- Case 2: `|φ⁻¹(1)| ≤ ε · 2^{n-2}`, so `OneSidedApprox φ f ε` implies `|f⁻¹(1)| ≤ 2^{n-2}`.
    push Not at hlarge
    have hsubEvent : {f : BooleanFunction n | OneSidedApprox φ f ε} ⊆
        {f : BooleanFunction n | ((ones f).card : ℝ) ≤ (2 : ℝ) ^ (n - 2)} := by
      intro f hf
      obtain ⟨_, _, hcard⟩ := (oneSidedApprox_iff_card φ f ε).mp hf
      exact (mul_le_mul_iff_right₀ hε0).mp (hcard.trans hlarge)
    have hmono : ((Cslib.Probability.PMF.uniformOfFintype (BooleanFunction n)).toOuterMeasure
        {f | OneSidedApprox φ f ε}).toReal ≤
        ((Cslib.Probability.PMF.uniformOfFintype (BooleanFunction n)).toOuterMeasure
          {f | ((ones f).card : ℝ) ≤ (2 : ℝ) ^ (n - 2)}).toReal :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsubEvent
    -- Apply Hoeffding (`Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul`) with `γ = 1 / 4`.
    let p : BitString n → PMF Bool := fun _ ↦ Cslib.Probability.PMF.uniformOfFintype Bool
    let score : BitString n → Bool → ℝ := fun _ b ↦ if b then 1 else 0
    have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul p score
      (fun _ b _ ↦ by dsimp only [score]; split_ifs <;> norm_num) (γ := 1 / 4) (by norm_num)
    have hpiEq : Cslib.Probability.PMF.pi p =
        Cslib.Probability.PMF.uniformOfFintype (BooleanFunction n) :=
      Cslib.Probability.PMF.pi_uniformOfFintype
    have hsumScore (f : BooleanFunction n) :
        ∑ x : BitString n, score x (f x) = ((ones f).card : ℝ) := by
      simp only [score, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, ones_eq_filter]
    have hmean : ∑ x : BitString n, ∑ a : Bool, (p x a).toReal * score x a =
        (Fintype.card (BitString n) : ℝ) * (1 / 2) := by
      have h1 : ∀ x : BitString n, ∑ a : Bool, (p x a).toReal * score x a = 1 / 2 := fun x ↦ by
        simp [p, score, Cslib.Probability.PMF.uniformOfFintype_apply]
      simp_rw [h1]; simp
    have hcardBS : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by simp
    have hthresh : (Fintype.card (BitString n) : ℝ) * (1 / 2) -
        (Fintype.card (BitString n) : ℝ) * (1 / 4) = (2 : ℝ) ^ (n - 2) := by
      rw [hcardBS]
      have hpow : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (n - 2) = n by omega]
      linarith
    have hevEq : {f : BooleanFunction n |
        ∑ x : BitString n, score x (f x) ≤
          (∑ x : BitString n, ∑ a : Bool, (p x a).toReal * score x a) -
            (Fintype.card (BitString n) : ℝ) * (1 / 4)} =
        {f : BooleanFunction n | ((ones f).card : ℝ) ≤ (2 : ℝ) ^ (n - 2)} := by
      ext f
      simp only [Set.mem_ofPred_eq, hsumScore, hmean, hthresh]
    rw [hpiEq, hevEq, hcardBS] at hhoeff
    have hexpBound : Real.exp (-2 * (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (-ε * (2 : ℝ) ^ (n - 4)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hpow : (2 : ℝ) ^ n = 16 * (2 : ℝ) ^ (n - 4) := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add, show 4 + (n - 4) = n by omega]
      have hlog : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
      rw [hpow]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 4) := by positivity
      have h1 : Real.log 2 * (ε * (2 : ℝ) ^ (n - 4)) ≤ 2 * (2 : ℝ) ^ (n - 4) := by
        have hεmul : ε * (2 : ℝ) ^ (n - 4) ≤ 1 * (2 : ℝ) ^ (n - 4) :=
          mul_le_mul_of_nonneg_right hε1 hpos
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      nlinarith
    exact hmono.trans (hhoeff.trans hexpBound)

private theorem sum_two_rpow_neg_two_pow_lt (k : ℕ) :
    ∑ i ∈ range k, (2 : ℝ) ^ (-(2 : ℝ) ^ i) < 7 / 8 := by
  -- Bound the tail `i ≥ 2` by a geometric series `∑ 2^{-(i+2)} < 1/4` (in fact `≤ 1/8` since
  -- `2^2=4`).
  have hterm : ∀ i : ℕ, 2 ≤ i → (2 : ℝ) ^ (-(2 : ℝ) ^ i) ≤ (1 / 2 : ℝ) ^ (i + 2) := by
    intro i hi
    have hpowGe : i + 2 ≤ 2 ^ i := by
      induction i with
      | zero => omega
      | succ m ih =>
        match m with
        | 0 => omega
        | 1 => norm_num
        | m' + 2 =>
          have h1 := ih (by omega)
          have h2 : 2 ^ (m' + 3) = 2 * 2 ^ (m' + 2) := by ring
          omega
    have hR : ((i + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast hpowGe
    rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) (i + 2), ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hgeom : ∀ m : ℕ, ∑ i ∈ range m, (1 / 2 : ℝ) ^ (i + 2) < 1 / 2 := by
    intro m
    have h1 : ∑ i ∈ range m, (1 / 2 : ℝ) ^ (i + 2) =
        (1 / 4 : ℝ) * ∑ i ∈ range m, (1 / 2 : ℝ) ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [pow_add]; ring
    rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    have hsimp : (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1)) =
        1 / 2 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
    linarith
  have hgeom4 : ∀ m : ℕ, ∑ i ∈ range m, (1 / 2 : ℝ) ^ (i + 4) < 1 / 8 := by
    intro m
    have h1 : ∑ i ∈ range m, (1 / 2 : ℝ) ^ (i + 4) =
        (1 / 4 : ℝ) * ∑ i ∈ range m, (1 / 2 : ℝ) ^ (i + 2) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [show i + 4 = i + 2 + 2 by omega, pow_add]; ring
    rw [h1]
    linarith [hgeom m]
  match k with
  | 0 => norm_num
  | 1 => norm_num
  | 2 =>
    rw [sum_range_succ, sum_range_one]
    norm_num
  | m + 2 =>
    have hsplit : ∑ i ∈ range (m + 2), (2 : ℝ) ^ (-(2 : ℝ) ^ i) =
        (2 : ℝ) ^ (-(2 : ℝ) ^ 0) + (2 : ℝ) ^ (-(2 : ℝ) ^ 1) +
          ∑ j ∈ range m, (2 : ℝ) ^ (-(2 : ℝ) ^ (j + 2)) := by
      rw [add_comm m 2, sum_range_add, sum_range_succ, sum_range_one]
      have hcomm : ∑ j ∈ range m, (2 : ℝ) ^ (-(2 : ℝ) ^ (2 + j)) =
          ∑ j ∈ range m, (2 : ℝ) ^ (-(2 : ℝ) ^ (j + 2)) :=
        sum_congr rfl fun j _ ↦ by rw [add_comm]
      rw [hcomm]
    rw [hsplit]
    have htail : ∑ j ∈ range m, (2 : ℝ) ^ (-(2 : ℝ) ^ (j + 2)) ≤
        ∑ j ∈ range m, (1 / 2 : ℝ) ^ (j + 4) :=
      sum_le_sum fun j _ ↦ by simpa [add_assoc] using hterm (j + 2) (by omega)
    have hfirst : (2 : ℝ) ^ (-(2 : ℝ) ^ 0) + (2 : ℝ) ^ (-(2 : ℝ) ^ 1) = 3 / 4 := by norm_num
    linarith [hgeom4 m]

/-- **Theorem 13 (`thm:universalapproximator`)**: Tight universal bounds on one-sided-error
approximation by CNF formulas:
1. For every `n ≥ 1` and every `f : {0,1}^n → {0,1}` with `f⁻¹(1)` nonempty, there exist
   `ε ∈ (0, 1]` and a CNF `φ` of size at most `ε · 2^{n+3} / n` approximating `f` with one-sided
   error and advantage `ε`.
2. For every `n ≥ 7`, there exists `f : {0,1}^n → {0,1}` such that for every `ε ∈ (0, 1]` and
   every CNF `φ` approximating `f` with one-sided error and advantage `ε`,
   `φ.length ≥ ε · 2^{n-7} / n`. -/
theorem thm_universal_approximator_upper {n : ℕ} (hn : 1 ≤ n) (f : BooleanFunction n)
    (hne : (ones f).Nonempty) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ φ : CNF (Fin n),
      OneSidedApprox φ f ε ∧ (φ.length : ℝ) ≤ ε * (2 : ℝ) ^ (n + 3) / (n : ℝ) := by
  classical
  by_cases hconst : ∀ x, f x = true
  · refine ⟨1, zero_lt_one, le_rfl, [], ?_, ?_⟩
    · refine ⟨fun x _ ↦ hconst x, hne, ?_⟩
      rw [(DistOn.uniform hne).probEvent_congr (q := fun _ ↦ true) (fun _ _ ↦ CNF.eval_nil _),
        DistOn.probEvent_const_true]
    · simp only [List.length_nil, CharP.cast_eq_zero, one_mul]; positivity
  · push Not at hconst
    obtain ⟨y, hy⟩ := hconst
    have ⟨x, hx⟩ := hne
    have hpos : 0 < minDepthThreeSize f :=
      (minDepthThreeSize_pos_iff f).mpr ⟨⟨x, mem_ones.mp hx⟩, ⟨y, Bool.eq_false_iff.mpr hy⟩⟩
    have hadm := admissible_cnfClass hpos
    have ⟨hdualLow, _⟩ := duality_cnf hpos
    have hL3 := lemma_universal_bound hn f
    have hDpos : 0 < cnfCorr f := hadm.maxOneSidedCorr_pos
    have hDge : (n : ℝ) / (2 : ℝ) ^ (n + 3) ≤ cnfCorr f := by
      have hinvLe : (cnfCorr f)⁻¹ ≤ (2 : ℝ) ^ (n + 3) / (n : ℝ) := hdualLow.trans hL3
      rw [div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hinvLe (show 0 ≤ cnfCorr f * (n : ℝ) by positivity)
      have hL : cnfCorr f * (n : ℝ) * (cnfCorr f)⁻¹ = (n : ℝ) := by field_simp
      have hR : cnfCorr f * (n : ℝ) * ((2 : ℝ) ^ (n + 3) / (n : ℝ)) =
          cnfCorr f * (2 : ℝ) ^ (n + 3) := by field_simp
      linarith
    let μ := DistOn.uniform hne
    have hμge : (n : ℝ) / (2 : ℝ) ^ (n + 3) ≤ cnfCorrAtDist f μ :=
      hDge.trans (hadm.maxOneSidedCorr_le_corrAtDist μ)
    obtain ⟨φ, hφvalid, hφeq⟩ := hadm.exists_valid_corrPerSize_eq_corrAtDist μ
    have hφcorr : (n : ℝ) / (2 : ℝ) ^ (n + 3) ≤ (cnfClass n).corrPerSize μ φ := hφeq ▸ hμge
    have hφpos : 0 < (cnfClass n).corrPerSize μ φ := lt_of_lt_of_le (by positivity) hφcorr
    rw [CircuitClass.corrPerSize_eq, cnfClass_eval, cnfClass_size] at hφcorr hφpos
    have hεPos : 0 < μ.probEvent φ.eval := by
      by_contra hle
      push Not at hle
      have h0 : μ.probEvent φ.eval = 0 := le_antisymm hle (μ.probEvent_nonneg _)
      simp [h0] at hφpos
    have hlenPos : (0 : ℝ) < (φ.length : ℝ) := by
      by_contra hle
      push Not at hle
      have h0 : (φ.length : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      simp [h0] at hφpos
    refine ⟨μ.probEvent φ.eval, hεPos, μ.probEvent_le_one _, φ, ⟨hφvalid.2, hne, le_rfl⟩, ?_⟩
    rw [le_div_iff₀ (by positivity)]
    have hmul := (div_le_div_iff₀ (by positivity) hlenPos).mp hφcorr
    linarith

/-- **Theorem 13, Part 2 (`thm:universalapproximator`)**: For every `n ≥ 7`, there exists a Boolean
function `f : {0,1}^n → {0,1}` such that for every `ε ∈ (0, 1]`, any CNF formula `φ` approximating
`f` with one-sided error and advantage `ε` has size at least `ε · 2^{n-7} / n`. -/
theorem thm_universal_approximator_lower {n : ℕ} (hn : 7 ≤ n) :
    ∃ f : BooleanFunction n, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ φ : CNF (Fin n),
      OneSidedApprox φ f ε → ε * (2 : ℝ) ^ (n - 7) / (n : ℝ) ≤ (φ.length : ℝ) := by
  classical
  have hn4 : 4 ≤ n := by omega
  let epsOf (i : ℕ) : ℝ := (2 : ℝ) ^ (i + 5) / (2 : ℝ) ^ n
  let sizeOf (i : ℕ) : ℕ := Nat.floor (epsOf i * (2 : ℝ) ^ (n - 6) / (n : ℝ))
  -- Bad event for `i ∈ range (n - 4)`: `f` is nonconstant and approximated by some CNF of size `≤
  -- sizeOf i`
  -- with advantage `epsOf i`.
  let badAt (i : ℕ) : Finset (BooleanFunction n) :=
    univ.filter fun f ↦ f ≠ (fun _ ↦ true) ∧
      ∃ φ : CNF (Fin n), φ.length ≤ sizeOf i ∧ OneSidedApprox φ f (epsOf i)
  have hbadAtCard : ∀ i ∈ range (n - 4),
      (#(badAt i) : ℝ) ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ i) * (2 : ℝ) ^ (2 ^ n) := by
    intro i hi
    have hiLt : i < n - 4 := mem_range.mp hi
    have hε0 : 0 < epsOf i := by dsimp only [epsOf]; positivity
    have hε1 : epsOf i ≤ 1 := by
      dsimp only [epsOf]
      rw [div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    set s := sizeOf i
    -- Every `f ∈ badAt i` is covered by some canonical CNF `ψ : Fin s → Fin n → Option Bool`.
    have hcover : badAt i ⊆ (univ : Finset (Fin s → Fin n → Option Bool)).biUnion fun ψ ↦
        univ.filter fun f : BooleanFunction n ↦
          OneSidedSub (evalCanonCNF ψ) f ∧ (ones f).Nonempty ∧
            epsOf i * ((ones f).card : ℝ) ≤ ((ones (evalCanonCNF ψ)).card : ℝ) := by
      intro f hf
      obtain ⟨hfNe, φ, hφlen, hφapp⟩ := (mem_filter.mp hf).2
      obtain ⟨hsub, hne, hcard⟩ := (oneSidedApprox_iff_card φ f (epsOf i)).mp hφapp
      have hφfalse : ∃ x, φ.eval x = false := by
        by_contra hall
        push Not at hall
        apply hfNe
        funext x
        exact hsub x (Bool.eq_true_of_not_eq_false (hall x))
      obtain ⟨ψ, hψev⟩ := exists_canonCNF_eval_eq hφlen hφfalse
      refine mem_biUnion.mpr ⟨ψ, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_, hne, ?_⟩⟩
      · intro x hx; exact hsub x ((hψev x).symm.trans hx)
      · have hEq : ones (evalCanonCNF ψ) = ones φ.eval := by
          ext x; simp [hψev x]
        rwa [hEq]
    -- Each canonical `ψ` corresponds to a concrete CNF `φ_ψ`, so `claim_random_func_approx_prob`
    -- applies!
    let toCNF (ψ : Fin s → Fin n → Option Bool) : CNF (Fin n) :=
      (List.finRange s).map fun j ↦
        (List.finRange n).filterMap fun v ↦ (ψ j v).map fun b ↦ (v, b)
    have htoCNFEv : ∀ (ψ : Fin s → Fin n → Option Bool) (x : BitString n),
        (toCNF ψ).eval x = evalCanonCNF ψ x := by
      intro ψ x
      rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, evalCanonCNF, decide_eq_true_eq]
      simp only [toCNF, List.mem_map, List.mem_finRange, true_and]
      constructor
      · intro h j
        rw [evalCanonClause, decide_eq_true_eq]
        obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff x _).mp (h _ ⟨j, rfl⟩)
        obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp hl
        cases hψv : ψ j v with
        | none => simp [hψv] at hv
        | some b =>
          simp only [hψv, Option.map_some, Option.some.injEq] at hv
          subst hv
          exact ⟨v, by rw [hψv, hlx]⟩
      · rintro h _ ⟨j, rfl⟩
        rw [Clause.eval_eq_true_iff]
        obtain ⟨v, hv⟩ := decide_eq_true_eq.mp (h j)
        refine ⟨(v, x v), List.mem_filterMap.mpr ⟨v, List.mem_finRange v, ?_⟩, rfl⟩
        simp [hv]
    have hsingle : ∀ ψ : Fin s → Fin n → Option Bool,
        (#(univ.filter fun f : BooleanFunction n ↦
            OneSidedSub (evalCanonCNF ψ) f ∧ (ones f).Nonempty ∧
              epsOf i * ((ones f).card : ℝ) ≤ ((ones (evalCanonCNF ψ)).card : ℝ)) : ℝ) ≤
          (2 : ℝ) ^ (-epsOf i * (2 : ℝ) ^ (n - 4)) * (2 : ℝ) ^ (2 ^ n) := by
      intro ψ
      have hEqSet : (univ.filter fun f : BooleanFunction n ↦
            OneSidedSub (evalCanonCNF ψ) f ∧ (ones f).Nonempty ∧
              epsOf i * ((ones f).card : ℝ) ≤ ((ones (evalCanonCNF ψ)).card : ℝ)) =
          (univ.filter fun f : BooleanFunction n ↦ OneSidedApprox (toCNF ψ) f (epsOf i)) := by
        ext f
        simp only [mem_filter, mem_univ, true_and, oneSidedApprox_iff_card]
        have hEqOnes : ones (toCNF ψ).eval = ones (evalCanonCNF ψ) := by
          ext x; simp [htoCNFEv]
        have hEqSub : OneSidedSub (toCNF ψ).eval f ↔ OneSidedSub (evalCanonCNF ψ) f := by
          simp only [oneSidedSub_iff, htoCNFEv]
        rw [hEqOnes, hEqSub]
      rw [hEqSet]
      have hcl := claim_random_func_approx_prob hn4 (toCNF ψ) hε0 hε1
      have hbridge :=
        Cslib.Probability.PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype
        (α := BooleanFunction n) (fun f ↦ OneSidedApprox (toCNF ψ) f (epsOf i))
      have hcardAll : (Fintype.card (BooleanFunction n) : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
        rw [card_booleanFunction]; norm_cast
      rw [hcardAll] at hbridge
      rw [hbridge, mul_comm]
      exact mul_le_mul_of_nonneg_right hcl (by positivity)
    have hunion : (#(badAt i) : ℝ) ≤
        ((3 : ℝ) ^ (n * s)) * ((2 : ℝ) ^ (-epsOf i * (2 : ℝ) ^ (n - 4)) * (2 : ℝ) ^ (2 ^ n)) := by
      have h1 : #(badAt i) ≤ ∑ ψ : Fin s → Fin n → Option Bool,
          #(univ.filter fun f : BooleanFunction n ↦
            OneSidedSub (evalCanonCNF ψ) f ∧ (ones f).Nonempty ∧
              epsOf i * ((ones f).card : ℝ) ≤ ((ones (evalCanonCNF ψ)).card : ℝ)) :=
        (card_le_card hcover).trans card_biUnion_le
      have h1R : (#(badAt i) : ℝ) ≤ ∑ ψ : Fin s → Fin n → Option Bool,
          (#(univ.filter fun f : BooleanFunction n ↦
            OneSidedSub (evalCanonCNF ψ) f ∧ (ones f).Nonempty ∧
              epsOf i * ((ones f).card : ℝ) ≤ ((ones (evalCanonCNF ψ)).card : ℝ)) : ℝ) := by
        exact_mod_cast h1
      calc (#(badAt i) : ℝ)
          ≤ ∑ _ψ : Fin s → Fin n → Option Bool,
              ((2 : ℝ) ^ (-epsOf i * (2 : ℝ) ^ (n - 4)) * (2 : ℝ) ^ (2 ^ n)) :=
            h1R.trans (sum_le_sum fun ψ _ ↦ hsingle ψ)
        _ = (Fintype.card (Fin s → Fin n → Option Bool) : ℝ) *
              ((2 : ℝ) ^ (-epsOf i * (2 : ℝ) ^ (n - 4)) * (2 : ℝ) ^ (2 ^ n)) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ = (3 : ℝ) ^ (n * s) *
              ((2 : ℝ) ^ (-epsOf i * (2 : ℝ) ^ (n - 4)) * (2 : ℝ) ^ (2 ^ n)) := by
            congr 1
            simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_bool,
              Fintype.card_fin]
            push_cast
            rw [← pow_mul]
    -- Show `3^(n * s) * 2^{-epsOf i * 2^{n-4}} ≤ 2^{-2^i}`.
    have hsLe : (s : ℝ) ≤ epsOf i * (2 : ℝ) ^ (n - 6) / (n : ℝ) :=
      Nat.floor_le (by positivity)
    have hnsLe : ((n * s : ℕ) : ℝ) ≤ epsOf i * (2 : ℝ) ^ (n - 6) := by
      push_cast
      have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
      calc (n : ℝ) * (s : ℝ) ≤ (n : ℝ) * (epsOf i * (2 : ℝ) ^ (n - 6) / (n : ℝ)) := by gcongr
        _ = epsOf i * (2 : ℝ) ^ (n - 6) := by field_simp
    have h3bound : (3 : ℝ) ^ (n * s) ≤ (2 : ℝ) ^ (epsOf i * (2 : ℝ) ^ (n - 5)) := by
      have h34 : (3 : ℝ) ^ (n * s) ≤ (4 : ℝ) ^ (n * s) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h42 : (4 : ℝ) ^ (n * s) = (2 : ℝ) ^ (2 * ((n * s : ℕ) : ℝ)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast]
        push_cast; rfl
      have hpow5 : (2 : ℝ) ^ (n - 5) = 2 * (2 : ℝ) ^ (n - 6) := by
        rw [← pow_succ', show n - 6 + 1 = n - 5 by omega]
      calc (3 : ℝ) ^ (n * s) ≤ (2 : ℝ) ^ (2 * ((n * s : ℕ) : ℝ)) := h42 ▸ h34
        _ ≤ (2 : ℝ) ^ (epsOf i * (2 : ℝ) ^ (n - 5)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hpow5]; linarith)
    have hcomb : (3 : ℝ) ^ (n * s) * (2 : ℝ) ^ (-epsOf i * (2 : ℝ) ^ (n - 4)) ≤
        (2 : ℝ) ^ (-(2 : ℝ) ^ i) := by
      have hpow4 : (2 : ℝ) ^ (n - 4) = 2 * (2 : ℝ) ^ (n - 5) := by
        rw [← pow_succ', show n - 5 + 1 = n - 4 by omega]
      have hval : epsOf i * (2 : ℝ) ^ (n - 5) = (2 : ℝ) ^ i := by
        dsimp only [epsOf]
        rw [div_mul_eq_mul_div, ← pow_add, show i + 5 + (n - 5) = i + n by omega, pow_add,
          mul_div_cancel_right₀ _ (by positivity)]
      calc (3 : ℝ) ^ (n * s) * (2 : ℝ) ^ (-epsOf i * (2 : ℝ) ^ (n - 4))
          ≤ (2 : ℝ) ^ (epsOf i * (2 : ℝ) ^ (n - 5)) *
              (2 : ℝ) ^ (-epsOf i * (2 : ℝ) ^ (n - 4)) := by gcongr
        _ = (2 : ℝ) ^ (epsOf i * (2 : ℝ) ^ (n - 5) + (-epsOf i * (2 : ℝ) ^ (n - 4))) :=
            (Real.rpow_add (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ (-(2 : ℝ) ^ i) := by
            congr 1
            rw [hpow4]
            linarith [hval]
    calc (#(badAt i) : ℝ)
        ≤ ((3 : ℝ) ^ (n * s) * (2 : ℝ) ^ (-epsOf i * (2 : ℝ) ^ (n - 4))) * (2 : ℝ) ^ (2 ^ n) := by
          linarith [hunion]
      _ ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ i) * (2 : ℝ) ^ (2 ^ n) := by gcongr
  -- Union over `i ∈ range (n - 4)` plus `{const true}` has cardinality `< 2^(2^n)`.
  let badAll : Finset (BooleanFunction n) :=
    insert (fun _ ↦ true) ((range (n - 4)).biUnion badAt)
  have hbadLt : (#badAll : ℝ) < (2 : ℝ) ^ (2 ^ n) := by
    have hle1 : #badAll ≤ 1 + ∑ i ∈ range (n - 4), #(badAt i) := by
      calc #badAll ≤ #((range (n - 4)).biUnion badAt) + 1 := card_insert_le _ _
        _ ≤ (∑ i ∈ range (n - 4), #(badAt i)) + 1 := Nat.add_le_add_right card_biUnion_le 1
        _ = 1 + ∑ i ∈ range (n - 4), #(badAt i) := add_comm _ _
    have hle1R : (#badAll : ℝ) ≤ 1 + ∑ i ∈ range (n - 4), (#(badAt i) : ℝ) := by
      exact_mod_cast hle1
    have hsumLe : ∑ i ∈ range (n - 4), (#(badAt i) : ℝ) ≤
        (∑ i ∈ range (n - 4), (2 : ℝ) ^ (-(2 : ℝ) ^ i)) * (2 : ℝ) ^ (2 ^ n) := by
      rw [sum_mul]
      exact sum_le_sum hbadAtCard
    have h78 := sum_two_rpow_neg_two_pow_lt (n - 4)
    have hbig : (8 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by
      have h1 : 8 < 2 ^ (2 ^ n) := by
        have h2n : 4 ≤ 2 ^ n := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 8 < 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h2n
      exact_mod_cast h1
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (2 ^ n)]
  have hbadCardLt : #badAll < #(univ : Finset (BooleanFunction n)) := by
    have hR : (#badAll : ℝ) < (#(univ : Finset (BooleanFunction n)) : ℝ) := by
      simpa [card_univ, Fintype.card_fun] using hbadLt
    exact_mod_cast hR
  obtain ⟨f, -, hfNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hbadCardLt
  have hfNeTrue : f ≠ fun _ ↦ true := fun h ↦ hfNot (h ▸ mem_insert_self _ _)
  have hfNotBad : ∀ i ∈ range (n - 4), f ∉ badAt i := fun i hi hmem ↦
    hfNot (mem_insert_of_mem (mem_biUnion.mpr ⟨i, hi, hmem⟩))
  refine ⟨f, fun ε hε0 hε1 φ hφapp ↦ ?_⟩
  by_cases hsmall : ε < epsOf 0
  · -- `ε < 2^{5 - n}` implies `ε · 2^{n-7} / n < 1 / (4 n) < 1 ≤ φ.length`.
    have hlen1 : 1 ≤ φ.length := by
      by_contra h0
      have hnil : φ = [] := List.eq_nil_of_length_eq_zero (by omega)
      apply hfNeTrue
      funext x
      exact hφapp.1 x (by simp [hnil])
    have hlenR : (1 : ℝ) ≤ (φ.length : ℝ) := by exact_mod_cast hlen1
    have hbound : ε * (2 : ℝ) ^ (n - 7) / (n : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      have h1 : epsOf 0 * (2 : ℝ) ^ (n - 7) = 1 / 4 := by
        dsimp only [epsOf]
        rw [zero_add, div_mul_eq_mul_div, ← pow_add]
        have hpow : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (5 + (n - 7)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (5 + (n - 7)) = n by omega]
        rw [hpow]
        field_simp
      have h2 : ε * (2 : ℝ) ^ (n - 7) < 1 / 4 := by
        calc ε * (2 : ℝ) ^ (n - 7) < epsOf 0 * (2 : ℝ) ^ (n - 7) := by gcongr
          _ = 1 / 4 := h1
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    linarith
  · -- `ε ≥ epsOf 0`: pick the largest `iStar ∈ range (n - 4)` with `epsOf iStar ≤ ε`.
    push Not at hsmall
    let I : Finset ℕ := (range (n - 4)).filter fun i ↦ epsOf i ≤ ε
    have h0I : 0 ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega), hsmall⟩
    let iStar := I.max' ⟨0, h0I⟩
    have hiStarMem : iStar ∈ I := max'_mem I ⟨0, h0I⟩
    have hiStarRange : iStar ∈ range (n - 4) := (mem_filter.mp hiStarMem).1
    have hiStarLe : epsOf iStar ≤ ε := (mem_filter.mp hiStarMem).2
    have hhalfLe : ε / 2 ≤ epsOf iStar := by
      by_cases htop : iStar + 1 < n - 4
      · have hnotIn : iStar + 1 ∉ I := fun hmem ↦ by
          have := le_max' I (iStar + 1) hmem
          omega
        have hgt : ε < epsOf (iStar + 1) := by
          by_contra hle
          push Not at hle
          exact hnotIn (mem_filter.mpr ⟨mem_range.mpr htop, hle⟩)
        have hdouble : epsOf (iStar + 1) = 2 * epsOf iStar := by
          dsimp only [epsOf]
          rw [show iStar + 1 + 5 = iStar + 5 + 1 by omega, pow_succ]
          ring
        linarith
      · have hiStarEq : iStar = n - 5 := by
          have := mem_range.mp hiStarRange
          omega
        have hone : epsOf iStar = 1 := by
          dsimp only [epsOf]
          rw [hiStarEq, show n - 5 + 5 = n by omega, div_self (by positivity)]
        linarith
    have happ' : OneSidedApprox φ f (epsOf iStar) := by
      obtain ⟨hsub, hne, hprob⟩ := hφapp
      exact ⟨hsub, hne, hiStarLe.trans hprob⟩
    have hlenGt : sizeOf iStar < φ.length := by
      by_contra hle
      push Not at hle
      exact hfNotBad iStar hiStarRange (mem_filter.mpr ⟨mem_univ _, hfNeTrue, φ, hle, happ'⟩)
    have hltFloor : epsOf iStar * (2 : ℝ) ^ (n - 6) / (n : ℝ) < (sizeOf iStar : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hlenR : (sizeOf iStar : ℝ) + 1 ≤ (φ.length : ℝ) := by exact_mod_cast hlenGt
    have hpow67 : (2 : ℝ) ^ (n - 6) = 2 * (2 : ℝ) ^ (n - 7) := by
      rw [← pow_succ', show n - 7 + 1 = n - 6 by omega]
    calc ε * (2 : ℝ) ^ (n - 7) / (n : ℝ)
        = (ε / 2) * (2 : ℝ) ^ (n - 6) / (n : ℝ) := by rw [hpow67]; ring
      _ ≤ epsOf iStar * (2 : ℝ) ^ (n - 6) / (n : ℝ) := by gcongr
      _ ≤ (φ.length : ℝ) := by linarith

end Papers.arxiv_1705_03588
