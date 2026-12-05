module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tuzov, "Two-step General Linear
   Methods for Retarded Functional Differential Equations", arXiv:1704.04619,
   https://arxiv.org/abs/1704.04619. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_04619.Counterexamples3

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample for Unamended Theorem 3.7 in `arXiv:1704.04619`

Explicit compiling counterexample on a genuine explicit zero-stable `TSRKMethod` and polynomial
`IsRFDESolution` object demonstrating the necessity of the two-step confluent amendment to
Theorem 3.7 of Anton Tuzov, *Two-step General Linear Methods for Retarded Functional Differential
Equations* (`arXiv:1704.04619v1`).

## Main declarations

- `unamendedThm37Method`, `unamendedThm37Method_satisfies_unamended_thm37`,
  `unamended_theorem_3_7_counterexample`: concrete $3$-stage explicit zero-stable TSRK method
  satisfying `HasOrderThreeCond`, $\Gamma_4 = 0$ on $[0, 1]$,
  $\sum_{c_i = c_m^*} b_i(\alpha) \Gamma_{i,3}(\beta) = 0$, and all four second-order confluent
  double sums for $\Gamma_{j,2}$, while
  $\sum_{c_i = c_m^*} \widetilde{b}_i(\alpha) \Gamma_{i,3}(\beta) \ne 0$, failing both discrete
  and uniform convergence of order $4$ on $y(t) = t^3$ with exact starting values
  $z^{[0]} = Z^{[0]}$.
-/

@[expose] public section

namespace Papers.arxiv_1704_04619

open Polynomial Asymptotics Filter

section Theorem37Counterexample

/-- Three-stage explicit zero-stable TSRK method ($c = [0, 1, 1]$, $v(\alpha) = (1 - \alpha^2)^2$,
$b = [0, \frac{1}{24}\alpha^2(\alpha + 1)^2, \frac{1}{24}\alpha^2(\alpha + 1)^2]$,
$\widetilde{b} = [\frac{1}{12}(7\alpha^2 + 2\alpha^3 - 5\alpha^4),
\alpha + \frac{4}{3}\alpha^2 - \frac{1}{3}\alpha^3 - \frac{2}{3}\alpha^4, 0]$,
$u = [1, 1 - \alpha^2, 1 - \alpha^2]$, $a_{3,2}(\alpha) = \frac{1}{3}\alpha^2(\alpha + 1)$,
$\widetilde{a}_{2,2}(\alpha) = \alpha + \alpha^2$,
$\widetilde{a}_{3,1}(\alpha) = \frac{1}{3}\alpha^2(\alpha + 1)$,
$\widetilde{a}_{3,2}(\alpha) = \alpha + \frac{1}{3}\alpha^2 - \frac{2}{3}\alpha^3$,
all other stage entries $0$) demonstrating the necessity of the confluent $\widetilde{b}$
condition in Theorem 3.7. -/
noncomputable def unamendedThm37Method : TSRKMethod 3 where
  c := ![0, 1, 1]
  a := ![![0, 0, 0], ![0, 0, 0], ![0, C (1 / 3) * X ^ 2 * (X + 1), 0]]
  aTilde :=
    ![![0, 0, 0],
      ![0, X + X ^ 2, 0],
      ![C (1 / 3) * X ^ 2 * (X + 1), X + C (1 / 3) * X ^ 2 - C (2 / 3) * X ^ 3, 0]]
  u := ![1, 1 - X ^ 2, 1 - X ^ 2]
  b := ![0, C (1 / 24) * X ^ 2 * (X + 1) ^ 2, C (1 / 24) * X ^ 2 * (X + 1) ^ 2]
  bTilde :=
    ![C (1 / 12) * (7 * X ^ 2 + 2 * X ^ 3 - 5 * X ^ 4),
      X + C (4 / 3) * X ^ 2 - C (1 / 3) * X ^ 3 - C (2 / 3) * X ^ 4, 0]
  v := (1 - X ^ 2) ^ 2

lemma unamendedThm37Method_isBasicValid : unamendedThm37Method.IsBasicValid := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases i <;> simp [unamendedThm37Method]
  · fin_cases i <;> fin_cases j <;> simp [unamendedThm37Method]
  · fin_cases i <;> fin_cases j <;> simp [unamendedThm37Method]
  · fin_cases i <;> simp [unamendedThm37Method]
  · fin_cases j <;> simp [unamendedThm37Method]
  · fin_cases j <;> simp [unamendedThm37Method]
  · simp [unamendedThm37Method]

lemma unamendedThm37Method_isExplicit : unamendedThm37Method.IsExplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [unamendedThm37Method]

lemma unamendedThm37Method_isZeroStable : unamendedThm37Method.IsZeroStable := by
  rw [TSRKMethod.isZeroStable_iff]
  have hv : unamendedThm37Method.uShiftedExt 0 (Fin.last 3) 0 = 0 := by
    rw [TSRKMethod.uShiftedExt_of_ge _ 0 (Fin.last 3) (by simp),
      TSRKMethod.uExt_last, TSRKMethod.cExt_last, zero_div, zero_add]
    simp [unamendedThm37Method]
  rw [hv]
  norm_num

lemma unamendedThm37Method_stageOrderOne :
    unamendedThm37Method.HasUniformStageOrderCond 1 := by
  intro k hk
  have hk1 : k = 1 := by have := Finset.mem_Icc.mp hk; omega
  subst hk1
  refine ⟨fun α _ ↦ ?_, fun i α hα ↦ ?_⟩
  · rw [TSRKMethod.gammaPoly_eval _ le_rfl α, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [unamendedThm37Method]
    ring
  · rw [TSRKMethod.gammaStagePoly_eval _ i.castSucc le_rfl α,
      Fin.sum_univ_three, Fin.sum_univ_three, TSRKMethod.uExt_castSucc]
    simp only [TSRKMethod.aTildeExt_castSucc, TSRKMethod.aExt_castSucc]
    fin_cases i
    · have hα0 : α = 0 := le_antisymm (by simpa [unamendedThm37Method] using hα.2) hα.1
      subst hα0
      simp [unamendedThm37Method]
    · simp [unamendedThm37Method]
    · simp [unamendedThm37Method]; ring

lemma unamendedThm37Method_gammaPoly_two (α : ℝ) :
    (unamendedThm37Method.gammaPoly 2).eval α = 0 := by
  rw [TSRKMethod.gammaPoly_eval _ (by omega : 1 ≤ 2) α, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [unamendedThm37Method]
  ring

lemma unamendedThm37Method_gammaPoly_three (α : ℝ) :
    (unamendedThm37Method.gammaPoly 3).eval α = 0 := by
  rw [TSRKMethod.gammaPoly_eval _ (by omega : 1 ≤ 3) α, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [unamendedThm37Method]
  ring

lemma unamendedThm37Method_gammaPoly_four (α : ℝ) :
    (unamendedThm37Method.gammaPoly 4).eval α = 0 := by
  rw [TSRKMethod.gammaPoly_eval _ (by omega : 1 ≤ 4) α, Fin.sum_univ_three, Fin.sum_univ_three]
  refine mul_eq_zero.mpr (Or.inr ?_)
  simp [unamendedThm37Method]
  ring

lemma unamendedThm37Method_gammaStage2_eq_zero (i : Fin 3) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) (unamendedThm37Method.c i)) :
    (unamendedThm37Method.gammaStagePoly i.castSucc 2).eval β = 0 := by
  rw [TSRKMethod.gammaStagePoly_eval _ i.castSucc (by omega : 1 ≤ 2) β,
    Fin.sum_univ_three, Fin.sum_univ_three, TSRKMethod.uExt_castSucc]
  simp only [TSRKMethod.aTildeExt_castSucc, TSRKMethod.aExt_castSucc]
  fin_cases i
  · have hβ0 : β = 0 := le_antisymm (by simpa [unamendedThm37Method] using hβ.2) hβ.1
    subst hβ0
    simp [unamendedThm37Method]
  · simp [unamendedThm37Method]
  · simp [unamendedThm37Method]

lemma unamendedThm37Method_gammaStage3_one (β : ℝ) :
    (unamendedThm37Method.gammaStagePoly (1 : Fin 3).castSucc 3).eval β =
      -(β ^ 2 * (β + 1)) / 6 := by
  rw [TSRKMethod.gammaStagePoly_eval _ _ (by omega : 1 ≤ 3) β,
    Fin.sum_univ_three, Fin.sum_univ_three, TSRKMethod.uExt_castSucc]
  simp only [TSRKMethod.aTildeExt_castSucc, TSRKMethod.aExt_castSucc]
  simp [unamendedThm37Method]
  ring

lemma unamendedThm37Method_gammaStage3_two (β : ℝ) :
    (unamendedThm37Method.gammaStagePoly (2 : Fin 3).castSucc 3).eval β =
      β ^ 2 * (β + 1) / 6 := by
  rw [TSRKMethod.gammaStagePoly_eval _ _ (by omega : 1 ≤ 3) β,
    Fin.sum_univ_three, Fin.sum_univ_three, TSRKMethod.uExt_castSucc]
  simp only [TSRKMethod.aTildeExt_castSucc, TSRKMethod.aExt_castSucc]
  simp [unamendedThm37Method]
  ring

lemma unamendedThm37Method_hasOrderThreeCond :
    unamendedThm37Method.HasOrderThreeCond := by
  refine ⟨unamendedThm37Method_stageOrderOne,
    fun α _ ↦ unamendedThm37Method_gammaPoly_two α,
    fun α _ ↦ unamendedThm37Method_gammaPoly_three α, ?_, ?_⟩ <;>
  · intro m α _ β hβ
    rw [unamendedThm37Method.confluentSum1_eq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hcm
    · simp [unamendedThm37Method_gammaStage2_eq_zero i (by rwa [hcm])]
    · rfl

lemma unamendedThm37Method_b_confluentSum1_three (m : Fin 3) (α : ℝ) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) (unamendedThm37Method.c m)) :
    unamendedThm37Method.confluentSum1 unamendedThm37Method.b
      (fun i ↦ unamendedThm37Method.gammaStagePoly i.castSucc 3) m α β = 0 := by
  rw [TSRKMethod.confluentSum1_eq, Fin.sum_univ_three]
  have hc0 : unamendedThm37Method.c 0 = 0 := rfl
  have hc1 : unamendedThm37Method.c 1 = 1 := rfl
  have hc2 : unamendedThm37Method.c 2 = 1 := rfl
  fin_cases m
  · have hβ0 : β = 0 := le_antisymm (by simpa [unamendedThm37Method] using hβ.2) hβ.1
    subst hβ0
    simp only [hc0, hc1, hc2, unamendedThm37Method_gammaStage3_one,
      unamendedThm37Method_gammaStage3_two]
    simp [unamendedThm37Method]
  · simp only [hc0, hc1, hc2, unamendedThm37Method_gammaStage3_one,
      unamendedThm37Method_gammaStage3_two]
    simp [unamendedThm37Method]
    ring
  · simp only [hc0, hc1, hc2, unamendedThm37Method_gammaStage3_one,
      unamendedThm37Method_gammaStage3_two]
    simp [unamendedThm37Method]
    ring

lemma unamendedThm37Method_bTilde_confluentSum1_ne_zero :
    unamendedThm37Method.confluentSum1 unamendedThm37Method.bTilde
      (fun i ↦ unamendedThm37Method.gammaStagePoly i.castSucc 3) ⟨1, by omega⟩ 1 1 = -4 / 9 := by
  rw [TSRKMethod.confluentSum1_eq, Fin.sum_univ_three]
  have hc0 : unamendedThm37Method.c 0 = 0 := rfl
  have hc1 : unamendedThm37Method.c 1 = 1 := rfl
  have hc2 : unamendedThm37Method.c 2 = 1 := rfl
  have hm : unamendedThm37Method.c ⟨1, by omega⟩ = 1 := rfl
  simp only [hc0, hc1, hc2, hm, ↓reduceIte, show (0 : ℝ) ≠ 1 by norm_num,
    unamendedThm37Method_gammaStage3_one, unamendedThm37Method_gammaStage3_two]
  simp [unamendedThm37Method]
  norm_num

/-- All conditions required by the unamended Theorem 3.7 in `arXiv:1704.04619v1` hold for
`unamendedThm37Method` (as well as all four $\Gamma_{j,2}$ confluent double sums), yet the
amended confluent condition on $\widetilde{b}$ with $\Gamma_{i,3}$ fails. -/
theorem unamendedThm37Method_satisfies_unamended_thm37 :
    unamendedThm37Method.IsBasicValid ∧
    unamendedThm37Method.IsExplicit ∧
    unamendedThm37Method.IsZeroStable ∧
    unamendedThm37Method.HasOrderThreeCond ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, (unamendedThm37Method.gammaPoly 4).eval α = 0) ∧
    (∀ (m : Fin 3), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (unamendedThm37Method.c m),
      unamendedThm37Method.confluentSum1 unamendedThm37Method.b
        (fun i ↦ unamendedThm37Method.gammaStagePoly i.castSucc 3) m α β = 0) ∧
    (∀ (m l : Fin 3), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (unamendedThm37Method.c m),
      ∀ γ ∈ Set.Icc (0 : ℝ) (unamendedThm37Method.c l),
        unamendedThm37Method.confluentSum2 unamendedThm37Method.b unamendedThm37Method.a
          (fun i ↦ unamendedThm37Method.gammaStagePoly i.castSucc 2) m l α β γ = 0 ∧
        unamendedThm37Method.confluentSum2 unamendedThm37Method.b unamendedThm37Method.aTilde
          (fun i ↦ unamendedThm37Method.gammaStagePoly i.castSucc 2) m l α β γ = 0 ∧
        unamendedThm37Method.confluentSum2 unamendedThm37Method.bTilde unamendedThm37Method.a
          (fun i ↦ unamendedThm37Method.gammaStagePoly i.castSucc 2) m l α β γ = 0 ∧
        unamendedThm37Method.confluentSum2 unamendedThm37Method.bTilde unamendedThm37Method.aTilde
          (fun i ↦ unamendedThm37Method.gammaStagePoly i.castSucc 2) m l α β γ = 0) ∧
    ¬ unamendedThm37Method.HasOrderFourCond := by
  refine ⟨unamendedThm37Method_isBasicValid, unamendedThm37Method_isExplicit,
    unamendedThm37Method_isZeroStable, unamendedThm37Method_hasOrderThreeCond,
    fun α _ ↦ unamendedThm37Method_gammaPoly_four α,
    fun m α _ β hβ ↦ unamendedThm37Method_b_confluentSum1_three m α hβ,
    fun m l α _ β _ γ hγ ↦ ?_, fun hOrd ↦ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [unamendedThm37Method.confluentSum2_eq]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hij
      · simp [unamendedThm37Method_gammaStage2_eq_zero j (by rwa [hij.2])]
      · rfl
  · have h := hOrd.2.2.2.1 ⟨1, by omega⟩ 1 ⟨zero_le_one, le_rfl⟩ 1
      (by simp [unamendedThm37Method])
    rw [unamendedThm37Method_bTilde_confluentSum1_ne_zero] at h
    norm_num at h

private lemma order4_recurrence_lower_bound {h : ℝ} (hh : 0 < h) {N : ℕ}
    (hNh_ge : 1 / 2 ≤ ((N : ℝ) - 1) * h) (e : ℕ → ℝ) (qS : ℕ → Fin 3 → ℝ)
    (hInit : e 0 = 0 ∧ qS 0 0 = 0 ∧ qS 0 1 = 0)
    (hRec : ∀ n, n < N →
      qS (n + 1) 0 = e n ∧
      qS (n + 1) 1 = (if n = 0 then 0 else e (n - 1)) + 2 * h * qS n 1 + 2 * h ^ 3 ∧
      qS (n + 1) 2 = (if n = 0 then 0 else e (n - 1)) +
        (2 / 3 : ℝ) * h * (qS n 0 + qS n 1 + qS (n + 1) 1) - 2 * h ^ 3 ∧
      e (n + 1) = (if n = 0 then 0 else e (n - 1)) +
        (1 / 3 : ℝ) * h * qS n 0 + (4 / 3 : ℝ) * h * qS n 1 +
        (1 / 6 : ℝ) * h * (qS (n + 1) 1 + qS (n + 1) 2)) :
    (2 / 3 : ℝ) * h ^ 3 ≤ e N := by
  have hInv : ∀ n, n ≤ N →
      0 ≤ e n ∧ 0 ≤ qS n 0 ∧ (n = 0 ∨ 2 * h ^ 3 ≤ qS n 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnN
      rcases n with _ | n
      · exact ⟨by linarith [hInit.1], by linarith [hInit.2.1], Or.inl rfl⟩
      · obtain ⟨he_nn, hq0_nn, hq1_pos⟩ := ih n (Nat.lt_succ_self n) (Nat.le_of_succ_le hnN)
        obtain ⟨hq0, hq1, hq2, he⟩ := hRec n hnN
        have hePrev_nn : 0 ≤ if n = 0 then (0 : ℝ) else e (n - 1) := by
          cases n with
          | zero => simp
          | succ m =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            exact (ih m (by omega) (by omega)).1
        have hq1_nn : 0 ≤ qS n 1 := by
          rcases hq1_pos with rfl | hle
          · linarith [hInit.2.2]
          · linarith [pow_nonneg hh.le 3]
        have hq1_ge : 2 * h ^ 3 ≤ qS (n + 1) 1 := by nlinarith [pow_nonneg hh.le 3]
        have hqSum_nn : 0 ≤ qS (n + 1) 1 + qS (n + 1) 2 := by
          have hq1'_nn : 0 ≤ qS (n + 1) 1 := (mul_nonneg (by norm_num) (pow_nonneg hh.le 3)).trans
            hq1_ge
          have hSum_eq : qS (n + 1) 1 + qS (n + 1) 2 =
              2 * (if n = 0 then (0 : ℝ) else e (n - 1)) +
                (8 / 3 : ℝ) * h * qS n 1 + (2 / 3 : ℝ) * h * qS n 0 +
                (2 / 3 : ℝ) * h * qS (n + 1) 1 := by linarith
          rw [hSum_eq]
          nlinarith
        have he1_nn : 0 ≤ e (n + 1) := by nlinarith
        exact ⟨he1_nn, by linarith, Or.inr hq1_ge⟩
  have hStep2 : ∀ n, n + 2 ≤ N → (8 / 3 : ℝ) * h ^ 4 ≤ e (n + 2) - e n := by
    intro n hn2
    obtain ⟨_, hq1, hq2, he⟩ := hRec (n + 1) (by omega)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at he
    obtain ⟨he_nn, hq0_nn, hq1_pos⟩ := hInv (n + 1) (by omega)
    have hq1_ge : 2 * h ^ 3 ≤ qS (n + 1) 1 := by
      rcases hq1_pos with h0 | hle
      · omega
      · exact hle
    have hq1'_nn : 0 ≤ qS (n + 2) 1 := by
      rcases (hInv (n + 2) hn2).2.2 with h0 | hle
      · omega
      · linarith [pow_nonneg hh.le 3]
    have hqSum_nn : 0 ≤ qS (n + 2) 1 + qS (n + 2) 2 := by
      have he_n_nn := (hInv n (by omega)).1
      have hq1_step := (hRec (n + 1) (by omega)).2.1
      have hq2_step := (hRec (n + 1) (by omega)).2.2.1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hq1_step hq2_step
      have hSum_eq : qS (n + 2) 1 + qS (n + 2) 2 =
          2 * e n + (8 / 3 : ℝ) * h * qS (n + 1) 1 + (2 / 3 : ℝ) * h * qS (n + 1) 0 +
            (2 / 3 : ℝ) * h * qS (n + 2) 1 := by linarith
      rw [hSum_eq]
      nlinarith [pow_nonneg hh.le 3]
    nlinarith
  have hBoundAll : ∀ n, n ≤ N → (4 / 3 : ℝ) * ((n : ℝ) - 1) * h ^ 4 ≤ e n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnN
      rcases n with _ | _ | k
      · simp only [Nat.cast_zero, zero_sub, hInit.1]
        nlinarith [pow_nonneg hh.le 4]
      · have h0 : (4 / 3 : ℝ) * (((Nat.succ Nat.zero : ℕ) : ℝ) - 1) * h ^ 4 = 0 := by norm_num
        rw [h0]
        exact (hInv 1 hnN).1
      · have ihk := ih k (by omega) (by omega)
        have hs := hStep2 k hnN
        push_cast at ihk ⊢
        linarith
  have hB := hBoundAll N le_rfl
  calc
    (2 / 3 : ℝ) * h ^ 3 = (4 / 3 : ℝ) * (1 / 2) * h ^ 3 := by ring
    _ ≤ (4 / 3 : ℝ) * (((N : ℝ) - 1) * h) * h ^ 3 := by
      have hh3 : 0 ≤ h ^ 3 := pow_nonneg hh.le 3
      nlinarith
    _ = (4 / 3 : ℝ) * ((N : ℝ) - 1) * h ^ 4 := by ring
    _ ≤ e N := hB

/-- Counterexample showing that Theorem 3.7 of `arXiv:1704.04619v1` fails without the confluent
condition $\sum_{c_i = c_m^*} \widetilde{b}_i(\alpha) \Gamma_{i,3}(\beta) = 0$:
`unamendedThm37Method` satisfies all order-$3$ conditions (including both $\Gamma_{i,2}$ confluent
conditions), $\Gamma_4 = 0$, $\sum_{c_i = c_m^*} b_i(\alpha)\Gamma_{i,3}(\beta) = 0$, and all
four second-order confluent double sums for $\Gamma_{j,2}$, yet with exact starting history
$z^{[0]} = Z^{[0]}$ on $y(t) = t^3$ ($f(t, \varphi) = \varphi(0) + 3t^2 - t^3$), it fails both
discrete and uniform convergence of order $4$. -/
theorem unamended_theorem_3_7_counterexample :
    ∃ (f : ℝ → HistorySpace 1 ℝ → ℝ) (y : ℝ → ℝ) (φInit : HistorySpace 1 ℝ)
      (N : ℝ → ℕ) (hN : ∀ h, 2 ≤ N h)
      (hy : ∀ (h : ℝ) (_hh : 0 < h) (k : ℕ), k ≤ N h →
        ContinuousOn y (Set.Icc (0 - 1 - h) (0 + ((k : ℝ) + unamendedThm37Method.maxAbsNode) * h)))
      (z qErr : ℝ → ℕ → StageHistorySpace 3 1 ℝ),
      IsRFDELipschitz f 1 ∧
      (∀ (t : ℝ) (φ : HistorySpace 1 ℝ), DifferentiableAt ℝ (f t) φ) ∧
      (∀ (t : ℝ) (φ ψ : HistorySpace 1 ℝ), ‖fderiv ℝ (f t) φ - fderiv ℝ (f t) ψ‖ ≤ 0 * ‖φ - ψ‖) ∧
      IsRFDESolution f (-2) 3 φInit y ∧
      ContDiffOn ℝ 5 y (Set.Icc (-2) 3) ∧
      (∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (N h : ℝ) * h ≤ 1 - 0) ∧
      (∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
        (-2 : ℝ) ≤ 0 - h ∧ 0 - 1 - h ∈ Set.Icc (-2 : ℝ) 3 ∧
          unamendedThm37Method.maxAbsNode * h ≤ 1 ∧
          0 + ((N h : ℝ) + unamendedThm37Method.maxAbsNode) * h ≤ 3) ∧
      (∀ (h : ℝ) (hh : 0 < h) (k : ℕ), k < N h →
        unamendedThm37Method.IsTSRKStepMatrix unamendedThm37Method_isBasicValid f
          (0 + (k : ℝ) * h) h hh.le (z h k) (z h (k + 1))) ∧
      (∀ (h : ℝ) (hh : 0 < h) (k : ℕ) (hk : k ≤ N h),
        qErr h k = globalError (exactStageSeq unamendedThm37Method unamendedThm37Method_isBasicValid
          y 0 h hh.le k (hy h hh k hk)) (z h k)) ∧
      ((fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ 4)) ∧
      ¬ HasDiscreteConvergence (by norm_num : (0 : ℝ) ≤ 1) qErr N
          (fun h ↦ by have := hN h; omega) 4 ∧
      ¬ HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) 4 := by
  let h0r : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  let g : ℝ → ℝ := fun t ↦ 3 * t ^ 2 - t ^ 3
  let f : ℝ → HistorySpace 1 ℝ → ℝ := fun t φ ↦ φ ⟨0, h0r⟩ + g t
  let y : ℝ → ℝ := fun t ↦ t ^ 3
  let φInit : HistorySpace 1 ℝ := ⟨fun θ ↦ (-2 + θ.1) ^ 3, by fun_prop⟩
  let N : ℝ → ℕ := fun h ↦ max 2 (Nat.floor (1 / h))
  have hN : ∀ h, 2 ≤ N h := fun _ ↦ le_max_left _ _
  have hy : ∀ (h : ℝ) (_hh : 0 < h) (k : ℕ), k ≤ N h →
      ContinuousOn y (Set.Icc (0 - 1 - h) (0 + ((k : ℝ) + unamendedThm37Method.maxAbsNode) * h)) :=
    fun _ _ _ _ ↦ Continuous.continuousOn (by fun_prop)
  have hySmoothTop : ContDiff ℝ ⊤ y := ContDiff.pow contDiff_id 3
  have hSol : IsRFDESolution f (-2) 3 φInit y := by
    refine ⟨Continuous.continuousOn (by fun_prop), fun θ ↦ rfl, fun t _ ↦ ?_⟩
    convert ((hasDerivAt_id' t).pow 3).hasDerivWithinAt using 1
    simp only [f, g, historyShift_apply, add_zero, y]
    ring
  have hySmooth5 : ContDiffOn ℝ 5 y (Set.Icc (-2) 3) :=
    (hySmoothTop.of_le le_top).contDiffOn
  have hMaxNode : unamendedThm37Method.maxAbsNode = 4 := by
    change 1 + ∑ i : Fin 4, |unamendedThm37Method.cExt i| = 4
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_three, TSRKMethod.cExt_castSucc,
      TSRKMethod.cExt_castSucc, TSRKMethod.cExt_castSucc, TSRKMethod.cExt_last]
    have h0 : unamendedThm37Method.c 0 = 0 := rfl
    have h1 : unamendedThm37Method.c 1 = 1 := rfl
    have h2 : unamendedThm37Method.c 2 = 1 := rfl
    rw [h0, h1, h2]
    norm_num
  let z : ℝ → ℕ → StageHistorySpace 3 1 ℝ := fun h k ↦
    if hh : 0 < h then
      explicitLinearSeq unamendedThm37Method unamendedThm37Method_isBasicValid zero_lt_one g 0 h hh
        (exactStageSeq unamendedThm37Method unamendedThm37Method_isBasicValid y 0 h hh.le 0
          (hy h hh 0 (Nat.zero_le _))) k
    else 0
  let qErr : ℝ → ℕ → StageHistorySpace 3 1 ℝ := fun h k ↦
    if hk : 0 < h ∧ k ≤ N h then
      globalError (exactStageSeq unamendedThm37Method unamendedThm37Method_isBasicValid y 0 h
        hk.1.le k (hy h hk.1 k hk.2)) (z h k)
    else 0
  have hSteps : ∀ (h : ℝ) (hh : 0 < h) (k : ℕ), k < N h →
      unamendedThm37Method.IsTSRKStepMatrix unamendedThm37Method_isBasicValid f (0 + (k : ℝ) * h) h
        hh.le (z h k) (z h (k + 1)) := by
    intro h hh k _
    simp only [z, hh, ↓reduceDIte]
    exact explicitLinearSeq_isTSRKStepMatrix unamendedThm37Method unamendedThm37Method_isBasicValid
      unamendedThm37Method_isExplicit zero_lt_one g 0 h hh _ k
  have hqErr : ∀ (h : ℝ) (hh : 0 < h) (k : ℕ) (hk : k ≤ N h),
      qErr h k = globalError (exactStageSeq unamendedThm37Method unamendedThm37Method_isBasicValid
        y 0 h hh.le k (hy h hh k hk)) (z h k) := by
    intro h hh k hk; simp [qErr, hh, hk]
  have hNotDisc : ¬ HasDiscreteConvergence (by norm_num : (0 : ℝ) ≤ 1) qErr N
      (fun h ↦ by have := hN h; omega) 4 := by
    rw [hasDiscreteConvergence_def, Asymptotics.isBigO_iff]
    rintro ⟨C, hC⟩
    rw [eventually_nhdsWithin_Ioi_zero_iff] at hC
    obtain ⟨δ, hδ_pos, hδ⟩ := hC
    let h := min (min (δ / 2) (1 / 4)) (1 / (3 * |C| + 1))
    have hh : 0 < h := by dsimp only [h]; positivity
    have hh_δ : h < δ := by
      dsimp only [h]
      linarith [min_le_left (min (δ / 2) (1 / 4)) (1 / (3 * |C| + 1)),
        min_le_left (δ / 2) (1 / 4)]
    have hh_qtr : h ≤ 1 / 4 := by
      dsimp only [h]
      linarith [min_le_left (min (δ / 2) (1 / 4)) (1 / (3 * |C| + 1)),
        min_le_right (δ / 2) (1 / 4)]
    have hh_C : h ≤ 1 / (3 * |C| + 1) := min_le_right _ _
    have hfl4 : 4 ≤ Nat.floor (1 / h) :=
      Nat.le_floor ((le_div_iff₀ hh).mpr (by push_cast; linarith))
    have hN_eq : N h = Nat.floor (1 / h) := max_eq_right (by omega)
    have hNh_ge : 1 / 2 ≤ ((N h : ℝ) - 1) * h := by
      have hgt : 1 / h - 1 < (Nat.floor (1 / h) : ℝ) := Nat.sub_one_lt_floor (1 / h)
      have h1 : (1 / h - 2) * h = 1 - 2 * h := by field_simp [hh.ne']
      rw [hN_eq]
      nlinarith
    have hMeshAt : (-2 : ℝ) ≤ 0 - h ∧ 0 - 1 - h ∈ Set.Icc (-2 : ℝ) 3 ∧
        unamendedThm37Method.maxAbsNode * h ≤ 1 ∧
        0 + ((N h : ℝ) + unamendedThm37Method.maxAbsNode) * h ≤ 3 := by
      have hNh_le : (N h : ℝ) * h ≤ 1 := by
        rw [hN_eq]
        exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hh.le).trans_eq
          (div_mul_cancel₀ 1 hh.ne')
      have h4 : (4 : ℝ) * h ≤ 1 := by linarith
      have hsum : 0 + ((N h : ℝ) + 4) * h = (N h : ℝ) * h + 4 * h := by ring
      rw [hMaxNode]
      exact ⟨by linarith, ⟨by linarith, by linarith⟩, h4, by rw [hsum]; linarith⟩
    let q0 : ℕ → Fin 5 → ℝ := fun n ↦
      if hn : n ≤ N h then qErr h n ⟨0, h0r⟩ else 0
    let e : ℕ → ℝ := fun n ↦ q0 n (Fin.last 3).castSucc
    let qS : ℕ → Fin 3 → ℝ := fun n j ↦ q0 n j.castSucc.castSucc
    have hRec : ∀ n, n < N h →
        qS (n + 1) 0 = e n ∧
        qS (n + 1) 1 = (if n = 0 then 0 else e (n - 1)) + 2 * h * qS n 1 + 2 * h ^ 3 ∧
        qS (n + 1) 2 = (if n = 0 then 0 else e (n - 1)) +
          (2 / 3 : ℝ) * h * (qS n 0 + qS n 1 + qS (n + 1) 1) - 2 * h ^ 3 ∧
        e (n + 1) = (if n = 0 then 0 else e (n - 1)) +
          (1 / 3 : ℝ) * h * qS n 0 + (4 / 3 : ℝ) * h * qS n 1 +
          (1 / 6 : ℝ) * h * (qS (n + 1) 1 + qS (n + 1) 2) := by
      intro n hn
      have hStepN := hSteps h hh n hn
      have hGE := unamendedThm37Method.globalError_step_zero_eq unamendedThm37Method_isBasicValid
        (y := y) (t0 := 0) (by norm_num : (0 : ℝ) ≤ 1) hh n
        (hyPrev := hy h hh n hn.le) (hyCurr := hy h hh (n + 1) hn) hStepN
      dsimp only at hGE
      have hqPrev : globalError
          (exactStageSeq unamendedThm37Method unamendedThm37Method_isBasicValid
            y 0 h hh.le n (hy h hh n hn.le)) (z h n) ⟨0, h0r⟩ = q0 n := by
        simp [q0, hn.le, qErr, hh]
      have hqCurr : globalError
          (exactStageSeq unamendedThm37Method unamendedThm37Method_isBasicValid
            y 0 h hh.le (n + 1) (hy h hh (n + 1) hn)) (z h (n + 1)) ⟨0, h0r⟩ = q0 (n + 1) := by
        simp [q0, hn, qErr, hh]
      rw [hqPrev, hqCurr] at hGE
      have hdPhiPrev : ∀ j : Fin 3,
          (unamendedThm37Method.stageRHS f (0 + (n : ℝ) * h) h
              (stageComponent (exactStageSeq unamendedThm37Method unamendedThm37Method_isBasicValid
                y 0 h hh.le n (hy h hh n hn.le))) -
            unamendedThm37Method.stageRHS f (0 + (n : ℝ) * h) h
              (stageComponent (z h n))) j.castSucc.castSucc = qS n j := fun j ↦ by
        simp only [Pi.sub_apply, TSRKMethod.stageRHS_castSucc_castSucc, f, stageComponent_apply]
        have hEq : qS n j =
            exactStageSeq unamendedThm37Method unamendedThm37Method_isBasicValid
              y 0 h hh.le n (hy h hh n hn.le) ⟨0, h0r⟩ j.castSucc.castSucc -
            z h n ⟨0, h0r⟩ j.castSucc.castSucc := by
          simp [qS, q0, hn.le, qErr, hh, globalError_apply]
        linarith only [hEq]
      have hdPhiCurr : ∀ j : Fin 3,
          (unamendedThm37Method.stageRHS f (0 + (n : ℝ) * h + h) h
              (stageComponent (exactStageSeq unamendedThm37Method unamendedThm37Method_isBasicValid
                y 0 h hh.le (n + 1) (hy h hh (n + 1) hn))) -
            unamendedThm37Method.stageRHS f (0 + (n : ℝ) * h + h) h
              (stageComponent (z h (n + 1)))) j.castSucc.castSucc = qS (n + 1) j := fun j ↦ by
        simp only [Pi.sub_apply, TSRKMethod.stageRHS_castSucc_castSucc, f, stageComponent_apply]
        have hEq : qS (n + 1) j =
            exactStageSeq unamendedThm37Method unamendedThm37Method_isBasicValid
              y 0 h hh.le (n + 1) (hy h hh (n + 1) hn) ⟨0, h0r⟩ j.castSucc.castSucc -
            z h (n + 1) ⟨0, h0r⟩ j.castSucc.castSucc := by
          simp [qS, q0, hn, qErr, hh, globalError_apply]
        linarith only [hEq]
      have hStepBound : ∀ i : Fin 4, unamendedThm37Method.cExt i * h ≤ 1 := fun i ↦ by
        have := (abs_le.mp (unamendedThm37Method.abs_cExt_le_maxAbsNode i)).2
        have hmul := mul_le_mul_of_nonneg_right this hh.le
        linarith only [hmul, hMeshAt.2.2.1]
      have hZero4 : ∀ w ∈ Set.Icc (-2 : ℝ) 3, iteratedDerivWithin 4 y (Set.Icc (-2) 3) w = 0 := by
        intro w hw
        have hU := uniqueDiffOn_Icc (by norm_num : (-2 : ℝ) < 3)
        rw [iteratedDerivWithin_eq_iteratedDeriv hU (hySmoothTop.of_le le_top).contDiffAt hw]
        have h34 : (3 : ℕ).descFactorial 4 = 0 := by decide
        have hp : iteratedDeriv 4 (fun t : ℝ ↦ t ^ 3) w = 0 := by
          rw [iteratedDeriv_pow 3 4, h34]
          simp
        exact hp
      have hy3 : ∀ w ∈ Set.Icc (-2 : ℝ) 3, iteratedDerivWithin 3 y (Set.Icc (-2) 3) w = 6 := by
        intro w hw
        have hU := uniqueDiffOn_Icc (by norm_num : (-2 : ℝ) < 3)
        rw [iteratedDerivWithin_eq_iteratedDeriv hU (hySmoothTop.of_le le_top).contDiffAt hw]
        have h33 : (3 : ℕ).descFactorial 3 = 6 := by decide
        have hp : iteratedDeriv 3 (fun t : ℝ ↦ t ^ 3) w = 6 := by
          rw [iteratedDeriv_pow 3 3, h33]
          simp
        exact hp
      have hDef : ∀ (i : Fin 4) (ω : Set.Icc (-1 : ℝ) 0), ω.1 = 0 →
          h • localDefect unamendedThm37Method unamendedThm37Method_isBasicValid f y 0 h hh.le n
              (hy h hh n hn.le) (hy h hh (n + 1) hn) ω i.castSucc =
            -((unamendedThm37Method.gammaStagePoly i 3).eval (unamendedThm37Method.cExt i) *
              6 * h ^ 3) := fun i ω hω0 ↦ by
        have hcNn : 0 ≤ unamendedThm37Method.cExt i :=
          unamendedThm37Method.cExt_nonneg unamendedThm37Method_isBasicValid i
        have hα : unamendedThm37Method.cExt i ∈ Set.Icc (0 : ℝ) (unamendedThm37Method.cExt i) :=
          ⟨hcNn, le_rfl⟩
        have hωEq : (unamendedThm37Method.cExt i - unamendedThm37Method.cExt i) * h = 0 := by
          ring
        have hωMem : (unamendedThm37Method.cExt i - unamendedThm37Method.cExt i) * h ∈
            Set.Icc (-1 : ℝ) 0 := by rw [hωEq]; exact h0r
        have hnLo : (-2 : ℝ) ≤ 0 + (n : ℝ) * h - h := by
          have : (0 : ℝ) ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.le
          linarith only [this, hMeshAt.1]
        have hnHi : 0 + (((n + 1 : ℕ) : ℝ) + unamendedThm37Method.maxAbsNode) * h ≤ 3 := by
          have hle : ((n + 1 : ℕ) : ℝ) ≤ (N h : ℝ) := by exact_mod_cast hn
          have hmul := mul_le_mul_of_nonneg_right hle hh.le
          have h1 : (((n + 1 : ℕ) : ℝ) + unamendedThm37Method.maxAbsNode) * h =
              ((n + 1 : ℕ) : ℝ) * h + unamendedThm37Method.maxAbsNode * h := add_mul _ _ _
          have h2 : ((N h : ℝ) + unamendedThm37Method.maxAbsNode) * h =
              (N h : ℝ) * h + unamendedThm37Method.maxAbsNode * h := add_mul _ _ _
          linarith only [hmul, h1, h2, hMeshAt.2.2.2]
        have hQ := localDefect_apply_eq_quadDefect unamendedThm37Method
          unamendedThm37Method_isBasicValid hSol (by norm_num : (-2 : ℝ) < 3) hh hStepBound n
          hnLo hnHi (hy h hh n hn.le) (hy h hh (n + 1) hn) i hα hωMem
        have hSub0 : (⟨(unamendedThm37Method.cExt i - unamendedThm37Method.cExt i) * h,
            hωMem⟩ : Set.Icc (-1 : ℝ) 0) = ω := Subtype.ext (hωEq.trans hω0.symm)
        rw [hSub0] at hQ
        have h1M : 1 ≤ unamendedThm37Method.maxAbsNode := unamendedThm37Method.one_le_maxAbsNode
        have hMemT : 0 + (n : ℝ) * h ∈ Set.Icc (-2 : ℝ) 3 := by
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          refine ⟨by nlinarith only [hn_nn, hh.le], ?_⟩
          have hle : (n : ℝ) ≤ (N h : ℝ) := by exact_mod_cast hn.le
          have hmul := mul_le_mul_of_nonneg_right hle hh.le
          have h2 : ((N h : ℝ) + unamendedThm37Method.maxAbsNode) * h =
              (N h : ℝ) * h + unamendedThm37Method.maxAbsNode * h := add_mul _ _ _
          linarith only [hmul, h2, hMeshAt.2.2.2, mul_nonneg (zero_le_one.trans h1M) hh.le]
        have hMemSub : 0 + (n : ℝ) * h - h ∈ Set.Icc (-2 : ℝ) 3 :=
          ⟨hnLo, by linarith only [hMemT.2, hh.le]⟩
        have hMemStg : ∀ j : Fin 3, 0 + (n : ℝ) * h - (1 - unamendedThm37Method.c j) * h ∈
            Set.Icc (-2 : ℝ) 3 := fun j ↦ by
          have hcj : unamendedThm37Method.c j = 0 ∨ unamendedThm37Method.c j = 1 := by
            fin_cases j <;> simp [unamendedThm37Method]
          rcases hcj with hcj0 | hcj1
          · simpa [hcj0] using hMemSub
          · simpa [hcj1] using hMemT
        have hMemCurr : ∀ j : Fin 3, 0 + (n : ℝ) * h + unamendedThm37Method.c j * h ∈
            Set.Icc (-2 : ℝ) 3 := fun j ↦ by
          have hcj0 : 0 ≤ unamendedThm37Method.c j := unamendedThm37Method_isBasicValid.1 j
          have hcjM := (abs_le.mp (unamendedThm37Method.abs_cExt_le_maxAbsNode j.castSucc)).2
          rw [TSRKMethod.cExt_castSucc] at hcjM
          have hmul := mul_le_mul_of_nonneg_right hcjM hh.le
          have hcm := mul_nonneg hcj0 hh.le
          have h1 : (((n + 1 : ℕ) : ℝ) + unamendedThm37Method.maxAbsNode) * h =
              ((n + 1 : ℕ) : ℝ) * h + unamendedThm37Method.maxAbsNode * h := add_mul _ _ _
          push_cast at hnHi h1
          refine ⟨by linarith only [hMemT.1, hcm], by linarith only [hnHi, h1, hmul, hh.le]⟩
        have hMemA : 0 + (n : ℝ) * h + unamendedThm37Method.cExt i * h ∈ Set.Icc (-2 : ℝ) 3 := by
          have hci := (abs_le.mp (unamendedThm37Method.abs_cExt_le_maxAbsNode i)).2
          have hmul := mul_le_mul_of_nonneg_right hci hh.le
          have hcm := mul_nonneg hcNn hh.le
          have h1 : (((n + 1 : ℕ) : ℝ) + unamendedThm37Method.maxAbsNode) * h =
              ((n + 1 : ℕ) : ℝ) * h + unamendedThm37Method.maxAbsNode * h := add_mul _ _ _
          push_cast at hnHi h1
          refine ⟨by linarith only [hMemT.1, hcm], by linarith only [hnHi, h1, hmul, hh.le]⟩
        have hQD := unamendedThm37Method.quadDefect_eq_neg_sum_of_iteratedDeriv_eq_zero
          (by omega : 1 ≤ 4) hh.le (hySmooth5.of_le (by exact_mod_cast (by omega : 4 ≤ 5)))
          hMemT hMemSub hMemStg hMemCurr i hMemA hZero4
        rw [hQ, hQD]
        have h123 : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
        have hg1 : (unamendedThm37Method.gammaStagePoly i 1).eval (unamendedThm37Method.cExt i) =
            0 := (unamendedThm37Method.hasUniformStageOrderCond_iff_ext 1).mp
              unamendedThm37Method_stageOrderOne 1 (by simp) i (unamendedThm37Method.cExt i) hα
        have hg2 : (unamendedThm37Method.gammaStagePoly i 2).eval (unamendedThm37Method.cExt i) =
            0 := by
          revert hα
          refine Fin.lastCases ?_ (fun j hα ↦ ?_) i
          · intro _; exact unamendedThm37Method_gammaPoly_two _
          · rw [TSRKMethod.cExt_castSucc] at hα ⊢
            exact unamendedThm37Method_gammaStage2_eq_zero j hα
        rw [h123, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
          Finset.sum_pair (by omega : 2 ≠ 3), hy3 _ hMemT]
        simp only [hg1, hg2, zero_mul, zero_add, smul_eq_mul]
        ring
      have hLast : q0 n (Fin.last 4) = if n = 0 then 0 else e (n - 1) := by
        cases n with
        | zero =>
          simp [q0, qErr, hh, z, explicitLinearSeq_zero, globalError_apply]
        | succ m =>
          have hmN : m < N h := by omega
          have hS := (hSteps h hh m hmN).2.2 ⟨0, h0r⟩
          have hZ : exactStageSeq unamendedThm37Method unamendedThm37Method_isBasicValid y 0 h hh.le
              (m + 1) (hy h hh (m + 1) hn.le) ⟨0, h0r⟩ (Fin.last 4) =
              exactStageSeq unamendedThm37Method unamendedThm37Method_isBasicValid y 0 h hh.le
                m (hy h hh m hmN.le) ⟨0, h0r⟩ (Fin.last 3).castSucc := by
            simp only [exactStageSeq_apply_last, exactStageSeq_apply_last_castSucc,
              Nat.cast_add, Nat.cast_one, add_zero]
            congr 1; ring
          have hEq : q0 (m + 1) (Fin.last 4) = e m := by
            dsimp only [e, q0]
            simp only [hn.le, hmN.le, ↓reduceDIte]
            rw [hqErr h hh (m + 1) hn.le, hqErr h hh m hmN.le,
              globalError_apply, globalError_apply, Pi.sub_apply, Pi.sub_apply, hZ, hS]
          simpa using hEq
      have hce0 : ∀ i : Fin 4, -unamendedThm37Method.cExt i * h ≤ 0 := fun i ↦ by
        have := mul_nonneg (unamendedThm37Method.cExt_nonneg unamendedThm37Method_isBasicValid i)
          hh.le
        linarith only [this]
      have huS : ∀ i : Fin 4,
          unamendedThm37Method.uShiftedExt 0 i 0 =
            (unamendedThm37Method.uExt i).eval (unamendedThm37Method.cExt i) := fun i ↦ by
        rw [unamendedThm37Method.uShiftedExt_of_ge 0 i (by simp)]
        simp
      have hRow0 := congr_fun hGE (0 : Fin 3).castSucc.castSucc
      have hRow1 := congr_fun hGE (1 : Fin 3).castSucc.castSucc
      have hRow2 := congr_fun hGE (2 : Fin 3).castSucc.castSucc
      have hRow3 := congr_fun hGE (Fin.last 3).castSucc
      simp only [Pi.add_apply, Pi.smul_apply, TSRKMethod.matVecMul_matM_castSucc,
        TSRKMethod.matVecMul_matATilde_castSucc, TSRKMethod.matVecMul_matA_castSucc,
        Fin.sum_univ_three, hdPhiPrev, hdPhiCurr] at hRow0 hRow1 hRow2 hRow3
      simp only [huS, unamendedThm37Method.aTildeShiftedExt_of_ge h _ _ (hce0 _),
        unamendedThm37Method.aShiftedExt_of_ge h _ _ (hce0 _),
        zero_div, zero_add, TSRKMethod.cExt_castSucc, TSRKMethod.cExt_last,
        TSRKMethod.uExt_castSucc, TSRKMethod.uExt_last,
        TSRKMethod.aTildeExt_castSucc, TSRKMethod.aTildeExt_last,
        TSRKMethod.aExt_castSucc, TSRKMethod.aExt_last] at hRow0 hRow1 hRow2 hRow3
      have hD0 : ∀ (ω : Set.Icc (-1 : ℝ) 0), ω.1 = 0 →
          h • localDefect unamendedThm37Method unamendedThm37Method_isBasicValid f y 0 h hh.le n
              (hy h hh n hn.le) (hy h hh (n + 1) hn) ω
              (0 : Fin 3).castSucc.castSucc = 0 := fun ω hω0 ↦ by
        have h := hDef (0 : Fin 3).castSucc ω hω0
        have hc0 : unamendedThm37Method.c 0 = 0 := rfl
        have hg03 : (unamendedThm37Method.gammaStagePoly (0 : Fin 3).castSucc 3).eval 0 = 0 :=
          unamendedThm37Method.gammaStagePoly_eval_zero
            unamendedThm37Method_isBasicValid _ (by omega)
        simp only [TSRKMethod.cExt_castSucc, hc0, hg03, zero_mul, neg_zero] at h
        exact h
      have hD1 : ∀ (ω : Set.Icc (-1 : ℝ) 0), ω.1 = 0 →
          h • localDefect unamendedThm37Method unamendedThm37Method_isBasicValid f y 0 h hh.le n
              (hy h hh n hn.le) (hy h hh (n + 1) hn) ω
              (1 : Fin 3).castSucc.castSucc = 2 * h ^ 3 := fun ω hω0 ↦ by
        have h := hDef (1 : Fin 3).castSucc ω hω0
        have hc1 : unamendedThm37Method.c 1 = 1 := rfl
        simp only [TSRKMethod.cExt_castSucc, hc1, unamendedThm37Method_gammaStage3_one] at h
        linarith only [h]
      have hD2 : ∀ (ω : Set.Icc (-1 : ℝ) 0), ω.1 = 0 →
          h • localDefect unamendedThm37Method unamendedThm37Method_isBasicValid f y 0 h hh.le n
              (hy h hh n hn.le) (hy h hh (n + 1) hn) ω
              (2 : Fin 3).castSucc.castSucc = -(2 * h ^ 3) := fun ω hω0 ↦ by
        have h := hDef (2 : Fin 3).castSucc ω hω0
        have hc2 : unamendedThm37Method.c 2 = 1 := rfl
        simp only [TSRKMethod.cExt_castSucc, hc2, unamendedThm37Method_gammaStage3_two] at h
        linarith only [h]
      have hD3 : ∀ (ω : Set.Icc (-1 : ℝ) 0), ω.1 = 0 →
          h • localDefect unamendedThm37Method unamendedThm37Method_isBasicValid f y 0 h hh.le n
              (hy h hh n hn.le) (hy h hh (n + 1) hn) ω (Fin.last 3).castSucc = 0 :=
        fun ω hω0 ↦ by
          have h := hDef (Fin.last 3) ω hω0
          have hgLast3 : (unamendedThm37Method.gammaStagePoly (Fin.last 3) 3).eval 1 = 0 := by
            rw [TSRKMethod.gammaStagePoly_eval _ (Fin.last 3) (by omega : 1 ≤ 3) 1,
              TSRKMethod.uExt_last, Fin.sum_univ_three, Fin.sum_univ_three]
            simp only [TSRKMethod.aTildeExt_last, TSRKMethod.aExt_last]
            simp [unamendedThm37Method]
            norm_num
          simp only [TSRKMethod.cExt_last, hgLast3, zero_mul, neg_zero] at h
          exact h
      have hc0 : unamendedThm37Method.c 0 = 0 := rfl
      have hc1 : unamendedThm37Method.c 1 = 1 := rfl
      have hc2 : unamendedThm37Method.c 2 = 1 := rfl
      have hu0 : (unamendedThm37Method.u 0).eval 0 = 1 := by simp [unamendedThm37Method]
      have hu1 : (unamendedThm37Method.u 1).eval 1 = 0 := by simp [unamendedThm37Method]
      have hu2 : (unamendedThm37Method.u 2).eval 1 = 0 := by simp [unamendedThm37Method]
      have hv1 : unamendedThm37Method.v.eval 1 = 0 := by simp [unamendedThm37Method]
      have ha0 : ∀ j : Fin 3, (unamendedThm37Method.a 0 j).eval 0 = 0 := fun j ↦ by
        fin_cases j <;> simp [unamendedThm37Method]
      have ha1 : ∀ j : Fin 3, (unamendedThm37Method.a 1 j).eval 1 = 0 := fun j ↦ by
        fin_cases j <;> simp [unamendedThm37Method]
      have ha20 : (unamendedThm37Method.a 2 0).eval 1 = 0 := by simp [unamendedThm37Method]
      have ha21 : (unamendedThm37Method.a 2 1).eval 1 = 2 / 3 := by
        simp [unamendedThm37Method]; norm_num
      have ha22 : (unamendedThm37Method.a 2 2).eval 1 = 0 := by simp [unamendedThm37Method]
      have haT0 : ∀ j : Fin 3, (unamendedThm37Method.aTilde 0 j).eval 0 = 0 := fun j ↦ by
        fin_cases j <;> simp [unamendedThm37Method]
      have haT10 : (unamendedThm37Method.aTilde 1 0).eval 1 = 0 := by simp [unamendedThm37Method]
      have haT11 : (unamendedThm37Method.aTilde 1 1).eval 1 = 2 := by
        simp [unamendedThm37Method]; norm_num
      have haT12 : (unamendedThm37Method.aTilde 1 2).eval 1 = 0 := by simp [unamendedThm37Method]
      have haT20 : (unamendedThm37Method.aTilde 2 0).eval 1 = 2 / 3 := by
        simp [unamendedThm37Method]; norm_num
      have haT21 : (unamendedThm37Method.aTilde 2 1).eval 1 = 2 / 3 := by
        simp [unamendedThm37Method]; norm_num
      have haT22 : (unamendedThm37Method.aTilde 2 2).eval 1 = 0 := by simp [unamendedThm37Method]
      have hb0 : (unamendedThm37Method.b 0).eval 1 = 0 := by simp [unamendedThm37Method]
      have hb1 : (unamendedThm37Method.b 1).eval 1 = 1 / 6 := by
        simp [unamendedThm37Method]; norm_num
      have hb2 : (unamendedThm37Method.b 2).eval 1 = 1 / 6 := by
        simp [unamendedThm37Method]; norm_num
      have hbT0 : (unamendedThm37Method.bTilde 0).eval 1 = 1 / 3 := by
        simp [unamendedThm37Method]; norm_num
      have hbT1 : (unamendedThm37Method.bTilde 1).eval 1 = 4 / 3 := by
        simp [unamendedThm37Method]; norm_num
      have hbT2 : (unamendedThm37Method.bTilde 2).eval 1 = 0 := by simp [unamendedThm37Method]
      have hqS0 : q0 (n + 1) (0 : Fin 3).castSucc.castSucc = qS (n + 1) 0 := rfl
      have hqS1 : q0 (n + 1) (1 : Fin 3).castSucc.castSucc = qS (n + 1) 1 := rfl
      have hqS2 : q0 (n + 1) (2 : Fin 3).castSucc.castSucc = qS (n + 1) 2 := rfl
      have he1 : q0 (n + 1) (Fin.last 3).castSucc = e (n + 1) := rfl
      have he0 : q0 n (Fin.last 3).castSucc = e n := rfl
      rw [hqS0, he0, hc0, hu0, ha0 0, ha0 1, ha0 2, haT0 0, haT0 1, haT0 2, hD0 _ rfl] at hRow0
      rw [hqS1, he0, hLast, hc1, hu1, ha1 0, ha1 1, ha1 2, haT10, haT11, haT12, hD1 _ rfl] at hRow1
      rw [hqS2, he0, hLast, hc2, hu2, ha20, ha21, ha22, haT20, haT21, haT22, hD2 _ rfl] at hRow2
      rw [he1, he0, hLast, hv1, hb0, hb1, hb2, hbT0, hbT1, hbT2, hD3 _ rfl] at hRow3
      simp only [smul_eq_mul] at hRow0 hRow1 hRow2 hRow3
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith only [hRow0]
      · linarith only [hRow1]
      · linarith only [hRow2]
      · linarith only [hRow3]
    have hInit : e 0 = 0 ∧ qS 0 0 = 0 ∧ qS 0 1 = 0 := by
      simp [e, qS, q0, qErr, hh, z, globalError_apply]
    have hMax : (2 / 3 : ℝ) * h ^ 3 ≤ e (N h) :=
      order4_recurrence_lower_bound hh hNh_ge e qS hInit hRec
    have hev := hδ h hh hh_δ
    have hsup_nn : 0 ≤ Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr (by have := hN h; omega))
        (fun n ↦ ‖qErr h n ⟨0, h0r⟩ (Fin.last 3).castSucc‖) :=
      (norm_nonneg _).trans (Finset.le_sup'
        (fun n ↦ ‖qErr h n ⟨0, h0r⟩ (Fin.last 3).castSucc‖)
        (Finset.left_mem_Icc.mpr (by have := hN h; omega)))
    rw [Real.norm_eq_abs, abs_of_nonneg hsup_nn, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hh.le 4)] at hev
    have hMemN : N h ∈ Finset.Icc 1 (N h) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hLeN : e (N h) ≤ Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr (by have := hN h; omega))
        (fun n ↦ ‖qErr h n ⟨0, h0r⟩ (Fin.last 3).castSucc‖) := by
      have heq : e (N h) ≤ ‖qErr h (N h) ⟨0, h0r⟩ (Fin.last 3).castSucc‖ := by
        simp only [e, q0, le_rfl, ↓reduceDIte, Real.norm_eq_abs]
        exact le_abs_self _
      exact heq.trans (Finset.le_sup'
        (fun n ↦ ‖qErr h n ⟨0, h0r⟩ (Fin.last 3).castSucc‖) hMemN)
    have hC_le : C * h ^ 4 ≤ |C| * h ^ 4 :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hh.le 4)
    have hAbsUpper : (2 / 3 : ℝ) * h ^ 3 ≤ |C| * h ^ 4 := by
      linarith only [hMax, hLeN, hev, hC_le]
    have h1_le : 2 / 3 ≤ |C| * h := by
      have hh3 : 0 < h ^ 3 := pow_pos hh 3
      have hmul : h ^ 3 * (2 / 3 : ℝ) ≤ h ^ 3 * (|C| * h) := by nlinarith only [hAbsUpper]
      exact le_of_mul_le_mul_left hmul hh3
    have hCh_lt : |C| * h < 2 / 3 := by
      have hprod : (3 * |C| + 1) * h ≤ 1 :=
        (le_div_iff₀' (by positivity : 0 < 3 * |C| + 1)).mp hh_C
      nlinarith only [hprod, hh]
    linarith only [h1_le, hCh_lt]
  refine ⟨f, y, φInit, N, hN, hy, z, qErr,
    linearRFDE_lipschitz (by norm_num) g,
    (linearRFDE_diff (by norm_num) g).1, (linearRFDE_diff (by norm_num) g).2,
    hSol, hySmooth5, ?_, ?_, hSteps, hqErr, ?_, hNotDisc,
    not_hasUniformConvergence_of_not_hasDiscreteConvergence (by norm_num) qErr N
      (fun h ↦ by have := hN h; omega) 4 hNotDisc⟩
  · rw [eventually_nhdsWithin_Ioi_zero_iff]
    refine ⟨1 / 2, by norm_num, fun h hh hlt ↦ ?_⟩
    have hfl : 2 ≤ Nat.floor (1 / h) :=
      Nat.le_floor ((le_div_iff₀ hh).mpr (by push_cast; linarith))
    dsimp only [N]
    rw [max_eq_right hfl]
    calc
      (Nat.floor (1 / h) : ℝ) * h ≤ (1 / h) * h :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hh.le
      _ = 1 - 0 := by rw [div_mul_cancel₀ 1 hh.ne']; ring
  · rw [eventually_nhdsWithin_Ioi_zero_iff]
    refine ⟨1 / 4, by norm_num, fun h hh hlt ↦ ?_⟩
    have hfl : 2 ≤ Nat.floor (1 / h) :=
      Nat.le_floor ((le_div_iff₀ hh).mpr (by push_cast; linarith))
    have hN_eq : N h = Nat.floor (1 / h) := max_eq_right hfl
    have hNh_le : (N h : ℝ) * h ≤ 1 := by
      rw [hN_eq]
      exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hh.le).trans_eq
        (div_mul_cancel₀ 1 hh.ne')
    have h4 : (4 : ℝ) * h ≤ 1 := by linarith
    have hsum : 0 + ((N h : ℝ) + 4) * h = (N h : ℝ) * h + 4 * h := by ring
    rw [hMaxNode]
    exact ⟨by linarith, ⟨by linarith, by linarith⟩, h4, by rw [hsum]; linarith⟩
  · refine Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun h ↦ ?_)
    by_cases hh : 0 < h
    · have h0 : qErr h 0 = 0 := by
        ext ω idx
        simp only [qErr, hh, Nat.zero_le, and_self, ↓reduceDIte, globalError_apply, Pi.sub_apply,
          ContinuousMap.zero_apply, Pi.zero_apply, z, explicitLinearSeq_zero, sub_self]
      simp [h0]
    · simp [qErr, hh]

end Theorem37Counterexample

end Papers.arxiv_1704_04619
