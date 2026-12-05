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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_1704_04619.Stability

/-!
# Convergence Theorem (Theorem 2.7) and Starting-Error Analysis for TSRK Methods

Formalization of the discrete Gronwall argument and Theorem 2.7 of Anton Tuzov, *Two-step General
Linear Methods for Retarded Functional Differential Equations* (`arXiv:1704.04619`), proved under
standard Lean axioms.

## Main declarations

- `discrete_gronwall_implicit`: implicit discrete Gronwall inequality from the proof of
  Theorem 2.7 ($a_n \le B + D h \sum_{l=1}^n a_l \implies a_n \le B e^{2 D n h}$ for $D h \le 1/2$).
- `TSRKMethod.globalError_master_bound`: combined master bound on $\vvvert q^{[n]} \vvvert$ in
  terms of the starting error, local defects, and cumulative stage error norms.
- `TSRKMethod.uniform_convergence_of_zeroStable`: Theorem 2.7 (repaired), establishing uniform
  stage convergence of order $p$ (and hence uniform convergence of order $p$) when
  $\vvvert q^{[0]} \vvvert = O(h^p)$.
- `TSRKMethod.convergence_of_zeroStable_weak_start`: uniform stage and uniform output
  convergence of order $p - 1$ under Tuzov's weaker starting hypothesis
  $\vvvert q^{[0]} \vvvert = O(h^{p-1})$, $\|q^{[0]}(0)\| = O(h^p)$, plus discrete stage/output
  convergence of order $p$ when $L = 0$ (e.g. quadrature / $y'(t) = g(t)$).
- `TSRKMethod.uniform_output_convergence_of_zeroStable`: uniform stage and uniform output
  convergence of order $p$ under $\vvvert q^{[0]} \vvvert = O(h^p)$ and output discrete consistency
  `HasDiscreteConsistency`.
-/

@[expose] public section

namespace Papers.arxiv_1704_04619

open Asymptotics Filter
open scoped Matrix.Norms.Operator NNReal

section DiscreteGronwallAndConvergence

variable {s : ℕ}

/-- Implicit discrete Gronwall inequality from the proof of Theorem 2.7: if $a_0 \le B$ and
$a_n \le B + D h \sum_{l=1}^n a_l$ for $1 \le n \le N$ with $0 \le B$, $0 \le D$, $0 < h$, and
$D h \le 1 / 2$, then $a_n \le B \exp(2 D n h)$ for all $0 \le n \le N$. -/
theorem discrete_gronwall_implicit {a : ℕ → ℝ} {B D h : ℝ} {N : ℕ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hh : 0 < h) (hDh : D * h ≤ 1 / 2)
    (ha0 : a 0 ≤ B) (han : ∀ n, 1 ≤ n → n ≤ N → a n ≤ B + D * h * ∑ l ∈ Finset.Icc 1 n, a l) :
    ∀ n ≤ N, a n ≤ B * Real.exp (2 * D * (n : ℝ) * h) := by
  have h1Dh_pos : 0 < 1 - D * h := by linarith
  have h1Dh_ge : 1 / 2 ≤ 1 - D * h := by linarith
  let K : ℕ → ℝ := fun n ↦ B * (1 - D * h)⁻¹ ^ n
  have hK_eq : ∀ n, K (n + 1) = B + D * h * ∑ l ∈ Finset.Icc 1 (n + 1), K l := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton]
      dsimp only [K]
      rw [pow_one]
      have hne : 1 - D * h ≠ 0 := h1Dh_pos.ne'
      field_simp [hne]; ring
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2), mul_add, ← add_assoc, ← ih]
      dsimp only [K]
      rw [pow_succ]
      have hne : 1 - D * h ≠ 0 := h1Dh_pos.ne'
      field_simp [hne]; ring
  have ha_le_K : ∀ n ≤ N, a n ≤ K n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnN
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · simpa [K] using ha0
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have h1 : a (m + 1) ≤ B + D * h * ∑ l ∈ Finset.Icc 1 (m + 1), a l := han (m + 1) hn1 hnN
        have hK_recur := hK_eq m
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ← add_assoc] at h1 hK_recur
        have hsub : ∑ l ∈ Finset.Icc 1 m, a l ≤ ∑ l ∈ Finset.Icc 1 m, K l := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hlt : l < m + 1 := by have := (Finset.mem_Icc.mp hl).2; omega
          exact ih l hlt (hlt.le.trans hnN)
        have hsub_mul : D * h * ∑ l ∈ Finset.Icc 1 m, a l ≤
            D * h * ∑ l ∈ Finset.Icc 1 m, K l :=
          mul_le_mul_of_nonneg_left hsub (mul_nonneg hD hh.le)
        exact le_of_mul_le_mul_left
          (by linarith : (1 - D * h) * a (m + 1) ≤ (1 - D * h) * K (m + 1)) h1Dh_pos
  intro n hnN
  refine (ha_le_K n hnN).trans ?_
  dsimp only [K]
  refine mul_le_mul_of_nonneg_left ?_ hB
  have hinv : (1 - D * h)⁻¹ ≤ Real.exp (2 * D * h) := by
    have hexp := Real.add_one_le_exp (D * h / (1 - D * h))
    have heq : D * h / (1 - D * h) + 1 = (1 - D * h)⁻¹ := by
      have hne : 1 - D * h ≠ 0 := h1Dh_pos.ne'
      field_simp [hne]; ring
    rw [heq] at hexp
    refine hexp.trans (Real.exp_le_exp.mpr ?_)
    rw [div_le_iff₀ h1Dh_pos]
    nlinarith [mul_nonneg hD hh.le]
  calc
    (1 - D * h)⁻¹ ^ n ≤ (Real.exp (2 * D * h)) ^ n :=
      pow_le_pow_left₀ (inv_nonneg.mpr h1Dh_pos.le) hinv n
    _ = Real.exp ((n : ℝ) * (2 * D * h)) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp (2 * D * (n : ℝ) * h) := by ring_nf

private lemma sum_range_shift_le_Icc {k m : ℕ} (hkm : k ≤ m) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ l ∈ Finset.range k, g (l + 1) ≤ ∑ l ∈ Finset.Icc 1 m, g l := by
  induction k generalizing m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Finset.sum_nonneg fun l _ ↦ hg l
  | succ k ih =>
    rcases Nat.eq_zero_or_pos m with rfl | _
    · omega
    · have hlt : k < m := hkm
      have h1 : ∑ l ∈ Finset.range (k + 1), g (l + 1) ≤
          (∑ l ∈ Finset.Icc 1 k, g l) + g (k + 1) := by
        rw [Finset.sum_range_succ]
        exact add_le_add (ih le_rfl) le_rfl
      have h2 : (∑ l ∈ Finset.Icc 1 k, g l) + g (k + 1) = ∑ l ∈ Finset.Icc 1 (k + 1), g l := by
        rw [Finset.sum_Icc_succ_top (by omega)]
      have h3 : ∑ l ∈ Finset.Icc 1 (k + 1), g l ≤ ∑ l ∈ Finset.Icc 1 m, g l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hkm) fun _ _ _ ↦ hg _
      exact h1.trans (h2.le.trans h3)

private lemma exists_one_le_power_bound {s : ℕ} (M : TSRKMethod s) (hZero : M.IsZeroStable) :
    ∃ C1 : ℝ, 1 ≤ C1 ∧ ∀ k : ℕ, 1 ≤ k → ‖(M.matM 0 0) ^ k‖ ≤ C1 := by
  obtain ⟨C, _, hPow⟩ := hZero
  exact ⟨max C 1, le_max_right _ _, fun k hk ↦ (hPow k hk).trans (le_max_left _ _)⟩

/-- Master global error bound combining zero-stability, uniform operator norm bounds on
$M, \widetilde{\mathcal{A}}, \mathcal{A}$, and the unrolled $\omega = 0$ recurrence. -/
theorem TSRKMethod.globalError_master_bound (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E}
    {L : ℝ} (hf : IsRFDELipschitz f L) (hZero : M.IsZeroStable) :
    ∃ (Ainit D C0 : ℝ), 0 < Ainit ∧ 0 < D ∧ 0 < C0 ∧
      ∀ {y : ℝ → E} {t0 h : ℝ} (hr : 0 ≤ r) (hh : 0 < h) (_hh1 : h ≤ 1) (N : ℕ)
        (hy : ∀ k ≤ N, ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
        (z : ℕ → StageHistorySpace s r E)
        (_hSteps : ∀ k < N, M.IsTSRKStepMatrix hM f (t0 + (k : ℝ) * h) h hh.le (z k) (z (k + 1)))
        (n : ℕ) (_hn1 : 1 ≤ n) (_hnN : n ≤ N),
        let h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
        let Z : ∀ k ≤ N, StageHistorySpace s r E :=
          fun k hk ↦ exactStageSeq M hM y t0 h hh.le k (hy k hk)
        let q : ∀ k ≤ N, StageHistorySpace s r E := fun k hk ↦ globalError (Z k hk) (z k)
        let d : ∀ k < N, StageHistorySpace s r E := fun k hk ↦
          localDefect M hM f y t0 h hh.le k (hy k hk.le) (hy (k + 1) hk)
        ‖q n ‹n ≤ N›‖ ≤
          Ainit * (‖q 0 (Nat.zero_le N) ⟨0, h0r⟩‖ + ‖q 0 (Nat.zero_le N)‖) +
            D * h * ∑ l ∈ Finset.Icc 1 n, (if hl : l ≤ N then ‖q l hl‖ else 0) +
            h * C0 * ∑ l ∈ Finset.range (n - 1),
              (if hl : l < N then ‖d l hl ⟨0, h0r⟩‖ else 0) +
            h * Finset.sup' (Finset.range n) (Finset.nonempty_range_iff.mpr (by omega))
              (fun k ↦ if hk : k < N then ‖d k hk‖ else 0) := by
  obtain ⟨C1, hC1, hPow1⟩ := exists_one_le_power_bound M hZero
  obtain ⟨CM, hCM1, hCM⟩ := M.exists_norm_matM_le
  obtain ⟨CAT, hCAT0, hCAT⟩ := M.exists_norm_matATilde_le
  obtain ⟨CA, hCA0, hCA⟩ := M.exists_norm_matA_le
  let K := C1 * L
  have hK0 : 0 ≤ K := mul_nonneg (by linarith) hf.1
  let Ainit := CM * C1 + 1 + (CM * K * CAT + L * CAT)
  let D := CM * K * (CAT + CA) + L * (CAT + CA) + 1
  let C0 := CM * C1
  have hAinit_pos : 0 < Ainit := by
    dsimp only [Ainit]
    linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ CM) hK0) hCAT0,
      mul_nonneg hf.1 hCAT0, mul_nonneg (by linarith : 0 ≤ CM) (by linarith : 0 ≤ C1)]
  have hD_pos : 0 < D := by
    dsimp only [D]
    linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ CM) hK0) (add_nonneg hCAT0 hCA0),
      mul_nonneg hf.1 (add_nonneg hCAT0 hCA0)]
  have hC0_pos : 0 < C0 := mul_pos (by linarith) (by linarith)
  refine ⟨Ainit, D, C0, hAinit_pos, hD_pos, hC0_pos, ?_⟩
  intro y t0 h hr hh hh1 N hy z hSteps n hn1 hnN h0r Z q d
  induction n with
  | zero => omega
  | succ m ih =>
    have hmN : m ≤ N := by omega
    have hmLt : m < N := by omega
    have hy_m : ∀ k ≤ m,
        ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)) :=
      fun k hk ↦ hy k (hk.trans hmN)
    have hSteps_m : ∀ k < m,
        M.IsTSRKStepMatrix hM f (t0 + (k : ℝ) * h) h hh.le (z k) (z (k + 1)) :=
      fun k hk ↦ hSteps k (hk.trans_le hmN)
    have hq0_m := M.norm_globalError_zero_le hM hf hC1 hPow1 hr hh m hy_m z hSteps_m
    have hCAT0_le : ‖M.matATilde h 0‖ ≤ CAT := hCAT hh le_rfl
    have hCA0_le : ‖M.matA h 0‖ ≤ CA := hCA hh le_rfl
    let qExt : ℕ → ℝ := fun k ↦ if hk : k ≤ N then ‖q k hk‖ else 0
    have hqExt_nonneg : ∀ k, 0 ≤ qExt k :=
      fun k ↦ by dsimp only [qExt]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
    have hqExt_eq : ∀ k (hk : k ≤ N), qExt k = ‖q k hk‖ :=
      fun k hk ↦ by simp only [qExt, hk, ↓reduceDIte]
    let S : ℝ := ∑ l ∈ Finset.Icc 1 (m + 1), (if hl : l ≤ N then ‖q l hl‖ else 0)
    let Sd : ℝ := ∑ l ∈ Finset.range m, (if hl : l < N then ‖d l hl ⟨0, h0r⟩‖ else 0)
    let Dsup : ℝ := Finset.sup' (Finset.range (m + 1))
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
      (fun k ↦ if hk : k < N then ‖d k hk‖ else 0)
    let q0pt : ℝ := ‖q 0 (Nat.zero_le N) ⟨0, h0r⟩‖
    let q0n : ℝ := ‖q 0 (Nat.zero_le N)‖
    have hq0pt_nn : 0 ≤ q0pt := norm_nonneg _
    have hq0n_nn : 0 ≤ q0n := norm_nonneg _
    have hS_nn : 0 ≤ S :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
    have hSd_nn : 0 ≤ Sd :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
    have hdm_le_Dsup : ‖d m hmLt‖ ≤ Dsup := by
      have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
      have hdm := Finset.le_sup' (fun k ↦ if hk : k < N then ‖d k hk‖ else 0) hmem
      simpa only [hmLt, ↓reduceDIte] using hdm
    have hDsup_nn : 0 ≤ Dsup := (norm_nonneg _).trans hdm_le_Dsup
    have hIccSum : ∑ l ∈ Finset.Icc 1 (m + 1), qExt l = S := rfl
    have hsum2 : (∑ l ∈ Finset.range m,
        (if hl : l < m then ‖q (l + 1) (hl.trans_le hmN)‖ else 0)) ≤ S := by
      have h1 : (∑ l ∈ Finset.range m,
          if hl : l < m then ‖q (l + 1) (hl.trans_le hmN)‖ else 0) =
          ∑ l ∈ Finset.range m, qExt (l + 1) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlm : l < m := Finset.mem_range.mp hl
        simp only [hlm, ↓reduceDIte, hqExt_eq (l + 1) (by omega)]
      exact (h1.le.trans (sum_range_shift_le_Icc (Nat.le_succ m) qExt hqExt_nonneg)).trans_eq
        hIccSum
    have hsum1 : (∑ l ∈ Finset.range m,
        (if hl : l < m then ‖q l (hl.le.trans hmN)‖ else 0)) ≤ q0n + S := by
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · simp only [Finset.range_zero, Finset.sum_empty]
        exact add_nonneg hq0n_nn hS_nn
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm1.ne'
        rw [Finset.sum_range_succ']
        simp only [hm1, ↓reduceDIte, add_comm]
        refine add_le_add le_rfl ?_
        have h1 : (∑ l ∈ Finset.range k,
            if hl : l + 1 < k + 1 then ‖q (l + 1) (hl.le.trans hmN)‖ else 0) =
            ∑ l ∈ Finset.range k, qExt (l + 1) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hlk : l < k := Finset.mem_range.mp hl
          simp only [Nat.succ_lt_succ hlk, ↓reduceDIte, hqExt_eq (l + 1) (by omega)]
        exact (h1.le.trans (sum_range_shift_le_Icc (by omega) qExt hqExt_nonneg)).trans_eq hIccSum
    have hsum3 : (∑ l ∈ Finset.range m,
        (if hl : l < m then ‖d l (hl.trans hmLt) ⟨0, h0r⟩‖ else 0)) ≤ Sd := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hlm : l < m := Finset.mem_range.mp hl
      simp only [hlm, hlm.trans hmLt, ↓reduceDIte, le_rfl]
    have hsum_q1_nn : 0 ≤ ∑ l ∈ Finset.range m, if hl : l < m then ‖q l (hl.le.trans hmN)‖ else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
    have hsum_q2_nn : 0 ≤
        ∑ l ∈ Finset.range m, if hl : l < m then ‖q (l + 1) (hl.trans_le hmN)‖ else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
    have hAT_mul : h * (C1 * L) * ‖M.matATilde h 0‖ *
        (∑ l ∈ Finset.range m, if hl : l < m then ‖q l (hl.le.trans hmN)‖ else 0) ≤
        h * K * CAT * (q0n + S) := by
      have h1 : h * (C1 * L) * ‖M.matATilde h 0‖ ≤ h * K * CAT := by dsimp only [K]; gcongr
      exact mul_le_mul h1 hsum1 hsum_q1_nn (by positivity)
    have hA_mul : h * (C1 * L) * ‖M.matA h 0‖ *
        (∑ l ∈ Finset.range m, if hl : l < m then ‖q (l + 1) (hl.trans_le hmN)‖ else 0) ≤
        h * K * CA * S := by
      have h1 : h * (C1 * L) * ‖M.matA h 0‖ ≤ h * K * CA := by dsimp only [K]; gcongr
      exact mul_le_mul h1 hsum2 hsum_q2_nn (by positivity)
    have hq0_bound : ‖q m hmN ⟨0, h0r⟩‖ ≤
        C1 * q0pt + h * K * CAT * (q0n + S) + h * K * CA * S + h * C1 * Sd := by
      have hA3 : 0 ≤ h * C1 := by positivity
      linarith [hq0_m, hAT_mul, hA_mul, mul_le_mul_of_nonneg_left hsum3 hA3]
    have hqm_in : ‖q m hmN‖ ≤ q0n + S := by
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · simp [q0n, hS_nn]
      · have hle : qExt m ≤ ∑ l ∈ Finset.Icc 1 (m + 1), qExt l :=
          Finset.single_le_sum (fun l _ ↦ hqExt_nonneg l) (Finset.mem_Icc.mpr ⟨hm1, Nat.le_succ m⟩)
        rw [hqExt_eq m hmN] at hle
        rw [← hIccSum]
        linarith [hq0n_nn]
    have hqm1_in : ‖q (m + 1) hnN‖ ≤ S := by
      have hle : qExt (m + 1) ≤ ∑ l ∈ Finset.Icc 1 (m + 1), qExt l :=
        Finset.single_le_sum (fun l _ ↦ hqExt_nonneg l)
          (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩)
      rw [hqExt_eq (m + 1) hnN] at hle
      rwa [← hIccSum]
    have hprev_le : ‖q m hmN‖ ≤ Ainit * (q0pt + q0n) + D * h * S + h * C0 * Sd + h * Dsup := by
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · have hAinit1 : 1 ≤ Ainit := by
          dsimp only [Ainit]
          linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ CM) hK0) hCAT0,
            mul_nonneg hf.1 hCAT0, show 1 ≤ CM * C1 by nlinarith]
        have hq0_le : q0n ≤ Ainit * (q0pt + q0n) := by
          have : q0n ≤ q0pt + q0n := le_add_of_nonneg_left hq0pt_nn
          exact this.trans (le_mul_of_one_le_left (add_nonneg hq0pt_nn hq0n_nn) hAinit1)
        have hrem : 0 ≤ D * h * S + h * C0 * Sd + h * Dsup := by positivity
        exact hq0_le.trans (by linarith)
      · have hprev := ih hm1 hmN
        have hS_prev : ∑ l ∈ Finset.Icc 1 m, (if hl : l ≤ N then ‖q l hl‖ else 0) ≤ S :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ m))
            fun _ _ _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
        have hSd_prev : ∑ l ∈ Finset.range (m - 1),
            (if hl : l < N then ‖d l hl ⟨0, h0r⟩‖ else 0) ≤ Sd :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.sub_le m 1))
            fun _ _ _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
        have hDsup_prev : Finset.sup' (Finset.range m) (Finset.nonempty_range_iff.mpr hm1.ne')
            (fun k ↦ if hk : k < N then ‖d k hk‖ else 0) ≤ Dsup := by
          refine Finset.sup'_le _ _ fun k hk ↦ ?_
          exact Finset.le_sup' (fun k ↦ if hk : k < N then ‖d k hk‖ else 0)
            (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
        have hDmul : D * h * ∑ l ∈ Finset.Icc 1 m, (if hl : l ≤ N then ‖q l hl‖ else 0) ≤
            D * h * S :=
          mul_le_mul_of_nonneg_left hS_prev (by positivity)
        have hCmul : h * C0 * ∑ l ∈ Finset.range (m - 1),
            (if hl : l < N then ‖d l hl ⟨0, h0r⟩‖ else 0) ≤ h * C0 * Sd :=
          mul_le_mul_of_nonneg_left hSd_prev (by positivity)
        have hDsupmul : h * Finset.sup' (Finset.range m) (Finset.nonempty_range_iff.mpr hm1.ne')
            (fun k ↦ if hk : k < N then ‖d k hk‖ else 0) ≤ h * Dsup :=
          mul_le_mul_of_nonneg_left hDsup_prev hh.le
        exact hprev.trans (by linarith)
    have hRnn : 0 ≤ Ainit * (q0pt + q0n) + D * h * S + h * C0 * Sd + h * Dsup :=
      add_nonneg (add_nonneg (add_nonneg (mul_nonneg hAinit_pos.le (add_nonneg hq0pt_nn hq0n_nn))
        (mul_nonneg (mul_nonneg hD_pos.le hh.le) hS_nn))
        (mul_nonneg (mul_nonneg hh.le hC0_pos.le) hSd_nn))
        (mul_nonneg hh.le hDsup_nn)
    refine norm_stageHistorySpace_le _ hRnn fun ω j ↦ ?_
    have hpt := M.norm_globalError_apply_le hM hf hh m
      (hyPrev := hy m hmN) (hyCurr := hy (m + 1) hnN) (hSteps m hmLt) ω
    have hCMω : ‖M.matM h ω.1‖ ≤ CM := hCM hh ω.2.2
    have hCATω : ‖M.matATilde h ω.1‖ ≤ CAT := hCAT hh ω.2.2
    have hCAω : ‖M.matA h ω.1‖ ≤ CA := hCA hh ω.2.2
    have hdω : ‖d m hmLt ω‖ ≤ ‖d m hmLt‖ := ContinuousMap.norm_coe_le_norm (d m hmLt) ω
    have hrhs_le :
        ‖M.matM h ω.1‖ * ‖q m hmN ⟨0, h0r⟩‖ +
          h * ‖M.matATilde h ω.1‖ * (L * ‖q m hmN‖) +
          h * ‖M.matA h ω.1‖ * (L * ‖q (m + 1) hnN‖) +
          h * ‖d m hmLt ω‖ ≤
        Ainit * (q0pt + q0n) + D * h * S + h * C0 * Sd + h * Dsup := by
      have h1 : ‖M.matM h ω.1‖ * ‖q m hmN ⟨0, h0r⟩‖ ≤
          CM * (C1 * q0pt + h * K * CAT * (q0n + S) + h * K * CA * S + h * C1 * Sd) :=
        mul_le_mul hCMω hq0_bound (norm_nonneg _) (by linarith)
      have h2 : h * ‖M.matATilde h ω.1‖ * (L * ‖q m hmN‖) ≤
          h * CAT * (L * (q0n + S)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hCATω hh.le)
          (mul_le_mul_of_nonneg_left hqm_in hf.1) (mul_nonneg hf.1 (norm_nonneg _))
          (mul_nonneg hh.le hCAT0)
      have h3 : h * ‖M.matA h ω.1‖ * (L * ‖q (m + 1) hnN‖) ≤
          h * CA * (L * S) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hCAω hh.le)
          (mul_le_mul_of_nonneg_left hqm1_in hf.1) (mul_nonneg hf.1 (norm_nonneg _))
          (mul_nonneg hh.le hCA0)
      have h4 : h * ‖d m hmLt ω‖ ≤ h * Dsup :=
        (mul_le_mul_of_nonneg_left hdω hh.le).trans (mul_le_mul_of_nonneg_left hdm_le_Dsup hh.le)
      have hcomb := add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
      have hS_bnd : (CM * K * (CAT + CA) + L * (CAT + CA)) * h * S ≤ D * h * S := by
        dsimp only [D]
        have hnon : 0 ≤ h * S := mul_nonneg hh.le hS_nn
        linarith
      have hq0pt_bnd : CM * C1 * q0pt ≤ Ainit * q0pt := by
        have hc : CM * C1 ≤ Ainit := by
          dsimp only [Ainit]
          linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ CM) hK0) hCAT0,
            mul_nonneg hf.1 hCAT0]
        exact mul_le_mul_of_nonneg_right hc hq0pt_nn
      have hq0n_bnd : (CM * K * CAT + L * CAT) * h * q0n ≤ Ainit * q0n := by
        have hc0 : 0 ≤ CM * K * CAT + L * CAT :=
          add_nonneg (mul_nonneg (mul_nonneg (by linarith) hK0) hCAT0) (mul_nonneg hf.1 hCAT0)
        have hstep : (CM * K * CAT + L * CAT) * h ≤ CM * K * CAT + L * CAT :=
          mul_le_of_le_one_right hc0 hh1
        have hc : CM * K * CAT + L * CAT ≤ Ainit := by
          dsimp only [Ainit]
          linarith [mul_nonneg (by linarith : 0 ≤ CM) (by linarith : 0 ≤ C1)]
        exact mul_le_mul_of_nonneg_right (hstep.trans hc) hq0n_nn
      have hexpand :
          CM * (C1 * q0pt + h * K * CAT * (q0n + S) + h * K * CA * S + h * C1 * Sd) +
            h * CAT * (L * (q0n + S)) + (h * CA * (L * S) + h * Dsup) =
          CM * C1 * q0pt + (CM * K * CAT + L * CAT) * h * q0n +
            (CM * K * (CAT + CA) + L * (CAT + CA)) * h * S + h * C0 * Sd + h * Dsup := by
        dsimp only [C0]; ring
      linarith [hcomb, hexpand, hS_bnd, hq0pt_bnd, hq0n_bnd, show Ainit * (q0pt + q0n) =
        Ainit * q0pt + Ainit * q0n by ring]
    have hcomp : ‖q (m + 1) hnN ω j‖ ≤ ‖q (m + 1) hnN ω‖ := norm_le_pi_norm _ _
    have hstep := hcomp.trans (hpt.trans (max_le hprev_le hrhs_le))
    simpa [Nat.add_sub_cancel] using hstep

lemma isBigO_sup'_Icc_extract {α : Type*} [SeminormedAddCommGroup α] {M : ℝ → ℕ}
    (hM : ∀ h, 1 ≤ M h) {g : ℝ → ℕ → α} {q : ℕ}
    (hO : (fun h ↦ Finset.sup' (Finset.Icc 1 (M h)) (Finset.nonempty_Icc.mpr (hM h))
      (fun k ↦ ‖g h k‖)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ q)) :
    ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
      ∀ h : ℝ, 0 < h → h < δ → ∀ n ∈ Finset.Icc 1 (M h), ‖g h n‖ ≤ C * h ^ q := by
  obtain ⟨C0, hC0⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨δ, hδ, H⟩ := eventually_nhdsWithin_Ioi_zero_iff.mp hC0
  refine ⟨max |C0| 1, δ, by positivity, hδ, fun h hh hlt n hn ↦ ?_⟩
  have hsup : ‖g h n‖ ≤ Finset.sup' (Finset.Icc 1 (M h))
      (Finset.nonempty_Icc.mpr (hM h)) (fun k ↦ ‖g h k‖) :=
    Finset.le_sup' (fun k ↦ ‖g h k‖) hn
  have hev := H h hh hlt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hsup.trans' (norm_nonneg _)),
    abs_of_nonneg (pow_nonneg hh.le q)] at hev
  exact hsup.trans (hev.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self C0).trans (le_max_left _ _)) (pow_nonneg hh.le q)))

lemma isBigO_sup'_Icc_mono_order {α : Type*} [SeminormedAddCommGroup α] {M : ℝ → ℕ}
    (hM : ∀ h, 1 ≤ M h) {g : ℝ → ℕ → α} {q1 q2 : ℕ} (hq : q1 ≤ q2)
    (hO : (fun h ↦ Finset.sup' (Finset.Icc 1 (M h)) (Finset.nonempty_Icc.mpr (hM h))
      (fun k ↦ ‖g h k‖)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ q2)) :
    (fun h ↦ Finset.sup' (Finset.Icc 1 (M h)) (Finset.nonempty_Icc.mpr (hM h))
      (fun k ↦ ‖g h k‖)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ q1) := by
  refine hO.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  rw [eventually_nhdsWithin_Ioi_zero_iff]
  refine ⟨1, zero_lt_one, fun h hh hlt ↦ ?_⟩
  simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.le _)]
  exact pow_le_pow_of_le_one hh.le hlt.le hq

private lemma hasUniformConvergence_of_hasUniformStageConvergence
    {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    (qErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h) {p : ℕ}
    (hUnifStage : HasUniformStageConvergence qErr N hN p) :
    HasUniformConvergence qErr N hN p := by
  rw [hasUniformConvergence_def]
  rw [hasUniformStageConvergence_def] at hUnifStage
  refine Asymptotics.IsBigO.trans ?_ hUnifStage
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ ?_)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Finset.le_sup' (fun n ↦ ‖stageComponent (qErr h n) (Fin.last s).castSucc‖)
      (Finset.mem_Icc.mpr ⟨le_rfl, hN h⟩) |>.trans' (norm_nonneg _)),
    abs_of_nonneg (Finset.le_sup' (fun n ↦ ‖qErr h n‖)
      (Finset.mem_Icc.mpr ⟨le_rfl, hN h⟩) |>.trans' (norm_nonneg _))]
  refine Finset.sup'_le _ _ fun n hn ↦ ?_
  have hcomp : ‖stageComponent (qErr h n) (Fin.last s).castSucc‖ ≤ ‖qErr h n‖ :=
    norm_historySpace_le _ (norm_nonneg _) fun θ ↦ norm_apply_le_stageHistorySpace _ θ _
  exact hcomp.trans (Finset.le_sup' (fun k ↦ ‖qErr h k‖) hn)

private lemma hasDiscreteConvergence_of_hasDiscreteStageConvergence
    {r : ℝ} (hr : 0 ≤ r) {E : Type*} [NormedAddCommGroup E]
    (qErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h) {p : ℕ}
    (hDiscStage : HasDiscreteStageConvergence hr qErr N hN p) :
    HasDiscreteConvergence hr qErr N hN p := by
  rw [hasDiscreteConvergence_def]
  rw [hasDiscreteStageConvergence_def] at hDiscStage
  refine Asymptotics.IsBigO.trans ?_ hDiscStage
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ ?_)
  have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Finset.le_sup' (fun n ↦ ‖qErr h n ⟨0, h0r⟩ (Fin.last s).castSucc‖)
      (Finset.mem_Icc.mpr ⟨le_rfl, hN h⟩) |>.trans' (norm_nonneg _)),
    abs_of_nonneg (Finset.le_sup' (fun n ↦ ‖qErr h n ⟨0, h0r⟩‖)
      (Finset.mem_Icc.mpr ⟨le_rfl, hN h⟩) |>.trans' (norm_nonneg _))]
  refine Finset.sup'_le _ _ fun n hn ↦ ?_
  exact (norm_le_pi_norm (qErr h n ⟨0, h0r⟩) (Fin.last s).castSucc).trans
    (Finset.le_sup' (fun k ↦ ‖qErr h k ⟨0, h0r⟩‖) hn)

/-- Unified asymptotic Gronwall step extracting uniform stage convergence of order $q$ from
`globalError_master_bound` whenever $\vvvert q^{[0]} \vvvert = O(h^q)$,
$\max_{1 \le n \le N} \vvvert d^{[n]} \vvvert = O(h^{q-1})$, and
$\max_{1 \le n \le N-1} \|d^{[n]}(0)\| = O(h^q)$ ($q \ge 1$ or $q = 0$). -/
private lemma uniform_stage_convergence_core (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} (hr : 0 ≤ r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L : ℝ} (hf : IsRFDELipschitz f L) (hZero : M.IsZeroStable)
    {t0 T : ℝ} (ht0T : t0 ≤ T) {y : ℝ → E} {N : ℝ → ℕ} (hN : ∀ h, 2 ≤ N h)
    (hNh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (N h : ℝ) * h ≤ T - t0)
    (hy : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (k : ℕ), k ≤ N h →
      ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
    (z : ℝ → ℕ → StageHistorySpace s r E)
    (hSteps : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      M.IsTSRKStepMatrix hM f (t0 + (k : ℝ) * h) h hh.le (z h k) (z h (k + 1)))
    (qErr : ℝ → ℕ → StageHistorySpace s r E)
    (hqErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k ≤ N h →
      ∃ hyk : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)),
        qErr h k = globalError (exactStageSeq M hM y t0 h hh.le k hyk) (z h k))
    (dErr : ℝ → ℕ → StageHistorySpace s r E)
    (hdErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      ∃ (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
        (hyCurr : ContinuousOn y
          (Set.Icc (t0 - r - h) (t0 + (((k + 1 : ℕ) : ℝ) + M.maxAbsNode) * h))),
        dErr h (k + 1) = localDefect M hM f y t0 h hh.le k hyPrev hyCurr)
    {q u d : ℕ} (hu : q ≤ u + 1) (hd : q ≤ d)
    (hStart : (fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ q))
    (hUnifCons : HasUniformStageConsistency dErr N (fun h ↦ by have := hN h; omega) u)
    (hDiscCons : HasDiscreteStageConsistency hr dErr N hN d) :
    HasUniformStageConvergence qErr N (fun h ↦ by have := hN h; omega) q := by
  obtain ⟨Ainit, D, C0, hAinit, hD, hC0, hMaster⟩ := M.globalError_master_bound hM hf hZero
  rw [hasUniformStageConvergence_def, Asymptotics.isBigO_iff]
  obtain ⟨Cs0, hCs0⟩ := Asymptotics.isBigO_iff.mp hStart
  obtain ⟨δs, _, hδs⟩ := eventually_nhdsWithin_Ioi_zero_iff.mp hCs0
  let Cs := max |Cs0| 1
  obtain ⟨Cu, δu, hCu, _, hu_le⟩ :=
    isBigO_sup'_Icc_extract (fun h ↦ by have := hN h; omega) hUnifCons
  obtain ⟨Cd, δd, hCd, _, hd_le⟩ :=
    isBigO_sup'_Icc_extract (fun h ↦ by have := hN h; omega) hDiscCons
  obtain ⟨δn, _, hδn⟩ := eventually_nhdsWithin_Ioi_zero_iff.mp
    (hNh.and (hy.and (hSteps.and (hqErr.and hdErr))))
  have hTt0 : 0 ≤ T - t0 := sub_nonneg.mpr ht0T
  let Bconst := max Cs (2 * Ainit * Cs + C0 * (T - t0) * Cd + Cu)
  have hBconst : 0 < Bconst := by dsimp only [Bconst, Cs]; positivity
  refine ⟨Bconst * Real.exp (2 * D * (T - t0)), ?_⟩
  rw [eventually_nhdsWithin_Ioi_zero_iff]
  refine ⟨min (min δs δu) (min (min δd δn) (min 1 (1 / (2 * D)))), by positivity,
    fun h hh hh_dist ↦ ?_⟩
  have hh_s : h < δs := lt_of_lt_of_le hh_dist ((min_le_left _ _).trans (min_le_left _ _))
  have hh_u : h < δu := lt_of_lt_of_le hh_dist ((min_le_left _ _).trans (min_le_right _ _))
  have hh_d : h < δd :=
    lt_of_lt_of_le hh_dist ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hh_n : h < δn :=
    lt_of_lt_of_le hh_dist ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hh_1 : h < 1 :=
    lt_of_lt_of_le hh_dist ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_D : h < 1 / (2 * D) :=
    lt_of_lt_of_le hh_dist ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hNh_pt, hy_h, hSteps_h, hqErr_h, hdErr_h⟩ := hδn h hh hh_n
  have hDh : D * h ≤ 1 / 2 := by
    have := (lt_div_iff₀' (by positivity : 0 < 2 * D)).mp hh_D
    linarith
  have hs_ev := hδs h hh hh_s
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (pow_nonneg hh.le _)] at hs_ev
  have hs_le : ‖qErr h 0‖ ≤ Cs * h ^ q :=
    hs_ev.trans (mul_le_mul_of_nonneg_right ((le_abs_self Cs0).trans (le_max_left _ _))
      (pow_nonneg hh.le _))
  have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
  have hpow_d : h ^ d ≤ h ^ q := pow_le_pow_of_le_one hh.le hh_1.le hd
  have hpow_u : h * h ^ u ≤ h ^ q := by
    have heq : h * h ^ u = h ^ (u + 1) := by ring
    rw [heq]
    exact pow_le_pow_of_le_one hh.le hh_1.le hu
  have hgron := discrete_gronwall_implicit (a := fun n ↦ ‖qErr h n‖)
    (B := Bconst * h ^ q) (D := D) (h := h) (N := N h)
    (mul_nonneg hBconst.le (pow_nonneg hh.le q)) hD.le hh hDh
    (hs_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh.le q)))
    (by
      intro n hn1 hnN
      have hm := hMaster hr hh hh_1.le (N h) hy_h (z h) (hSteps_h hh) n hn1 hnN
      dsimp only at hm
      obtain ⟨_, hqn⟩ := hqErr_h hh n hnN
      obtain ⟨_, hq0⟩ := hqErr_h hh 0 (Nat.zero_le (N h))
      rw [← hqn, ← hq0] at hm
      have hq0_pt : ‖qErr h 0 ⟨0, h0r⟩‖ ≤ ‖qErr h 0‖ :=
        ContinuousMap.norm_coe_le_norm (qErr h 0) ⟨0, h0r⟩
      have hd_sup : Finset.sup' (Finset.range n) (Finset.nonempty_range_iff.mpr (by omega))
          (fun k ↦ if hk : k < N h then
            ‖localDefect M hM f y t0 h hh.le k (hy_h k hk.le) (hy_h (k + 1) hk)‖
          else 0) ≤ Cu * h ^ u := by
        refine Finset.sup'_le _ _ fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hkN : k < N h := by omega
        simp only [hkN, ↓reduceDIte]
        have hbound := hu_le h hh hh_u (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, by omega⟩)
        obtain ⟨_, _, hdk⟩ := hdErr_h hh k hkN
        rwa [hdk] at hbound
      have hd_sum : (∑ l ∈ Finset.range (n - 1),
          if hl : l < N h then
            ‖localDefect M hM f y t0 h hh.le l (hy_h l hl.le) (hy_h (l + 1) hl) ⟨0, h0r⟩‖
          else 0) ≤ ((n - 1 : ℕ) : ℝ) * (Cd * h ^ d) := by
        calc
          _ ≤ ∑ l ∈ Finset.range (n - 1), Cd * h ^ d := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hln : l < n - 1 := Finset.mem_range.mp hl
            have hlN : l < N h := by omega
            simp only [hlN, ↓reduceDIte]
            have hbound := hd_le h hh hh_d (l + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos l, by omega⟩)
            obtain ⟨_, _, hdl⟩ := hdErr_h hh l hlN
            have hpt_eq : (dErr h (l + 1)) ⟨0, h0r⟩ =
                (localDefect M hM f y t0 h hh.le l (hy_h l hlN.le)
                  (hy_h (l + 1) hlN)) ⟨0, h0r⟩ :=
              congrArg (fun x ↦ x ⟨0, h0r⟩) hdl
            rwa [hpt_eq] at hbound
          _ = ((n - 1 : ℕ) : ℝ) * (Cd * h ^ d) := by simp
      have hnh_le : h * ((n - 1 : ℕ) : ℝ) ≤ T - t0 := by
        have hn_cast : ((n - 1 : ℕ) : ℝ) ≤ (N h : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ N h)
        calc
          h * ((n - 1 : ℕ) : ℝ) ≤ (N h : ℝ) * h := by nlinarith
          _ ≤ T - t0 := hNh_pt
      have hsum_q_eq : (∑ l ∈ Finset.Icc 1 n,
          (if hl : l ≤ N h then
            ‖globalError (exactStageSeq M hM y t0 h hh.le l (hy_h l hl)) (z h l)‖
          else 0)) =
          ∑ l ∈ Finset.Icc 1 n, ‖qErr h l‖ := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlN : l ≤ N h := (Finset.mem_Icc.mp hl).2.trans hnN
        obtain ⟨_, hql⟩ := hqErr_h hh l hlN
        simp only [hlN, ↓reduceDIte, hql]
      rw [hsum_q_eq] at hm
      have h1 : Ainit * (‖qErr h 0 ⟨0, h0r⟩‖ + ‖qErr h 0‖) ≤ 2 * Ainit * Cs * h ^ q := by
        nlinarith [hq0_pt, hs_le, hAinit]
      have h2 : h * C0 * ∑ l ∈ Finset.range (n - 1),
          (if hl : l < N h then
            ‖localDefect M hM f y t0 h hh.le l (hy_h l hl.le) (hy_h (l + 1) hl) ⟨0, h0r⟩‖
          else 0) ≤ C0 * (T - t0) * Cd * h ^ q := by
        have hpos2 : 0 ≤ Cd * h ^ d := by positivity
        calc
          h * C0 * _ ≤ h * C0 * (((n - 1 : ℕ) : ℝ) * (Cd * h ^ d)) :=
            mul_le_mul_of_nonneg_left hd_sum (by positivity)
          _ = C0 * (h * ((n - 1 : ℕ) : ℝ)) * (Cd * h ^ d) := by ring
          _ ≤ C0 * (T - t0) * (Cd * h ^ d) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnh_le hC0.le) hpos2
          _ ≤ C0 * (T - t0) * (Cd * h ^ q) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_d hCd.le) (by positivity)
          _ = C0 * (T - t0) * Cd * h ^ q := by ring
      have h3 : h * Finset.sup' (Finset.range n) (Finset.nonempty_range_iff.mpr (by omega))
          (fun k ↦ if hk : k < N h then
            ‖localDefect M hM f y t0 h hh.le k (hy_h k hk.le) (hy_h (k + 1) hk)‖
          else 0) ≤ Cu * h ^ q := by
        calc
          h * _ ≤ h * (Cu * h ^ u) := mul_le_mul_of_nonneg_left hd_sup hh.le
          _ = Cu * (h * h ^ u) := by ring
          _ ≤ Cu * h ^ q := mul_le_mul_of_nonneg_left hpow_u hCu.le
      have hB_le : 2 * Ainit * Cs + C0 * (T - t0) * Cd + Cu ≤ Bconst := le_max_right _ _
      nlinarith [hm, h1, h2, h3, pow_nonneg hh.le q, hB_le])
  have hsup_nonneg : 0 ≤ Finset.sup' (Finset.Icc 1 (N h))
      (Finset.nonempty_Icc.mpr (by have := hN h; omega)) (fun n ↦ ‖qErr h n‖) :=
    (norm_nonneg (qErr h 1)).trans
      (Finset.le_sup' (fun n ↦ ‖qErr h n‖) (Finset.mem_Icc.mpr ⟨le_rfl, by have := hN h; omega⟩))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsup_nonneg,
    abs_of_nonneg (pow_nonneg hh.le q)]
  refine Finset.sup'_le _ _ fun n hn ↦ ?_
  obtain ⟨_, hnN⟩ := Finset.mem_Icc.mp hn
  refine (hgron n hnN).trans ?_
  have hnh : 2 * D * (n : ℝ) * h ≤ 2 * D * (T - t0) := by
    have hn_cast : (n : ℝ) ≤ (N h : ℝ) := by exact_mod_cast hnN
    calc
      2 * D * (n : ℝ) * h = (2 * D) * ((n : ℝ) * h) := by ring
      _ ≤ (2 * D) * ((N h : ℝ) * h) := by gcongr
      _ ≤ 2 * D * (T - t0) := by gcongr
  calc
    Bconst * h ^ q * Real.exp (2 * D * (n : ℝ) * h)
        ≤ Bconst * h ^ q * Real.exp (2 * D * (T - t0)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hnh)
        (mul_nonneg hBconst.le (pow_nonneg hh.le q))
    _ = Bconst * Real.exp (2 * D * (T - t0)) * h ^ q := by ring

/-- Theorem 2.7 (repaired): A zero-stable TSRK method applied to a Lipschitz RFDE with
starting accuracy $\vvvert q^{[0]} \vvvert = O(h^p)$ ($p \ge 1$), uniform stage consistency of
order $p - 1$, and discrete stage consistency of order $p$ on
$[t_0, t_0 + N(h) h] \subseteq [t_0, T]$ has uniform stage order of convergence
$p$ (and hence uniform order of convergence $p$). -/
theorem TSRKMethod.uniform_convergence_of_zeroStable (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} (hr : 0 ≤ r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L : ℝ} (hf : IsRFDELipschitz f L) (hZero : M.IsZeroStable)
    {t0 T : ℝ} (ht0T : t0 ≤ T) {y : ℝ → E} {N : ℝ → ℕ} (hN : ∀ h, 2 ≤ N h)
    (hNh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (N h : ℝ) * h ≤ T - t0)
    (hy : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (k : ℕ), k ≤ N h →
      ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
    (z : ℝ → ℕ → StageHistorySpace s r E)
    (hSteps : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      M.IsTSRKStepMatrix hM f (t0 + (k : ℝ) * h) h hh.le (z h k) (z h (k + 1)))
    {p : ℕ} (_hp : 1 ≤ p)
    (qErr : ℝ → ℕ → StageHistorySpace s r E)
    (hqErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k ≤ N h →
      ∃ hyk : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)),
        qErr h k = globalError (exactStageSeq M hM y t0 h hh.le k hyk) (z h k))
    (dErr : ℝ → ℕ → StageHistorySpace s r E)
    (hdErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      ∃ (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
        (hyCurr : ContinuousOn y
          (Set.Icc (t0 - r - h) (t0 + (((k + 1 : ℕ) : ℝ) + M.maxAbsNode) * h))),
        dErr h (k + 1) = localDefect M hM f y t0 h hh.le k hyPrev hyCurr)
    (hStart : (fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ p))
    (hUnifCons : HasUniformStageConsistency dErr N (fun h ↦ by have := hN h; omega) (p - 1))
    (hDiscCons : HasDiscreteStageConsistency hr dErr N hN p) :
    HasUniformStageConvergence qErr N (fun h ↦ by have := hN h; omega) p ∧
      HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) p := by
  have hUnifStage : HasUniformStageConvergence qErr N (fun h ↦ by have := hN h; omega) p :=
    uniform_stage_convergence_core M hM hr hf hZero ht0T hN hNh hy z hSteps qErr hqErr dErr hdErr
      (by omega) le_rfl hStart hUnifCons hDiscCons
  exact ⟨hUnifStage, hasUniformConvergence_of_hasUniformStageConvergence qErr N _ hUnifStage⟩

/-- Under Tuzov's weaker starting condition $\vvvert q^{[0]} \vvvert = O(h^{p-1})$ and
$\|q^{[0]}(0)\| = O(h^p)$ ($p \ge 1$), a zero-stable method with uniform stage consistency
order $p - 1$ and discrete stage consistency order $p$ attains uniform stage convergence and
uniform convergence of order $p - 1$ (which is sharp for general RFDEs with $L > 0$, $r > 0$). -/
theorem TSRKMethod.convergence_of_zeroStable_weak_start (M : TSRKMethod s)
    (hM : M.IsBasicValid) {r : ℝ} (hr : 0 ≤ r) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E} {L : ℝ} (hf : IsRFDELipschitz f L)
    (hZero : M.IsZeroStable) {t0 T : ℝ} (ht0T : t0 ≤ T) {y : ℝ → E} {N : ℝ → ℕ}
    (hN : ∀ h, 2 ≤ N h) (hNh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (N h : ℝ) * h ≤ T - t0)
    (hy : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (k : ℕ), k ≤ N h →
      ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
    (z : ℝ → ℕ → StageHistorySpace s r E)
    (hSteps : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      M.IsTSRKStepMatrix hM f (t0 + (k : ℝ) * h) h hh.le (z h k) (z h (k + 1)))
    {p : ℕ} (_hp : 1 ≤ p)
    (qErr : ℝ → ℕ → StageHistorySpace s r E)
    (hqErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k ≤ N h →
      ∃ hyk : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)),
        qErr h k = globalError (exactStageSeq M hM y t0 h hh.le k hyk) (z h k))
    (dErr : ℝ → ℕ → StageHistorySpace s r E)
    (hdErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      ∃ (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
        (hyCurr : ContinuousOn y
          (Set.Icc (t0 - r - h) (t0 + (((k + 1 : ℕ) : ℝ) + M.maxAbsNode) * h))),
        dErr h (k + 1) = localDefect M hM f y t0 h hh.le k hyPrev hyCurr)
    (hStartUnif : (fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ (p - 1)))
    (hUnifCons : HasUniformStageConsistency dErr N (fun h ↦ by have := hN h; omega) (p - 1))
    (hDiscCons : HasDiscreteStageConsistency hr dErr N hN p) :
    HasUniformStageConvergence qErr N (fun h ↦ by have := hN h; omega) (p - 1) ∧
      HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) (p - 1) := by
  have hUnifPred : HasUniformStageConvergence qErr N (fun h ↦ by have := hN h; omega) (p - 1) :=
    uniform_stage_convergence_core M hM hr hf hZero ht0T hN hNh hy z hSteps qErr hqErr dErr hdErr
      (by omega) (Nat.sub_le p 1) hStartUnif hUnifCons hDiscCons
  exact ⟨hUnifPred, hasUniformConvergence_of_hasUniformStageConvergence qErr N _ hUnifPred⟩

/-- When $L = 0$ (e.g. quadrature problems $y'(t) = g(t)$) and $\|q^{[0]}(0)\| = O(h^p)$,
zero-stability and discrete stage consistency order $p$ yield discrete stage convergence and
discrete convergence of order $p$ up to step $N - 1$ (even with $\vvvert q^{[0]} \vvvert$
unconstrained on $[-r, 0)$). -/
theorem TSRKMethod.discrete_convergence_of_zeroStable_lipschitz_zero (M : TSRKMethod s)
    (hM : M.IsBasicValid) {r : ℝ} (hr : 0 ≤ r) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → HistorySpace r E → E} (hf : IsRFDELipschitz f 0)
    (hZero : M.IsZeroStable) {t0 T : ℝ} (_ht0T : t0 ≤ T) {y : ℝ → E} {N : ℝ → ℕ}
    (hN : ∀ h, 2 ≤ N h) (hNh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (N h : ℝ) * h ≤ T - t0)
    (hy : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (k : ℕ), k ≤ N h →
      ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
    (z : ℝ → ℕ → StageHistorySpace s r E)
    (hSteps : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      M.IsTSRKStepMatrix hM f (t0 + (k : ℝ) * h) h hh.le (z h k) (z h (k + 1)))
    {p : ℕ} (_hp : 1 ≤ p)
    (qErr : ℝ → ℕ → StageHistorySpace s r E)
    (hqErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k ≤ N h →
      ∃ hyk : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)),
        qErr h k = globalError (exactStageSeq M hM y t0 h hh.le k hyk) (z h k))
    (dErr : ℝ → ℕ → StageHistorySpace s r E)
    (hdErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      ∃ (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
        (hyCurr : ContinuousOn y
          (Set.Icc (t0 - r - h) (t0 + (((k + 1 : ℕ) : ℝ) + M.maxAbsNode) * h))),
        dErr h (k + 1) = localDefect M hM f y t0 h hh.le k hyPrev hyCurr)
    (hStartDisc : (fun h ↦ ‖qErr h 0 ⟨0, ⟨by linarith, le_rfl⟩⟩‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ p))
    (hDiscCons : HasDiscreteStageConsistency hr dErr N hN p) :
    HasDiscreteStageConvergence hr qErr (fun h ↦ N h - 1) (fun h ↦ by have := hN h; omega) p ∧
      HasDiscreteConvergence hr qErr (fun h ↦ N h - 1) (fun h ↦ by have := hN h; omega) p := by
  obtain ⟨C1, hC1, hPow1⟩ := exists_one_le_power_bound M hZero
  have hDiscStage :
      HasDiscreteStageConvergence hr qErr (fun h ↦ N h - 1) (fun h ↦ by have := hN h; omega) p := by
    rw [hasDiscreteStageConvergence_def, Asymptotics.isBigO_iff]
    obtain ⟨C0s, hC0s⟩ := Asymptotics.isBigO_iff.mp hStartDisc
    obtain ⟨δ0, _, hδ0⟩ := eventually_nhdsWithin_Ioi_zero_iff.mp hC0s
    obtain ⟨Cd, δd, _, _, hd_le⟩ :=
      isBigO_sup'_Icc_extract (fun h ↦ by have := hN h; omega) hDiscCons
    obtain ⟨δn, _, hδn⟩ := eventually_nhdsWithin_Ioi_zero_iff.mp
      (hNh.and (hy.and (hSteps.and (hqErr.and hdErr))))
    let Bdisc := C1 * max |C0s| 1 + (T - t0) * C1 * Cd
    refine ⟨Bdisc, ?_⟩
    rw [eventually_nhdsWithin_Ioi_zero_iff]
    refine ⟨min δ0 (min δd δn), by positivity, fun h hh hh_dist ↦ ?_⟩
    have hh0 : h < δ0 := lt_of_lt_of_le hh_dist (min_le_left _ _)
    have hhd : h < δd := lt_of_lt_of_le hh_dist ((min_le_right _ _).trans (min_le_left _ _))
    have hhn : h < δn := lt_of_lt_of_le hh_dist ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hNh_pt, hy_h, hSteps_h, hqErr_h, hdErr_h⟩ := hδn h hh hhn
    have h0_ev := hδ0 h hh hh0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (pow_nonneg hh.le _)] at h0_ev
    have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
    have h0_le : ‖qErr h 0 ⟨0, h0r⟩‖ ≤ max |C0s| 1 * h ^ p :=
      h0_ev.trans (mul_le_mul_of_nonneg_right ((le_abs_self C0s).trans (le_max_left _ _))
        (pow_nonneg hh.le _))
    have hsup_nonneg : 0 ≤ Finset.sup' (Finset.Icc 1 (N h - 1))
        (Finset.nonempty_Icc.mpr (by have := hN h; omega)) (fun n ↦ ‖qErr h n ⟨0, h0r⟩‖) :=
      (norm_nonneg (qErr h 1 ⟨0, h0r⟩)).trans
        (Finset.le_sup' (fun n ↦ ‖qErr h n ⟨0, h0r⟩‖)
          (Finset.mem_Icc.mpr ⟨le_rfl, by have := hN h; omega⟩))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsup_nonneg,
      abs_of_nonneg (pow_nonneg hh.le p)]
    refine Finset.sup'_le _ _ fun n hn ↦ ?_
    obtain ⟨hn1, hnN1⟩ := Finset.mem_Icc.mp hn
    have hnN : n ≤ N h := by omega
    have hq0_bound := M.norm_globalError_zero_le hM hf hC1 hPow1 hr hh n
      (fun k hk ↦ hy_h k (hk.trans hnN)) (z h) (fun k hk ↦ hSteps_h hh k (hk.trans_le hnN))
    dsimp only at hq0_bound
    obtain ⟨_, hqn⟩ := hqErr_h hh n hnN
    obtain ⟨_, hq0⟩ := hqErr_h hh 0 (Nat.zero_le (N h))
    rw [← hqn, ← hq0] at hq0_bound
    simp only [mul_zero, zero_mul, add_zero] at hq0_bound
    have hnh_le : (n : ℝ) * h ≤ T - t0 := by
      have hn_cast : (n : ℝ) ≤ (N h : ℝ) := by exact_mod_cast hnN
      calc
        (n : ℝ) * h ≤ (N h : ℝ) * h := by nlinarith
        _ ≤ T - t0 := hNh_pt
    have hsum3 : (∑ l ∈ Finset.range n,
        if hl : l < n then
          ‖localDefect M hM f y t0 h hh.le l
            (hy_h l (hl.le.trans hnN)) (hy_h (l + 1) (hl.trans_le hnN)) ⟨0, h0r⟩‖
        else 0) ≤ (n : ℝ) * (Cd * h ^ p) := by
      calc
        _ ≤ ∑ l ∈ Finset.range n, Cd * h ^ p := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hln : l < n := Finset.mem_range.mp hl
          simp only [hln, ↓reduceDIte]
          have hlN1 : l + 1 ≤ N h - 1 := by omega
          have hbound := hd_le h hh hhd (l + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos l, hlN1⟩)
          obtain ⟨_, _, hdl⟩ := hdErr_h hh l (lt_of_lt_of_le hln hnN)
          have hpt_eq : (dErr h (l + 1)) ⟨0, h0r⟩ =
              (localDefect M hM f y t0 h hh.le l (hy_h l (hln.le.trans hnN))
                (hy_h (l + 1) (hln.trans_le hnN))) ⟨0, h0r⟩ :=
            congrArg (fun x ↦ x ⟨0, h0r⟩) hdl
          rwa [hpt_eq] at hbound
        _ = (n : ℝ) * (Cd * h ^ p) := by simp
    have hCd0 : 0 ≤ Cd := by
      have := hd_le h hh hhd 1 (Finset.mem_Icc.mpr ⟨le_rfl, by have := hN h; omega⟩)
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans this) (pow_pos hh p)
    have ht1 : C1 * ‖qErr h 0 ⟨0, h0r⟩‖ ≤ C1 * max |C0s| 1 * h ^ p := by nlinarith [h0_le, hC1]
    have ht4 : h * C1 * ∑ l ∈ Finset.range n,
        (if hl : l < n then
          ‖localDefect M hM f y t0 h hh.le l
            (hy_h l (hl.le.trans hnN)) (hy_h (l + 1) (hl.trans_le hnN)) ⟨0, h0r⟩‖
        else 0) ≤ (T - t0) * C1 * Cd * h ^ p := by
      calc
        _ ≤ h * C1 * ((n : ℝ) * (Cd * h ^ p)) := mul_le_mul_of_nonneg_left hsum3 (by positivity)
        _ = ((n : ℝ) * h) * C1 * Cd * h ^ p := by ring
        _ ≤ (T - t0) * C1 * Cd * h ^ p := by
          have hpos : 0 ≤ C1 * Cd * h ^ p := by positivity
          nlinarith [hnh_le, hpos]
    dsimp only [Bdisc]
    linarith [hq0_bound, ht1, ht4]
  exact ⟨hDiscStage, hasDiscreteConvergence_of_hasDiscreteStageConvergence hr qErr _ _ hDiscStage⟩

/-- Uniform output convergence of order $p$ under zero-stability, exact starting error
$\vvvert q^{[0]} \vvvert = O(h^p)$ ($p \ge 1$), uniform stage consistency of order $p - 1$, and
**discrete output consistency** `HasDiscreteConsistency` of order $p$ (Definitions 3.1–3.2):
using `norm_globalError_zero_output_le`, all accumulated discrete defect terms $l < n - 1$ only
depend on the output component $d^{[l], s+1}(0)$, while the single boundary term $l = n - 2$ is
already $h \cdot O(h^{p-1}) = O(h^p)$ by uniform stage consistency of order $p - 1$. -/
theorem TSRKMethod.uniform_output_convergence_of_zeroStable (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} (hr : 0 ≤ r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L : ℝ} (hf : IsRFDELipschitz f L) (hZero : M.IsZeroStable)
    {t0 T : ℝ} (ht0T : t0 ≤ T) {y : ℝ → E} {N : ℝ → ℕ} (hN : ∀ h, 2 ≤ N h)
    (hNh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (N h : ℝ) * h ≤ T - t0)
    (hy : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (k : ℕ), k ≤ N h →
      ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
    (z : ℝ → ℕ → StageHistorySpace s r E)
    (hSteps : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      M.IsTSRKStepMatrix hM f (t0 + (k : ℝ) * h) h hh.le (z h k) (z h (k + 1)))
    {p : ℕ} (hp : 1 ≤ p)
    (qErr : ℝ → ℕ → StageHistorySpace s r E)
    (hqErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k ≤ N h →
      ∃ hyk : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)),
        qErr h k = globalError (exactStageSeq M hM y t0 h hh.le k hyk) (z h k))
    (dErr : ℝ → ℕ → StageHistorySpace s r E)
    (hdErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      ∃ (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
        (hyCurr : ContinuousOn y
          (Set.Icc (t0 - r - h) (t0 + (((k + 1 : ℕ) : ℝ) + M.maxAbsNode) * h))),
        dErr h (k + 1) = localDefect M hM f y t0 h hh.le k hyPrev hyCurr)
    (hStart : (fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ p))
    (hUnifStageCons : HasUniformStageConsistency dErr N (fun h ↦ by have := hN h; omega) (p - 1))
    (hDiscOutCons : HasDiscreteConsistency hr dErr N hN p) :
    HasUniformStageConvergence qErr N (fun h ↦ by have := hN h; omega) p ∧
      HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) p := by
  have hUnifStage : HasUniformStageConvergence qErr N (fun h ↦ by have := hN h; omega) p := by
    obtain ⟨C1, hC1, hPow1⟩ := exists_one_le_power_bound M hZero
    obtain ⟨CM, hCM1, hCM⟩ := M.exists_norm_matM_le
    obtain ⟨CAT, hCAT0, hCAT⟩ := M.exists_norm_matATilde_le
    obtain ⟨CA, hCA0, hCA⟩ := M.exists_norm_matA_le
    rw [hasUniformStageConvergence_def, Asymptotics.isBigO_iff]
    obtain ⟨Cs0, hCs0⟩ := Asymptotics.isBigO_iff.mp hStart
    obtain ⟨δs, _, hδs⟩ := eventually_nhdsWithin_Ioi_zero_iff.mp hCs0
    let Cs := max |Cs0| 1
    obtain ⟨Cu, δu, hCu, _, hu_le⟩ :=
      isBigO_sup'_Icc_extract (fun h ↦ by have := hN h; omega) hUnifStageCons
    obtain ⟨Cd, δd, hCd, _, hd_le⟩ :=
      isBigO_sup'_Icc_extract (fun h ↦ by have := hN h; omega) hDiscOutCons
    obtain ⟨δn, _, hδn⟩ := eventually_nhdsWithin_Ioi_zero_iff.mp
      (hNh.and (hy.and (hSteps.and (hqErr.and hdErr))))
    have hTt0 : 0 ≤ T - t0 := sub_nonneg.mpr ht0T
    let K := C1 * L
    have hK0 : 0 ≤ K := mul_nonneg (by linarith) hf.1
    let Ainit := CM * C1 + 1 + (CM * K * CAT + L * CAT)
    let D := CM * K * (CAT + CA) + L * (CAT + CA) + 1
    let C0 := CM * C1
    have hAinit_pos : 0 < Ainit := by
      dsimp only [Ainit]; linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ CM) hK0) hCAT0,
        mul_nonneg hf.1 hCAT0, mul_nonneg (by linarith : 0 ≤ CM) (by linarith : 0 ≤ C1)]
    have hD_pos : 0 < D := by
      dsimp only [D]
      linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ CM) hK0) (add_nonneg hCAT0 hCA0),
        mul_nonneg hf.1 (add_nonneg hCAT0 hCA0)]
    have hC0_pos : 0 < C0 := mul_pos (by linarith) (by linarith)
    let Bconst := max Cs (2 * Ainit * Cs + C0 * (T - t0) * Cd + (CM + 1) * Cu)
    have hBconst : 0 < Bconst := by dsimp only [Bconst, Cs]; positivity
    refine ⟨Bconst * Real.exp (2 * D * (T - t0)), ?_⟩
    rw [eventually_nhdsWithin_Ioi_zero_iff]
    refine ⟨min (min δs δu) (min (min δd δn) (min 1 (1 / (2 * D)))), by positivity,
      fun h hh hh_dist ↦ ?_⟩
    have hh_s : h < δs := lt_of_lt_of_le hh_dist ((min_le_left _ _).trans (min_le_left _ _))
    have hh_u : h < δu := lt_of_lt_of_le hh_dist ((min_le_left _ _).trans (min_le_right _ _))
    have hh_d : h < δd :=
      lt_of_lt_of_le hh_dist ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hh_n : h < δn :=
      lt_of_lt_of_le hh_dist ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hh_1 : h < 1 :=
      lt_of_lt_of_le hh_dist ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hh_D : h < 1 / (2 * D) := lt_of_lt_of_le hh_dist
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨hNh_pt, hy_h, hSteps_h, hqErr_h, hdErr_h⟩ := hδn h hh hh_n
    have hDh : D * h ≤ 1 / 2 := by
      have := (lt_div_iff₀' (by positivity : 0 < 2 * D)).mp hh_D
      linarith
    have hs_ev := hδs h hh hh_s
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (pow_nonneg hh.le _)] at hs_ev
    have hs_le : ‖qErr h 0‖ ≤ Cs * h ^ p :=
      hs_ev.trans (mul_le_mul_of_nonneg_right ((le_abs_self Cs0).trans (le_max_left _ _))
        (pow_nonneg hh.le _))
    have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
    have hpow_p : h * h ^ (p - 1) = h ^ p := by
      conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    have hStepBound : ∀ n ≤ N h,
        ‖qErr h n‖ ≤
          Ainit * (‖qErr h 0 ⟨0, h0r⟩‖ + ‖qErr h 0‖) +
            D * h * ∑ l ∈ Finset.Icc 1 n, ‖qErr h l‖ +
            C0 * (T - t0) * Cd * h ^ p +
            (CM + 1) * Cu * h ^ p := by
      intro n hnN
      have hp_pow_nn : 0 ≤ h ^ p := pow_nonneg hh.le p
      have hCu0 : 0 ≤ Cu := hCu.le
      have hCd0 : 0 ≤ Cd := hCd.le
      have hC0_nn : 0 ≤ C0 * (T - t0) * Cd * h ^ p :=
        mul_nonneg (mul_nonneg (mul_nonneg hC0_pos.le hTt0) hCd0) hp_pow_nn
      have hCu_nn : 0 ≤ (CM + 1) * Cu * h ^ p :=
        mul_nonneg (mul_nonneg (by linarith) hCu0) hp_pow_nn
      induction n with
      | zero =>
        have h1 : ‖qErr h 0‖ ≤ Ainit * (‖qErr h 0 ⟨0, h0r⟩‖ + ‖qErr h 0‖) := by
          have hAinit1 : 1 ≤ Ainit := by
            dsimp only [Ainit]
            linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ CM) hK0) hCAT0,
              mul_nonneg hf.1 hCAT0, show 1 ≤ CM * C1 by nlinarith]
          have hadd : ‖qErr h 0‖ ≤ ‖qErr h 0 ⟨0, h0r⟩‖ + ‖qErr h 0‖ :=
            le_add_of_nonneg_left (norm_nonneg _)
          exact hadd.trans
            (le_mul_of_one_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _)) hAinit1)
        simp only [Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty, mul_zero,
          add_zero]
        linarith
      | succ m ih =>
        have hmN : m ≤ N h := by omega
        have hmLt : m < N h := by omega
        have hprev : ‖qErr h m‖ ≤
            Ainit * (‖qErr h 0 ⟨0, h0r⟩‖ + ‖qErr h 0‖) +
              D * h * ∑ l ∈ Finset.Icc 1 (m + 1), ‖qErr h l‖ +
              C0 * (T - t0) * Cd * h ^ p + (CM + 1) * Cu * h ^ p := by
          refine (ih hmN).trans ?_
          have hsub : ∑ l ∈ Finset.Icc 1 m, ‖qErr h l‖ ≤ ∑ l ∈ Finset.Icc 1 (m + 1), ‖qErr h l‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ m))
              fun _ _ _ ↦ norm_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left hsub (mul_nonneg hD_pos.le hh.le)]
        let S : ℝ := ∑ l ∈ Finset.Icc 1 (m + 1), ‖qErr h l‖
        have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hrhs_nn : 0 ≤
            Ainit * (‖qErr h 0 ⟨0, h0r⟩‖ + ‖qErr h 0‖) + D * h * S +
              C0 * (T - t0) * Cd * h ^ p + (CM + 1) * Cu * h ^ p := by
          have ha : 0 ≤ Ainit * (‖qErr h 0 ⟨0, h0r⟩‖ + ‖qErr h 0‖) :=
            mul_nonneg hAinit_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))
          have hb : 0 ≤ D * h * S := mul_nonneg (mul_nonneg hD_pos.le hh.le) hS_nn
          linarith
        refine norm_stageHistorySpace_le _ hrhs_nn fun ω j ↦ ?_
        have hpt := M.norm_globalError_apply_le hM hf hh m
          (hyPrev := hy_h m hmN) (hyCurr := hy_h (m + 1) hnN) (hSteps_h hh m hmLt) ω
        obtain ⟨_, hqm1⟩ := hqErr_h hh (m + 1) hnN
        obtain ⟨_, hqm⟩ := hqErr_h hh m hmN
        obtain ⟨_, hq0⟩ := hqErr_h hh 0 (Nat.zero_le (N h))
        rw [← hqm1, ← hqm] at hpt
        have hCMω : ‖M.matM h ω.1‖ ≤ CM := hCM hh ω.2.2
        have hCATω : ‖M.matATilde h ω.1‖ ≤ CAT := hCAT hh ω.2.2
        have hCAω : ‖M.matA h ω.1‖ ≤ CA := hCA hh ω.2.2
        have hd_m : ‖localDefect M hM f y t0 h hh.le m (hy_h m hmN) (hy_h (m + 1) hnN) ω‖ ≤
            Cu * h ^ (p - 1) := by
          refine (ContinuousMap.norm_coe_le_norm _ ω).trans ?_
          obtain ⟨_, _, heq⟩ := hdErr_h hh m hmLt
          rw [← heq]
          exact hu_le h hh hh_u (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hnN⟩)
        have hq0_out := M.norm_globalError_zero_output_le hM hf hC1 hPow1 hr hh m
          (fun k hk ↦ hy_h k (hk.trans hmN)) (z h) (fun k hk ↦ hSteps_h hh k (hk.trans_le hmN))
        have hCAT0_le : ‖M.matATilde h 0‖ ≤ CAT := hCAT hh le_rfl
        have hCA0_le : ‖M.matA h 0‖ ≤ CA := hCA hh le_rfl
        dsimp only at hq0_out
        rw [← hqm, ← hq0] at hq0_out
        let qExt : ℕ → ℝ := fun k ↦ if k ≤ N h then ‖qErr h k‖ else 0
        have hqExt_nn : ∀ k, 0 ≤ qExt k :=
          fun k ↦ by dsimp only [qExt]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
        have hqExt_eq : ∀ k ≤ N h, qExt k = ‖qErr h k‖ :=
          fun k hk ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot
        have hIcc_qExt : ∑ l ∈ Finset.Icc 1 (m + 1), qExt l = S :=
          Finset.sum_congr rfl fun l hl ↦ hqExt_eq l ((Finset.mem_Icc.mp hl).2.trans hnN)
        have hsum2 : (∑ l ∈ Finset.range m, if hl : l < m then
            ‖globalError (exactStageSeq M hM y t0 h hh.le (l + 1)
              (hy_h (l + 1) (hl.trans_le hmN))) (z h (l + 1))‖ else 0) ≤ S := by
          have h1 : (∑ l ∈ Finset.range m, if hl : l < m then
              ‖globalError (exactStageSeq M hM y t0 h hh.le (l + 1)
                (hy_h (l + 1) (hl.trans_le hmN))) (z h (l + 1))‖ else 0) =
              ∑ l ∈ Finset.range m, qExt (l + 1) := by
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hlm : l < m := Finset.mem_range.mp hl
            obtain ⟨_, hql1⟩ := hqErr_h hh (l + 1) (by omega)
            simp only [hlm, ↓reduceDIte, hqExt_eq (l + 1) (by omega), hql1]
          exact (h1.le.trans (sum_range_shift_le_Icc (Nat.le_succ m) qExt hqExt_nn)).trans_eq
            hIcc_qExt
        have hsum1 : (∑ l ∈ Finset.range m, if hl : l < m then
            ‖globalError (exactStageSeq M hM y t0 h hh.le l (hy_h l (hl.le.trans hmN)))
              (z h l)‖ else 0) ≤ ‖qErr h 0‖ + S := by
          rcases Nat.eq_zero_or_pos m with rfl | hm1
          · simp only [Finset.range_zero, Finset.sum_empty]
            exact add_nonneg (norm_nonneg _) hS_nn
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm1.ne'
            rw [Finset.sum_range_succ']
            simp only [hm1, ↓reduceDIte, ← hq0, add_comm]
            refine add_le_add le_rfl ?_
            have h1 : (∑ l ∈ Finset.range k, if hl : l + 1 < k + 1 then
                ‖globalError (exactStageSeq M hM y t0 h hh.le (l + 1)
                  (hy_h (l + 1) (hl.le.trans hmN))) (z h (l + 1))‖ else 0) =
                ∑ l ∈ Finset.range k, qExt (l + 1) := by
              refine Finset.sum_congr rfl fun l hl ↦ ?_
              have hlk : l < k := Finset.mem_range.mp hl
              obtain ⟨_, hql1⟩ := hqErr_h hh (l + 1) (by omega)
              simp only [Nat.succ_lt_succ hlk, ↓reduceDIte, hqExt_eq (l + 1) (by omega), hql1]
            exact (h1.le.trans (sum_range_shift_le_Icc (by omega) qExt hqExt_nn)).trans_eq
              hIcc_qExt
        have hd_out_sum : h * C1 * (∑ l ∈ Finset.range (m - 1), if hl : l < m then
            ‖localDefect M hM f y t0 h hh.le l (hy_h l (hl.le.trans hmN))
              (hy_h (l + 1) (hl.trans_le hmN)) ⟨0, h0r⟩ (Fin.last s).castSucc‖ else 0) ≤
            C1 * (T - t0) * Cd * h ^ p := by
          have hsub : (∑ l ∈ Finset.range (m - 1), if hl : l < m then
              ‖localDefect M hM f y t0 h hh.le l (hy_h l (hl.le.trans hmN))
                (hy_h (l + 1) (hl.trans_le hmN)) ⟨0, h0r⟩ (Fin.last s).castSucc‖ else 0) ≤
              ((m - 1 : ℕ) : ℝ) * (Cd * h ^ p) := by
            calc
              _ ≤ ∑ l ∈ Finset.range (m - 1), Cd * h ^ p := by
                refine Finset.sum_le_sum fun l hl ↦ ?_
                have hln : l < m - 1 := Finset.mem_range.mp hl
                have hlm : l < m := lt_of_lt_of_le hln (Nat.sub_le m 1)
                simp only [hlm, ↓reduceDIte]
                have hlN : l < N h := by omega
                have hbound := hd_le h hh hh_d (l + 1)
                  (Finset.mem_Icc.mpr ⟨Nat.succ_pos l, by omega⟩)
                obtain ⟨_, _, hdEq⟩ := hdErr_h hh l hlN
                have hpt_eq : (dErr h (l + 1)) ⟨0, h0r⟩ (Fin.last s).castSucc =
                    (localDefect M hM f y t0 h hh.le l (hy_h l (hlm.le.trans hmN))
                      (hy_h (l + 1) (hlm.trans_le hmN))) ⟨0, h0r⟩ (Fin.last s).castSucc := by
                  exact congrFun (congrArg (fun x ↦ x ⟨0, h0r⟩) hdEq) (Fin.last s).castSucc
                rwa [hpt_eq] at hbound
              _ = ((m - 1 : ℕ) : ℝ) * (Cd * h ^ p) := by simp
          have hmh : h * ((m - 1 : ℕ) : ℝ) ≤ T - t0 := by
            have hm_cast : ((m - 1 : ℕ) : ℝ) ≤ (N h : ℝ) :=
              by exact_mod_cast (by omega : m - 1 ≤ N h)
            calc
              h * ((m - 1 : ℕ) : ℝ) ≤ (N h : ℝ) * h := by
                rw [mul_comm h]; exact mul_le_mul_of_nonneg_right hm_cast hh.le
              _ ≤ T - t0 := hNh_pt
          have hpos : 0 ≤ Cd * h ^ p := mul_nonneg hCd0 hp_pow_nn
          have hpos1 : 0 ≤ h * C1 := mul_nonneg hh.le (by linarith)
          calc
            h * C1 * _ ≤ h * C1 * (((m - 1 : ℕ) : ℝ) * (Cd * h ^ p)) :=
              mul_le_mul_of_nonneg_left hsub hpos1
            _ = C1 * (h * ((m - 1 : ℕ) : ℝ)) * (Cd * h ^ p) := by ring
            _ ≤ C1 * (T - t0) * (Cd * h ^ p) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmh (by linarith)) hpos
            _ = C1 * (T - t0) * Cd * h ^ p := by ring
        have hd_edge : (if hm0 : 0 < m then
            h * ‖localDefect M hM f y t0 h hh.le (m - 1)
              (hy_h (m - 1) ((Nat.sub_le m 1).trans hmN))
              (hy_h (m - 1 + 1) (by omega)) ⟨0, h0r⟩‖ else 0) ≤ Cu * h ^ p := by
          by_cases hm0 : 0 < m
          · simp only [hm0, ↓reduceDIte]
            have hlt : m - 1 < N h := by omega
            obtain ⟨_, _, heq⟩ := hdErr_h hh (m - 1) hlt
            have hadd : m - 1 + 1 = m := by omega
            have hpt_d : ‖localDefect M hM f y t0 h hh.le (m - 1)
                (hy_h (m - 1) ((Nat.sub_le m 1).trans hmN))
                (hy_h (m - 1 + 1) (by omega)) ⟨0, h0r⟩‖ ≤ Cu * h ^ (p - 1) := by
              have hc : localDefect M hM f y t0 h hh.le (m - 1)
                  (hy_h (m - 1) ((Nat.sub_le m 1).trans hmN))
                  (hy_h (m - 1 + 1) (by omega)) = dErr h m := by
                rw [← heq, hadd]
              rw [hc]
              exact (ContinuousMap.norm_coe_le_norm _ ⟨0, h0r⟩).trans
                (hu_le h hh hh_u m (Finset.mem_Icc.mpr ⟨hm0, hmN⟩))
            calc
              h * _ ≤ h * (Cu * h ^ (p - 1)) := mul_le_mul_of_nonneg_left hpt_d hh.le
              _ = Cu * (h * h ^ (p - 1)) := by ring
              _ = Cu * h ^ p := by rw [hpow_p]
          · simp only [hm0, ↓reduceDIte]
            exact mul_nonneg hCu0 hp_pow_nn
        have hsum1_nn : 0 ≤ ∑ l ∈ Finset.range m, if hl : l < m then
            ‖globalError (exactStageSeq M hM y t0 h hh.le l (hy_h l (hl.le.trans hmN)))
              (z h l)‖ else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
        have hsum2_nn : 0 ≤ ∑ l ∈ Finset.range m, if hl : l < m then
            ‖globalError (exactStageSeq M hM y t0 h hh.le (l + 1)
              (hy_h (l + 1) (hl.trans_le hmN))) (z h (l + 1))‖ else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
        have hAT0_mul : h * (C1 * L) * ‖M.matATilde h 0‖ * ∑ l ∈ Finset.range m,
            (if hl : l < m then ‖globalError (exactStageSeq M hM y t0 h hh.le l
              (hy_h l (hl.le.trans hmN))) (z h l)‖ else 0) ≤
            h * K * CAT * (‖qErr h 0‖ + S) := by
          have h1 : h * (C1 * L) * ‖M.matATilde h 0‖ ≤ h * K * CAT := by
            dsimp only [K]
            exact mul_le_mul_of_nonneg_left hCAT0_le (mul_nonneg hh.le hK0)
          exact mul_le_mul h1 hsum1 hsum1_nn (mul_nonneg (mul_nonneg hh.le hK0) hCAT0)
        have hA0_mul : h * (C1 * L) * ‖M.matA h 0‖ * ∑ l ∈ Finset.range m,
            (if hl : l < m then ‖globalError (exactStageSeq M hM y t0 h hh.le (l + 1)
              (hy_h (l + 1) (hl.trans_le hmN))) (z h (l + 1))‖ else 0) ≤
            h * K * CA * S := by
          have h1 : h * (C1 * L) * ‖M.matA h 0‖ ≤ h * K * CA := by
            dsimp only [K]
            exact mul_le_mul_of_nonneg_left hCA0_le (mul_nonneg hh.le hK0)
          exact mul_le_mul h1 hsum2 hsum2_nn (mul_nonneg (mul_nonneg hh.le hK0) hCA0)
        have hq0_le : ‖qErr h m ⟨0, h0r⟩‖ ≤
            C1 * ‖qErr h 0 ⟨0, h0r⟩‖ + h * K * CAT * (‖qErr h 0‖ + S) + h * K * CA * S +
              C1 * (T - t0) * Cd * h ^ p + Cu * h ^ p :=
          by linarith [hq0_out, hAT0_mul, hA0_mul, hd_out_sum, hd_edge]
        have hqm_in : ‖qErr h m‖ ≤ ‖qErr h 0‖ + S := by
          rcases Nat.eq_zero_or_pos m with rfl | hm1
          · exact le_add_of_nonneg_right hS_nn
          · have hle : ‖qErr h m‖ ≤ S :=
              Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
                (Finset.mem_Icc.mpr ⟨hm1, Nat.le_succ m⟩)
            linarith [norm_nonneg (qErr h 0)]
        have hqm1_in : ‖qErr h (m + 1)‖ ≤ S :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩)
        have hrhs :
            ‖M.matM h ω.1‖ * ‖qErr h m ⟨0, h0r⟩‖ +
              h * ‖M.matATilde h ω.1‖ * (L * ‖qErr h m‖) +
              h * ‖M.matA h ω.1‖ * (L * ‖qErr h (m + 1)‖) +
              h * ‖localDefect M hM f y t0 h hh.le m (hy_h m hmN) (hy_h (m + 1) hnN) ω‖ ≤
            Ainit * (‖qErr h 0 ⟨0, h0r⟩‖ + ‖qErr h 0‖) + D * h * S +
              C0 * (T - t0) * Cd * h ^ p + (CM + 1) * Cu * h ^ p := by
          have h1 : ‖M.matM h ω.1‖ * ‖qErr h m ⟨0, h0r⟩‖ ≤
              CM * (C1 * ‖qErr h 0 ⟨0, h0r⟩‖ + h * K * CAT * (‖qErr h 0‖ + S) + h * K * CA * S +
                C1 * (T - t0) * Cd * h ^ p + Cu * h ^ p) :=
            mul_le_mul hCMω hq0_le (norm_nonneg _) (by linarith)
          have h2 : h * ‖M.matATilde h ω.1‖ * (L * ‖qErr h m‖) ≤
              h * CAT * (L * (‖qErr h 0‖ + S)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hCATω hh.le)
              (mul_le_mul_of_nonneg_left hqm_in hf.1) (mul_nonneg hf.1 (norm_nonneg _))
              (mul_nonneg hh.le hCAT0)
          have h3 : h * ‖M.matA h ω.1‖ * (L * ‖qErr h (m + 1)‖) ≤ h * CA * (L * S) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hCAω hh.le)
              (mul_le_mul_of_nonneg_left hqm1_in hf.1) (mul_nonneg hf.1 (norm_nonneg _))
              (mul_nonneg hh.le hCA0)
          have h4 :
              h * ‖localDefect M hM f y t0 h hh.le m (hy_h m hmN) (hy_h (m + 1) hnN) ω‖ ≤
              Cu * h ^ p := by
            calc
              h * _ ≤ h * (Cu * h ^ (p - 1)) := mul_le_mul_of_nonneg_left hd_m hh.le
              _ = Cu * (h * h ^ (p - 1)) := by ring
              _ = Cu * h ^ p := by rw [hpow_p]
          have hcomb := add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
          have hS_bnd : (CM * K * (CAT + CA) + L * (CAT + CA)) * h * S ≤ D * h * S := by
            have hhS : 0 ≤ h * S := mul_nonneg hh.le hS_nn
            have hDle : CM * K * (CAT + CA) + L * (CAT + CA) ≤ D := by dsimp only [D]; linarith
            rw [mul_assoc _ h S, mul_assoc D h S]
            exact mul_le_mul_of_nonneg_right hDle hhS
          have hq0pt_bnd : CM * C1 * ‖qErr h 0 ⟨0, h0r⟩‖ ≤ Ainit * ‖qErr h 0 ⟨0, h0r⟩‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            dsimp only [Ainit]; linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ CM) hK0) hCAT0,
              mul_nonneg hf.1 hCAT0]
          have hq0n_bnd : (CM * K * CAT + L * CAT) * h * ‖qErr h 0‖ ≤ Ainit * ‖qErr h 0‖ := by
            have hc0 : 0 ≤ CM * K * CAT + L * CAT :=
              add_nonneg (mul_nonneg (mul_nonneg (by linarith) hK0) hCAT0) (mul_nonneg hf.1 hCAT0)
            have hstep : (CM * K * CAT + L * CAT) * h ≤ CM * K * CAT + L * CAT :=
              mul_le_of_le_one_right hc0 hh_1.le
            have hc : CM * K * CAT + L * CAT ≤ Ainit := by
              dsimp only [Ainit]
              linarith [mul_nonneg (by linarith : 0 ≤ CM) (by linarith : 0 ≤ C1)]
            exact mul_le_mul_of_nonneg_right (hstep.trans hc) (norm_nonneg _)
          have hexpand :
              CM * (C1 * ‖qErr h 0 ⟨0, h0r⟩‖ + h * K * CAT * (‖qErr h 0‖ + S) + h * K * CA * S +
                C1 * (T - t0) * Cd * h ^ p + Cu * h ^ p) +
                h * CAT * (L * (‖qErr h 0‖ + S)) + (h * CA * (L * S) + Cu * h ^ p) =
              CM * C1 * ‖qErr h 0 ⟨0, h0r⟩‖ + (CM * K * CAT + L * CAT) * h * ‖qErr h 0‖ +
                (CM * K * (CAT + CA) + L * (CAT + CA)) * h * S +
                C0 * (T - t0) * Cd * h ^ p + (CM + 1) * Cu * h ^ p := by
            dsimp only [C0]; ring
          linarith [hcomb, hexpand, hS_bnd, hq0pt_bnd, hq0n_bnd,
            show Ainit * (‖qErr h 0 ⟨0, h0r⟩‖ + ‖qErr h 0‖) =
              Ainit * ‖qErr h 0 ⟨0, h0r⟩‖ + Ainit * ‖qErr h 0‖ by ring]
        exact (norm_le_pi_norm (qErr h (m + 1) ω) j).trans (hpt.trans (max_le hprev hrhs))
    have hgron := discrete_gronwall_implicit (a := fun n ↦ ‖qErr h n‖)
      (B := Bconst * h ^ p) (D := D) (h := h) (N := N h)
      (mul_nonneg hBconst.le (pow_nonneg hh.le p)) hD_pos.le hh hDh
      (hs_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh.le p)))
      (by
        intro n hn1 hnN
        have hsb := hStepBound n hnN
        have hq0_pt : ‖qErr h 0 ⟨0, h0r⟩‖ ≤ ‖qErr h 0‖ :=
          ContinuousMap.norm_coe_le_norm (qErr h 0) ⟨0, h0r⟩
        have h1 : Ainit * (‖qErr h 0 ⟨0, h0r⟩‖ + ‖qErr h 0‖) ≤ 2 * Ainit * Cs * h ^ p := by
          have hsum_le : ‖qErr h 0 ⟨0, h0r⟩‖ + ‖qErr h 0‖ ≤ 2 * (Cs * h ^ p) := by linarith
          calc
            Ainit * (‖qErr h 0 ⟨0, h0r⟩‖ + ‖qErr h 0‖) ≤ Ainit * (2 * (Cs * h ^ p)) :=
              mul_le_mul_of_nonneg_left hsum_le hAinit_pos.le
            _ = 2 * Ainit * Cs * h ^ p := by ring
        have hB_le : 2 * Ainit * Cs + C0 * (T - t0) * Cd + (CM + 1) * Cu ≤ Bconst :=
          le_max_right _ _
        have hB_mul : (2 * Ainit * Cs + C0 * (T - t0) * Cd + (CM + 1) * Cu) * h ^ p ≤
            Bconst * h ^ p :=
          mul_le_mul_of_nonneg_right hB_le (pow_nonneg hh.le p)
        linarith)
    have hsup_nonneg : 0 ≤ Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr (by have := hN h; omega)) (fun n ↦ ‖qErr h n‖) :=
      (norm_nonneg (qErr h 1)).trans
        (Finset.le_sup' (fun n ↦ ‖qErr h n‖) (Finset.mem_Icc.mpr ⟨le_rfl, by have := hN h; omega⟩))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsup_nonneg,
      abs_of_nonneg (pow_nonneg hh.le p)]
    refine Finset.sup'_le _ _ fun n hn ↦ ?_
    obtain ⟨_, hnN⟩ := Finset.mem_Icc.mp hn
    refine (hgron n hnN).trans ?_
    have hnh : 2 * D * (n : ℝ) * h ≤ 2 * D * (T - t0) := by
      have hn_cast : (n : ℝ) ≤ (N h : ℝ) := by exact_mod_cast hnN
      calc
        2 * D * (n : ℝ) * h = (2 * D) * ((n : ℝ) * h) := by ring
        _ ≤ (2 * D) * ((N h : ℝ) * h) := by gcongr
        _ ≤ 2 * D * (T - t0) := by gcongr
    calc
      Bconst * h ^ p * Real.exp (2 * D * (n : ℝ) * h)
          ≤ Bconst * h ^ p * Real.exp (2 * D * (T - t0)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hnh)
          (mul_nonneg hBconst.le (pow_nonneg hh.le p))
      _ = Bconst * Real.exp (2 * D * (T - t0)) * h ^ p := by ring
  exact ⟨hUnifStage, hasUniformConvergence_of_hasUniformStageConvergence qErr N _ hUnifStage⟩

end DiscreteGronwallAndConvergence

end Papers.arxiv_1704_04619
