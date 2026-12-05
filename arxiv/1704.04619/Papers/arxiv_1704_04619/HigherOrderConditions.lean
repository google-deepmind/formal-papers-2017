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

public import Papers.arxiv_1704_04619.OrderConditions
public import Papers.arxiv_1704_04619.Convergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Higher-Order Output Consistency and Convergence (Theorem 3.11)

Formalization of Theorem 3.11 of Anton Tuzov, *Two-step General Linear Methods for Retarded
Functional Differential Equations* (`arXiv:1704.04619v1`), proved under standard Lean axioms.
Theorem 3.5 and Corollaries 3.9–3.10 are packaged alongside Theorems 3.6–3.7 in
`OrderThree.lean` and `OrderFour.lean`.

## Main declarations

- `TSRKMethod.discreteConsistency_of_hasUniformStageOrderCond_and_gamma_one`,
  `TSRKMethod.uniformConsistency_of_hasUniformStageOrderCond_and_gamma`,
  `TSRKMethod.uniformOrder_succ_of_gamma_zero`,
  `TSRKMethod.uniformOrder_succ_consistency_iff`,
  `TSRKMethod.gamma_one_eq_zero_of_discreteConvergence`,
  `TSRKMethod.uniformOrder_succ_convergence_iff`: Theorem 3.11 (output consistency and uniform
  convergence of order $\widetilde{q} + 1$ under uniform stage order $\widetilde{q}$).
-/

@[expose] public section

namespace Papers.arxiv_1704_04619

open Polynomial Asymptotics Filter

section Section3Core

variable {s : ℕ}

namespace TSRKMethod

private lemma localDefect_apply_eq_gammaSum_of_step (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} (_hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {a b t0 K : ℝ} {φInit : HistorySpace r E} {y : ℝ → E}
    (hSol : IsRFDESolution f a b φInit y) (hab : a < b) {q : ℕ}
    (hy : ContDiffOn ℝ (q + 1) y (Set.Icc a b))
    (hK : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin (q + 1) y (Set.Icc a b) z‖ ≤ K)
    {qTilde : ℕ} (hOrder : M.HasUniformStageOrderCond qTilde) (_hq : qTilde ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h : ℝ) (hh : 0 < h) (_hStepBound : ∀ i : Fin (s + 1), M.cExt i * h ≤ r)
        (n : ℕ) (_hnLo : a ≤ t0 + (n : ℝ) * h - h)
        (_hnHi : t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h ≤ b)
        (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((n : ℝ) + M.maxAbsNode) * h)))
        (hyCurr : ContinuousOn y
          (Set.Icc (t0 - r - h) (t0 + (((n + 1 : ℕ) : ℝ) + M.maxAbsNode) * h)))
        (i : Fin (s + 1)) (α : ℝ) (_hα : α ∈ Set.Icc (0 : ℝ) (M.cExt i))
        (hωMem : (α - M.cExt i) * h ∈ Set.Icc (-r) 0),
        ‖h • localDefect M hM f y t0 h hh.le n hyPrev hyCurr
              ⟨(α - M.cExt i) * h, hωMem⟩ i.castSucc +
            ∑ k ∈ Finset.Icc (qTilde + 1) q,
              ((M.gammaStagePoly i k).eval α * h ^ k) •
                iteratedDerivWithin k y (Set.Icc a b) (t0 + (n : ℝ) * h)‖ ≤
          C * h ^ (q + 1) := by
  obtain ⟨C, hC0, hTaylor⟩ :=
    localDefect_taylor_expansion M hM hSol hab (Nat.succ_pos q) hy hK
  refine ⟨C, hC0, fun h hh hStepBound n hnLo hnHi hyPrev hyCurr i α hα hωMem ↦ ?_⟩
  have hT := hTaylor h hh hStepBound n hnLo hnHi hyPrev hyCurr i α hα hωMem
  have hSplit :
      ∑ k ∈ Finset.Icc 1 (q + 1 - 1),
          ((M.gammaStagePoly i k).eval α * h ^ k) •
            iteratedDerivWithin k y (Set.Icc a b) (t0 + (n : ℝ) * h) =
        ∑ k ∈ Finset.Icc (qTilde + 1) q,
          ((M.gammaStagePoly i k).eval α * h ^ k) •
            iteratedDerivWithin k y (Set.Icc a b) (t0 + (n : ℝ) * h) := by
    rw [Nat.add_sub_cancel]
    have hUnion : Finset.Icc 1 q = Finset.Icc 1 qTilde ∪ Finset.Icc (qTilde + 1) q := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hDisj : Disjoint (Finset.Icc 1 qTilde) (Finset.Icc (qTilde + 1) q) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hUnion, Finset.sum_union hDisj]
    have hLow : ∑ k ∈ Finset.Icc 1 qTilde,
        ((M.gammaStagePoly i k).eval α * h ^ k) •
          iteratedDerivWithin k y (Set.Icc a b) (t0 + (n : ℝ) * h) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 := (M.hasUniformStageOrderCond_iff_ext qTilde).mp hOrder k hk i α hα
      simp [hk0]
    rw [hLow, zero_add]
  rwa [hSplit] at hT

/-- Under `HasUniformStageOrderCond qTilde`, if $\Gamma_{\widetilde{q}+1}(1) = 0$, then for
every $C^{\widetilde{q}+2}$ RFDE solution $y$, the TSRK method achieves discrete output
consistency of order $\widetilde{q} + 1$. -/
theorem discreteConsistency_of_hasUniformStageOrderCond_and_gamma_one (M : TSRKMethod s)
    (hM : M.IsBasicValid) {qTilde : ℕ} (hOrder : M.HasUniformStageOrderCond qTilde)
    (hGamma1 : (M.gammaPoly (qTilde + 1)).eval 1 = 0)
    {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {a b t0 : ℝ} {φInit : HistorySpace r E} {y : ℝ → E}
    (hSol : IsRFDESolution f a b φInit y) (hab : a < b)
    (hy : ContDiffOn ℝ (qTilde + 2) y (Set.Icc a b))
    {K : ℝ} (hK : ∀ z ∈ Set.Icc a b,
      ‖iteratedDerivWithin (qTilde + 2) y (Set.Icc a b) z‖ ≤ K)
    (N : ℝ → ℕ) (hN : ∀ h, 2 ≤ N h)
    (hMesh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      a ≤ t0 - h ∧ t0 - r - h ∈ Set.Icc a b ∧ M.maxAbsNode * h ≤ r ∧
        t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b)
    (dErr : ℝ → ℕ → StageHistorySpace s r E)
    (hdErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ n ∈ Finset.Icc 1 (N h - 1),
        ∃ (hh : 0 < h)
          (hyPrev : ContinuousOn y
            (Set.Icc (t0 - r - h) (t0 + (((n - 1 : ℕ) : ℝ) + M.maxAbsNode) * h)))
          (hyCurr : ContinuousOn y
            (Set.Icc (t0 - r - h) (t0 + (((n - 1 + 1 : ℕ) : ℝ) + M.maxAbsNode) * h))),
          dErr h n = localDefect M hM f y t0 h hh.le (n - 1) hyPrev hyCurr) :
    HasDiscreteConsistency hr.le dErr N hN (qTilde + 1) := by
  have hy' : ContDiffOn ℝ ((qTilde + 1) + 1) y (Set.Icc a b) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hy
  have hK' : ∀ z ∈ Set.Icc a b,
      ‖iteratedDerivWithin ((qTilde + 1) + 1) y (Set.Icc a b) z‖ ≤ K := by
    intro z hz; simpa only [add_assoc, one_add_one_eq_two] using hK z hz
  obtain ⟨C, hC0, hT⟩ := localDefect_apply_eq_gammaSum_of_step M hM hr hSol hab
    hy' hK' hOrder (Nat.le_succ qTilde)
  rw [hasDiscreteConsistency_def, Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
  refine (hSelf.and (hMesh.and hdErr)).mono fun h ⟨hh, ⟨haLo, _, hMaxR, hbHi⟩, hdAt⟩ ↦ ?_
  have hStepBound : ∀ i : Fin (s + 1), M.cExt i * h ≤ r := fun i ↦ by
    have hci : M.cExt i ≤ M.maxAbsNode := (abs_le.mp (M.abs_cExt_le_maxAbsNode i)).2
    nlinarith
  have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
  have hSupLe : Finset.sup' (Finset.Icc 1 (N h - 1))
      (Finset.nonempty_Icc.mpr (by have := hN h; omega))
      (fun n ↦ ‖dErr h n ⟨0, h0r⟩ (Fin.last s).castSucc‖) ≤ C * h ^ (qTilde + 1) := by
    rw [Finset.sup'_le_iff]
    intro n hn
    obtain ⟨hh', hyPrev, hyCurr, hdEq⟩ := hdAt n hn
    rw [hdEq]
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N h - 1 := (Finset.mem_Icc.mp hn).2
    have hnSub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
    have hnCast : (((n - 1 : ℕ) + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hnSub
    have hnLo : a ≤ t0 + ((n - 1 : ℕ) : ℝ) * h - h := by
      have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hnHi : t0 + ((((n - 1 : ℕ) + 1 : ℕ) : ℝ) + M.maxAbsNode) * h ≤ b := by
      rw [hnCast]
      have : (n : ℝ) ≤ (N h : ℝ) := by exact_mod_cast (by omega : n ≤ N h)
      nlinarith
    have hα : (1 : ℝ) ∈ Set.Icc (0 : ℝ) (M.cExt (Fin.last s)) := by simp
    have hω : (1 - M.cExt (Fin.last s)) * h = 0 := by simp
    have hEst := hT h hh hStepBound (n - 1) hnLo hnHi hyPrev hyCurr (Fin.last s) 1 hα
      (by rw [hω]; exact h0r)
    have hSum0 : ∑ k ∈ Finset.Icc (qTilde + 1) (qTilde + 1),
        ((M.gammaStagePoly (Fin.last s) k).eval 1 * h ^ k) •
          iteratedDerivWithin k y (Set.Icc a b) (t0 + ((n - 1 : ℕ) : ℝ) * h) = 0 := by
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have hG : (M.gammaStagePoly (Fin.last s) (qTilde + 1)).eval 1 = 0 := hGamma1
      simp [hG]
    have hSub0 : (⟨(1 - M.cExt (Fin.last s)) * h, by rw [hω]; exact h0r⟩ : Set.Icc (-r) 0) =
        ⟨0, h0r⟩ := Subtype.ext hω
    rw [hSum0, add_zero, hSub0, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hEst
    have hPow : C * h ^ ((qTilde + 1) + 1) = h * (C * h ^ (qTilde + 1)) := by ring
    rw [hPow] at hEst
    exact le_of_mul_le_mul_left hEst hh
  have hSupNn : 0 ≤ Finset.sup' (Finset.Icc 1 (N h - 1))
      (Finset.nonempty_Icc.mpr (by have := hN h; omega))
      (fun n ↦ ‖dErr h n ⟨0, h0r⟩ (Fin.last s).castSucc‖) :=
    (norm_nonneg _).trans (Finset.le_sup'
      (fun n ↦ ‖dErr h n ⟨0, h0r⟩ (Fin.last s).castSucc‖)
      (Finset.left_mem_Icc.mpr (by have := hN h; omega)))
  rw [Real.norm_eq_abs, abs_of_nonneg hSupNn,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.le _)]
  exact hSupLe

/-- **Theorem 3.11 (output consistency sufficiency)**: If `M` has uniform stage order
$\widetilde{q}$ and $\Gamma_{\widetilde{q}+1}(\alpha) = 0$ for all $\alpha \in [0, 1]$, then
for every $C^{\widetilde{q}+2}$ RFDE solution $y$, `M` has uniform consistency of order
$\widetilde{q} + 1$. -/
theorem uniformConsistency_of_hasUniformStageOrderCond_and_gamma (M : TSRKMethod s)
    (hM : M.IsBasicValid) {qTilde : ℕ} (hOrder : M.HasUniformStageOrderCond qTilde)
    (hGamma : ∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly (qTilde + 1)).eval α = 0)
    {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {a b t0 : ℝ} {φInit : HistorySpace r E} {y : ℝ → E}
    (hSol : IsRFDESolution f a b φInit y) (hab : a < b)
    (hy : ContDiffOn ℝ (qTilde + 2) y (Set.Icc a b))
    {K : ℝ} (hK : ∀ z ∈ Set.Icc a b,
      ‖iteratedDerivWithin (qTilde + 2) y (Set.Icc a b) z‖ ≤ K)
    (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h)
    (hMesh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      a ≤ t0 - h ∧ t0 - r - h ∈ Set.Icc a b ∧ M.maxAbsNode * h ≤ r ∧
        t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b)
    (dErr : ℝ → ℕ → StageHistorySpace s r E)
    (hdErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      ∀ n ∈ Finset.Icc 1 (N h),
        ∃ (hh : 0 < h)
          (hyPrev : ContinuousOn y
            (Set.Icc (t0 - r - h) (t0 + (((n - 1 : ℕ) : ℝ) + M.maxAbsNode) * h)))
          (hyCurr : ContinuousOn y
            (Set.Icc (t0 - r - h) (t0 + (((n - 1 + 1 : ℕ) : ℝ) + M.maxAbsNode) * h))),
          dErr h n = localDefect M hM f y t0 h hh.le (n - 1) hyPrev hyCurr) :
    HasUniformConsistency dErr N hN (qTilde + 1) := by
  have hy' : ContDiffOn ℝ ((qTilde + 1) + 1) y (Set.Icc a b) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hy
  have hK' : ∀ z ∈ Set.Icc a b,
      ‖iteratedDerivWithin ((qTilde + 1) + 1) y (Set.Icc a b) z‖ ≤ K := by
    intro z hz; simpa only [add_assoc, one_add_one_eq_two] using hK z hz
  obtain ⟨C, hC0, hT⟩ := localDefect_apply_eq_gammaSum_of_step M hM hr hSol hab
    hy' hK' hOrder (Nat.le_succ qTilde)
  rw [hasUniformConsistency_def, Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
  refine (hSelf.and (hMesh.and hdErr)).mono fun h ⟨hh, ⟨haLo, _, hMaxR, hbHi⟩, hdAt⟩ ↦ ?_
  have hStepBound : ∀ i : Fin (s + 1), M.cExt i * h ≤ r := fun i ↦ by
    have hci : M.cExt i ≤ M.maxAbsNode := (abs_le.mp (M.abs_cExt_le_maxAbsNode i)).2
    nlinarith
  have hSupLe : Finset.sup' (Finset.Icc 1 (N h)) (Finset.nonempty_Icc.mpr (hN h))
      (fun n ↦ ‖stageComponent (dErr h n) (Fin.last s).castSucc‖) ≤ C * h ^ (qTilde + 1) := by
    rw [Finset.sup'_le_iff]
    intro n hn
    obtain ⟨hh', hyPrev, hyCurr, hdEq⟩ := hdAt n hn
    rw [hdEq]
    refine norm_historySpace_le _ (mul_nonneg hC0 (pow_nonneg hh.le _)) fun ω ↦ ?_
    rw [stageComponent_apply, localDefect_apply]
    by_cases hωGe : -M.cExt (Fin.last s) * h ≤ ω.1
    · set α : ℝ := ω.1 / h + 1
      have hα : α ∈ Set.Icc (0 : ℝ) (M.cExt (Fin.last s)) := by
        rw [cExt_last]
        have hGe' : -1 * h ≤ ω.1 := by simpa only [cExt_last] using hωGe
        refine ⟨?_, ?_⟩
        · have h1 : -1 ≤ ω.1 / h := (le_div_iff₀ hh).mpr (by linarith)
          linarith
        · have h2 : ω.1 / h ≤ 0 := (div_le_iff₀ hh).mpr (by linarith [ω.2.2])
          linarith
      have hωEq : (α - M.cExt (Fin.last s)) * h = ω.1 := by
        rw [cExt_last]; dsimp only [α]; field_simp [hh.ne']; ring
      have hωMem : (α - M.cExt (Fin.last s)) * h ∈ Set.Icc (-r) 0 := by
        rw [hωEq]; exact ω.2
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N h := (Finset.mem_Icc.mp hn).2
      have hnCast : (((n - 1 : ℕ) + 1 : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hn1
      have hnLo : a ≤ t0 + ((n - 1 : ℕ) : ℝ) * h - h := by
        have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hnHi : t0 + ((((n - 1 : ℕ) + 1 : ℕ) : ℝ) + M.maxAbsNode) * h ≤ b := by
        rw [hnCast]
        have : (n : ℝ) ≤ (N h : ℝ) := Nat.cast_le.mpr hnN
        nlinarith
      have hEst := hT h hh hStepBound (n - 1) hnLo hnHi hyPrev hyCurr (Fin.last s) α hα hωMem
      have hSum0 : ∑ k ∈ Finset.Icc (qTilde + 1) (qTilde + 1),
          ((M.gammaStagePoly (Fin.last s) k).eval α * h ^ k) •
            iteratedDerivWithin k y (Set.Icc a b) (t0 + ((n - 1 : ℕ) : ℝ) * h) = 0 := by
        simp only [Finset.Icc_self, Finset.sum_singleton]
        rw [cExt_last] at hα
        have hG := hGamma α hα
        change ((M.gammaPoly (qTilde + 1)).eval α * h ^ (qTilde + 1)) •
          iteratedDerivWithin (qTilde + 1) y (Set.Icc a b) (t0 + ((n - 1 : ℕ) : ℝ) * h) = 0
        simp [hG]
      have hωSub : (⟨(α - M.cExt (Fin.last s)) * h, hωMem⟩ : Set.Icc (-r) 0) = ω :=
        Subtype.ext hωEq
      rw [hSum0, add_zero, hωSub, norm_smul, Real.norm_eq_abs, abs_of_pos hh,
        localDefect_apply] at hEst
      have hPow : C * h ^ ((qTilde + 1) + 1) = h * (C * h ^ (qTilde + 1)) := by ring
      rw [hPow] at hEst
      exact le_of_mul_le_mul_left hEst hh
    · push Not at hωGe
      rw [localDefectFun_apply_castSucc_of_lt M f _ h _ _ ω (Fin.last s) hωGe, norm_zero]
      exact mul_nonneg hC0 (pow_nonneg hh.le _)
  have hSupNn : 0 ≤ Finset.sup' (Finset.Icc 1 (N h)) (Finset.nonempty_Icc.mpr (hN h))
      (fun n ↦ ‖stageComponent (dErr h n) (Fin.last s).castSucc‖) :=
    (norm_nonneg _).trans (Finset.le_sup'
      (fun n ↦ ‖stageComponent (dErr h n) (Fin.last s).castSucc‖)
      (Finset.left_mem_Icc.mpr (hN h)))
  rw [Real.norm_eq_abs, abs_of_nonneg hSupNn,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.le _)]
  exact hSupLe

/-- **Theorem 3.11 (uniform convergence sufficiency)**: Under zero-stability, exact starting
error $\vvvert q^{[0]} \vvvert = O(h^{\widetilde{q}+1})$, uniform stage order $\widetilde{q}$, and
$\Gamma_{\widetilde{q}+1}(1) = 0$ (which in particular holds whenever $\Gamma_{\widetilde{q}+1} = 0$
on $[0, 1]$), the TSRK method attains uniform stage convergence and uniform convergence of order
$\widetilde{q} + 1$. -/
theorem uniformOrder_succ_of_gamma_zero (M : TSRKMethod s) (hM : M.IsBasicValid)
    {qTilde : ℕ} (hOrder : M.HasUniformStageOrderCond qTilde)
    (hGamma1 : (M.gammaPoly (qTilde + 1)).eval 1 = 0)
    {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L : ℝ} (hf : IsRFDELipschitz f L) (hZero : M.IsZeroStable)
    {a b t0 T : ℝ} (ht0T : t0 ≤ T) {φInit : HistorySpace r E} {y : ℝ → E}
    (hSol : IsRFDESolution f a b φInit y) (hab : a < b)
    (hySmooth : ContDiffOn ℝ (qTilde + 2) y (Set.Icc a b))
    {K : ℝ} (hK : ∀ z ∈ Set.Icc a b,
      ‖iteratedDerivWithin (qTilde + 2) y (Set.Icc a b) z‖ ≤ K)
    {N : ℝ → ℕ} (hN : ∀ h, 2 ≤ N h)
    (hNh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (N h : ℝ) * h ≤ T - t0)
    (hMesh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      a ≤ t0 - h ∧ t0 - r - h ∈ Set.Icc a b ∧ M.maxAbsNode * h ≤ r ∧
        t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b)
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
    (hStart : (fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ (qTilde + 1))) :
    HasUniformStageConvergence qErr N (fun h ↦ by have := hN h; omega) (qTilde + 1) ∧
      HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) (qTilde + 1) := by
  have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
  have hyEv : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (k : ℕ), k ≤ N h →
      ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)) :=
    (hSelf.and hMesh).mono fun h ⟨hh, _, ht0rh, _, hbHi⟩ k hk ↦
      hSol.1.mono fun x hx ↦ ⟨by linarith [hr.le, ht0rh.1, hx.1], hx.2.trans (by
        have hkn : (k : ℝ) ≤ (N h : ℝ) := Nat.cast_le.mpr hk
        nlinarith [hh.le])⟩
  have hdErr' : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ n ∈ Finset.Icc 1 (N h),
      ∃ (hh : 0 < h)
        (hyPrev : ContinuousOn y
          (Set.Icc (t0 - r - h) (t0 + (((n - 1 : ℕ) : ℝ) + M.maxAbsNode) * h)))
        (hyCurr : ContinuousOn y
          (Set.Icc (t0 - r - h) (t0 + (((n - 1 + 1 : ℕ) : ℝ) + M.maxAbsNode) * h))),
        dErr h n = localDefect M hM f y t0 h hh.le (n - 1) hyPrev hyCurr := by
    refine (hSelf.and hdErr).mono fun h ⟨hh, hd⟩ n hn ↦ ?_
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hnSub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
    have hlt : n - 1 < N h := by omega
    obtain ⟨hyPrev, hyCurr, hdEq⟩ := hd hh (n - 1) hlt
    exact ⟨hh, hyPrev, by simpa only [hnSub] using hyCurr, by simpa only [hnSub] using hdEq⟩
  have hUnifStage : HasUniformStageConsistency dErr N
      (fun h ↦ by have := hN h; omega) (qTilde + 1 - 1) := by
    have hySub : ContDiffOn ℝ (qTilde + 1) y (Set.Icc a b) :=
      hySmooth.of_le (by exact_mod_cast Nat.le_succ (qTilde + 1))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hySmooth.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.le_succ (qTilde + 1))
        (uniqueDiffOn_Icc hab)))
    rw [Nat.add_sub_cancel]
    exact M.uniformStageConsistency_of_hasUniformStageOrderCond hM hOrder hr hSol hab hySub
      (K := B) (fun z hz ↦ hB z hz) N _ hMesh dErr hdErr'
  have hDiscOut : HasDiscreteConsistency hr.le dErr N hN (qTilde + 1) :=
    M.discreteConsistency_of_hasUniformStageOrderCond_and_gamma_one hM hOrder hGamma1 hr
      hSol hab hySmooth hK N hN hMesh dErr (hdErr'.mono fun h hd n hn ↦ by
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
        exact hd n (Finset.mem_Icc.mpr ⟨hn1, by omega⟩))
  exact M.uniform_output_convergence_of_zeroStable hM hr.le hf hZero ht0T hN hNh hyEv z hSteps
    (Nat.succ_pos qTilde) qErr hqErr dErr hdErr hStart hUnifStage hDiscOut

private lemma contDiff_monomial (m : ℕ) : ContDiff ℝ ⊤ (fun t : ℝ ↦ t ^ m) :=
  ContDiff.pow (contDiff_id : ContDiff ℝ ⊤ (fun t : ℝ ↦ t)) m

private lemma iteratedDeriv_monomial_top (m k : ℕ) (hk : m < k) (z : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ m) z = 0 := by
  have h1 : iteratedDeriv k (fun t : ℝ ↦ t ^ m) z = (m.descFactorial k : ℝ) * z ^ (m - k) := by
    simp
  have h2 : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hk
  rw [h1, h2]
  simp

private lemma iteratedDeriv_monomial_self (m : ℕ) (z : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ m) z = (m.factorial : ℝ) := by
  have h1 : iteratedDeriv m (fun t : ℝ ↦ t ^ m) z = (m.descFactorial m : ℝ) * z ^ (m - m) := by
    simp
  rw [h1, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]

/-- **Theorem 3.11 (output consistency equivalence)**: Under uniform stage order $\widetilde{q}$,
the method has uniform consistency of order $\widetilde{q} + 1$ (on scalar polynomial test
equations) if and only if $\Gamma_{\widetilde{q}+1}(\alpha) = 0$ for all $\alpha \in [0, 1]$. -/
theorem uniformOrder_succ_consistency_iff (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} (hr : 0 < r) (qTilde : ℕ) (hOrder : M.HasUniformStageOrderCond qTilde) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly (qTilde + 1)).eval α = 0) ↔
      (let m := qTilde + 1
      let y : ℝ → ℝ := fun t ↦ t ^ m
      let f : ℝ → HistorySpace r ℝ → ℝ := fun t _ ↦ (m : ℝ) * t ^ (m - 1)
      let N : ℝ → ℕ := fun _ ↦ 1
      let dErr : ℝ → ℕ → StageHistorySpace s r ℝ := fun h _ ↦
        if hh : 0 ≤ h then
          localDefect M hM f y 0 h hh 0
            (Continuous.continuousOn (by fun_prop))
            (Continuous.continuousOn (by fun_prop))
        else 0
      HasUniformConsistency dErr N (fun _ ↦ le_rfl) m) := by
  constructor
  · intro hGamma
    dsimp only
    let m := qTilde + 1
    let y : ℝ → ℝ := fun t ↦ t ^ m
    let f : ℝ → HistorySpace r ℝ → ℝ := fun t _ ↦ (m : ℝ) * t ^ (m - 1)
    let φ0 : HistorySpace r ℝ := ⟨fun θ ↦ (-2 * r + θ.1) ^ m, by fun_prop⟩
    have hySmooth : ContDiff ℝ ⊤ y := contDiff_monomial m
    have hSol : IsRFDESolution f (-2 * r) (M.maxAbsNode + 1) φ0 y := by
      refine ⟨Continuous.continuousOn (by fun_prop), fun θ ↦ rfl, fun t _ ↦ ?_⟩
      convert (hasDerivAt_pow m t).hasDerivWithinAt using 1
    have hyCont : ContDiffOn ℝ (qTilde + 2) y (Set.Icc (-2 * r) (M.maxAbsNode + 1)) :=
      (hySmooth.of_le le_top).contDiffOn
    have hK : ∀ z ∈ Set.Icc (-2 * r) (M.maxAbsNode + 1),
        ‖iteratedDerivWithin (qTilde + 2) y (Set.Icc (-2 * r) (M.maxAbsNode + 1)) z‖ ≤ 1 := by
      intro z hz
      have hU :=
        uniqueDiffOn_Icc (by linarith [M.one_le_maxAbsNode] : (-2 * r : ℝ) < M.maxAbsNode + 1)
      rw [iteratedDerivWithin_eq_iteratedDeriv hU (hySmooth.of_le le_top).contDiffAt hz,
        iteratedDeriv_monomial_top m (qTilde + 2) (by omega) z]
      norm_num
    refine M.uniformConsistency_of_hasUniformStageOrderCond_and_gamma hM hOrder hGamma hr hSol
      (t0 := 0) (by linarith [M.one_le_maxAbsNode]) hyCont hK (fun _ ↦ 1) (fun _ ↦ le_rfl) ?_ _ ?_
    · have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
      have hEvMax : ∀ᶠ h : ℝ in nhds 0, M.maxAbsNode * h ≤ r :=
        (continuous_const.mul continuous_id).continuousAt.eventually
          (Iic_mem_nhds (by linarith : M.maxAbsNode * 0 < r))
      have hEvHi : ∀ᶠ h : ℝ in nhds 0, (1 + M.maxAbsNode) * h ≤ M.maxAbsNode + 1 :=
        (continuous_const.mul continuous_id).continuousAt.eventually
          (Iic_mem_nhds
            (by linarith [M.one_le_maxAbsNode] : (1 + M.maxAbsNode) * 0 < M.maxAbsNode + 1))
      have hEvR : ∀ᶠ h : ℝ in nhds 0, h ≤ r :=
        continuous_id.continuousAt.eventually (Iic_mem_nhds hr)
      have hEvAll : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
          0 < h ∧ M.maxAbsNode * h ≤ r ∧ (1 + M.maxAbsNode) * h ≤ M.maxAbsNode + 1 ∧ h ≤ r :=
        hSelf.and (((hEvMax.and (hEvHi.and hEvR))).filter_mono nhdsWithin_le_nhds)
      refine hEvAll.mono fun h ⟨hh, hMax, hHi, hhR⟩ ↦ ?_
      refine ⟨by linarith, ⟨by linarith, by linarith [M.one_le_maxAbsNode]⟩, hMax, ?_⟩
      simpa using hHi
    · have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
      refine hSelf.mono fun h hh n hn ↦ ?_
      have hn1 : n = 1 := by have := Finset.mem_Icc.mp hn; omega
      subst hn1
      refine ⟨hh, Continuous.continuousOn (by fun_prop), Continuous.continuousOn (by fun_prop), ?_⟩
      dsimp only [y, f, m]
      simp [hh.le]
  · intro hUnif α hα
    dsimp only at hUnif
    let m := qTilde + 1
    let y : ℝ → ℝ := fun t ↦ t ^ m
    let f : ℝ → HistorySpace r ℝ → ℝ := fun t _ ↦ (m : ℝ) * t ^ (m - 1)
    let φ0 : HistorySpace r ℝ := ⟨fun θ ↦ (-r + θ.1) ^ m, by fun_prop⟩
    have hySmooth : ContDiff ℝ ⊤ y := contDiff_monomial m
    have hSol : IsRFDESolution f (-r) (M.maxAbsNode + 1) φ0 y := by
      refine ⟨Continuous.continuousOn (by fun_prop), fun θ ↦ rfl, fun t _ ↦ ?_⟩
      convert (hasDerivAt_pow m t).hasDerivWithinAt using 1
    have hyCont : ContDiffOn ℝ (m + 1) y (Set.Icc (-r) (M.maxAbsNode + 1)) :=
      (hySmooth.of_le le_top).contDiffOn
    have hZero : ∀ z ∈ Set.Icc (-r) (M.maxAbsNode + 1),
        iteratedDerivWithin (m + 1) y (Set.Icc (-r) (M.maxAbsNode + 1)) z = 0 := by
      intro z hz
      have hU :=
        uniqueDiffOn_Icc (by linarith [M.one_le_maxAbsNode] : (-r : ℝ) < M.maxAbsNode + 1)
      rw [iteratedDerivWithin_eq_iteratedDeriv hU (hySmooth.of_le le_top).contDiffAt hz,
        iteratedDeriv_monomial_top m (m + 1) (Nat.lt_succ_self m) z]
    rw [hasUniformConsistency_def, Asymptotics.isBigO_iff] at hUnif
    obtain ⟨C, hC⟩ := hUnif
    by_contra hNe
    set gVal : ℝ := |(M.gammaPoly m).eval α| * ((m.factorial : ℕ) : ℝ)
    have hgPos : 0 < gVal := mul_pos (abs_pos.mpr hNe) (Nat.cast_pos.mpr (Nat.factorial_pos m))
    have hSmall : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
        0 < h ∧ h ≤ r ∧ M.maxAbsNode * h ≤ r ∧ (1 + M.maxAbsNode) * h ≤ M.maxAbsNode + 1 ∧
          C * h < gVal := by
      have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
      have hEvR : ∀ᶠ h : ℝ in nhds 0, h ≤ r :=
        continuous_id.continuousAt.eventually (Iic_mem_nhds hr)
      have hEvMax : ∀ᶠ h : ℝ in nhds 0, M.maxAbsNode * h ≤ r :=
        (continuous_const.mul continuous_id).continuousAt.eventually
          (Iic_mem_nhds (by linarith : M.maxAbsNode * 0 < r))
      have hEvHi : ∀ᶠ h : ℝ in nhds 0, (1 + M.maxAbsNode) * h ≤ M.maxAbsNode + 1 :=
        (continuous_const.mul continuous_id).continuousAt.eventually
          (Iic_mem_nhds
            (by linarith [M.one_le_maxAbsNode] : (1 + M.maxAbsNode) * 0 < M.maxAbsNode + 1))
      have hEvCmp : ∀ᶠ h : ℝ in nhds 0, C * h < gVal :=
        (continuous_const.mul continuous_id).continuousAt.eventually
          (Iio_mem_nhds (by simpa using hgPos))
      exact hSelf.and
        ((hEvR.and (hEvMax.and (hEvHi.and hEvCmp))).filter_mono nhdsWithin_le_nhds)
    obtain ⟨h, ⟨hh0, hhR, hMaxR, hHiB, hCmp⟩, hBnd⟩ := (hSmall.and hC).exists
    have hStepBound : ∀ j : Fin (s + 1), M.cExt j * h ≤ r := fun j ↦ by
      have hcj : M.cExt j ≤ M.maxAbsNode := (abs_le.mp (M.abs_cExt_le_maxAbsNode j)).2
      nlinarith
    have hωEq : (α - 1) * h ∈ Set.Icc (-r) 0 := ⟨by nlinarith [hα.1], by nlinarith [hα.2]⟩
    have hQuad := localDefect_apply_eq_quadDefect M hM (a := -r) (b := M.maxAbsNode + 1)
      (t0 := 0) hSol
      (by linarith [M.one_le_maxAbsNode] : (-r : ℝ) < M.maxAbsNode + 1) hh0 hStepBound 0
      (by simp [hhR]) (by simpa using hHiB)
      (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) (Fin.last s) (by simpa using hα)
      (by simpa using hωEq)
    simp only [Nat.cast_zero, zero_mul, add_zero] at hQuad
    have hExact := M.quadDefect_eq_neg_sum_of_iteratedDeriv_eq_zero
      (a := -r) (b := M.maxAbsNode + 1) (tPrev := 0) (h := h) (α := α)
      (Nat.succ_pos m) hh0.le hyCont
      ⟨by linarith, by linarith [M.one_le_maxAbsNode]⟩
      ⟨by linarith, by linarith [M.one_le_maxAbsNode]⟩
      (fun j ↦ by
        have hcj0 : 0 ≤ M.c j := hM.1 j
        have hcj : M.c j ≤ M.maxAbsNode := by
          simpa using (abs_le.mp (M.abs_cExt_le_maxAbsNode j.castSucc)).2
        exact ⟨by nlinarith, by nlinarith [M.one_le_maxAbsNode]⟩)
      (fun j ↦ by
        have hcj0 : 0 ≤ M.c j := hM.1 j
        have hcj : M.c j ≤ M.maxAbsNode := by
          simpa using (abs_le.mp (M.abs_cExt_le_maxAbsNode j.castSucc)).2
        exact ⟨by nlinarith, by nlinarith [M.one_le_maxAbsNode]⟩)
      (Fin.last s) ⟨by nlinarith [hα.1], by nlinarith [hα.2, M.one_le_maxAbsNode]⟩ hZero
    rw [hExact, Nat.succ_sub_one] at hQuad
    have hSplit : Finset.Icc 1 m = Finset.Icc 1 qTilde ∪ {m} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hSumEq :
        -∑ k ∈ Finset.Icc 1 m,
          ((M.gammaStagePoly (Fin.last s) k).eval α * h ^ k) •
            iteratedDerivWithin k y (Set.Icc (-r) (M.maxAbsNode + 1)) 0 =
        -((M.gammaPoly m).eval α * h ^ m * (m.factorial : ℝ)) := by
      rw [hSplit, Finset.sum_union (by simp; omega), Finset.sum_singleton]
      have hLow : ∑ k ∈ Finset.Icc 1 qTilde,
          ((M.gammaStagePoly (Fin.last s) k).eval α * h ^ k) •
            iteratedDerivWithin k y (Set.Icc (-r) (M.maxAbsNode + 1)) 0 = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk0 := (hOrder k hk).1 α hα
        change ((M.gammaPoly k).eval α * h ^ k) •
          iteratedDerivWithin k y (Set.Icc (-r) (M.maxAbsNode + 1)) 0 = 0
        simp [hk0]
      rw [hLow, zero_add]
      have hU := uniqueDiffOn_Icc (by linarith [M.one_le_maxAbsNode] : (-r : ℝ) < M.maxAbsNode + 1)
      have hDerivM :
          iteratedDerivWithin m y (Set.Icc (-r) (M.maxAbsNode + 1)) 0 = (m.factorial : ℝ) := by
        rw [iteratedDerivWithin_eq_iteratedDeriv hU (hySmooth.of_le le_top).contDiffAt
          ⟨by linarith, by linarith [M.one_le_maxAbsNode]⟩, iteratedDeriv_monomial_self m 0]
      change -(((M.gammaPoly m).eval α * h ^ m) •
        iteratedDerivWithin m y (Set.Icc (-r) (M.maxAbsNode + 1)) 0) = _
      rw [hDerivM, smul_eq_mul]
    rw [hSumEq] at hQuad
    have hNormEq : ‖localDefect M hM f y 0 h hh0.le 0
        (Continuous.continuousOn (by fun_prop))
        (Continuous.continuousOn (by fun_prop)) ⟨(α - 1) * h, hωEq⟩
        (Fin.last s).castSucc‖ = gVal * h ^ (m - 1) := by
      have hStep : h * ‖localDefect M hM f y 0 h hh0.le 0
          (Continuous.continuousOn (by fun_prop))
          (Continuous.continuousOn (by fun_prop)) ⟨(α - 1) * h, hωEq⟩
          (Fin.last s).castSucc‖ = h * (gVal * h ^ (m - 1)) := by
        have hN1 := congrArg norm hQuad
        simp only [cExt_last] at hN1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0, Real.norm_eq_abs, norm_neg,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos hh0, Nat.abs_cast] at hN1
        refine hN1.trans ?_
        have hmPow : h ^ m = h * h ^ (m - 1) := by
          dsimp only [m]; rw [Nat.add_sub_cancel, pow_succ']
        dsimp only [gVal]; rw [hmPow]; ring
      exact mul_left_cancel₀ hh0.ne' hStep
    have hBound1 := hBnd
    simp only [Finset.Icc_self, Finset.sup'_singleton, hh0.le, ↓reduceDIte, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] at hBound1
    rw [abs_of_pos (pow_pos hh0 m)] at hBound1
    have hLeSup := norm_apply_le_historySpace
      (stageComponent (localDefect M hM f y 0 h hh0.le 0
        (Continuous.continuousOn (by fun_prop))
        (Continuous.continuousOn (by fun_prop))) (Fin.last s).castSucc)
      ⟨(α - 1) * h, hωEq⟩
    rw [stageComponent_apply, hNormEq] at hLeSup
    have hQPow : h ^ m = h * h ^ (m - 1) := by
      dsimp only [m]; rw [Nat.add_sub_cancel, pow_succ']
    rw [hQPow] at hBound1
    have hSub : (C * h) * h ^ (m - 1) = C * (h * h ^ (m - 1)) := by ring
    rw [← hSub] at hBound1
    have hFinal : gVal * h ^ (m - 1) ≤ (C * h) * h ^ (m - 1) := hLeSup.trans hBound1
    have hCancel := le_of_mul_le_mul_right hFinal (pow_pos hh0 (m - 1))
    linarith

private noncomputable def exactStepAux (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    (hr : 0 ≤ r) (f : ℝ → HistorySpace r ℝ → ℝ) (t0 h : ℝ) (hh : 0 ≤ h)
    (y : ℝ → ℝ) (hy : Continuous y) : ℕ → StageHistorySpace s r ℝ
  | 0 => exactStageSeq M hM y t0 h hh 0 hy.continuousOn
  | n + 1 =>
    let zPrev := exactStepAux M hM hr f t0 h hh y hy n
    let z0Pt : Set.Icc (-r) 0 := ⟨0, ⟨by linarith, le_rfl⟩⟩
    let zLast : ℝ := zPrev z0Pt (Fin.last s).castSucc
    let phiPrev := M.stageRHS f (t0 + (n : ℝ) * h) h (stageComponent zPrev)
    let phiCurr := M.stageRHS f (t0 + (n : ℝ) * h + h) h (stageComponent zPrev)
    let stepBranch : Set.Icc (-r) 0 → Fin (s + 1) → ℝ := fun ω i ↦
      if -M.cExt i * h ≤ ω.1 then
        (matVecMul (M.matM h ω.1) (zPrev z0Pt) +
          h • matVecMul (M.matATilde h ω.1) phiPrev +
          h • matVecMul (M.matA h ω.1) phiCurr) i.castSucc
      else
        zPrev ⟨min 0 (ω.1 + M.cExt i * h),
          ⟨by have := mul_nonneg (M.cExt_nonneg hM i) hh
              exact le_min (by linarith) (by linarith [ω.2.1]),
           min_le_left _ _⟩⟩ (Fin.last s).castSucc
    { toFun := fun ω ↦
        if hh0 : h = 0 then zPrev ω
        else Fin.lastCases zLast (stepBranch ω)
      continuous_toFun := by
        by_cases hh0 : h = 0
        · simp only [hh0, ↓reduceDIte]
          exact zPrev.continuous
        · simp only [hh0, ↓reduceDIte]
          have hComp : ∀ i : Fin (s + 1), Continuous (fun ω : Set.Icc (-r) 0 ↦ stepBranch ω i) := by
            intro i
            dsimp only [stepBranch]
            refine Continuous.if_le ?_ ?_ continuous_const continuous_subtype_val ?_
            · have hMCont : Continuous (fun ω : Set.Icc (-r) 0 ↦
                  matVecMul (M.matM h ω.1) (zPrev z0Pt) i.castSucc) := by
                simp only [matVecMul_matM_castSucc]
                have hu : Continuous (fun ω : Set.Icc (-r) 0 ↦ M.uShiftedExt h i ω.1) :=
                  (M.continuous_uShiftedExt hM hh0 i).comp continuous_subtype_val
                exact ((continuous_const.sub hu).smul continuous_const).add
                  (hu.smul continuous_const)
              have hATCont : Continuous (fun ω : Set.Icc (-r) 0 ↦
                  (h • matVecMul (M.matATilde h ω.1) phiPrev) i.castSucc) := by
                simp only [Pi.smul_apply, matVecMul_matATilde_castSucc, smul_eq_mul]
                refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_)
                have haT : Continuous (fun ω : Set.Icc (-r) 0 ↦ M.aTildeShiftedExt h i k ω.1) :=
                  (M.continuous_aTildeShiftedExt hM hh0 i k).comp continuous_subtype_val
                exact haT.mul continuous_const
              have hACont : Continuous (fun ω : Set.Icc (-r) 0 ↦
                  (h • matVecMul (M.matA h ω.1) phiCurr) i.castSucc) := by
                simp only [Pi.smul_apply, matVecMul_matA_castSucc, smul_eq_mul]
                refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_)
                have haC : Continuous (fun ω : Set.Icc (-r) 0 ↦ M.aShiftedExt h i k ω.1) :=
                  (M.continuous_aShiftedExt hM hh0 i k).comp continuous_subtype_val
                exact haC.mul continuous_const
              exact (hMCont.add hATCont).add hACont
            · refine ((continuous_apply (Fin.last s).castSucc).comp zPrev.continuous).comp ?_
              refine Continuous.subtype_mk ?_ _
              exact continuous_const.min (continuous_subtype_val.add continuous_const)
            · intro ω hω
              have harg : ω.1 / h + M.cExt i = 0 := by
                rw [← hω, neg_mul, neg_div, mul_div_cancel_right₀ _ hh0, neg_add_cancel]
              have hpt : (⟨min 0 (ω.1 + M.cExt i * h),
                  ⟨by have := mul_nonneg (M.cExt_nonneg hM i) hh
                      exact le_min (by linarith) (by linarith [ω.2.1]),
                   min_le_left _ _⟩⟩ : Set.Icc (-r) 0) = z0Pt := by
                ext; dsimp only [z0Pt]; rw [← hω, neg_mul, neg_add_cancel, min_self]
              simp only [Pi.add_apply, Pi.smul_apply, matVecMul_matM_castSucc,
                matVecMul_matATilde_castSucc, matVecMul_matA_castSucc,
                M.uShiftedExt_of_ge h i hω.le, M.aTildeShiftedExt_of_ge h i _ hω.le,
                M.aShiftedExt_of_ge h i _ hω.le, harg, M.uExt_eval_zero hM i,
                M.aTildeExt_eval_zero hM i, M.aExt_eval_zero hM i, hpt]
              simp
          have hAll : ∀ idx : Fin (s + 2),
              Continuous (fun ω : Set.Icc (-r) 0 ↦
                (@Fin.lastCases (s + 1) (fun _ ↦ ℝ) zLast (stepBranch ω) idx)) := by
            intro idx
            obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last idx
            · simp only [Fin.lastCases_castSucc]
              exact hComp i
            · simp only [Fin.lastCases_last]
              exact continuous_const
          exact continuous_pi hAll }

private lemma exactStepAux_isTSRKStepMatrix (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    (hr : 0 ≤ r) (f : ℝ → HistorySpace r ℝ → ℝ) (hfIndep : ∀ t φ ψ, f t φ = f t ψ)
    (t0 h : ℝ) (hh : 0 < h) (y : ℝ → ℝ) (hy : Continuous y) (n : ℕ) :
    M.IsTSRKStepMatrix hM f (t0 + (n : ℝ) * h) h hh.le
      (exactStepAux M hM hr f t0 h hh.le y hy n)
      (exactStepAux M hM hr f t0 h hh.le y hy (n + 1)) := by
  have hRHS_indep : ∀ t (z1 z2 : Fin (s + 2) → HistorySpace r ℝ),
      M.stageRHS f t h z1 = M.stageRHS f t h z2 := by
    intro t z1 z2
    ext idx
    refine Fin.lastCases (by simp) (fun j ↦ ?_) idx
    refine Fin.lastCases (by simp) (fun k ↦ ?_) j
    simp only [stageRHS_castSucc_castSucc]
    exact hfIndep _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro i ω hω
    have hRHS_eq :
        M.stageRHS f (t0 + (n : ℝ) * h + h) h
            (stageComponent (exactStepAux M hM hr f t0 h hh.le y hy (n + 1))) =
          M.stageRHS f (t0 + (n : ℝ) * h + h) h
            (stageComponent (exactStepAux M hM hr f t0 h hh.le y hy n)) :=
      hRHS_indep _ _ _
    rw [show t0 + (n : ℝ) * h + h = t0 + (n : ℝ) * h + h from rfl, hRHS_eq]
    dsimp only [exactStepAux]
    simp only [hh.ne', ↓reduceDIte, ContinuousMap.coe_mk, Fin.lastCases_castSucc, hω, ↓reduceIte]
  · intro i ω hω
    dsimp only [exactStepAux]
    by_cases hge : -M.cExt i * h ≤ ω.1
    · have heq : ω.1 = -M.cExt i * h := le_antisymm hω hge
      have harg : ω.1 / h + M.cExt i = 0 := by
        rw [heq, neg_mul, neg_div, mul_div_cancel_right₀ _ hh.ne', neg_add_cancel]
      have hpt : (⟨0, ⟨by linarith [ω.2.1, ω.2.2], le_rfl⟩⟩ : Set.Icc (-r) 0) =
          ⟨ω.1 + M.cExt i * h,
            ⟨by have := mul_nonneg (M.cExt_nonneg hM i) hh.le; linarith [ω.2.1],
             by linarith [hω]⟩⟩ := by
        ext; dsimp only; linarith
      simp only [hh.ne', ↓reduceDIte, ContinuousMap.coe_mk, Fin.lastCases_castSucc, hge, ↓reduceIte,
        Pi.add_apply, Pi.smul_apply, matVecMul_matM_castSucc,
        matVecMul_matATilde_castSucc, matVecMul_matA_castSucc,
        M.uShiftedExt_of_ge h i hge, harg, M.uExt_eval_zero hM i,
        sub_self, zero_smul, one_smul, zero_add]
      have hS1 : ∑ k : Fin s, M.aTildeShiftedExt h i k ω.1 •
          M.stageRHS f (t0 + (n : ℝ) * h) h
            (stageComponent (exactStepAux M hM hr f t0 h hh.le y hy n)) k.castSucc.castSucc = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [M.aTildeShiftedExt_of_ge h i k hge, harg, M.aTildeExt_eval_zero hM i k, zero_smul]
      have hS2 : ∑ k : Fin s, M.aShiftedExt h i k ω.1 •
          M.stageRHS f (t0 + (n : ℝ) * h + h) h
            (stageComponent (exactStepAux M hM hr f t0 h hh.le y hy n)) k.castSucc.castSucc = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [M.aShiftedExt_of_ge h i k hge, harg, M.aExt_eval_zero hM i k, zero_smul]
      rw [hS1, hS2, smul_zero, add_zero, add_zero]
      exact congrArg (fun x ↦ exactStepAux M hM hr f t0 h hh.le y hy n x (Fin.last s).castSucc)
        hpt
    · simp only [hh.ne', ↓reduceDIte, ContinuousMap.coe_mk, Fin.lastCases_castSucc, hge, ↓reduceIte]
      have hmin : min 0 (ω.1 + M.cExt i * h) = ω.1 + M.cExt i * h :=
        min_eq_right (by linarith)
      exact congrArg (fun x ↦ exactStepAux M hM hr f t0 h hh.le y hy n x (Fin.last s).castSucc)
        (Subtype.ext hmin)
  · intro ω
    dsimp only [exactStepAux]
    simp [hh.ne']

private lemma sum_Icc_geomPartialSum_lower {v0 : ℝ} (hv0 : 0 ≤ v0) (hv2 : v0 < 2) (n : ℕ)
    (hn : 1 ≤ n) :
    (n : ℝ) - 1 - 2 / (2 - v0) ≤ (2 - v0) * ∑ k ∈ Finset.Icc 1 n, geomPartialSum v0 k := by
  have hden : 0 < 2 - v0 := by linarith
  have habs1 : |v0 - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpow_le : ∀ k : ℕ, |(v0 - 1) ^ k| ≤ 1 := fun k ↦ by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) habs1
  have hgeom_sum : |(2 - v0) * ∑ k ∈ Finset.Icc 1 n, (v0 - 1) ^ k| ≤ 2 := by
    have hid :
        (2 - v0) * ∑ k ∈ Finset.Icc 1 n, (v0 - 1) ^ k = (v0 - 1) - (v0 - 1) ^ (n + 1) := by
      have h1 : 2 - v0 = 1 - (v0 - 1) := by ring
      have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [h1, Finset.mul_sum, hIcc]
      calc
        ∑ k ∈ Finset.Ico 1 (n + 1), (1 - (v0 - 1)) * (v0 - 1) ^ k
            = ∑ k ∈ Finset.Ico 1 (n + 1), ((v0 - 1) ^ k - (v0 - 1) ^ (k + 1)) := by
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (v0 - 1) ^ 1 - (v0 - 1) ^ (n + 1) := by
              have hs := Finset.sum_Ico_sub (fun k ↦ (v0 - 1) ^ k) (by omega : 1 ≤ n + 1)
              have hneg :
                  ∑ k ∈ Finset.Ico 1 (n + 1), ((v0 - 1) ^ k - (v0 - 1) ^ (k + 1)) =
                    -∑ k ∈ Finset.Ico 1 (n + 1), ((v0 - 1) ^ (k + 1) - (v0 - 1) ^ k) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
              linarith
        _ = (v0 - 1) - (v0 - 1) ^ (n + 1) := by rw [pow_one]
    rw [hid]
    calc
      |(v0 - 1) - (v0 - 1) ^ (n + 1)| ≤ |v0 - 1| + |(v0 - 1) ^ (n + 1)| := abs_sub _ _
      _ = |(v0 - 1) ^ 1| + |(v0 - 1) ^ (n + 1)| := by rw [pow_one]
      _ ≤ 1 + 1 := add_le_add (hpow_le 1) (hpow_le (n + 1))
      _ = 2 := by norm_num
  have hsum_abs : |∑ k ∈ Finset.Icc 1 n, (v0 - 1) ^ k| ≤ 2 / (2 - v0) := by
    rw [abs_mul, abs_of_pos hden] at hgeom_sum
    exact (le_div_iff₀' hden).mpr hgeom_sum
  have hsum_lower : -(2 / (2 - v0)) ≤ -∑ k ∈ Finset.Icc 1 n, (v0 - 1) ^ k :=
    neg_le_neg (le_trans (le_abs_self _) hsum_abs)
  have hsum_eq : (2 - v0) * ∑ k ∈ Finset.Icc 1 n, geomPartialSum v0 k =
      ∑ k ∈ Finset.Icc 1 n, (1 - (v0 - 1) ^ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ two_sub_mul_geomPartialSum v0 k
  rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have hcard : (n + 1 - 1 : ℕ) = n := by omega
  rw [hcard]
  linarith [hsum_lower]

/-- **Theorem 3.11 (necessity of $\Gamma_{\widetilde{q}+1}(1) = 0$ for convergence)**: If a
zero-stable valid TSRK method has uniform stage order $\widetilde{q}$ and achieves discrete (or
uniform) convergence of order $\widetilde{q} + 1$ on the scalar monomial test equation
$y'(t) = (\widetilde{q}+1) t^{\widetilde{q}}$ starting from $z^{[0]} = Z^{[0]}$, then
necessarily $\Gamma_{\widetilde{q}+1}(1) = 0$. (In contrast, vanishing of $\Gamma_{\widetilde{q}+1}$
off $\alpha = 1$ is not necessary for uniform convergence of order $\widetilde{q} + 1$.) -/
theorem gamma_one_eq_zero_of_discreteConvergence (M : TSRKMethod s) (hM : M.IsBasicValid)
    (hZero : M.IsZeroStable) {r : ℝ} (hr : 0 < r) (qTilde : ℕ)
    (hOrder : M.HasUniformStageOrderCond qTilde)
    (z : ℝ → ℕ → StageHistorySpace s r ℝ)
    (hSteps :
      let m := qTilde + 1
      let f : ℝ → HistorySpace r ℝ → ℝ := fun t _ ↦ (m : ℝ) * t ^ (m - 1)
      let N : ℝ → ℕ := fun h ↦ max 2 (Nat.floor (1 / h))
      ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
        M.IsTSRKStepMatrix hM f (0 + (k : ℝ) * h) h hh.le (z h k) (z h (k + 1)))
    (hz0 :
      let m := qTilde + 1
      let y : ℝ → ℝ := fun t ↦ t ^ m
      ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h),
        z h 0 = exactStageSeq M hM y 0 h hh.le 0 (Continuous.continuousOn (by fun_prop)))
    (hConv :
      let m := qTilde + 1
      let y : ℝ → ℝ := fun t ↦ t ^ m
      let N : ℝ → ℕ := fun h ↦ max 2 (Nat.floor (1 / h))
      let qErr : ℝ → ℕ → StageHistorySpace s r ℝ := fun h k ↦
        if hk : 0 ≤ h then
          globalError (exactStageSeq M hM y 0 h hk k (Continuous.continuousOn (by fun_prop)))
            (z h k)
        else 0
      HasDiscreteConvergence hr.le qErr N (fun h ↦ by
        exact (by norm_num : 1 ≤ 2).trans (le_max_left 2 (Nat.floor (1 / h)))) m) :
    (M.gammaPoly (qTilde + 1)).eval 1 = 0 := by
  dsimp only at hSteps hz0 hConv
  let m := qTilde + 1
  let y : ℝ → ℝ := fun t ↦ t ^ m
  let f : ℝ → HistorySpace r ℝ → ℝ := fun t _ ↦ (m : ℝ) * t ^ (m - 1)
  let N : ℝ → ℕ := fun h ↦ max 2 (Nat.floor (1 / h))
  let φ0 : HistorySpace r ℝ := ⟨fun θ ↦ (-r + θ.1) ^ m, by fun_prop⟩
  have hySmooth : ContDiff ℝ ⊤ y := contDiff_monomial m
  have hSol : IsRFDESolution f (-r) (M.maxAbsNode + 2) φ0 y := by
    refine ⟨Continuous.continuousOn (by fun_prop), fun θ ↦ rfl, fun t _ ↦ ?_⟩
    convert (hasDerivAt_pow m t).hasDerivWithinAt using 1
  have hyCont : ContDiffOn ℝ (m + 1) y (Set.Icc (-r) (M.maxAbsNode + 2)) :=
    (hySmooth.of_le le_top).contDiffOn
  have hZeroDeriv : ∀ z ∈ Set.Icc (-r) (M.maxAbsNode + 2),
      iteratedDerivWithin (m + 1) y (Set.Icc (-r) (M.maxAbsNode + 2)) z = 0 := by
    intro z hz
    have hU :=
      uniqueDiffOn_Icc (by linarith [M.one_le_maxAbsNode] : (-r : ℝ) < M.maxAbsNode + 2)
    rw [iteratedDerivWithin_eq_iteratedDeriv hU (hySmooth.of_le le_top).contDiffAt hz,
      iteratedDeriv_monomial_top m (m + 1) (Nat.lt_succ_self m) z]
  obtain ⟨hv0_lo, hv0_hi⟩ := M.isZeroStable_iff.mp hZero
  set v0 := M.uShiftedExt 0 (Fin.last s) 0
  have hden_pos : 0 < 2 - v0 := by linarith
  by_contra hNe
  rw [hasDiscreteConvergence_def, Asymptotics.isBigO_iff] at hConv
  obtain ⟨C, hC⟩ := hConv
  let gAbs : ℝ := |(M.gammaPoly m).eval 1| * (m.factorial : ℝ)
  have hgPos : 0 < gAbs := mul_pos (abs_pos.mpr hNe) (Nat.cast_pos.mpr (Nat.factorial_pos m))
  let B := |C| + 1
  have hB_pos : 0 < B := by positivity
  let H0 : ℝ := min (min r 1) (min (1 / (8 + 8 / (2 - v0))) (gAbs / (4 * (2 - v0) * B + 1)))
  have hH0_pos : 0 < H0 := by dsimp only [H0]; positivity
  have hSmall : ∃ (h : ℝ) (hh0 : 0 < h), h ≤ 1 ∧ h ≤ r ∧ M.maxAbsNode * h ≤ r ∧
      (1 + M.maxAbsNode) * h ≤ M.maxAbsNode + 1 ∧ h ≤ 1 / (8 + 8 / (2 - v0)) ∧
      h < gAbs / (4 * (2 - v0) * B) ∧
      (∀ (k : ℕ), k < N h →
        M.IsTSRKStepMatrix hM f (0 + (k : ℝ) * h) h hh0.le (z h k) (z h (k + 1))) ∧
      (z h 0 = exactStageSeq M hM y 0 h hh0.le 0 (Continuous.continuousOn (by fun_prop))) ∧
      ‖Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr ((by norm_num : 1 ≤ 2).trans (le_max_left _ _)))
        (fun n ↦ ‖(if hk : 0 ≤ h then
            globalError (exactStageSeq M hM y 0 h hk n (Continuous.continuousOn (by fun_prop)))
              (z h n)
          else 0) ⟨0, ⟨by linarith, le_rfl⟩⟩ (Fin.last s).castSucc‖)‖ ≤
        C * ‖h ^ m‖ := by
    have hEv := hC.and (hSteps.and hz0)
    rw [eventually_nhdsWithin_Ioi_zero_iff] at hEv
    obtain ⟨δ, hδ_pos, hδ⟩ := hEv
    let h := min (min (δ / 2) H0) (min (r / (2 * M.maxAbsNode)) (gAbs / (8 * (2 - v0) * B)))
    have hh0 : 0 < h := by
      have hm1 := M.one_le_maxAbsNode
      dsimp only [h]; positivity
    have hhδ : h < δ := by
      have h1 : h ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hhH : h ≤ H0 := (min_le_left _ _).trans (min_le_right _ _)
    have hhR : h ≤ r := hhH.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hh1 : h ≤ 1 := hhH.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hhMax : M.maxAbsNode * h ≤ r := by
      have h1 : h ≤ r / (2 * M.maxAbsNode) := (min_le_right _ _).trans (min_le_left _ _)
      have hm1 := M.one_le_maxAbsNode
      have h2 : 2 * M.maxAbsNode * h ≤ r :=
        (le_div_iff₀' (by positivity : 0 < 2 * M.maxAbsNode)).mp h1
      nlinarith
    have hh8 : h ≤ 1 / (8 + 8 / (2 - v0)) :=
      hhH.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hhCmp : h < gAbs / (4 * (2 - v0) * B) := by
      have h1 : h ≤ gAbs / (8 * (2 - v0) * B) := (min_le_right _ _).trans (min_le_right _ _)
      have hden0 : 0 < 8 * (2 - v0) * B := by positivity
      have heq : 2 * (gAbs / (8 * (2 - v0) * B)) = gAbs / (4 * (2 - v0) * B) := by
        field_simp [hden0.ne']; ring
      linarith
    obtain ⟨hC_h, hSt_h, hz0_h⟩ := hδ h hh0 hhδ
    exact ⟨h, hh0, hh1, hhR, hhMax, by nlinarith [M.one_le_maxAbsNode], hh8, hhCmp,
      hSt_h hh0, hz0_h hh0, hC_h⟩
  obtain ⟨h, hh0, hh1, hhR, hMaxR, hHiB, hh8, hhCmp, hSteps', hz0', hBnd⟩ := hSmall
  have hStepBound : ∀ j : Fin (s + 1), M.cExt j * h ≤ r := fun j ↦ by
    have hcj : M.cExt j ≤ M.maxAbsNode := (abs_le.mp (M.abs_cExt_le_maxAbsNode j)).2
    nlinarith
  have hHalf_le : (1 / 2 : ℝ) * (1 / h) ≤ (N h : ℝ) - 1 - 2 / (2 - v0) := by
    set invh := 1 / h
    set q2 := 2 / (2 - v0)
    have hfl : invh - 1 < (Nat.floor invh : ℝ) := Nat.sub_one_lt_floor invh
    have hXpos : 0 < 8 + 4 * q2 := by
      have : (0 : ℝ) < q2 := by dsimp only [q2]; positivity
      linarith
    have hprod : h * (8 + 4 * q2) ≤ 1 := by
      have hh8' : h ≤ 1 / (8 + 4 * q2) := by
        refine hh8.trans_eq ?_
        dsimp only [q2]; ring
      exact (le_div_iff₀ hXpos).mp hh8'
    have hle1 : 8 + 4 * q2 ≤ invh := by
      dsimp only [invh]
      rw [le_div_iff₀ hh0]
      linarith
    have hN_fl : (Nat.floor invh : ℝ) ≤ (N h : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.floor invh)
    have h2pos : 0 < q2 := by dsimp only [q2]; positivity
    have hsub1 : (1 / 2 : ℝ) * invh ≤ invh - (4 + 2 * q2) := by linarith
    have hsub2 : invh - (4 + 2 * q2) ≤ (N h : ℝ) - 1 - q2 := by linarith
    exact hsub1.trans hsub2
  have hNh_bound : (N h : ℝ) * h ≤ 1 := by
    have hle8 : 8 ≤ 1 / h := by
      have hXpos : 0 < 8 + 8 / (2 - v0) := by positivity
      have hprod : h * (8 + 8 / (2 - v0)) ≤ 1 := (le_div_iff₀ hXpos).mp hh8
      have h1 : 8 + 8 / (2 - v0) ≤ 1 / h := (le_div_iff₀ hh0).mpr (by linarith)
      linarith [show (0 : ℝ) < 8 / (2 - v0) by positivity]
    have hfl_ge : 8 ≤ Nat.floor (1 / h) := Nat.le_floor hle8
    have hNeq : N h = Nat.floor (1 / h) := max_eq_right (by omega)
    dsimp only [N] at hNeq ⊢
    rw [hNeq]
    calc
      (Nat.floor (1 / h) : ℝ) * h ≤ (1 / h) * h :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hh0.le
      _ = 1 := by rw [div_mul_cancel₀ 1 hh0.ne']
  have hyContAll : ∀ k ≤ N h,
      ContinuousOn y (Set.Icc (0 - r - h) (0 + ((k : ℝ) + M.maxAbsNode) * h)) :=
    fun _ _ ↦ Continuous.continuousOn (by fun_prop)
  have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
  have hunroll := M.globalError_zero_unrolled hM hr.le hh0 (N h) hyContAll (z h) hSteps'
  dsimp only at hunroll
  have hRHS_indep : ∀ t (z1 z2 : Fin (s + 2) → HistorySpace r ℝ),
      M.stageRHS f t h z1 = M.stageRHS f t h z2 := by
    intro t z1 z2
    ext idx
    refine Fin.lastCases (by simp) (fun j ↦ ?_) idx
    refine Fin.lastCases (by simp) (fun k ↦ ?_) j
    simp [stageRHS_castSucc_castSucc, f]
  have hq0_zero :
      globalError (exactStageSeq M hM y 0 h hh0.le 0 (hyContAll 0 (Nat.zero_le _)))
        (z h 0) ⟨0, h0r⟩ = 0 := by
    rw [globalError_apply, hz0', sub_self]
  have hd_val : ∀ (l : ℕ) (hl : l < N h),
      localDefect M hM f y 0 h hh0.le l (hyContAll l hl.le) (hyContAll (l + 1) hl)
          ⟨0, h0r⟩ (Fin.last s).castSucc =
        -((M.gammaPoly m).eval 1 * (m.factorial : ℝ) * h ^ (m - 1)) := by
    intro l hl
    have hSol2 : IsRFDESolution f (-2 * r) (M.maxAbsNode + 2)
        ⟨fun θ ↦ (-2 * r + θ.1) ^ m, by fun_prop⟩ y := by
      refine ⟨Continuous.continuousOn (by fun_prop), fun θ ↦ rfl, fun t _ ↦ ?_⟩
      convert (hasDerivAt_pow m t).hasDerivWithinAt using 1
    have hyCont2 : ContDiffOn ℝ (m + 1) y (Set.Icc (-2 * r) (M.maxAbsNode + 2)) :=
      (hySmooth.of_le le_top).contDiffOn
    have hZero2 : ∀ z ∈ Set.Icc (-2 * r) (M.maxAbsNode + 2),
        iteratedDerivWithin (m + 1) y (Set.Icc (-2 * r) (M.maxAbsNode + 2)) z = 0 := by
      intro z hz
      have hU :=
        uniqueDiffOn_Icc (by linarith [M.one_le_maxAbsNode] : (-2 * r : ℝ) < M.maxAbsNode + 2)
      rw [iteratedDerivWithin_eq_iteratedDeriv hU (hySmooth.of_le le_top).contDiffAt hz,
        iteratedDeriv_monomial_top m (m + 1) (Nat.lt_succ_self m) z]
    have hα : (1 : ℝ) ∈ Set.Icc (0 : ℝ) (M.cExt (Fin.last s)) := by simp
    have hω0 : (1 - M.cExt (Fin.last s)) * h = 0 := by simp
    have hωMem : (1 - M.cExt (Fin.last s)) * h ∈ Set.Icc (-r) 0 := by rw [hω0]; exact h0r
    have hnLo : -2 * r ≤ 0 + (l : ℝ) * h - h := by
      have hl0 : (0 : ℝ) ≤ (l : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh0.le
      linarith
    have hnHi : 0 + (((l + 1 : ℕ) : ℝ) + M.maxAbsNode) * h ≤ M.maxAbsNode + 2 := by
      have hlN : ((l + 1 : ℕ) : ℝ) ≤ (N h : ℝ) := by exact_mod_cast hl
      have hlh : ((l + 1 : ℕ) : ℝ) * h ≤ 1 :=
        (mul_le_mul_of_nonneg_right hlN hh0.le).trans hNh_bound
      linarith
    have hQuad := localDefect_apply_eq_quadDefect M hM (a := -2 * r) (b := M.maxAbsNode + 2)
      (t0 := 0) hSol2 (by linarith [M.one_le_maxAbsNode]) hh0 hStepBound l hnLo hnHi
      (hyContAll l hl.le) (hyContAll (l + 1) hl) (Fin.last s) hα hωMem
    have hl0 : (0 : ℝ) ≤ (l : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh0.le
    have hl1 : ((l + 1 : ℕ) : ℝ) * h ≤ 1 := by
      have hlN : ((l + 1 : ℕ) : ℝ) ≤ (N h : ℝ) := by exact_mod_cast hl
      exact (mul_le_mul_of_nonneg_right hlN hh0.le).trans hNh_bound
    have hlt1 : (l : ℝ) * h ≤ 1 := by
      have hle : (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ l
      exact (mul_le_mul_of_nonneg_right hle hh0.le).trans hl1
    have htPrevMem : 0 + (l : ℝ) * h ∈ Set.Icc (-2 * r) (M.maxAbsNode + 2) :=
      ⟨by linarith, by linarith [M.one_le_maxAbsNode]⟩
    have hExact := M.quadDefect_eq_neg_sum_of_iteratedDeriv_eq_zero
      (a := -2 * r) (b := M.maxAbsNode + 2) (tPrev := 0 + (l : ℝ) * h) (h := h) (α := 1)
      (Nat.succ_pos m) hh0.le hyCont2 htPrevMem
      ⟨hnLo, by linarith [htPrevMem.2]⟩
      (fun j ↦ by
        have hcj0 : 0 ≤ M.c j := hM.1 j
        have hcj : M.c j ≤ M.maxAbsNode := by
          simpa using (abs_le.mp (M.abs_cExt_le_maxAbsNode j.castSucc)).2
        exact ⟨by nlinarith [htPrevMem.1], by nlinarith [M.one_le_maxAbsNode]⟩)
      (fun j ↦ by
        have hcj0 : 0 ≤ M.c j := hM.1 j
        have hcj : M.c j ≤ M.maxAbsNode := by
          simpa using (abs_le.mp (M.abs_cExt_le_maxAbsNode j.castSucc)).2
        exact ⟨by nlinarith [htPrevMem.1], by nlinarith [M.one_le_maxAbsNode]⟩)
      (Fin.last s) ⟨by linarith [htPrevMem.1], by
        have : (0 : ℝ) + (l : ℝ) * h + 1 * h = 0 + ((l + 1 : ℕ) : ℝ) * h := by push_cast; ring
        linarith [M.one_le_maxAbsNode]⟩ hZero2
    rw [hExact, Nat.succ_sub_one] at hQuad
    have hSplit : Finset.Icc 1 m = Finset.Icc 1 qTilde ∪ {m} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hSumEq :
        -∑ k ∈ Finset.Icc 1 m,
          ((M.gammaStagePoly (Fin.last s) k).eval 1 * h ^ k) •
            iteratedDerivWithin k y (Set.Icc (-2 * r) (M.maxAbsNode + 2)) (0 + (l : ℝ) * h) =
        -((M.gammaPoly m).eval 1 * h ^ m * (m.factorial : ℝ)) := by
      rw [hSplit, Finset.sum_union (by simp; omega), Finset.sum_singleton]
      have hLow : ∑ k ∈ Finset.Icc 1 qTilde,
          ((M.gammaStagePoly (Fin.last s) k).eval 1 * h ^ k) •
            iteratedDerivWithin k y (Set.Icc (-2 * r) (M.maxAbsNode + 2)) (0 + (l : ℝ) * h) =
          0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk0 := (hOrder k hk).1 1 ⟨zero_le_one, le_rfl⟩
        change ((M.gammaPoly k).eval 1 * h ^ k) • _ = 0
        simp [hk0]
      rw [hLow, zero_add]
      have hU :=
        uniqueDiffOn_Icc (by linarith [M.one_le_maxAbsNode] : (-2 * r : ℝ) < M.maxAbsNode + 2)
      have hDerivM :
          iteratedDerivWithin m y (Set.Icc (-2 * r) (M.maxAbsNode + 2)) (0 + (l : ℝ) * h) =
            (m.factorial : ℝ) := by
        rw [iteratedDerivWithin_eq_iteratedDeriv hU (hySmooth.of_le le_top).contDiffAt htPrevMem,
          iteratedDeriv_monomial_self m _]
      change -(((M.gammaPoly m).eval 1 * h ^ m) •
        iteratedDerivWithin m y (Set.Icc (-2 * r) (M.maxAbsNode + 2)) (0 + (l : ℝ) * h)) = _
      rw [hDerivM, smul_eq_mul]
    rw [hSumEq] at hQuad
    have hSub0 : (⟨(1 - M.cExt (Fin.last s)) * h, hωMem⟩ : Set.Icc (-r) 0) = ⟨0, h0r⟩ :=
      Subtype.ext hω0
    rw [hSub0, smul_eq_mul] at hQuad
    have hmPow : h ^ m = h * h ^ (m - 1) := by
      dsimp only [m]; rw [Nat.add_sub_cancel, pow_succ']
    have hMul : h * localDefect M hM f y 0 h hh0.le l (hyContAll l hl.le)
        (hyContAll (l + 1) hl) ⟨0, h0r⟩ (Fin.last s).castSucc =
        h * -((M.gammaPoly m).eval 1 * (m.factorial : ℝ) * h ^ (m - 1)) := by
      rw [hQuad, hmPow]; ring
    exact mul_left_cancel₀ hh0.ne' hMul
  have hMatRow : ∀ (k : ℕ) (w : Fin (s + 2) → ℝ), w (Fin.last (s + 1)) = 0 →
      matVecMul ((M.matM 0 0) ^ k) w (Fin.last s).castSucc =
        geomPartialSum v0 (k + 1) * w (Fin.last s).castSucc := by
    intro k w hw
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, matVecMul_one]; simp
    · rw [M.matM_zero_pow hk, matVecMul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hColLast : ∀ x : Fin s,
          twoColUnitRowMatrix
            (fun i ↦ (1 - M.uShiftedExt 0 i 0) * geomPartialSum v0 (k - 1) +
              M.uShiftedExt 0 i 0 * geomPartialSum v0 k)
            (geomPartialSum v0 k) (Fin.last s).castSucc x.castSucc.castSucc = 0 := by
        intro x
        have hne1 : x.castSucc.castSucc ≠ (Fin.last s).castSucc := by
          intro heq
          have := congrArg Fin.val heq
          simp only [Fin.val_castSucc, Fin.val_last] at this
          omega
        have hne2 : x.castSucc.castSucc ≠ Fin.last (s + 1) := Fin.castSucc_ne_last x.castSucc
        rw [twoColUnitRowMatrix_apply_castSucc]
        simp [hne1, hne2]
      have hzeroSum : ∑ x : Fin s,
          twoColUnitRowMatrix
            (fun i ↦ (1 - M.uShiftedExt 0 i 0) * geomPartialSum v0 (k - 1) +
              M.uShiftedExt 0 i 0 * geomPartialSum v0 k)
            (geomPartialSum v0 k) (Fin.last s).castSucc x.castSucc.castSucc •
            w x.castSucc.castSucc = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [hColLast x, zero_smul]
      rw [hzeroSum, zero_add, hw, smul_zero, add_zero, twoColUnitRowMatrix_apply_castSucc_self,
        smul_eq_mul]
      congr 1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, geomPartialSum_succ]
      ring
  have hqN_eq :
      (globalError (exactStageSeq M hM y 0 h hh0.le (N h) (hyContAll (N h) le_rfl))
          (z h (N h))) ⟨0, h0r⟩ (Fin.last s).castSucc =
        -((M.gammaPoly m).eval 1 * (m.factorial : ℝ) * h ^ m *
          ∑ k ∈ Finset.Icc 1 (N h), geomPartialSum v0 k) := by
    have heval := congrFun hunroll (Fin.last s).castSucc
    have hMv0 : matVecMul ((M.matM 0 0) ^ N h)
        (globalError (exactStageSeq M hM y 0 h hh0.le 0 (hyContAll 0 (Nat.zero_le _))) (z h 0)
          ⟨0, h0r⟩) = 0 := by
      rw [hq0_zero]; ext idx; simp [matVecMul_apply]
    rw [hMv0] at heval
    let termFun : ℕ → Fin (s + 2) → ℝ := fun l ↦
      if hl : l < N h then
        matVecMul ((M.matM 0 0) ^ (N h - 1 - l) * M.matATilde h 0)
          (M.stageRHS f (0 + (l : ℝ) * h) h
            (stageComponent (exactStageSeq M hM y 0 h hh0.le l (hyContAll l hl.le))) -
            M.stageRHS f (0 + (l : ℝ) * h) h (stageComponent (z h l))) +
        matVecMul ((M.matM 0 0) ^ (N h - 1 - l) * M.matA h 0)
          (M.stageRHS f (0 + ((l + 1 : ℕ) : ℝ) * h) h
            (stageComponent (exactStageSeq M hM y 0 h hh0.le (l + 1) (hyContAll (l + 1) hl))) -
            M.stageRHS f (0 + ((l + 1 : ℕ) : ℝ) * h) h (stageComponent (z h (l + 1)))) +
        matVecMul ((M.matM 0 0) ^ (N h - 1 - l))
          (localDefect M hM f y 0 h hh0.le l (hyContAll l hl.le)
            (hyContAll (l + 1) hl) ⟨0, h0r⟩)
      else 0
    have hLHS_eq :
        (globalError (exactStageSeq M hM y 0 h hh0.le (N h) (hyContAll (N h) le_rfl))
            (z h (N h))) ⟨0, h0r⟩ (Fin.last s).castSucc =
          h * (∑ l ∈ Finset.range (N h), termFun l (Fin.last s).castSucc) := by
      refine heval.trans ?_
      change (0 + h • ∑ l ∈ Finset.range (N h), termFun l) (Fin.last s).castSucc =
        h * ∑ l ∈ Finset.range (N h), termFun l (Fin.last s).castSucc
      simp only [zero_add, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hterm : ∀ l ∈ Finset.range (N h),
        termFun l (Fin.last s).castSucc =
          geomPartialSum v0 (N h - l) *
            (-((M.gammaPoly m).eval 1 * (m.factorial : ℝ) * h ^ (m - 1))) := by
      intro l hl_mem
      have hl : l < N h := Finset.mem_range.mp hl_mem
      dsimp only [termFun]
      simp only [hl, ↓reduceDIte, Pi.add_apply]
      rw [hRHS_indep (0 + (l : ℝ) * h) _ _,
        hRHS_indep (0 + ((l + 1 : ℕ) : ℝ) * h) _ _, sub_self, sub_self]
      have hmz1 : matVecMul ((M.matM 0 0) ^ (N h - 1 - l) * M.matATilde h 0)
          (0 : Fin (s + 2) → ℝ) = 0 := by
        ext idx; simp [matVecMul_apply]
      have hmz2 : matVecMul ((M.matM 0 0) ^ (N h - 1 - l) * M.matA h 0)
          (0 : Fin (s + 2) → ℝ) = 0 := by
        ext idx; simp [matVecMul_apply]
      rw [hmz1, hmz2, Pi.zero_apply, zero_add, zero_add]
      have hdLast : localDefect M hM f y 0 h hh0.le l (hyContAll l hl.le)
          (hyContAll (l + 1) hl) ⟨0, h0r⟩ (Fin.last (s + 1)) = 0 := by
        rw [localDefect_apply, localDefectFun_apply_last]
      rw [hMatRow (N h - 1 - l) _ hdLast, hd_val l hl, show N h - 1 - l + 1 = N h - l by omega]
    have hsumCongr :
        ∑ l ∈ Finset.range (N h), termFun l (Fin.last s).castSucc =
        ∑ l ∈ Finset.range (N h),
          geomPartialSum v0 (N h - l) *
            (-((M.gammaPoly m).eval 1 * (m.factorial : ℝ) * h ^ (m - 1))) :=
      Finset.sum_congr rfl hterm
    have hrev :
        ∑ l ∈ Finset.range (N h), geomPartialSum v0 (N h - l) =
          ∑ k ∈ Finset.Icc 1 (N h), geomPartialSum v0 k := by
      refine Finset.sum_bij (fun l _ ↦ N h - l) ?_ ?_ ?_ ?_
      · intro l hl_mem
        have hl : l < N h := Finset.mem_range.mp hl_mem
        rw [Finset.mem_Icc]
        omega
      · intro l1 hl1 l2 hl2 heq
        have h1 : l1 < N h := Finset.mem_range.mp hl1
        have h2 : l2 < N h := Finset.mem_range.mp hl2
        omega
      · intro k hk_mem
        obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk_mem
        exact ⟨N h - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hLHS_eq, hsumCongr, ← Finset.sum_mul, hrev]
    have hmPow : h ^ m = h * h ^ (m - 1) := by
      dsimp only [m]; rw [Nat.add_sub_cancel, pow_succ']
    rw [hmPow]
    ring
  have h2N : 2 ≤ N h := le_max_left _ _
  have hSumLower : (1 / (2 * (2 - v0))) ≤
      h * ∑ k ∈ Finset.Icc 1 (N h), geomPartialSum v0 k := by
    have h1 := sum_Icc_geomPartialSum_lower hv0_lo hv0_hi (N h) (by omega)
    have h2 : (1 / 2 : ℝ) * (1 / h) ≤ (2 - v0) * ∑ k ∈ Finset.Icc 1 (N h), geomPartialSum v0 k :=
      hHalf_le.trans h1
    have h3 : (1 / 2 : ℝ) ≤ h * ((2 - v0) * ∑ k ∈ Finset.Icc 1 (N h), geomPartialSum v0 k) := by
      calc
        (1 / 2 : ℝ) = h * ((1 / 2 : ℝ) * (1 / h)) := by field_simp [hh0.ne']
        _ ≤ h * ((2 - v0) * ∑ k ∈ Finset.Icc 1 (N h), geomPartialSum v0 k) :=
          mul_le_mul_of_nonneg_left h2 hh0.le
    have h3' : (1 / 2 : ℝ) ≤ (2 - v0) * (h * ∑ k ∈ Finset.Icc 1 (N h), geomPartialSum v0 k) := by
      have hassoc : h * ((2 - v0) * ∑ k ∈ Finset.Icc 1 (N h), geomPartialSum v0 k) =
          (2 - v0) * (h * ∑ k ∈ Finset.Icc 1 (N h), geomPartialSum v0 k) := by ring
      linarith
    have hdiv : (1 / 2 : ℝ) / (2 - v0) ≤ h * ∑ k ∈ Finset.Icc 1 (N h), geomPartialSum v0 k :=
      (div_le_iff₀' hden_pos).mpr h3'
    have heq : (1 / (2 * (2 - v0)) : ℝ) = (1 / 2) / (2 - v0) := by
      field_simp [hden_pos.ne']
    rwa [heq]
  have hqN_lower : gAbs / (2 * (2 - v0)) * h ^ (m - 1) ≤
      ‖(globalError (exactStageSeq M hM y 0 h hh0.le (N h) (hyContAll (N h) le_rfl))
        (z h (N h))) ⟨0, h0r⟩ (Fin.last s).castSucc‖ := by
    rw [hqN_eq, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul,
      Nat.abs_cast, abs_of_nonneg (pow_nonneg hh0.le _)]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 (N h), geomPartialSum v0 k := by
      have hpos : 0 < h * ∑ k ∈ Finset.Icc 1 (N h), geomPartialSum v0 k :=
        lt_of_lt_of_le (by positivity) hSumLower
      exact nonneg_of_mul_nonneg_right hpos.le hh0
    rw [abs_of_nonneg hsum_nn]
    have hmPow : h ^ m = h * h ^ (m - 1) := by
      dsimp only [m]; rw [Nat.add_sub_cancel, pow_succ']
    rw [hmPow]
    have hmul_eq : |(M.gammaPoly m).eval 1| * (m.factorial : ℝ) * (h * h ^ (m - 1)) *
        ∑ k ∈ Finset.Icc 1 (N h), geomPartialSum v0 k =
        gAbs * (h * ∑ k ∈ Finset.Icc 1 (N h), geomPartialSum v0 k) * h ^ (m - 1) := by
      dsimp only [gAbs]; ring
    rw [hmul_eq]
    have hstep1 : gAbs * (1 / (2 * (2 - v0))) ≤
        gAbs * (h * ∑ k ∈ Finset.Icc 1 (N h), geomPartialSum v0 k) :=
      mul_le_mul_of_nonneg_left hSumLower hgPos.le
    have hstep2 : gAbs * (1 / (2 * (2 - v0))) * h ^ (m - 1) =
        gAbs / (2 * (2 - v0)) * h ^ (m - 1) := by ring
    rw [← hstep2]
    exact mul_le_mul_of_nonneg_right hstep1 (pow_nonneg hh0.le _)
  have hN_mem : N h ∈ Finset.Icc 1 (N h) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsup_ge : ‖(globalError (exactStageSeq M hM y 0 h hh0.le (N h) (hyContAll (N h) le_rfl))
      (z h (N h))) ⟨0, h0r⟩ (Fin.last s).castSucc‖ ≤
      Finset.sup' (Finset.Icc 1 (N h))
        (Finset.nonempty_Icc.mpr ((by norm_num : 1 ≤ 2).trans (le_max_left _ _)))
        (fun n ↦ ‖(if hk : 0 ≤ h then
            globalError (exactStageSeq M hM y 0 h hk n (Continuous.continuousOn (by fun_prop)))
              (z h n)
          else 0) ⟨0, ⟨by linarith, le_rfl⟩⟩ (Fin.last s).castSucc‖) := by
    have heq : (if hk : 0 ≤ h then
          globalError (exactStageSeq M hM y 0 h hk (N h) (Continuous.continuousOn (by fun_prop)))
            (z h (N h))
        else 0) ⟨0, ⟨by linarith, le_rfl⟩⟩ (Fin.last s).castSucc =
        (globalError (exactStageSeq M hM y 0 h hh0.le (N h) (hyContAll (N h) le_rfl))
          (z h (N h))) ⟨0, h0r⟩ (Fin.last s).castSucc := by
      simp [hh0.le]
    rw [← heq]
    exact Finset.le_sup' (fun n ↦ ‖(if hk : 0 ≤ h then
      globalError (exactStageSeq M hM y 0 h hk n (Continuous.continuousOn (by fun_prop)))
        (z h n)
      else 0) ⟨0, ⟨by linarith, le_rfl⟩⟩ (Fin.last s).castSucc‖) hN_mem
  have hsup_nn : 0 ≤ Finset.sup' (Finset.Icc 1 (N h))
      (Finset.nonempty_Icc.mpr ((by norm_num : 1 ≤ 2).trans (le_max_left _ _)))
      (fun n ↦ ‖(if hk : 0 ≤ h then
          globalError (exactStageSeq M hM y 0 h hk n (Continuous.continuousOn (by fun_prop)))
            (z h n)
        else 0) ⟨0, ⟨by linarith, le_rfl⟩⟩ (Fin.last s).castSucc‖) :=
    (norm_nonneg _).trans hsup_ge
  rw [Real.norm_eq_abs, abs_of_nonneg hsup_nn,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh0.le _)] at hBnd
  have hmPow : h ^ m = h * h ^ (m - 1) := by
    dsimp only [m]; rw [Nat.add_sub_cancel, pow_succ']
  have hCmp_B : C * h ^ m ≤ (B * h) * h ^ (m - 1) := by
    have hCB : C ≤ B := (le_abs_self C).trans (by dsimp only [B]; linarith)
    calc
      C * h ^ m = C * (h * h ^ (m - 1)) := by rw [hmPow]
      _ ≤ B * (h * h ^ (m - 1)) :=
        mul_le_mul_of_nonneg_right hCB (mul_nonneg hh0.le (pow_nonneg hh0.le _))
      _ = (B * h) * h ^ (m - 1) := by ring
  have hFinal : gAbs / (2 * (2 - v0)) * h ^ (m - 1) ≤ (B * h) * h ^ (m - 1) :=
    hqN_lower.trans (hsup_ge.trans (hBnd.trans hCmp_B))
  have hCancel := le_of_mul_le_mul_right hFinal (pow_pos hh0 (m - 1))
  have hContr : B * h < gAbs / (4 * (2 - v0)) := by
    have h1 := (lt_div_iff₀' (by positivity : 0 < 4 * (2 - v0) * B)).mp hhCmp
    have h2 : B * (4 * (2 - v0)) * h = (4 * (2 - v0) * B) * h := by ring
    exact (lt_div_iff₀' (by positivity : 0 < 4 * (2 - v0))).mpr (by linarith)
  have hHalfLt : gAbs / (4 * (2 - v0)) < gAbs / (2 * (2 - v0)) := by
    have hpos : 0 < gAbs / (4 * (2 - v0)) := by positivity
    have heq : gAbs / (2 * (2 - v0)) = 2 * (gAbs / (4 * (2 - v0))) := by
      field_simp [hden_pos.ne']; ring
    linarith
  linarith

private lemma hasDiscreteConvergence_of_hasUniformConvergence
    {r : ℝ} (hr : 0 ≤ r) {E : Type*} [NormedAddCommGroup E]
    (qErr : ℝ → ℕ → StageHistorySpace s r E) (N : ℝ → ℕ) (hN : ∀ h, 1 ≤ N h) {p : ℕ}
    (hUnif : HasUniformConvergence qErr N hN p) :
    HasDiscreteConvergence hr qErr N hN p := by
  rw [hasDiscreteConvergence_def]
  rw [hasUniformConvergence_def] at hUnif
  refine Asymptotics.IsBigO.trans ?_ hUnif
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ ?_)
  have h0r : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith, le_rfl⟩
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ((norm_nonneg _).trans
      (Finset.le_sup' (fun n ↦ ‖qErr h n ⟨0, h0r⟩ (Fin.last s).castSucc‖)
        (Finset.mem_Icc.mpr ⟨le_rfl, hN h⟩))),
    abs_of_nonneg ((norm_nonneg _).trans
      (Finset.le_sup' (fun n ↦ ‖stageComponent (qErr h n) (Fin.last s).castSucc‖)
        (Finset.mem_Icc.mpr ⟨le_rfl, hN h⟩)))]
  refine Finset.sup'_le _ _ fun n hn ↦ ?_
  have hpt : ‖qErr h n ⟨0, h0r⟩ (Fin.last s).castSucc‖ ≤
      ‖stageComponent (qErr h n) (Fin.last s).castSucc‖ := by
    simpa [stageComponent_apply] using
      norm_apply_le_historySpace (stageComponent (qErr h n) (Fin.last s).castSucc) ⟨0, h0r⟩
  exact hpt.trans (Finset.le_sup' (fun k ↦ ‖stageComponent (qErr h k) (Fin.last s).castSucc‖) hn)

/-- **Theorem 3.11 (uniform and discrete convergence equivalence)**: For a zero-stable valid TSRK
method with uniform stage order $\widetilde{q}$, convergence of order $\widetilde{q} + 1$ holds
for every smooth RFDE (with exact starting history $z^{[0]} = Z^{[0]}$) if and only if
$\Gamma_{\widetilde{q}+1}(1) = 0$. -/
theorem uniformOrder_succ_convergence_iff (M : TSRKMethod s) (hM : M.IsBasicValid)
    (hZero : M.IsZeroStable) {r : ℝ} (hr : 0 < r) (qTilde : ℕ)
    (hOrder : M.HasUniformStageOrderCond qTilde) :
    (M.gammaPoly (qTilde + 1)).eval 1 = 0 ↔
      (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (f : ℝ → HistorySpace r E → E) (L : ℝ), IsRFDELipschitz f L →
        ∀ (a b t0 T : ℝ), t0 ≤ T → a < b →
        ∀ (φInit : HistorySpace r E) (y : ℝ → E),
          IsRFDESolution f a b φInit y →
          ContDiffOn ℝ (qTilde + 2) y (Set.Icc a b) →
          ∀ (K : ℝ), (∀ z ∈ Set.Icc a b,
            ‖iteratedDerivWithin (qTilde + 2) y (Set.Icc a b) z‖ ≤ K) →
          ∀ (N : ℝ → ℕ) (hN : ∀ h, 2 ≤ N h),
            (∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (N h : ℝ) * h ≤ T - t0) →
            (∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
              a ≤ t0 - h ∧ t0 - r - h ∈ Set.Icc a b ∧ M.maxAbsNode * h ≤ r ∧
                t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b) →
            ∀ (z : ℝ → ℕ → StageHistorySpace s r E),
              (∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
                M.IsTSRKStepMatrix hM f (t0 + (k : ℝ) * h) h hh.le (z h k) (z h (k + 1))) →
              ∀ (qErr : ℝ → ℕ → StageHistorySpace s r E),
                (∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k ≤ N h →
                  ∃ hyk : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)),
                    qErr h k = globalError (exactStageSeq M hM y t0 h hh.le k hyk) (z h k)) →
                ((fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)]
                  (fun h ↦ h ^ (qTilde + 1))) →
                HasUniformStageConvergence qErr N (fun h ↦ by have := hN h; omega) (qTilde + 1) ∧
                  HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) (qTilde + 1)) := by
  constructor
  · intro hGamma1 E _ _ f L hf a b t0 T ht0T hab φInit y hSol hySmooth K hK N hN hNh hMesh
      z hSteps qErr hqErr hStart
    let dErr : ℝ → ℕ → StageHistorySpace s r E := fun h n ↦
      if hn : 1 ≤ n then
        if hh : 0 < h then
          if hlt : n - 1 < N h then
            if hBox : a ≤ t0 - r - h ∧ t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b then
              have hyPrev : ContinuousOn y
                  (Set.Icc (t0 - r - h) (t0 + (((n - 1 : ℕ) : ℝ) + M.maxAbsNode) * h)) :=
                hSol.1.mono fun x hx ↦ ⟨by linarith [hr.le, hBox.1, hx.1], hx.2.trans (by
                  have hkn : ((n - 1 : ℕ) : ℝ) ≤ (N h : ℝ) := Nat.cast_le.mpr hlt.le
                  nlinarith [hh.le])⟩
              have hyCurr : ContinuousOn y
                  (Set.Icc (t0 - r - h) (t0 + (((n - 1 + 1 : ℕ) : ℝ) + M.maxAbsNode) * h)) :=
                hSol.1.mono fun x hx ↦ ⟨by linarith [hr.le, hBox.1, hx.1], hx.2.trans (by
                  have hkn : ((n - 1 + 1 : ℕ) : ℝ) ≤ (N h : ℝ) := Nat.cast_le.mpr hlt
                  nlinarith [hh.le])⟩
              localDefect M hM f y t0 h hh.le (n - 1) hyPrev hyCurr
            else 0
          else 0
        else 0
      else 0
    have hdErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
        ∃ (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
          (hyCurr : ContinuousOn y
            (Set.Icc (t0 - r - h) (t0 + (((k + 1 : ℕ) : ℝ) + M.maxAbsNode) * h))),
          dErr h (k + 1) = localDefect M hM f y t0 h hh.le k hyPrev hyCurr := by
      have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
      refine (hSelf.and hMesh).mono fun h ⟨hh0, _, ht0rh, _, hbHi⟩ hh k hk ↦ ?_
      have hBox : a ≤ t0 - r - h ∧ t0 + ((N h : ℝ) + M.maxAbsNode) * h ≤ b := ⟨ht0rh.1, hbHi⟩
      refine ⟨hSol.1.mono fun x hx ↦ ⟨by linarith [hr.le, ht0rh.1, hx.1], hx.2.trans (by
        have hkn : (k : ℝ) ≤ (N h : ℝ) := Nat.cast_le.mpr hk.le
        nlinarith [hh.le])⟩, hSol.1.mono fun x hx ↦ ⟨by linarith [hr.le, ht0rh.1, hx.1],
        hx.2.trans (by
          have hkn : ((k + 1 : ℕ) : ℝ) ≤ (N h : ℝ) := Nat.cast_le.mpr hk
          nlinarith [hh.le])⟩, ?_⟩
      simp [dErr, hh0, hk, hBox]
    exact M.uniformOrder_succ_of_gamma_zero hM hOrder hGamma1 hr hf hZero ht0T hSol hab hySmooth
      hK hN hNh hMesh z hSteps qErr hqErr dErr hdErr hStart
  · intro hAll
    let m := qTilde + 1
    let y : ℝ → ℝ := fun t ↦ t ^ m
    let f : ℝ → HistorySpace r ℝ → ℝ := fun t _ ↦ (m : ℝ) * t ^ (m - 1)
    let N : ℝ → ℕ := fun h ↦ max 2 (Nat.floor (1 / h))
    let z : ℝ → ℕ → StageHistorySpace s r ℝ := fun h k ↦
      if hk : 0 ≤ h then exactStepAux M hM hr.le f 0 h hk y (by fun_prop) k else 0
    let qErr : ℝ → ℕ → StageHistorySpace s r ℝ := fun h k ↦
      if hk : 0 ≤ h then
        globalError (exactStageSeq M hM y 0 h hk k (Continuous.continuousOn (by fun_prop)))
          (z h k)
      else 0
    have hN : ∀ h, 2 ≤ N h := fun _ ↦ le_max_left _ _
    have hN1 : ∀ h, 1 ≤ N h := fun h ↦ (by norm_num : 1 ≤ 2).trans (hN h)
    have hRes :
        HasUniformStageConvergence qErr N (fun h ↦ by have := hN h; omega) m ∧
          HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) m := by
      refine hAll ℝ f 0 ⟨le_rfl, fun _ _ _ ↦ by simp [f]⟩ (-2 * r) (M.maxAbsNode + 2)
        0 1 (by norm_num) (by linarith [M.one_le_maxAbsNode])
        ⟨fun θ ↦ (-2 * r + θ.1) ^ m, by fun_prop⟩ y
        ⟨Continuous.continuousOn (by fun_prop), fun _ ↦ rfl, fun t _ ↦ by
          convert (hasDerivAt_pow m t).hasDerivWithinAt using 1⟩
        ((contDiff_monomial m).of_le le_top).contDiffOn 0
        (fun x hx ↦ by
          have hU :=
            uniqueDiffOn_Icc (by linarith [M.one_le_maxAbsNode] : (-2 * r : ℝ) < M.maxAbsNode + 2)
          rw [iteratedDerivWithin_eq_iteratedDeriv hU
            ((contDiff_monomial m).of_le le_top).contDiffAt hx,
            iteratedDeriv_monomial_top m (qTilde + 2) (by omega) x]
          simp)
        N hN ?_ ?_ z ?_ qErr ?_ ?_
      · have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
        have hHalf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), h ≤ 1 / 2 :=
          (continuous_id.continuousAt.eventually
            (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).filter_mono nhdsWithin_le_nhds
        refine (hSelf.and hHalf).mono fun h ⟨hh, hh2⟩ ↦ ?_
        have h2 : 2 ≤ 1 / h := (le_div_iff₀ hh).mpr (by linarith)
        have hfl : 2 ≤ Nat.floor (1 / h) := Nat.le_floor h2
        dsimp only [N]
        rw [max_eq_right hfl]
        calc
          (Nat.floor (1 / h) : ℝ) * h ≤ (1 / h) * h :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hh.le
          _ = 1 - 0 := by rw [div_mul_cancel₀ 1 hh.ne']; ring
      · have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
        have hHalf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), h ≤ 1 / 2 :=
          (continuous_id.continuousAt.eventually
            (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).filter_mono nhdsWithin_le_nhds
        have hEvMax : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), M.maxAbsNode * h ≤ r :=
          ((continuous_const.mul continuous_id).continuousAt.eventually
            (Iic_mem_nhds (by linarith : M.maxAbsNode * 0 < r))).filter_mono nhdsWithin_le_nhds
        have hEvR : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), h ≤ r :=
          (continuous_id.continuousAt.eventually (Iic_mem_nhds hr)).filter_mono nhdsWithin_le_nhds
        have hEvB : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), M.maxAbsNode * h ≤ M.maxAbsNode + 1 := by
          have h0 : M.maxAbsNode * 0 < M.maxAbsNode + 1 := by linarith [M.one_le_maxAbsNode]
          exact ((continuous_const.mul continuous_id).continuousAt.eventually
            (Iic_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
        refine (hSelf.and (hHalf.and (hEvMax.and (hEvR.and hEvB)))).mono
          fun h ⟨hh, hh2, hMax, hhR, hB⟩ ↦ ?_
        have h2 : 2 ≤ 1 / h := (le_div_iff₀ hh).mpr (by linarith)
        have hfl : 2 ≤ Nat.floor (1 / h) := Nat.le_floor h2
        have hNh1 : (N h : ℝ) * h ≤ 1 := by
          dsimp only [N]
          rw [max_eq_right hfl]
          calc
            (Nat.floor (1 / h) : ℝ) * h ≤ (1 / h) * h :=
              mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hh.le
            _ = 1 := by rw [div_mul_cancel₀ 1 hh.ne']
        refine ⟨by linarith, ⟨by linarith, by linarith [M.one_le_maxAbsNode]⟩, hMax, ?_⟩
        nlinarith
      · refine Filter.Eventually.of_forall fun h hh k _ ↦ ?_
        simp only [z, hh.le, ↓reduceDIte]
        exact M.exactStepAux_isTSRKStepMatrix hM hr.le f (fun _ _ _ ↦ rfl) 0 h hh y (by fun_prop) k
      · refine Filter.Eventually.of_forall fun h hh k _ ↦
          ⟨Continuous.continuousOn (by fun_prop), ?_⟩
        change qErr h k =
          globalError (exactStageSeq M hM y 0 h hh.le k (Continuous.continuousOn (by fun_prop)))
            (z h k)
        dsimp only [qErr]
        simp only [hh.le, ↓reduceDIte]
      · refine Asymptotics.IsBigO.of_bound 0 ?_
        have hSelf : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
        refine hSelf.mono fun h hh ↦ ?_
        have hq0 : qErr h 0 = 0 := by
          change (if hk : 0 ≤ h then
            globalError (exactStageSeq M hM y 0 h hk 0 (Continuous.continuousOn (by fun_prop)))
              (z h 0)
          else 0) = 0
          simp only [z, hh.le, ↓reduceDIte, exactStepAux, globalError_def, sub_self]
        simp [hq0]
    have hStepsZ : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
        M.IsTSRKStepMatrix hM f (0 + (k : ℝ) * h) h hh.le (z h k) (z h (k + 1)) := by
      refine Filter.Eventually.of_forall fun h hh k _ ↦ ?_
      simp only [z, hh.le, ↓reduceDIte]
      exact M.exactStepAux_isTSRKStepMatrix hM hr.le f (fun _ _ _ ↦ rfl) 0 h hh y (by fun_prop) k
    have hz0Z : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h),
        z h 0 = exactStageSeq M hM y 0 h hh.le 0 (Continuous.continuousOn (by fun_prop)) := by
      refine Filter.Eventually.of_forall fun h hh ↦ ?_
      change (if hk : 0 ≤ h then exactStepAux M hM hr.le f 0 h hk y (by fun_prop) 0 else 0) = _
      simp only [hh.le, ↓reduceDIte]
      rfl
    have hConv : HasDiscreteConvergence hr.le qErr N hN1 m :=
      hasDiscreteConvergence_of_hasUniformConvergence hr.le qErr N
        (fun h ↦ by have := hN h; omega) hRes.2
    exact M.gamma_one_eq_zero_of_discreteConvergence hM hZero hr qTilde hOrder z
      hStepsZ hz0Z hConv

end TSRKMethod

end Section3Core

end Papers.arxiv_1704_04619
